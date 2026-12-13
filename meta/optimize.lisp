;;;; meta/optimize.lisp -- Phase 4: untrusted source-to-source KC AST optimizer.
;;;;
;;;; Performs semantics-preserving (modulo fuel counts, calculus.md §8)
;;;; optimizations on checked KC core ASTs before compilation by kc/compile.lisp:
;;;;   1. Small non-recursive, non-memoized function inlining (strict L-to-R let
;;;;      bindings preserving evaluation order and aborts).
;;;;   2. Constant folding of integer primitives, known-constructor matches,
;;;;      and trivial let-var/let-int propagation.
;;;;
;;;; Zero TCB impact: results are always validated against kc/ref/interp.lisp.

(in-package #:lean4lisp.meta)

(defstruct opt-stats
  (inlined-calls 0 :type integer)
  (folded-nodes 0 :type integer)
  (before-nodes 0 :type integer)
  (after-nodes 0 :type integer))

(defun kc-ast-size (node)
  "Count the number of AST nodes in NODE."
  (let ((n 0))
    (kc-ast-walk node (lambda (x) (declare (ignore x)) (incf n)))
    n))

;;; ------------------------------------------------------------------
;;; Capture-avoiding alpha-renaming for inlining

(defvar *opt-gensym-counter* 0)

(defun fresh-kc-var (prefix)
  (incf *opt-gensym-counter*)
  (lean4lisp.kc:kc-sym (format nil "~A_~D" prefix *opt-gensym-counter*)))

(defun alpha-rename (node env)
  "Rename all bound variables in NODE according to ENV (alist of old-sym . new-sym),
creating fresh KC symbols for every newly introduced binder."
  (if (not (consp node))
      node
      (case (car node)
        (:int node)
        (:var
         (let ((hit (assoc (second node) env :test #'eq)))
           (if hit (list :var (cdr hit)) node)))
        ((:con :global :prim)
         (list* (car node) (second node)
                (mapcar (lambda (a) (alpha-rename a env)) (cddr node))))
        (:call
         (list* :call (mapcar (lambda (a) (alpha-rename a env)) (cdr node))))
        (:abort
         (list :abort (alpha-rename (second node) env)
               (alpha-rename (third node) env)))
        (:let
         (let* ((old (second node))
                (fresh (fresh-kc-var "in"))
                (e1 (alpha-rename (third node) env))
                (e2 (alpha-rename (fourth node) (acons old fresh env))))
           (list :let fresh e1 e2)))
        (:lam
         (let* ((olds (second node))
                (freshs (mapcar (lambda (x) (declare (ignore x)) (fresh-kc-var "in")) olds))
                (env2 (append (mapcar #'cons olds freshs) env)))
           (list :lam freshs (alpha-rename (third node) env2))))
        (:match
         (list* :match
                (alpha-rename (second node) env)
                (mapcar (lambda (cl)
                          (if (eq (car cl) :default)
                              (list :default (alpha-rename (second cl) env))
                              (let* ((olds (second cl))
                                     (freshs (mapcar (lambda (x) (declare (ignore x))
                                                       (fresh-kc-var "in"))
                                                     olds))
                                     (env2 (append (mapcar #'cons olds freshs) env)))
                                (list (first cl) freshs (alpha-rename (third cl) env2)))))
                        (cddr node))))
        (t node))))

;;; ------------------------------------------------------------------
;;; Constant folding & known-constructor match elimination

(defun simple-value-p (node)
  (and (consp node) (member (car node) '(:int :var))))

(defun subst-var (node var repl)
  "Replace free occurrences of VAR with REPL (a simple value :int or :var) in NODE."
  (if (not (consp node))
      node
      (case (car node)
        (:int node)
        (:var (if (eq (second node) var) repl node))
        ((:con :global :prim)
         (list* (car node) (second node)
                (mapcar (lambda (a) (subst-var a var repl)) (cddr node))))
        (:call
         (list* :call (mapcar (lambda (a) (subst-var a var repl)) (cdr node))))
        (:abort
         (list :abort (subst-var (second node) var repl)
               (subst-var (third node) var repl)))
        (:let
         (let ((x (second node))
               (e1 (subst-var (third node) var repl)))
           (if (eq x var)
               (list :let x e1 (fourth node))
               (list :let x e1 (subst-var (fourth node) var repl)))))
        (:lam
         (if (member var (second node) :test #'eq)
             node
             (list :lam (second node) (subst-var (third node) var repl))))
        (:match
         (list* :match
                (subst-var (second node) var repl)
                (mapcar (lambda (cl)
                          (if (eq (car cl) :default)
                              (list :default (subst-var (second cl) var repl))
                              (if (member var (second cl) :test #'eq)
                                  cl
                                  (list (first cl) (second cl)
                                        (subst-var (third cl) var repl)))))
                        (cddr node))))
        (t node))))

(defun fold-node (node stats)
  "Local bottom-up simplification of a single KC AST node."
  (case (car node)
    ;; 1. Constant folding on integer primitives
    (:prim
     (let ((op (symbol-name (second node)))
           (args (cddr node)))
       (cond
         ((and (= (length args) 2)
               (eq (car (first args)) :int)
               (eq (car (second args)) :int))
          (let ((a (second (first args)))
                (b (second (second args)))
                (true-n (list :con (lean4lisp.kc:kc-sym "True")))
                (false-n (list :con (lean4lisp.kc:kc-sym "False"))))
            (cond
              ((string= op "+") (incf (opt-stats-folded-nodes stats)) (list :int (+ a b)))
              ((string= op "-") (incf (opt-stats-folded-nodes stats)) (list :int (- a b)))
              ((string= op "*") (incf (opt-stats-folded-nodes stats)) (list :int (* a b)))
              ((and (string= op "div") (/= b 0))
               (incf (opt-stats-folded-nodes stats)) (list :int (floor a b)))
              ((and (string= op "mod") (/= b 0))
               (incf (opt-stats-folded-nodes stats)) (list :int (mod a b)))
              ((string= op "<")
               (incf (opt-stats-folded-nodes stats)) (if (< a b) true-n false-n))
              ((string= op "=")
               (incf (opt-stats-folded-nodes stats)) (if (= a b) true-n false-n))
              (t node))))
         ((and (= (length args) 1) (string= op "int?"))
          (cond ((eq (car (first args)) :int)
                 (incf (opt-stats-folded-nodes stats))
                 (list :con (lean4lisp.kc:kc-sym "True")))
                ((eq (car (first args)) :con)
                 (incf (opt-stats-folded-nodes stats))
                 (list :con (lean4lisp.kc:kc-sym "False")))
                (t node)))
         (t node))))
    ;; 2. Known-constructor match elimination (when constructor args are pure/simple)
    (:match
     (let ((scrut (second node))
           (clauses (cddr node)))
       (if (and (eq (car scrut) :con)
                (every #'simple-value-p (cddr scrut)))
           (let* ((ctag (second scrut))
                  (cargs (cddr scrut))
                  (hit (find-if (lambda (cl)
                                  (or (eq (car cl) :default)
                                      (and (eq (first cl) ctag)
                                           (= (length (second cl)) (length cargs)))))
                                clauses)))
             (if hit
                 (progn
                   (incf (opt-stats-folded-nodes stats))
                   (if (eq (car hit) :default)
                       (second hit)
                       (reduce (lambda (pair body)
                                 (list :let (car pair) (cdr pair) body))
                               (mapcar #'cons (second hit) cargs)
                               :from-end t
                               :initial-value (third hit))))
                 node))
           node)))
    ;; 3. Trivial let-int / let-var propagation
    (:let
     (let ((x (second node))
           (e1 (third node))
           (e2 (fourth node)))
       (if (simple-value-p e1)
           (progn
             (incf (opt-stats-folded-nodes stats))
             (subst-var e2 x e1))
           node)))
    (t node)))

;;; ------------------------------------------------------------------
;;; Small non-recursive function inlining

(defun select-inline-candidates (model max-size)
  "Return a hash-table of KC function names eligible for inlining:
non-memoized, not in any recursion SCC, and AST size <= MAX-SIZE."
  (let ((fns (meta-model-functions model))
        (recursive (make-hash-table :test 'equal))
        (cands (make-hash-table :test 'equal)))
    (dolist (scc (find-sccs fns))
      (dolist (name scc) (setf (gethash name recursive) t)))
    (maphash (lambda (name info)
               (when (and (not (fn-info-memo-p info))
                          (not (gethash name recursive))
                          (<= (kc-ast-size (fn-info-body info)) max-size))
                 (setf (gethash name cands) info)))
             fns)
    cands))

(defun inline-in-body (body candidates stats)
  "Inline calls to CANDIDATES in BODY using strict left-to-right LET bindings."
  (kc-ast-map
   (lambda (node)
     (if (eq (car node) :global)
         (let* ((gname (symbol-name (second node)))
                (callee (gethash gname candidates)))
           (if callee
               (let* ((params (mapcar #'lean4lisp.kc:kc-sym (fn-info-params callee)))
                      (args (cddr node))
                      (freshs (mapcar (lambda (p) (declare (ignore p)) (fresh-kc-var "in"))
                                      params))
                      (env (mapcar #'cons params freshs))
                      (inlined-body (alpha-rename (fn-info-body callee) env)))
                 (incf (opt-stats-inlined-calls stats))
                 (reduce (lambda (pair acc) (list :let (car pair) (cdr pair) acc))
                         (mapcar #'cons freshs args)
                         :from-end t
                         :initial-value inlined-body))
               node))
         node))
   body))

(defun optimize-kc-model (model &key (max-inline-size 10) (rounds 2))
  "Optimize every function in MODEL.
Returns (values body-overrides-ht opt-stats)."
  (let* ((*opt-gensym-counter* 0)
         (fns (meta-model-functions model))
         (cands (select-inline-candidates model max-inline-size))
         (overrides (make-hash-table :test 'equal))
         (stats (make-opt-stats)))
    (maphash (lambda (name info)
               (let ((b (fn-info-body info)))
                 (incf (opt-stats-before-nodes stats) (kc-ast-size b))
                 (setf (gethash name overrides) b)))
             fns)
    (dotimes (r rounds)
      (declare (ignore r))
      (maphash (lambda (name body)
                 (let* ((b1 (if (> max-inline-size 0)
                                (inline-in-body body cands stats)
                                body))
                        (b2 (kc-ast-map (lambda (n) (fold-node n stats)) b1)))
                   (setf (gethash name overrides) b2)))
               overrides))
    (maphash (lambda (name body)
               (declare (ignore name))
               (incf (opt-stats-after-nodes stats) (kc-ast-size body)))
             overrides)
    (values overrides stats)))

(defun emit-optimized-program (model &key (kc-paths (lean4lisp:kc-kernel-pathnames))
                                          (max-inline-size 10)
                                          (rounds 2))
  "Optimize MODEL and emit a standalone KC source string.
Returns (values source-string opt-stats)."
  (multiple-value-bind (overrides stats)
      (optimize-kc-model model :max-inline-size max-inline-size :rounds rounds)
    (values (kc-program->source model :kc-paths kc-paths :body-overrides overrides)
            stats)))
