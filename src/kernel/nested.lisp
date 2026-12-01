;;;; nested.lisp -- nested inductive types: translation to a mutual block and back.
;;;;
;;;; Normative design: doc/design/inductive.md §9.  Rule: SPECIFICATION.md
;;;; §7.7 I-NESTED.  Correctness argument: SPECIFICATION.md §7.7.1.  It is an
;;;; [ASSUMPTION] outside the published metatheory (SOUNDNESS.md R-META).
;;;;
;;;; A field type such as `List Tree` is a NESTED OCCURRENCE: the head is an
;;;; inductive type J that is already in the environment, and a type of the
;;;; block occurs in one of J's PARAMETER arguments.  The kernel does not
;;;; check nested occurrences directly.  It follows the reference kernel
;;;; (Lean v4.36.0, elim_nested_inductive):
;;;;
;;;;   1. TRANSLATE.  Each distinct nested occurrence `J.{ls} As` becomes an
;;;;      auxiliary type `aux ps` of the block, where ps are the block
;;;;      parameters.  The auxiliary type is J's type with ls and As
;;;;      substituted; its constructors are J's constructors with ls and As
;;;;      substituted.  When J is a member of a mutual block, every member of
;;;;      that block gets an auxiliary type.  The auxiliary constructors can
;;;;      contain more nested occurrences (for example `Array I` gives
;;;;      `List I`), so the translation is a worklist: first the constructors
;;;;      of the original types, in block order, then the constructors of each
;;;;      auxiliary type, in the order of creation.  Inside one constructor
;;;;      type, the walk is top-down and left to right (function before
;;;;      argument, binder domain before binder body).  The order fixes the
;;;;      motive order and the names I.rec_1, I.rec_2, ... (fixture
;;;;      test/data/export/inductive/lean-nested.ndjson).
;;;;   2. CHECK.  inductive.lisp checks the translated block, a plain mutual
;;;;      block, with all its rules (I-TYPE ... I-REC), and generates its
;;;;      recursors.
;;;;   3. TRANSLATE BACK.  In the generated recursor types and rules, `aux ps
;;;;      idx` becomes `J.{ls} As idx` and `aux.c ps fs` becomes
;;;;      `J.c.{ls} As fs`.  The recursor of the k-th auxiliary type is
;;;;      renamed `I_1.rec_k` (I_1 is the first type of the block).  The
;;;;      environment receives the original types and the original
;;;;      constructor types, never an auxiliary constant.
;;;;
;;;; Defence in depth: three checks turn a defect of this file into UNKNOWN
;;;; (INVARIANT), never into ACCEPTED:
;;;;   - no auxiliary name occurs in a translated-back object;
;;;;   - the translation back of each translated constructor type is
;;;;     syntactically the original constructor type (after the parameters);
;;;;   - the translated-back recursors type-check, and each rule has its rule
;;;;     type, in an environment with only the original types and constructors
;;;;     (inductive.lisp, %SELF-CHECK-RECURSORS).
;;;;
;;;; What stays trusted: that a block with nested occurrences is equivalent to
;;;; its translation (SPECIFICATION.md §7.7.1).  The checks above establish
;;;; that the translated-back objects are well typed; they cannot establish
;;;; that the computation rules are consistent.

(in-package #:lean4lisp.kernel)

(defparameter +max-nested-auxes+ 256
  "The largest number of auxiliary types of one translated block.")

;;; One auxiliary type.
(defstruct (nested-aux (:copier nil) (:conc-name na-))
  name            ; the auxiliary type name (internal, fresh)
  key             ; J.{ls} As, open: As mention the parameter fvars of the translation
  key-lam         ; λ ps, J.{ls} As (closed), for the translation back
  j-name          ; J
  ctor-map)       ; alist (AUX-CTOR-NAME . J-CTOR-NAME), in J's constructor order

;;; The result of a translation.
(defstruct (nested-info (:copier nil) (:conc-name ni-))
  params          ; the block parameter fvars of the translation
  auxes           ; NESTED-AUX objects, in creation order
  aux-decl        ; the translated block (an INDUCTIVE-DECL without claims)
  bodies)         ; per original ctor: (CTOR-NAME ORIGINAL-BODY TRANSLATED-BODY), opened with PARAMS

(defun nested-aux-names (ni)
  "Every internal name of the translation: the auxiliary types, their
constructors and their recursors."
  (loop for a in (ni-auxes ni)
        collect (na-name a)
        collect (recursor-name (na-name a))
        append (mapcar #'car (na-ctor-map a))))

(defun nested-rec-name (first-type k)
  "The name of the recursor of the K-th auxiliary type (K from 1): I_1.rec_K."
  (name-str first-type (format nil "rec_~D" k)))

;;; ------------------------------------------------------------------
;;; Helpers

(defun %strip-params (e n vals)
  "E must start with N manifest Π binders.  Remove them and substitute VALS
(a list of N closed terms, outermost first).  Return NIL if E has fewer than
N manifest Π binders."
  (let ((body e))
    (dotimes (i n)
      (unless (pi-p body) (return-from %strip-params nil))
      (setf body (binder-body body)))
    (instantiate body (reverse vals))))

(defun %fresh-aux-name (env taken base ctor-suffixes)
  "A name BASE_k (k = 1, 2, ...) such that it, its recursor and the names
BASE_k.s for each s in CTOR-SUFFIXES are neither in ENV nor in TAKEN."
  (loop for k from 1
        for n = (name-str base (format nil "aux_~D" k))
        for all = (list* n (recursor-name n) (mapcar (lambda (s) (name-str n s)) ctor-suffixes))
        unless (some (lambda (x) (or (env-lookup env x) (member x taken :test #'eq))) all)
          return n))

(defun %ctor-suffixes (ctor-names)
  "Distinct name components for the auxiliary constructors: the last string
component of each constructor name, or cK when it is not a string or not
distinct.  The suffix is used only for binder names of minors."
  (let ((acc '()))
    (loop for c in ctor-names
          for k from 0
          do (let ((s (name-component c)))
               (push (if (and (stringp s) (not (member s acc :test #'string=)))
                         s
                         (format nil "c~D" k))
                     acc)))
    (nreverse acc)))

;;; ------------------------------------------------------------------
;;; Translation

(defstruct (nested-state (:copier nil) (:conc-name ns-))
  env us params names auxes queue first-name
  reserved)          ; the constructor names of the original block

(defun %nested-occurrence (st e)
  "If E is a nested occurrence J.{ls} As idx, return aux ps idx (creating
the auxiliary types if needed).  Else NIL."
  (when (app-p e)
    (let* ((fn (get-app-fn e))
           (info (and (const-p fn) (env-lookup (ns-env st) (const-name fn)))))
      (when (and info (eq (constant-kind info) :inductive))
        (let* ((iv (constant-extra info))
               (np (inductive-val-num-params iv))
               (args (get-app-args e)))
          (when (<= np (length args))
            (let ((pargs (subseq args 0 np)))
              (when (some (lambda (a) (%occurs-p a (ns-names st))) pargs)
                (with-rule (ind-nested)
                  ;; [LEAN] "nested inductive datatypes parameters cannot
                  ;; contain local variables": a parameter argument may not
                  ;; mention a field (a loose bound variable here).
                  (unless (every #'expr-closed-p pargs)
                    (reject "invalid nested occurrence of ~A: a parameter argument mentions a field"
                            (%nm (const-name fn))))
                  (unless (= (length (const-levels fn)) (length (constant-level-params info)))
                    (reject "nested occurrence of ~A with a wrong number of universe levels"
                            (%nm (const-name fn))))
                  (let* ((key (apply #'mk-app* fn pargs))
                         (aux (or (find key (ns-auxes st) :key #'na-key :test #'expr-equal)
                                  (%make-auxes st info fn pargs))))
                    (apply #'mk-app* (mk-const (na-name aux) (mapcar #'mk-param (ns-us st)))
                           (append (ns-params st) (nthcdr np args)))))))))))))

(defun %make-auxes (st info fn pargs)
  "Create the auxiliary types for J.{ls} As (FN = J.{ls}, PARGS = As): one
for each member of J's block, in block order.  Return the one for J."
  ;; Termination guard.  The keys are closed, so the translation is finite
  ;; in practice (Init has at most a few auxiliary types per block); a
  ;; bound makes it explicit.  Exceeding it is UNKNOWN, never a verdict.
  (when (>= (length (ns-auxes st)) +max-nested-auxes+)
    (error 'resource-exhausted :rule (first *current-rules*)
                               :message "nested translation: too many auxiliary types"))
  (let* ((env (ns-env st))
         (ls (const-levels fn))
         (subst (mapcar #'cons (constant-level-params info) ls))
         (np (length pargs))
         (ps (ns-params st))
         (result nil))
    (dolist (jn (inductive-val-all (constant-extra info)) result)
      (let* ((jinfo (env-lookup env jn))
             (jval (and jinfo (constant-extra jinfo))))
        (unless (and jinfo (eq (constant-kind jinfo) :inductive) (inductive-val-p jval)
                     (= (inductive-val-num-params jval) np))
          (invariant "nested: the block of ~A is not consistent" (%nm (const-name fn))))
        (let* ((jctors (inductive-val-ctors jval))
               (suffixes (%ctor-suffixes jctors))
               (taken (append (ns-names st) (ns-reserved st) (loop for a in (ns-auxes st) append (mapcar #'car (na-ctor-map a)))))
               (aux-name (%fresh-aux-name env taken (ns-first-name st) suffixes))
               (key (apply #'mk-app* (mk-const jn ls) pargs))
               (aux-type (%strip-params (expr-instantiate-levels (constant-type jinfo) subst) np pargs))
               (ctors (loop for c in jctors
                            for s in suffixes
                            collect (let* ((cinfo (env-lookup env c))
                                           (ct (and cinfo (%strip-params
                                                           (expr-instantiate-levels (constant-type cinfo) subst)
                                                           np pargs))))
                                      (unless ct
                                        (unsupported "nested occurrence of ~A: constructor ~A has no manifest parameters"
                                                     (%nm jn) (%nm c)))
                                      (list (name-str aux-name s) ct c))))
               (aux (make-nested-aux :name aux-name :key key :key-lam (%mk-lams ps key) :j-name jn
                                     :ctor-map (mapcar (lambda (c) (cons (first c) (third c))) ctors))))
          (unless aux-type
            (unsupported "nested occurrence of ~A: its type has no manifest parameters" (%nm jn)))
          (setf (ns-auxes st) (append (ns-auxes st) (list aux))
                (ns-names st) (append (ns-names st) (list aux-name)))
          ;; Queue entry: (NAME TYPE ((CTOR-NAME OPEN-CTOR-BODY) ...)).  The
          ;; constructor bodies are opened with the parameter fvars; the
          ;; nested occurrences in them are replaced when the entry is processed.
          (setf (ns-queue st)
                (append (ns-queue st)
                        (list (list aux-name (%mk-pis ps aux-type)
                                    (mapcar (lambda (c) (list (first c) (second c))) ctors)))))
          (when (eq jn (const-name fn)) (setf result aux)))))))

(defun %replace-nested (st e)
  "Replace each outermost nested occurrence in E (top-down, left to right).
[PERF] A node is processed once (DAG memo).  The result for a node does not
depend on its position: a second visit finds the same auxiliary type."
  (let ((memo (make-hash-table :test 'eq)))
    (labels ((walk (e)
               (multiple-value-bind (r found) (gethash e memo)
                 (if found r (setf (gethash e memo) (walk-node e)))))
             (walk-node (e)
               (or (%nested-occurrence st e)
                   (typecase e
                     (app (mk-app (walk (app-fn e)) (walk (app-arg e))))
                     (lam (%mk-lam (binder-name e) (binder-info e)
                                   (walk (binder-type e)) (walk (binder-body e))))
                     (pi (%mk-pi (binder-name e) (binder-info e)
                                 (walk (binder-type e)) (walk (binder-body e))))
                     (let-expr (mk-let (let-name e) (walk (let-type e))
                                       (walk (let-value e)) (walk (let-body e))))
                     (proj (mk-proj (proj-struct-name e) (proj-index e) (walk (proj-struct e))))
                     (t e)))))
      (walk e))))

(defun nested-translate (env decl)
  "If DECL has a nested occurrence, return a NESTED-INFO with the translated
block.  Else return NIL.  Also NIL when a constructor or the first type does
not start with p manifest Π binders: then inductive.lisp checks the block as
it is, and a nested occurrence in it is UNSUPPORTED (I-NESTED)."
  (let* ((p (inductive-decl-num-params decl))
         (us (inductive-decl-level-params decl))
         (specs (inductive-decl-types decl))
         (names (mapcar #'ind-type-spec-name specs))
         (params '()))
    ;; The parameter fvars, from the first type (as the reference kernel).
    (let ((ty (ind-type-spec-type (first specs))))
      (dotimes (i p)
        (unless (pi-p ty) (return-from nested-translate nil))
        (let ((x (fresh-local (binder-name ty) (binder-type ty))))
          (push x params)
          (setf ty (instantiate1 (binder-body ty) x)))))
    (setf params (nreverse params))
    ;; The original constructor bodies.
    (let ((queue (loop for s in specs
                       collect (list (ind-type-spec-name s) (ind-type-spec-type s)
                                     (loop for c in (ind-type-spec-ctors s)
                                           collect (let ((b (%strip-params (ind-ctor-spec-type c) p params)))
                                                     (unless b (return-from nested-translate nil))
                                                     (list (ind-ctor-spec-name c) b)))))))
      (let ((st (make-nested-state :env env :us us :params params :names names :auxes '()
                                   :queue queue :first-name (first names)
                                   :reserved (loop for s in specs
                                                   append (mapcar #'ind-ctor-spec-name (ind-type-spec-ctors s)))))
            (done '()))
        ;; Worklist: the queue grows while it is processed.
        (loop for qhead from 0
              while (< qhead (length (ns-queue st)))
              do (destructuring-bind (tname ttype ctors) (nth qhead (ns-queue st))
                   (push (list tname ttype
                               (mapcar (lambda (c) (list (first c) (second c) (%replace-nested st (second c))))
                                       ctors))
                         done)))
        (setf done (nreverse done))
        (when (ns-auxes st)
          (make-nested-info
           :params params
           :auxes (ns-auxes st)
           :aux-decl (make-inductive-decl
                      us p
                      (mapcar (lambda (ty)
                                (list (first ty) (second ty)
                                      (mapcar (lambda (c) (list (first c) (%mk-pis params (third c))))
                                              (third ty))))
                              done))
           :bodies (loop for ty in (subseq done 0 (length specs))
                         append (third ty))))))))

;;; ------------------------------------------------------------------
;;; Translation back

(defun %nested-restore-open (ni e ps)
  "Translate E back.  PS are the fvars that stand for the block parameters
in E."
  (let ((memo (make-hash-table :test 'eq))
        (p (length ps)))
    (labels ((aux-of-type (n) (find n (ni-auxes ni) :key #'na-name :test #'eq))
             (aux-of-ctor (n) (find-if (lambda (a) (assoc n (na-ctor-map a) :test #'eq)) (ni-auxes ni)))
             (key-at (aux)
               ;; J.{ls} As with the parameters PS.
               (let ((body (na-key-lam aux)))
                 (dotimes (i p) (setf body (binder-body body)))
                 (instantiate body (reverse ps))))
             (split (e what)
               (let ((args (get-app-args e)))
                 (unless (and (>= (length args) p) (every #'expr-equal (subseq args 0 p) ps))
                   (invariant "nested: ~A is not applied to the block parameters" what))
                 (nthcdr p args)))
             (walk (e)
               (multiple-value-bind (r found) (gethash e memo)
                 (if found r (setf (gethash e memo) (walk-node e)))))
             (walk-node (e)
               (let* ((h (get-app-fn e))
                      (hn (and (const-p h) (const-name h)))
                      (ta (and hn (aux-of-type hn)))
                      (ca (and hn (not ta) (aux-of-ctor hn)))
                      (k (and hn (not ta) (not ca)
                              (position hn (ni-auxes ni) :key (lambda (a) (recursor-name (na-name a)))))))
                 (cond
                   (ta (apply #'mk-app* (key-at ta) (mapcar #'walk (split e "an auxiliary type"))))
                   (ca (let* ((key (key-at ca))
                              (jc (cdr (assoc hn (na-ctor-map ca) :test #'eq))))
                         (apply #'mk-app* (mk-const jc (const-levels (get-app-fn key)))
                                (append (get-app-args key)
                                        (mapcar #'walk (split e "an auxiliary constructor"))))))
                   ((and k (const-p e))
                    (mk-const (nested-rec-name (ni-first-name ni) (1+ k)) (const-levels e)))
                   (t (typecase e
                        (app (mk-app (walk (app-fn e)) (walk (app-arg e))))
                        (lam (%mk-lam (binder-name e) (binder-info e)
                                      (walk (binder-type e)) (walk (binder-body e))))
                        (pi (%mk-pi (binder-name e) (binder-info e)
                                    (walk (binder-type e)) (walk (binder-body e))))
                        (let-expr (mk-let (let-name e) (walk (let-type e))
                                          (walk (let-value e)) (walk (let-body e))))
                        (proj (mk-proj (proj-struct-name e) (proj-index e) (walk (proj-struct e))))
                        (t e)))))))
      (walk e))))

(defun ni-first-name (ni)
  (ind-type-spec-name (first (inductive-decl-types (ni-aux-decl ni)))))

(defun %nested-restore-closed (ni e)
  "Translate back the closed term E, whose first p binders (Π or λ) are the
block parameters."
  (let ((ps '()) (kinds '()) (body e))
    (dotimes (i (length (ni-params ni)))
      (unless (binder-p body) (invariant "nested: a generated object lacks the parameters"))
      (let ((x (fresh-local (binder-name body) (binder-type body))))
        (push x ps)
        (push (if (pi-p body) :pi :lam) kinds)
        (setf body (instantiate1 (binder-body body) x))))
    (setf ps (nreverse ps) kinds (nreverse kinds))
    (let ((r (%nested-restore-open ni body ps)))
      (loop for x in (reverse ps)
            for kind in (reverse kinds)
            do (setf r (if (eq kind :pi)
                           (mk-pi (fvar-name x) (fvar-type x) (abstract1 r x))
                           (mk-lam (fvar-name x) (fvar-type x) (abstract1 r x)))))
      (when (%occurs-p r (nested-aux-names ni))
        (invariant "nested: an auxiliary name remains after the translation back"))
      r)))

(defun nested-check-bodies (ni)
  "Defence in depth: the translation back of each translated constructor
body is syntactically the original body."
  (with-rule (ind-nested)
    (dolist (b (ni-bodies ni))
      (destructuring-bind (cname orig translated) b
        (unless (expr-equal (%nested-restore-open ni translated (ni-params ni)) orig)
          (invariant "nested: the translation of constructor ~A is not invertible" (%nm cname)))))))

(defun nested-restore-recursors (ni gens orig-names)
  "Translate back the generated recursors GENS of the translated block (one
per type, in block order).  Return new GEN-RECs: I_j.rec for the original
types, then I_1.rec_k for the auxiliary types."
  (with-rule (ind-nested)
    (let ((m (length orig-names))
          (ctor-map (loop for a in (ni-auxes ni) append (na-ctor-map a))))
      (loop for g in gens
            for j from 0
            collect
            (let* ((rv (gr-val g))
                   (aux (and (>= j m) (nth (- j m) (ni-auxes ni))))
                   (name (if aux (nested-rec-name (first orig-names) (1+ (- j m))) (gr-name g))))
              (make-gen-rec
               :name name
               :level-params (gr-level-params g)
               :type (%nested-restore-closed ni (gr-type g))
               :rule-types (mapcar (lambda (rt) (%nested-restore-closed ni rt)) (gr-rule-types g))
               :val (%make-recursor-val
                     (if aux (na-j-name aux) (recursor-val-induct rv))
                     orig-names
                     (recursor-val-num-params rv) (recursor-val-num-indices rv)
                     (recursor-val-num-motives rv) (recursor-val-num-minors rv)
                     (mapcar (lambda (r)
                               (let ((c (recursor-rule-ctor r)))
                                 (%make-recursor-rule
                                  (if aux (or (cdr (assoc c ctor-map :test #'eq))
                                              (invariant "nested: unknown auxiliary constructor"))
                                      c)
                                  (recursor-rule-nfields r)
                                  (%nested-restore-closed ni (recursor-rule-rhs r)))))
                             (recursor-val-rules rv))
                     (recursor-val-k rv))))))))
