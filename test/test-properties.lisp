;;;; test-properties.lisp -- generative and metamorphic properties.
;;;;
;;;; Every property states its precondition.  "Well-typed" means: produced
;;;; by GEN-TERM, whose typing discipline is independent of the kernel.

(in-package #:lean4lisp.test)

(defun infer-closed (env e)
  (with-checking-context (env '()) (infer-type e)))

(defun defeq-closed (env a b)
  (with-checking-context (env '()) (defeq-p a b)))

(deftest prop-generated-terms-are-accepted ()
  ;; Completeness on the simply typed fragment.
  ;; Precondition: TERM is well-typed with simple type TY.
  (let ((env (fixture-env)))
    (for-all (g)
      (let* ((ty (gen-type g 2))
             (form (gen-term g ty '() 4))
             (term (parse-expr form))
             (inferred (infer-closed env term)))
        (check (defeq-closed env inferred (parse-expr (type->surface ty)))
               "~S : inferred ~A, expected ~S" form (expr-to-string inferred) ty)))))

(deftest prop-ill-typed-terms-are-rejected ()
  ;; Soundness on the mutant set.
  ;; Precondition: the fixture has distinct base-type axioms and no
  ;; definitions, so distinct simple types are not convertible.
  (let ((env (fixture-env)))
    (for-all (g)
      (multiple-value-bind (form why) (gen-ill-typed g 2)
        (let ((outcome (handler-case (progn (infer-closed env (parse-expr form)) :accepted)
                         (kernel-rejection () :rejected))))
          (check (eq outcome :rejected) "~A not rejected: ~S" why form))))))

(deftest prop-defeq-reflexive-symmetric ()
  ;; Precondition: A and B are well-typed with the same simple type.
  (let ((env (fixture-env)))
    (for-all (g)
      (let* ((ty (gen-type g 1))
             (a (parse-expr (gen-term g ty '() 3)))
             (b (parse-expr (gen-term g ty '() 3))))
        (check (defeq-closed env a a))
        (check (eq (defeq-closed env a b) (defeq-closed env b a))
               "asymmetric: ~A vs ~A" (expr-to-string a) (expr-to-string b))))))

(deftest prop-type-preservation-under-whnf ()
  ;; Subject reduction for beta/zeta/delta at the head.
  ;; Precondition: TERM is well-typed.
  (let ((env (fixture-env)))
    (for-all (g)
      (let* ((ty (gen-type g 2))
             (term (parse-expr (gen-term g ty '() 4)))
             (reduct (with-checking-context (env '()) (whnf term))))
        (check (defeq-closed env (infer-closed env term) (infer-closed env reduct))
               "type changed under whnf: ~A ~~> ~A" (expr-to-string term) (expr-to-string reduct))
        (check (defeq-closed env term reduct))))))

(deftest prop-alpha-renaming-invariance ()
  ;; Metamorphic: renaming every bound variable gives an EXPR-EQUAL term.
  (for-all (g :cases 100)
    (let* ((form (gen-term g (gen-type g 2) '() 3))
           (renamed (rename-vars form)))
      (check (expr-equal (parse-expr form) (parse-expr renamed))))))

(defun rename-vars (form)
  (cond ((and (symbolp form) (> (length (symbol-name form)) 1)
              (char= (char (symbol-name form) 0) #\x)
              (every #'digit-char-p (subseq (symbol-name form) 1)))
         (s (concatenate 'string "y" (subseq (symbol-name form) 1))))
        ((consp form) (mapcar #'rename-vars form))
        (t form)))

(deftest prop-surface-roundtrip-closed ()
  ;; Every generated closed term parses to a closed expression.
  (for-all (g :cases 100)
    (check (expr-closed-p (parse-expr (gen-term g (gen-type g 2) '() 3))))))

(defun closed-subterms (e)
  (remove-if-not #'expr-closed-p (all-subterms e)))

(deftest prop-defeq-cache-transparency ()
  ;; Cache transparency (ARCHITECTURE.md ADR-007, SOUNDNESS.md R-CACHE-1):
  ;; a sequence of conversion queries gives the same results with the cache
  ;; on and off.  The queries reuse the same node objects, so the cache is
  ;; hit, and the results include both T and NIL.
  ;; Precondition: every query term is a closed subterm of a well-typed
  ;; closed term, so it is well-typed.
  (let ((env (fixture-env)) (hits 0))
    (for-all (g :cases (max 1 (floor (env-int "L4L_CASES" 200) 2)))
      (let* ((ty (gen-type g 1))
             (pool (coerce (append (closed-subterms (parse-expr (gen-term g ty '() 3)))
                                   (closed-subterms (parse-expr (gen-term g ty '() 3))))
                           'vector))
             (pairs (loop repeat 12
                          collect (cons (aref pool (rand-below g (length pool)))
                                        (aref pool (rand-below g (length pool))))))
             (pairs (append pairs pairs))   ; each pair twice: the second one hits
             (cached (with-checking-context (env '())
                       (prog1 (mapcar (lambda (p) (defeq-p (car p) (cdr p))) pairs)
                         (incf hits (hash-table-count *defeq-cache*)))))
             (uncached (with-checking-context (env '())
                         (let ((*defeq-cache* nil))
                           (mapcar (lambda (p) (defeq-p (car p) (cdr p))) pairs)))))
        (check (equal cached uncached) "cache changed a result: ~S vs ~S" cached uncached)))
    (check (plusp hits))))

;;; DAG transparency (ARCHITECTURE.md ADR-010): the memoised walkers give
;;; the same result on a maximally shared copy of a term as on the tree.

(defun hash-cons (e)
  "A copy of E in which structurally equal subterms are one object.  The
key is the printed form, which identifies EXPR-EQUAL terms up to binder
names (binder names are printed, so the key is finer than alpha-equivalence)."
  (let ((table (make-hash-table :test 'equal)))
    (labels ((share (e)
               (let ((r (etypecase e
                          ((or bvar fvar sort const nat-lit str-lit) e)
                          (app (mk-app (share (app-fn e)) (share (app-arg e))))
                          (lam (mk-lam (binder-name e) (share (binder-type e)) (share (binder-body e))))
                          (pi (mk-pi (binder-name e) (share (binder-type e)) (share (binder-body e))))
                          (let-expr (mk-let (let-name e) (share (let-type e)) (share (let-value e))
                                            (share (let-body e)))))))
                 (let ((key (expr-to-string r)))
                   (or (gethash key table) (setf (gethash key table) r))))))
      (share e))))

(deftest prop-dag-walkers-are-transparent ()
  ;; Precondition: BODY has at most one loose index (#0); X is fresh.
  (for-all (g :cases 100)
    (let* ((tree (binder-body
                  (parse-expr (list (s "fun") (list (list (s "z") (s "A")))
                                    (gen-term g "A" (list (cons (s "z") "A")) 4)))))
           (dag (hash-cons tree))
           (x (fresh-local (nm "x") (ex "A")))
           (subst (list (cons (nm "u") (level-of-nat 1)))))
      (check (expr-equal tree dag))
      (check (expr-equal (instantiate1 tree (ex "a0")) (instantiate1 dag (ex "a0"))))
      (check (expr-equal (instantiate1 tree (mk-bvar 3)) (instantiate1 dag (mk-bvar 3))))
      (check (expr-equal (lift tree 2) (lift dag 2)))
      (check (expr-equal (lift tree 1 1) (lift dag 1 1)))
      (check (expr-equal (abstract1 (instantiate1 tree x) x) (abstract1 (instantiate1 dag x) x)))
      (check (expr-equal (expr-instantiate-levels tree subst) (expr-instantiate-levels dag subst)))
      (check (null (set-exclusive-or (expr-constants tree) (expr-constants dag))))
      (check (<= (expr-size dag) (expr-size tree))))))
