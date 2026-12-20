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

;;; Inference cache transparency (ARCHITECTURE.md ADR-018, SOUNDNESS.md
;;; R-CACHE-2): the same sequence of queries gives the same types and the
;;; same rejections with the cache on and off.

(defun %infer-outcome (e)
  (handler-case (infer-type e)
    (kernel-rejection () :rejected)))

(deftest prop-infer-cache-transparency ()
  ;; Precondition: the pool holds closed subterms of well-typed closed terms
  ;; (well-typed) and ill-typed mutants (rejected).  Each query is asked
  ;; twice, so the second one hits the cache.
  (let ((env (fixture-env)) (hits 0))
    (for-all (g :cases (max 1 (floor (env-int "L4L_CASES" 200) 2)))
      (let* ((ty (gen-type g 1))
             (pool (append (closed-subterms (parse-expr (gen-term g ty '() 3)))
                           (list (parse-expr (gen-ill-typed g 2)))))
             (queries (append pool pool))
             (cached (with-checking-context (env '())
                       (prog1 (mapcar #'%infer-outcome queries)
                         (incf hits (hash-table-count (cdr *infer-cache*))))))
             (uncached (with-checking-context (env '())
                         (let ((*infer-cache* nil))
                           (mapcar #'%infer-outcome queries)))))
        (check (= (length cached) (length uncached)))
        (loop for c in cached for u in uncached
              do (check (if (eq c :rejected) (eq u :rejected) (and (expr-p u) (expr-equal c u)))
                        "cache changed a result: ~A vs ~A"
                        (if (expr-p c) (expr-to-string c) c) (if (expr-p u) (expr-to-string u) u)))))
    (check (plusp hits))))

(deftest infer-cache-respects-level-params ()
  ;; A type inferred under the universe parameters (u) must not be reused
  ;; when the same node is inferred under (): there, u is undeclared.
  (let* ((env (fixture-env)) (u (nm "u")) (e (mk-sort (mk-param u))))
    (with-checking-context (env (list u))
      (check (expr-p (infer-type e)))
      (let ((*level-params* '()))
        (check (eq :rejected (%infer-outcome e))))
      (check (expr-p (infer-type e))))))

(deftest infer-cache-skips-failures ()
  ;; A rejection is not stored: the same ill-typed node is rejected again.
  (let ((env (fixture-env)))
    (for-all (g :cases 20)
      (let ((bad (parse-expr (gen-ill-typed g 2))))
        (with-checking-context (env '())
          (check (eq :rejected (%infer-outcome bad)))
          (check (eq :rejected (%infer-outcome bad))))))))

(deftest expr-memo-threshold-is-transparent ()
  ;; A DAG tower is walked with and without the memo table (the table
  ;; starts after +MEMO-THRESHOLD+ results).  Small and large towers give
  ;; the same result as a tree walk, and the large one stays linear.
  (flet ((tower (n leaf)
           (let ((e leaf))
             (dotimes (i n e) (setf e (mk-app (mk-app (ex "h") e) e))))))
    (dolist (n '(2 5 40))
      (let* ((open (tower n (mk-bvar 0)))
             (r (instantiate1 open (ex "a0"))))
        (check (expr-equal r (tower n (ex "a0"))))
        (check (expr-equal (lift open 3) (tower n (mk-bvar 3))))
        (check (expr-equal (instantiate1 (lift open 1 1) (ex "a0")) r))))))

;;; Reduction cache (ADR-020, SOUNDNESS.md R-CACHE-3) and structural hash
;;; (invariant E-2).

(deftest prop-whnf-cache-transparency ()
  ;; Precondition: the pool holds closed subterms of well-typed closed terms.
  ;; WHNF and WHNF-CORE give EXPR-EQUAL results with the cache on and off,
  ;; also when each query is asked twice (the second one hits).
  (let ((env (church-env)) (hits 0))
    (for-all (g :cases (max 1 (floor (env-int "L4L_CASES" 200) 2)))
      (let* ((ty (gen-type g 2))
             (pool (append (closed-subterms (parse-expr (gen-term g ty '() 4)))
                           (list (ex "(add two two)") (ex "(add (add two two) two)"))))
             (queries (append pool pool))
             (cached (with-checking-context (env '())
                       (prog1 (mapcar (lambda (e) (list (whnf e) (whnf-core e))) queries)
                         (incf hits (hash-table-count (third *whnf-cache*))))))
             (uncached (with-checking-context (env '())
                         (let ((*whnf-cache* nil))
                           (mapcar (lambda (e) (list (whnf e) (whnf-core e))) queries)))))
        (loop for c in cached for u in uncached
              do (check (and (expr-equal (first c) (first u)) (expr-equal (second c) (second u)))
                        "cache changed a reduct: ~A vs ~A"
                        (expr-to-string (first c)) (expr-to-string (first u))))))
    (check (plusp hits))))

;;; Term tables (ARCHITECTURE.md ADR-040, SOUNDNESS.md R-CACHE-1..4): the
;;; caches compare keys with EXPR-EQUAL.

(deftest prop-term-table-cache-transparency ()
  ;; Precondition: the pool holds closed subterms of a well-typed closed
  ;; term, and two copies of each that are other nodes: a parse of the
  ;; alpha-renamed form and a maximally shared copy.  The queries ask the
  ;; originals first, so the copies find their entries through keys that are
  ;; EXPR-EQUAL but not EQ.  Conversion, inference and reduction give the
  ;; same results with the caches on and off.
  (let ((env (church-env)) (copy-hits 0))
    (for-all (g :cases (max 1 (floor (env-int "L4L_CASES" 200) 2)))
      (let* ((form (gen-term g (gen-type g 2) '() 4))
             (orig (append (closed-subterms (parse-expr form)) (list (ex "(add two two)"))))
             (copies (append (closed-subterms (parse-expr (rename-vars form)))
                             (closed-subterms (hash-cons (parse-expr form)))
                             (list (ex "(add two two)"))))
             (pool (coerce (append orig copies) 'vector))
             (pairs (loop repeat 16
                          collect (cons (aref pool (rand-below g (length pool)))
                                        (aref pool (rand-below g (length pool))))))
             (pairs (append pairs (mapcar (lambda (p) (cons (aref pool (rand-below g (length pool)))
                                                            (cdr p)))
                                          pairs)))
             (queries (append orig copies)))
        (flet ((run (cached)
                 (with-checking-context (env '())
                   (unless cached
                     (setf *defeq-cache* nil *infer-cache* nil *whnf-cache* nil))
                   (list (mapcar (lambda (e)
                                   (when (and cached (member e copies :test #'eq)
                                              (nth-value 1 (gethash e (cdr *infer-cache*))))
                                     (incf copy-hits))
                                   (%infer-outcome e))
                                 queries)
                         (mapcar (lambda (e) (list (whnf e) (whnf-core e))) queries)
                         (mapcar (lambda (p) (defeq-p (car p) (cdr p))) pairs)))))
          (destructuring-bind (ci cw cd) (run t)
            (destructuring-bind (ui uw ud) (run nil)
              (loop for c in ci for u in ui
                    do (check (if (eq c :rejected) (eq u :rejected) (and (expr-p u) (expr-equal c u)))
                              "inference: cache changed a result"))
              (loop for c in cw for u in uw
                    do (check (and (expr-equal (first c) (first u)) (expr-equal (second c) (second u)))
                              "reduction: cache changed a reduct"))
              (check (equal cd ud) "conversion: cache changed a result: ~S vs ~S" cd ud))))))
    (check (plusp copy-hits))))

(deftest prop-expr-hash-consistent ()
  ;; E-2: EXPR-EQUAL terms have equal hashes: a term, its alpha-renamed copy
  ;; and its maximally shared copy.
  (for-all (g :cases 100)
    (let* ((form (gen-term g (gen-type g 2) '() 4))
           (e (parse-expr form))
           (r (parse-expr (rename-vars form)))
           (d (hash-cons e)))
      (check (expr-equal e r))
      (check (= (lean4lisp.kernel::expr-hash e) (lean4lisp.kernel::expr-hash r)))
      (check (= (lean4lisp.kernel::expr-hash e) (lean4lisp.kernel::expr-hash d)))
      (dolist (s (all-subterms e))
        (check (= (lean4lisp.kernel::expr-hash s)
                  (lean4lisp.kernel::expr-hash (hash-cons s))))))))

(deftest r-cache-j1-mode-switch ()
  ;; IP-4 / AnTT J1: switching *nat-extension* mode (:validated vs :assume vs :off)
  ;; on the same declarations must never leak cached reduction/conversion entries
  ;; across modes or corrupt verdicts/extensions.
  (let ((src "(def idA () (pi ((x A)) A) (fun ((x A)) x))
              (theorem t1 () (P (idA a0)) (pa a0))
              (theorem bad1 () (P (idA a0)) (pa (h a0 a0)))"))
    (flet ((run (mode plain)
             (let ((*nat-extension* mode)
                   (*use-infer-cache* (not plain))
                   (*use-whnf-cache* (not plain))
                   (*use-defeq-cache* (not plain))
                   (*use-hints* (not plain)))
               (mapcar (lambda (v)
                         (list (verdict-status v) (verdict-category v)
                               (verdict-axioms v) (verdict-extensions v)))
                       (check-all (decls src) :env (fixture-env))))))
      (let ((base (run :off t)))
        (dolist (mode '(:validated :assume :off))
          (check (equal (run mode nil) base) "J1 mode ~S cached != plain" mode)
          (check (equal (run mode t) base) "J1 mode ~S plain != base" mode))))))

(deftest r-cache-j2-shadowed-fvar-level ()
  ;; IP-4 / AnTT J2: sibling binders reusing the same binder depth with
  ;; incompatible types must never share infer/whnf/defeq cache entries.
  ;; First binder has (x : A), second sibling has (x : B) where A != B.
  (let ((src "(axiom B2 () Type)
              (axiom b2 () B2)
              (axiom PB2 () (pi ((x B2)) Prop))
              (axiom pb2 () (pi ((x B2)) (PB2 x)))
              (def f1 () (pi ((x A)) A) (fun ((x A)) x))
              (def f2 () (pi ((x B2)) B2) (fun ((x B2)) x))
              (theorem ok1 () (P (f1 a0)) (pa a0))
              (theorem ok2 () (PB2 (f2 b2)) (pb2 b2))
              (def bad_cross () (pi ((x A)) (pi ((y B2)) A))
                   (fun ((x A)) (fun ((y B2)) y)))"))
    (flet ((run (plain)
             (let ((*use-infer-cache* (not plain))
                   (*use-whnf-cache* (not plain))
                   (*use-defeq-cache* (not plain))
                   (*use-hints* (not plain)))
               (mapcar (lambda (v) (list (verdict-status v) (verdict-category v)))
                       (check-all (decls src) :env (fixture-env))))))
      (let ((opt (run nil)) (pln (run t)))
        (check (equal opt pln) "J2 cached != plain: ~S vs ~S" opt pln)
        (check (eq (first (car (last opt))) :rejected)
               "J2 ill-typed sibling binder must be REJECTED")))))

(deftest r-cache-j3-whnf-across-subst ()
  ;; IP-4 / AnTT J3: cached WHNF / beta / zeta results under substitution that
  ;; changes the head form must agree identically between cached and --plain.
  (let ((src "(def k1 () (pi ((f (pi ((x A)) A)) (x A)) A)
                   (fun ((f (pi ((x A)) A)) (x A)) (f x)))
              (def id1 () (pi ((x A)) A) (fun ((x A)) x))
              (def const_a0 () (pi ((x A)) A) (fun ((x A)) a0))
              (theorem t_id () (P (k1 id1 (h a0 a0))) (pa (h a0 a0)))
              (theorem t_const () (P (k1 const_a0 (h a0 a0))) (pa a0))
              (theorem bad_cross () (P (k1 id1 (h a0 a0))) (pa a0))"))
    (flet ((run (plain)
             (let ((*use-infer-cache* (not plain))
                   (*use-whnf-cache* (not plain))
                   (*use-defeq-cache* (not plain))
                   (*use-hints* (not plain)))
               (mapcar (lambda (v) (list (verdict-status v) (verdict-category v)))
                       (check-all (decls src) :env (fixture-env))))))
      (let ((opt (run nil)) (pln (run t)))
        (check (equal opt pln) "J3 cached != plain: ~S vs ~S" opt pln)
        (check (equal (mapcar #'first opt)
                      '(:accepted :accepted :accepted :accepted :accepted :rejected)))))))

(deftest r-cache-plain-differential ()
  ;; IP-4: unified --plain mode vs default optimized mode must agree on verdict,
  ;; category, axiom set, and extension set across examples.
  (dolist (rel '("examples/accept-basics.l4l" "examples/reject-mismatch.l4l"))
    (let* ((path (merge-pathnames rel (asdf:system-source-directory "lean4lisp")))
           (ds (decls (uiop:read-file-string path))))
      (flet ((run (plain)
               (let ((*use-infer-cache* (not plain))
                     (*use-whnf-cache* (not plain))
                     (*use-defeq-cache* (not plain))
                     (*use-hints* (not plain)))
                 (mapcar (lambda (v)
                           (list (verdict-status v) (verdict-category v)
                                 (verdict-axioms v) (verdict-extensions v)))
                         (check-all ds)))))
        (check (equal (run nil) (run t))
               "--plain vs default disagreed on ~A" rel)))))
