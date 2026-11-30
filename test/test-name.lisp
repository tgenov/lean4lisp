;;;; test-name.lisp -- names and test helpers.

(in-package #:lean4lisp.test)

;;; Helpers used by later test files.
(defun ex (str &optional (scope '()))
  "Parse one surface expression from STR."
  (parse-expr (first (read-surface-forms str)) scope))

(defun decls (str) (mapcar #'parse-decl (read-surface-forms str)))

(defun run-src (str &key (env (fixture-env)) (policy (make-axiom-policy)) (fuel +default-fuel+))
  "Check all declarations in STR.  Return the list of verdicts."
  (values (check-all (decls str) :env env :policy policy :fuel fuel)))

(defun statuses (str &rest keys)
  (mapcar #'verdict-status (apply #'run-src str keys)))

(defun last-verdict (str &rest keys)
  (car (last (apply #'run-src str keys))))

(defun infer-in (env str)
  (with-checking-context (env '()) (infer-type (ex str))))

(defun nm (str) (name-from-string str))

;;; Tests
(deftest name-interning ()
  (check (eq (nm "Nat.succ") (nm "Nat.succ")))
  (check (eq (name-str (nm "Nat") "succ") (nm "Nat.succ")))
  (check (not (eq (nm "Nat.succ") (nm "Nat.zero"))))
  (check (string= (name-to-string (nm "a.b.c")) "a.b.c"))
  (check (string= (name-to-string (anonymous-name)) "[anonymous]")))

(deftest name-case-sensitive ()
  ;; Regression guard for SOUNDNESS.md R-CL-2 (EQUALP folds case).
  (check (not (eq (nm "Foo") (nm "foo"))))
  (check (not (eq (nm "A.b") (nm "a.B")))))

(deftest name-num-vs-str ()
  (check (not (eq (name-num (anonymous-name) 1) (name-str (anonymous-name) "1")))))

(deftest name-immutable-input ()
  (let* ((s (copy-seq "abc")) (n (name-str (anonymous-name) s)))
    (setf (char s 0) #\z)
    (check (string= (name-to-string n) "abc"))
    (check (eq n (nm "abc")))))
