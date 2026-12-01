;;;; test-kc-kernel.lisp -- differential tests: the KC kernel (kernel/*.kc)
;;;; against the CL prototype kernel (src/kernel, the differential oracle).
;;;;
;;;; For every input, each declaration must get the same verdict status and
;;;; category from the CL kernel and from the KC kernel.  Messages may differ.
;;;; A result in category :resource on either side is excluded from the
;;;; comparison and counted (calculus.md §8, item 2): the two kernels count
;;;; fuel in different units.
;;;;
;;;; Inputs:
;;;;   1. the unit test corpus: every source string that the typing-, decl-
;;;;      and verdict- tests give to RUN-SRC (recorded by a wrapper around
;;;;      RUN-SRC during one pass over those tests), replayed after the
;;;;      fixture declarations from an empty environment.  Calls with their
;;;;      own environment or fuel are white-box tests: excluded and counted;
;;;;   2. declarations that the tests build directly (bad input values);
;;;;   3. generated well-typed and ill-typed terms (test/gen.lisp);
;;;;   4. the NDJSON fixtures in test/data/export.
;;;; The compiled KC path runs everything.  The KC reference interpreter runs
;;;; a deterministic subset (it is about two orders of magnitude slower).

(in-package #:lean4lisp.test)

(defun verdict-key (v) (list (verdict-status v) (verdict-category v)))

(defun resource-verdict-p (v) (eq (verdict-category v) :resource))

(defstruct (diff-stats (:conc-name ds-)) (compared 0) (excluded 0) (kc-subset 0))

(defun kc-not-yet-supported-p (v)
  "The KC kernel is a subset of the CL kernel until the KC port of M3 and
M2-LIT is complete.  A KC verdict UNKNOWN [unsupported] or UNKNOWN
[dependency] is allowed where the CL kernel decides; it is counted, not
compared.  Any other difference (for example KC ACCEPTED where CL
REJECTED) is a failure."
  (and (eq (verdict-status v) :unknown)
       (member (verdict-category v) '(:unsupported :dependency))))

(defun compare-verdict-lists (label cl-verdicts kc-verdicts stats engine)
  "Check that the two verdict lists agree declaration by declaration."
  (check (= (length cl-verdicts) (length kc-verdicts))
         "~A: ~D CL verdicts, ~D ~A verdicts" label (length cl-verdicts) (length kc-verdicts) engine)
  (loop for a in cl-verdicts for b in kc-verdicts
        do (cond
             ((or (resource-verdict-p a) (resource-verdict-p b))
              (incf (ds-excluded stats)))
             ((and (kc-not-yet-supported-p b) (not (equal (verdict-key a) (verdict-key b))))
              (incf (ds-kc-subset stats)))
             (t
                 (incf (ds-compared stats))
                 (check (equal (verdict-key a) (verdict-key b))
                        "~A: ~A: CL ~S, ~A ~S~%    CL: ~A~%    KC: ~A"
                        label (and (verdict-name a) (name-to-string (verdict-name a)))
                        (verdict-key a) engine (verdict-key b)
                        (verdict-message a) (verdict-message b))))))

(defun run-engines (decl-list &key (policy (make-axiom-policy)) (engines '(:kc)))
  "Verdicts of the CL kernel and of each KC engine on DECL-LIST, each from
an empty environment.  Return (cl-verdicts (engine . verdicts) ...)."
  (cons (check-all decl-list :env (make-empty-environment) :policy policy)
        (mapcar (lambda (e) (cons e (check-all decl-list :policy policy :engine e))) engines)))

(defun diff-decls (label decl-list stats &key (policy (make-axiom-policy)) (engines '(:kc)))
  (destructuring-bind (cl &rest others) (run-engines decl-list :policy policy :engines engines)
    (dolist (o others)
      (compare-verdict-lists label cl (cdr o) stats (car o)))))

(defun fixture-decls () (decls *fixture-source*))

;;; ------------------------------------------------------------------
;;; 1. Unit test corpus

(defun record-unit-corpus ()
  "Run the typing-, decl- and verdict- tests once with a wrapper around
RUN-SRC.  Return the recorded calls (source . keys), in order, and the
number of calls with their own ENV or FUEL (excluded)."
  (let ((calls '()) (excluded 0))
    (sb-int:encapsulate 'run-src 'record-corpus
                        (lambda (f str &rest keys)
                          (if (or (getf keys :env) (getf keys :fuel))
                              (incf excluded)
                              (push (cons str keys) calls))
                          (apply f str keys)))
    (unwind-protect
         (let ((*standard-output* (make-broadcast-stream))
               (*failures* 0) (*checks* 0) (*image-tainted* nil))
           (dolist (entry (reverse *tests*))
             (let ((name (symbol-name (car entry))))
               (when (and (some (lambda (p) (eql 0 (search p name))) '("TYPING-" "DECL-" "VERDICT-"))
                          ;; R-RES-1: a 200000-deep term; the compiled KC path
                          ;; would use the host stack (see kc-kernel-deep-term).
                          (not (string= name "VERDICT-DEEP-TERM-IS-UNKNOWN")))
                 (handler-case (funcall (cdr entry)) (serious-condition () nil))))))
      (sb-int:unencapsulate 'run-src 'record-corpus))
    (values (remove-duplicates (nreverse calls) :test #'equal :from-end t) excluded)))

(defvar *unit-corpus* nil)

(defun unit-corpus ()
  (or *unit-corpus* (setf *unit-corpus* (multiple-value-list (record-unit-corpus)))))

(deftest kc-kernel-unit-corpus-agrees ()
  ;; Every recorded unit-test input: CL kernel vs compiled KC kernel; every
  ;; fourth input also on the KC reference interpreter.
  (destructuring-bind (calls excluded-calls) (unit-corpus)
    (let ((stats (make-diff-stats)) (i 0))
      (check (> (length calls) 50) "only ~D corpus inputs recorded" (length calls))
      (dolist (c calls)
        (let ((policy (or (getf (cdr c) :policy) (make-axiom-policy))))
          (diff-decls (car c) (append (fixture-decls) (decls (car c))) stats
                      :policy policy
                      :engines (if (zerop (mod i 4)) '(:kc :kc-ref) '(:kc))))
        (incf i))
      (check (> (ds-compared stats) 200))
      (format t "~&  kc-kernel-unit-corpus: ~D inputs, ~D verdicts compared, ~D resource excluded, ~D white-box calls excluded~%"
              (length calls) (ds-compared stats) (ds-excluded stats) excluded-calls))))

;;; ------------------------------------------------------------------
;;; 1b. Targeted inputs: each separates one rule or check of the kernel that
;;; the unit corpus does not separate (found by scripts/mutants.py).

(defparameter *targeted-corpus*
  '(;; C-PI / C-LAM: binder congruence compares the domains.
    "(def bad () (-> A A) (fun ((x B)) a0))"
    "(axiom Q () (-> (-> A A) Prop)) (axiom q () (Q (fun ((x A)) x)))
     (theorem bad () (Q (fun ((x B)) a0)) q)"
    "(def ok () (-> A A) (fun ((x A)) a0))"
    ;; R-ZETA-FVAR: the value of a let variable is visible to conversion
    ;; inside the let body.
    "(def t () B (let y A a0 ((fun ((z (P a0))) b0) (pa y))))"
    "(def bad () B (let y A (h a0 a0) ((fun ((z (P a0))) b0) (pa y))))"
    ;; D-CLOSED comes before the kind check: a theorem whose type is not a
    ;; proposition and whose value has a loose bound variable is malformed.
    "(theorem bad () A (bvar 0))"
    "(theorem bad () A (fun ((x A)) (bvar 1)))"))

(deftest kc-kernel-level-split-limit-is-resource ()
  ;; SPEC §3.3: above the split limit (16 parameters in IMax right
  ;; arguments) level<= gives UNKNOWN [resource] on every engine.
  (let* ((ps (loop for i from 1 to 17 collect (format nil "u~D" i)))
         (l (reduce (lambda (p acc) (format nil "(imax ~A ~A)" p acc)) ps :from-end t
                    :initial-value "u1"))
         (src (format nil "(def bad (~{~A~^ ~}) (Sort (succ (max ~A ~A))) (Sort ~A))"
                      ps l l l)))
    (dolist (e '(:cl :kc :kc-ref))
      (let ((v (first (check-all (decls src) :engine e))))
        (check (equal (verdict-key v) '(:unknown :resource)) "~A: ~S ~A" e (verdict-key v)
               (verdict-message v))))))

(deftest kc-kernel-targeted-inputs-agree ()
  (let ((stats (make-diff-stats)))
    (dolist (src *targeted-corpus*)
      (diff-decls src (append (fixture-decls) (decls src)) stats :engines '(:kc :kc-ref)))
    (check (plusp (ds-compared stats)))))

(defun kc-whnf-of-constant (setup name engine)
  "White box: check SETUP (surface source) after the fixture on ENGINE, then
run the KC function whnf on the constant NAME in the resulting environment.
Return the KC result and the KC value of the constant."
  (let ((session (lean4lisp::make-kc-session engine)))
    (dolist (d (append (fixture-decls) (decls setup)))
      (check-one (make-empty-environment) d :engine session))
    (let* ((c (lean4lisp::kc-encode-expr (ex name) (make-hash-table :test 'eq)))
           (scope (lean4lisp::kc-value "Scope" (lean4lisp::kc-session-env session)
                                       (lean4lisp.kc:kc-list '())
                                       (lean4lisp::kc-value "Ctx" 0 (lean4lisp.kc:kc-list '()))))
           (args (list scope c)))
      (values (if (eq engine :kc)
                  (lean4lisp.kc:kc-compiled-run (lean4lisp::kc-compiled-program) "whnf" args)
                  (lean4lisp.kc:kc-run (lean4lisp::kc-reference-program) "whnf" args))
              c))))

(deftest kc-kernel-delta-scope ()
  ;; R-DELTA unfolds definitions only (SPEC §5.1, Q-3, D-OPAQUE).  Proof
  ;; irrelevance hides this at the verdict level for theorems, so this is a
  ;; white-box check, as decl-theorems-do-not-unfold is for the CL kernel.
  (dolist (engine '(:kc :kc-ref))
    (dolist (c '(("(theorem t () (P a0) (pa a0))" "t" nil)
                 ("(opaque t () A a0)" "t" nil)
                 ("(def t () A a0)" "t" t)))
      (multiple-value-bind (r value) (kc-whnf-of-constant (first c) (second c) engine)
        (check (eq (first r) :value) "~A: whnf aborted: ~S" engine r)
        (check (eq (third c) (not (lean4lisp.kc::kc-equal (second r) value)))
               "~A: ~A: whnf of ~A ~A" engine (first c) (second c)
               (if (third c) "must unfold" "must not unfold"))))))

;;; ------------------------------------------------------------------
;;; 2. Declarations built directly (input values the surface syntax cannot
;;; write)

(deftest kc-kernel-direct-declarations-agree ()
  (let ((stats (make-diff-stats))
        (x (fresh-local (nm "x") (ex "A"))))
    (dolist (d (list (make-definition-decl (nm "bad") '() (ex "A") (mk-bvar 0))
                     (make-definition-decl (nm "bad") '() (ex "A") x)
                     (make-axiom-decl (nm "bad") '() (mk-pi (nm "y") x (ex "A")))
                     (make-opaque-decl (nm "c") '() (ex "A") (mk-bvar 0))
                     (make-definition-decl (nm "n") '() (ex "A") (mk-nat-lit 5))
                     (make-definition-decl (nm "s") '() (ex "A") (mk-str-lit "abc"))
                     (make-definition-decl (nm "p") '() (ex "A") (mk-proj (nm "Prod") 0 (ex "a0")))
                     (lean4lisp.kernel::%make-declaration :theorem (nm "t") '() (ex "(P a0)")
                                                          (ex "(pa a0)") :abbrev)
                     (make-definition-decl (nm "h") '() (ex "A") (ex "a0") :hint '(:regular -1))
                     (make-definition-decl (nm "h") '() (ex "A") (ex "a0") :hint :sometimes)
                     (make-axiom-decl (nm "u") (list (nm "u") 7) (ex "Prop"))))
      (diff-decls (format nil "direct ~A" (name-to-string (decl-name d)))
                  (append (fixture-decls) (list d)) stats :engines '(:kc :kc-ref)))
    (check (= (+ (ds-compared stats) (ds-kc-subset stats)) (* 2 12 11)))))

;;; ------------------------------------------------------------------
;;; 3. Generated terms

(defun def-of (name ty-form term-form)
  (parse-decl (list (s "def") (s name) '() ty-form term-form)))

(deftest kc-kernel-generated-terms-agree ()
  ;; Precondition: as prop-generated-terms-are-accepted and
  ;; prop-ill-typed-terms-are-rejected (test-properties.lisp).
  (let ((stats (make-diff-stats)) (fixture (fixture-decls)))
    (for-all (g)
      (let* ((ty (gen-type g 2))
             (good (def-of "good" (type->surface ty) (gen-term g ty '() 4)))
             (bad (def-of "bad" (s "A") (gen-ill-typed g 2))))
        (diff-decls "generated" (append fixture (list good bad)) stats)))
    (check (plusp (ds-compared stats)))))

(deftest kc-kernel-generated-terms-reference ()
  ;; A smaller sample on the reference interpreter as well.
  (let ((stats (make-diff-stats)) (fixture (fixture-decls)))
    (for-all (g :cases 10)
      (let* ((ty (gen-type g 2))
             (good (def-of "good" (type->surface ty) (gen-term g ty '() 3)))
             (bad (def-of "bad" (s "A") (gen-ill-typed g 2))))
        (diff-decls "generated (reference)" (append fixture (list good bad)) stats
                    :engines '(:kc-ref))))
    (check (plusp (ds-compared stats)))))

;;; ------------------------------------------------------------------
;;; 4. NDJSON fixtures

(defun export-fixture-paths ()
  (directory (merge-pathnames (make-pathname :directory '(:relative :wild-inferiors)
                                             :name :wild :type "ndjson")
                              (asdf:system-relative-pathname "lean4lisp" "test/data/export/"))))

(defun export-verdicts (path engine)
  (with-open-file (in path :external-format :utf-8)
    (values (check-input (lambda () (read-export in)) :engine engine))))

(deftest kc-kernel-export-fixtures-agree ()
  (let ((stats (make-diff-stats)) (paths (export-fixture-paths)))
    (check (> (length paths) 10))
    (dolist (p paths)
      (let ((cl (handler-case (export-verdicts p :cl) (serious-condition () :error))))
        (unless (eq cl :error)            ; unreadable fixtures are reader tests
          (dolist (e '(:kc :kc-ref))
            (compare-verdict-lists (file-namestring p) cl (export-verdicts p e) stats e)))))
    (check (plusp (ds-compared stats)))))

;;; ------------------------------------------------------------------
;;; Engine plumbing

(deftest kc-kernel-certify ()
  ;; CHECK-ALL :CERTIFY re-checks on the reference interpreter.  Agreement
  ;; gives an empty report; a forced difference gives a report line.
  (let ((src (append (fixture-decls) (decls "(theorem t () (P a0) (pa a0)) (def bad () A b0)"))))
    (multiple-value-bind (vs env report) (check-all src :engine :kc :certify t)
      (declare (ignore env))
      (check (eq (verdict-status (car (last vs))) :rejected))
      (check (null report) "certify report: ~S" report))
    (multiple-value-bind (vs env report) (check-all src :engine :cl :certify t)
      (declare (ignore vs env))
      (check (null report) "certify report: ~S" report))
    (let ((ok (lean4lisp::%make-verdict :accepted :ok (nm "t") "" nil))
          (no (lean4lisp::%make-verdict :rejected :kernel-rule (nm "t") "" nil)))
      (check (= 1 (length (certify-report (list ok) (list no))))))))

(deftest kc-kernel-abort-table ()
  ;; calculus.md §5: each KC tag maps to its verdict through verdict.lisp.
  (dolist (c '(("Reject" :rejected :kernel-rule) ("Malformed" :rejected :malformed)
               ("Unsupported" :unknown :unsupported) ("OutOfFuel" :unknown :resource)
               ("MatchFailure" :unknown :internal) ("TypeError" :unknown :internal)
               ("Strange" :unknown :internal)))
    (let ((v (let ((d (make-axiom-decl (nm "z") '() (ex "Type"))))
               (sb-int:encapsulate 'lean4lisp::kc-session-check 'force-tag
                                   (lambda (f &rest args) (declare (ignore f args))
                                     (values :abort (first c) "forced")))
               (unwind-protect (check-one (make-empty-environment) d
                                          :engine (lean4lisp::make-kc-session :kc))
                 (sb-int:unencapsulate 'lean4lisp::kc-session-check 'force-tag)))))
      (check (equal (verdict-key v) (rest c)) "tag ~A gives ~S" (first c) (verdict-key v)))))

(deftest kc-kernel-fuel-exhaustion-is-unknown ()
  ;; OutOfFuel is UNKNOWN [resource] on both KC engines.
  ;; One CL fuel unit is *KC-FUEL-PER-CL-TICK* KC steps: too few for this.
  (let ((src (decls "(def NatC () (Sort 2) (pi ((X Type)) (-> (-> X X) X X)))")))
    (dolist (e '(:kc :kc-ref))
      (let ((v (first (check-all src :engine e :fuel 1))))
        (check (equal (verdict-key v) '(:unknown :resource)) "~A: ~S" e (verdict-key v))))))

(deftest kc-kernel-cli-certify-exit-codes ()
  ;; check-file --certify: agreement keeps the normal exit code and prints
  ;; CERTIFIED; any difference prints it and exits 3.
  (let ((path (namestring (asdf:system-relative-pathname "lean4lisp" "test/data/export/poly-id.ndjson"))))
    (dolist (e '(:cl :kc :kc-ref))
      (let* ((out (make-string-output-stream))
             (code (check-file path :engine e :certify t :stream out)))
        (check (= code 0) "~A: exit ~D" e code)
        (check (search "CERTIFIED" (get-output-stream-string out)))))
    (sb-int:encapsulate 'certify-report 'force-difference
                        (lambda (f &rest args) (declare (ignore f args)) (list "forced difference")))
    (let ((code (unwind-protect
                     (let ((*error-output* (make-broadcast-stream)))
                       (check-file path :engine :kc :certify t :stream (make-broadcast-stream)))
                  (sb-int:unencapsulate 'certify-report 'force-difference))))
      (check (= code 3) "forced certification difference: exit ~D" code))))
