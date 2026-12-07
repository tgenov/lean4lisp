;;;; test-kc-kernel.lisp -- differential tests: the KC kernel (kernel/*.kc)
;;;; against the CL prototype kernel (src/kernel, the differential oracle).
;;;;
;;;; For every input, each declaration must get the same verdict status and
;;;; category from the CL kernel and from the KC kernel, and an ACCEPTED
;;;; declaration the same axioms and extension IDs.  Messages may differ.
;;;; There is no allowance: since the KC port of M2-LIT and I-NESTED, every
;;;; other difference fails.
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
;;;;   4. the NDJSON fixtures in test/data/export (also in the mode assume).
;;;; Literal inputs run in the three trust modes validated, assume and off.
;;;; The compiled KC path runs everything.  The KC reference interpreter runs
;;;; a deterministic subset (it is about two orders of magnitude slower).

(in-package #:lean4lisp.test)

(defun verdict-key (v) (list (verdict-status v) (verdict-category v)))

(defun resource-verdict-p (v) (eq (verdict-category v) :resource))

(defstruct (diff-stats (:conc-name ds-)) (compared 0) (excluded 0))

(defun assumption-key (v)
  "The axioms and the extension IDs of an ACCEPTED verdict, as sorted
strings (the two kernels may list them in different orders)."
  (list (cl:sort (mapcar #'name-to-string (verdict-axioms v)) #'string<)
        (cl:sort (copy-list (verdict-extensions v)) #'string<)))

(defun compare-verdict-lists (label cl-verdicts kc-verdicts stats engine)
  "Check that the two verdict lists agree declaration by declaration."
  (check (= (length cl-verdicts) (length kc-verdicts))
         "~A: ~D CL verdicts, ~D ~A verdicts" label (length cl-verdicts) (length kc-verdicts) engine)
  (loop for a in cl-verdicts for b in kc-verdicts
        do (cond
             ((or (resource-verdict-p a) (resource-verdict-p b))
              (incf (ds-excluded stats)))
             (t
              (incf (ds-compared stats))
              (check (equal (verdict-key a) (verdict-key b))
                     "~A: ~A: CL ~S, ~A ~S~%    CL: ~A~%    KC: ~A"
                     label (and (verdict-name a) (name-to-string (verdict-name a)))
                     (verdict-key a) engine (verdict-key b)
                     (verdict-message a) (verdict-message b))
              (when (eq (verdict-status a) :accepted)
                (check (equal (assumption-key a) (assumption-key b))
                       "~A: ~A: CL assumes ~S, ~A assumes ~S"
                       label (and (verdict-name a) (name-to-string (verdict-name a)))
                       (assumption-key a) engine (assumption-key b)))))))

(defun run-engines (decl-list &key (policy (make-axiom-policy)) (engines '(:kc)) (mode :validated)
                                   (fuel +default-fuel+))
  "Verdicts of the CL kernel and of each KC engine on DECL-LIST, each from
an empty environment, in the trust mode MODE.  Return (cl-verdicts (engine
. verdicts) ...)."
  (cons (check-all decl-list :env (make-empty-environment) :policy policy :nat-extension mode :fuel fuel)
        (mapcar (lambda (e) (cons e (check-all decl-list :policy policy :engine e :nat-extension mode
                                                         :fuel fuel)))
                engines)))

(defun diff-decls (label decl-list stats &key (policy (make-axiom-policy)) (engines '(:kc))
                                              (mode :validated) (fuel +default-fuel+))
  (destructuring-bind (cl &rest others)
      (run-engines decl-list :policy policy :engines engines :mode mode :fuel fuel)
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
  ;; SPEC §3.3: above the split limit (16 zero-relevant parameters of IMax
  ;; right arguments) level<= gives UNKNOWN [resource] on every engine.
  ;; l = (imax u1 (max u1 (max u2 ... (max u17 u1)))): all 17 are zero-relevant.
  (let* ((ps (loop for i from 1 to 17 collect (format nil "u~D" i)))
         (l (format nil "(imax u1 ~A)"
                    (reduce (lambda (p acc) (format nil "(max ~A ~A)" p acc)) ps :from-end t
                            :initial-value "u1")))
         (src (format nil "(def bad (~{~A~^ ~}) (Sort (succ (max ~A ~A))) (Sort ~A))"
                      ps l l l)))
    (dolist (e '(:cl :kc :kc-ref))
      (let ((v (first (check-all (decls src) :engine e))))
        (check (equal (verdict-key v) '(:unknown :resource)) "~A: ~S ~A" e (verdict-key v)
               (verdict-message v))))))

(deftest r-lvl-1-kc-kernel-imax-zero-chains ()
  ;; R-LVL-1, ADR-037: the Mathlib levels of test-level.lisp equal 0 on
  ;; every engine (before: UNKNOWN [resource], 18 and 24 splits).
  (dolist (l *r-lvl-1-mathlib-chains*)
    (let* ((ps (mapcar #'name-to-string (level-params-of (lv l))))
           (src (format nil "(def ok (~{~A~^ ~}) (Sort 1) (Sort ~A))" ps l)))
      (dolist (e '(:cl :kc :kc-ref))
        (let ((v (first (check-all (decls src) :engine e))))
          (check (equal (verdict-key v) '(:accepted :ok)) "~A: ~S ~A" e (verdict-key v)
                 (verdict-message v)))))))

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
  ;; R-DELTA unfolds definitions and theorems, never opaque constants
  ;; (SPEC §5.1, Q-3 as decided in M3, D-OPAQUE).  Proof irrelevance hides
  ;; this at the verdict level for theorems, so this is a white-box check.
  (dolist (engine '(:kc :kc-ref))
    (dolist (c '(("(theorem t () (P a0) (pa a0))" "t" t)
                 ("(opaque t () A a0)" "t" nil)
                 ("(def t () A a0)" "t" t)))
      (multiple-value-bind (r value) (kc-whnf-of-constant (first c) (second c) engine)
        (check (eq (first r) :value) "~A: whnf aborted: ~S" engine r)
        (check (eq (third c) (not (lean4lisp.kc::kc-equal (second r) value)))
               "~A: ~A: whnf of ~A ~A" engine (first c) (second c)
               (if (third c) "must unfold" "must not unfold"))))))

;;; ------------------------------------------------------------------
;;; 1c. Inductive types, projections, quotients (M3), nested inductive
;;; types (I-NESTED) and literals (M2-LIT): every input of these tests
;;; (test-inductive, test-structure, test-quot, test-nested, test-literal),
;;; recorded by wrappers around their helpers, replayed from an empty
;;; environment.
;;;   IND-ENV: the setup sources of an environment;
;;;   IND-ENV/IND-VERDICT: the setup sources of an environment plus the
;;;     checked source;
;;;   IND-ENV/LIT-VERDICTS: the same, with the policy of the test; replayed
;;;     in the three trust modes;
;;;   CHECK-ONE in an empty environment with an inductive item: the forged
;;;     claims of the I-EXPORT tests (one item).

(defparameter *m3-test-prefixes*
  '("INDUCTIVE-" "IOTA-" "PROJ-" "STRUCTURE-" "UNIT-ETA" "R-IND-" "R-K-" "R-PROP-" "QUOT-"
    "DECL-THEOREMS-UNFOLD" "NESTED-" "R-NEST-" "LITERAL-" "R-LIT-" "R-PROJ-"))

(defun empty-environment-p (env)
  (and (zerop (lean4lisp.kernel::env-size env)) (null (lean4lisp.kernel::environment-parent env))))

(defun record-m3-corpus ()
  "Run the M3 tests once with the recording wrappers.  Return the inputs,
each (:sources list-of-strings) or (:items list-of-items), in order."
  (let ((env-sources (make-hash-table :test 'eq)) (inputs '()))
    (sb-int:encapsulate 'ind-env 'record-m3
                        (lambda (f &rest sources)
                          (let ((env (apply f sources)))
                            (setf (gethash env env-sources) sources)
                            (push (list :sources sources) inputs)
                            env)))
    (sb-int:encapsulate 'lit-verdicts 'record-m3
                        (lambda (f env src &rest keys)
                          (multiple-value-bind (srcs found) (gethash env env-sources)
                            (when (and found (not (getf keys :fuel)))
                              (push (list :lit (append srcs (list src))
                                          (getf keys :policy (make-axiom-policy))
                                          (getf keys :mode :validated))
                                    inputs)))
                          (apply f env src keys)))
    (sb-int:encapsulate 'ind-verdict 'record-m3
                        (lambda (f env src)
                          (multiple-value-bind (srcs found) (gethash env env-sources)
                            (when found (push (list :sources (append srcs (list src))) inputs)))
                          (funcall f env src)))
    (sb-int:encapsulate 'check-one 'record-m3
                        (lambda (f env item &rest keys)
                          (when (and (inductive-decl-p item) (eq (getf keys :engine :cl) :cl)
                                     (empty-environment-p env))
                            (push (list :items (list item)) inputs))
                          (apply f env item keys)))
    (unwind-protect
         (let ((*standard-output* (make-broadcast-stream))
               (*failures* 0) (*checks* 0) (*image-tainted* nil))
           (dolist (entry (reverse *tests*))
             (let ((name (symbol-name (car entry))))
               (when (some (lambda (p) (eql 0 (search p name))) *m3-test-prefixes*)
                 (handler-case (funcall (cdr entry)) (serious-condition () nil))))))
      (sb-int:unencapsulate 'ind-env 'record-m3)
      (sb-int:unencapsulate 'lit-verdicts 'record-m3)
      (sb-int:unencapsulate 'ind-verdict 'record-m3)
      (sb-int:unencapsulate 'check-one 'record-m3))
    (remove-duplicates (nreverse inputs) :test #'equal :from-end t)))

(defvar *m3-corpus* nil)
(defun m3-corpus () (or *m3-corpus* (setf *m3-corpus* (record-m3-corpus))))

(defparameter *literal-other-mode-fuel* 20000
  "CL fuel of a literal input replayed in a mode that is not its own.")

(defun m3-input-decls (input)
  (if (eq (first input) :items)
      (second input)
      (loop for src in (second input) append (decls src))))

(deftest kc-kernel-m3-corpus-agrees ()
  ;; Every recorded input: CL kernel vs compiled KC kernel; every fourth
  ;; input also on the KC reference interpreter.  A literal input runs in
  ;; the three trust modes, with the policy of its test.
  (let ((stats (make-diff-stats)) (inputs (m3-corpus)) (i 0) (lit 0))
    (check (> (length inputs) 60) "only ~D M3 inputs recorded" (length inputs))
    (dolist (input inputs)
      (let ((engines (if (zerop (mod i 4)) '(:kc :kc-ref) '(:kc))))
        (if (eq (first input) :lit)
            ;; The mode of the test with the normal fuel; the two other modes
            ;; on the compiled engine only, with little fuel
            ;; (*literal-other-mode-fuel*): an input that
            ;; computes on literals in the mode assume can take very long
            ;; unary steps in the modes validated and off.  A resource
            ;; verdict is excluded from the comparison.
            (dolist (mode '(:validated :assume :off))
              (incf lit)
              (let ((own (eq mode (fourth input))))
                (diff-decls (format nil "literal input ~D (~(~A~))" i mode) (m3-input-decls input) stats
                            :engines (if own engines '(:kc)) :mode mode :policy (third input)
                            :fuel (if own +default-fuel+ *literal-other-mode-fuel*))))
            (diff-decls (format nil "M3 input ~D" i) (m3-input-decls input) stats :engines engines)))
      (incf i))
    (check (> (ds-compared stats) 1000))
    (check (> lit 50) "only ~D literal runs" lit)
    (format t "~&  kc-kernel-m3-corpus: ~D inputs (~D literal runs), ~D verdicts compared, ~D resource excluded~%"
            (length inputs) lit (ds-compared stats) (ds-excluded stats))))

(deftest kc-kernel-quot-forgeries-agree ()
  ;; Q-INIT on forged quotient records (as quot-forged-records), on every
  ;; engine.
  (let ((stats (make-diff-stats)) (items (quot-file-items)))
    (let* ((prefix (loop for it in items until (quot-decl-p it) collect it))
           (quots (remove-if-not #'quot-decl-p items))
           (cases (list (list 0 (forged (first quots) :type (mk-sort (level-zero))))
                        (list 1 (forged (second quots) :kind :type))
                        (list 2 (forged (third quots) :name (nm "Quot.lift2")))
                        (list 2 (forged (third quots) :level-params (list (nm "u"))))
                        (list 3 (forged (fourth quots)
                                        :type (lean4lisp.kernel::quot-decl-type (second quots))))
                        (list 0 (second quots))
                        (list 1 (first quots)))))
      (dolist (c cases)
        (diff-decls "quot forgery" (append prefix (subseq quots 0 (first c)) (list (second c)))
                    stats :engines '(:kc :kc-ref)))
      ;; Without Eq, and with Eq of the wrong shape.
      (diff-decls "quot without Eq" (list (first quots)) stats :engines '(:kc :kc-ref))
      (diff-decls "quot with a bad Eq"
                  (append (decls "(inductive (u) 2 ((Eq (pi ((a (Sort u)) (x a)) (-> a Type))
                                    ((Eq.refl (pi ((a (Sort u)) (x a)) ((const Eq u) a x x)))))))")
                          (list (first quots)))
                  stats :engines '(:kc :kc-ref)))
    (check (>= (ds-compared stats) 30))))

;;; Targeted M3 inputs: each separates one KC check that the recorded M3
;;; corpus does not separate (found by scripts/mutants.py).
(defparameter *m3-targeted-corpus*
  '(;; I-MUTUAL: a later type of the block with other parameter types.
    "(inductive () 1 ((MA (-> Type Type) ()) (MB (-> Prop Type) ())))"
    ;; I-POS: an occurrence whose parameter is not the parameter variable.
    "(inductive () 1 ((L (-> Type Type) ((L.mk (pi ((a Type) (x (L (-> a a)))) (L a)))))))"
    "(inductive () 1 ((L (-> Type Type) ((L.mk (pi ((a Type)) (L (-> a a))))))))"
    ;; I-POS, I-RESULT: universe levels equivalent but not equal to the
    ;; parameters (syntactic check).
    "(inductive (u) 1 ((L (-> (Sort (succ u)) (Sort (succ u)))
       ((L.mk (pi ((a (Sort (succ u))) (x ((const L (max u u)) a))) ((const L u) a)))))))"
    "(inductive (u) 1 ((L (-> (Sort (succ u)) (Sort (succ u)))
       ((L.mk (pi ((a (Sort (succ u)))) ((const L (max u u)) a)))))))"
    ;; R-IOTA-ETA: no structure eta on a proof (R-PROP-1).
    "(theorem t () (pi ((h (And True True)))
        ((const Eq 1) Nat ((const And.rec 1) True True (fun ((x (And True True))) Nat)
                            (fun ((l True) (r True)) Nat.zero) h) Nat.zero))
       (fun ((h (And True True))) ((const Eq.refl 1) Nat Nat.zero)))"
    ;; I-NESTED, R-IOTA-ETA: the auxiliary recursor T.rec_1 has the major
    ;; premise type Box (the nested inductive J), so structure eta on a
    ;; variable major premise of type Box T lets iota fire.
    "(inductive () 1 ((Box (-> Type Type) ((Box.mk (pi ((a Type) (x a)) (Box a)))))))
     (inductive () 0 ((T Type ((T.mk (-> (Box T) T))))))
     (theorem t () (pi ((b (Box T)))
        ((const Eq 1) Nat ((const T.rec_1 1) (fun ((t T)) Nat) (fun ((c (Box T))) Nat)
                             (fun ((c (Box T)) (ih Nat)) ih) (fun ((x T) (ih Nat)) Nat.zero) b)
                      Nat.zero))
       (fun ((b (Box T))) ((const Eq.refl 1) Nat Nat.zero)))"))

(deftest kc-kernel-m3-targeted-inputs-agree ()
  (let ((stats (make-diff-stats))
        (prelude (loop for src in (list *ind-nat* *ind-eq* *ind-misc*) append (decls src))))
    (dolist (src *m3-targeted-corpus*)
      (diff-decls src (append prelude (decls src)) stats :engines '(:kc :kc-ref)))
    (check (plusp (ds-compared stats)))))

;;; Nested inductive types: forged claims of the fixture lean-nested.ndjson
;;; (as nested-export-forgeries), and the unchanged records, on every engine.
(defun nested-fixture-prefix (type-name)
  "The items of lean-nested.ndjson before TYPE-NAME."
  (loop for item in (read-export-file "inductive/lean-nested.ndjson")
        until (equal (name-to-string (input-name item)) type-name)
        collect item))

(deftest kc-kernel-nested-fixture-accepted ()
  ;; Every declaration of lean-nested.ndjson is ACCEPTED on both KC engines.
  ;; The differential tests exclude resource verdicts, so a defect that only
  ;; makes the translation loop to its bound (OutOfFuel) needs this check.
  (let ((path (asdf:system-relative-pathname "lean4lisp" "test/data/export/inductive/lean-nested.ndjson")))
    (dolist (e '(:kc :kc-ref))
      (dolist (v (export-verdicts path e))
        (check (eq (verdict-status v) :accepted) "~A: ~A ~A ~A" e
               (and (verdict-name v) (name-to-string (verdict-name v)))
               (verdict-key v) (verdict-message v))))))

(deftest kc-kernel-nested-forgeries-agree ()
  (let ((stats (make-diff-stats)))
    (flet ((run (type-name item)
             (diff-decls (format nil "nested ~A" type-name)
                         (append (nested-fixture-prefix type-name) (list item))
                         stats :engines '(:kc :kc-ref))))
      (let ((atree (nested-fixture-item "ATree"))
            (tree (nested-fixture-item "Tree")))
        (run "ATree" atree)
        (run "ATree" (forge-nested atree :types (lambda (tc) (copy-type-claim tc :num-nested 1))))
        (run "ATree" (forge-nested atree :types (lambda (tc) (copy-type-claim tc :is-rec nil))))
        (run "ATree" (forge-nested atree :recs (lambda (recs) (remove (rec-claim-named recs "ATree.rec_2") recs))))
        (run "ATree" (forge-nested atree :recs
                                   (lambda (recs)
                                     (let ((r1 (rec-claim-named recs "ATree.rec_1"))
                                           (r2 (rec-claim-named recs "ATree.rec_2")))
                                       (substitute (copy-rec-claim r1 :type (lean4lisp.kernel::rec-claim-type r2))
                                                   r1 recs)))))
        (run "ATree" (forge-nested atree :recs
                                   (lambda (recs)
                                     (let ((r1 (rec-claim-named recs "ATree.rec_1")))
                                       (substitute (copy-rec-claim r1 :all (list (nm "ATree") (nm "List")))
                                                   r1 recs)))))
        (run "Tree" tree)
        (run "Tree" (forge-nested tree :recs
                                  (lambda (recs)
                                    (let* ((r1 (rec-claim-named recs "Tree.rec_1"))
                                           (rules (lean4lisp.kernel::rec-claim-rules r1)))
                                      (substitute (copy-rec-claim r1 :rules (list (first rules)
                                                                                  (list (first (second rules)) 2
                                                                                        (third (first rules)))))
                                                  r1 recs)))))
        (run "Tree" (forge-nested tree :recs
                                  (lambda (recs)
                                    (let* ((r1 (rec-claim-named recs "Tree.rec_1"))
                                           (rules (lean4lisp.kernel::rec-claim-rules r1)))
                                      (substitute (copy-rec-claim r1 :rules (reverse rules)) r1 recs)))))))
    (check (>= (ds-compared stats) 20))))

;;; Targeted literal inputs: each separates one KC literal check that the
;;; recorded literal tests do not separate (found by scripts/mutants.py).
(defparameter *literal-targeted-corpus*
  '(;; C-NATLIT against Nat.succ x with x stuck: natLit 3 ≢ Nat.succ a.
    "(axiom a () Nat)
     (theorem t () ((const Eq 1) Nat 3 (Nat.succ a)) ((const Eq.refl 1) Nat 3))"
    ;; ... and natLit 3 ≡ Nat.succ b when b ≡ natLit 2.
    "(def b () Nat 2)
     (theorem t () ((const Eq 1) Nat 3 (Nat.succ b)) ((const Eq.refl 1) Nat 3))"
    ;; R-NATOP size guard on a result just above B = 2^22 bits: cheap to
    ;; compute without the guard, so a missing guard changes the verdict.
    "(theorem t () ((const Eq 1) Nat (Nat.pow 2 4194305) (Nat.mul 2 (Nat.pow 2 4194304)))
       ((const Eq.refl 1) Nat (Nat.pow 2 4194305)))"))

(deftest kc-kernel-literal-targeted-inputs-agree ()
  (let ((stats (make-diff-stats))
        (prelude (loop for src in (list *lit-nat-bool-eq* *lit-add* *lit-ops*) append (decls src))))
    (dolist (src *literal-targeted-corpus*)
      (dolist (mode '(:validated :assume))
        (diff-decls src (append prelude (decls src)) stats :engines '(:kc :kc-ref) :mode mode)))
    (check (plusp (ds-compared stats)))))

(deftest kc-kernel-lazy-delta-same-constant-equivalent-levels ()
  ;; ADR-017 in KC (WP-KC-INIT).  Two occurrences of one definition, with
  ;; no arguments and with levels that are equivalent but not syntactically
  ;; equal (idT.{max v v} against idT.{v}).  Without the C-CONST branch of
  ;; delta-step, app-congruence? called defeq on the same pair again: an
  ;; unbounded recursion (host stack exhaustion, or OutOfFuel with small
  ;; frames).  Full Init: Std.IterM.toArray.go (InvImage),
  ;; Nat.gcd._unary.eq_def (PSigma.casesOn).  t2: inequivalent levels are
  ;; still unequal (the branch checks the levels).
  (let ((src "(def idT (u) (Sort (succ u)) (Sort u))
              (def t1 (v) (pi ((y (const idT v))) (const idT (max v v)))
                (fun ((y (const idT v))) y))
              (def t2 (v) (pi ((y (const idT v))) (const idT (succ v)))
                (fun ((y (const idT v))) y))"))
    (destructuring-bind (cl &rest others)
        (run-engines (decls src) :engines '(:kc :kc-ref) :fuel 20000)
      (dolist (vs (cons cl (mapcar #'cdr others)))
        (check (equal (mapcar #'verdict-status vs) '(:accepted :accepted :rejected))
               "~S" (mapcar (lambda (v) (list (verdict-status v) (verdict-message v))) vs))))))

(deftest kc-kernel-lazy-delta-open-natop-order ()
  ;; ADR-028 [PERF], both kernels.  In lazy delta, R-NATOP on a side with a
  ;; free variable waits while the other side can unfold.
  ;; t1: under the binder x, Nat.add (Nat.sub x 1000000) 0 against the same
  ;; term with the literal written Nat.succ 999999 (the shape of
  ;; Init.Data.Range.Polymorphic.SInt, Int16.instRxcHasSize_eq: 16 against
  ;; Nat.succ 15 under BitVec.toNat).  Folding first puts
  ;; Nat.sub x 1000000 in whnf, and iota expands the literal one Nat.succ
  ;; at a time (fuel exhausted, UNKNOWN); delta and congruence answer at
  ;; once.
  ;; t2: closed sides still fold first.
  ;; t3: the other side (a literal) cannot unfold, so the open side folds
  ;; (the shape of ADR-022 and of the omega certificates in
  ;; Init.Data.Char.Ordinal); without the fold, delta expands 1000000.
  (let ((prelude (loop for src in (list *lit-nat-bool-eq* *lit-add* *lit-ops*) append (decls src)))
        (src "(theorem t1 ()
                (pi ((x Nat)) ((const Eq 1) Nat (Nat.add (Nat.sub x 1000000) 0)
                                                (Nat.add (Nat.sub x (Nat.succ 999999)) 0)))
                (fun ((x Nat)) ((const Eq.refl 1) Nat (Nat.add (Nat.sub x 1000000) 0))))
              (theorem t2 () ((const Eq 1) Nat (Nat.add (Nat.sub 3000000 1000000) 0) 2000000)
                ((const Eq.refl 1) Nat 2000000))
              (theorem t3 ()
                (pi ((x Nat)) ((const Eq 1) Nat (Nat.add (Nat.mul x 0) 1000000) 1000000))
                (fun ((x Nat)) ((const Eq.refl 1) Nat 1000000)))"))
    (destructuring-bind (cl &rest others)
        (run-engines (append prelude (decls src)) :engines '(:kc) :fuel 200000)
      (dolist (vs (cons cl (mapcar #'cdr others)))
        (let ((last3 (last vs 3)))
          (check (= (length last3) 3))
          (dolist (v last3)
            (check (eq (verdict-status v) :accepted) "~A: ~A ~A"
                   (and (verdict-name v) (name-to-string (verdict-name v)))
                   (verdict-status v) (verdict-message v))))))))

(defparameter *delta-order-source*
  "(def ab () A (h a0 a0) (hint abbrev))
   (def r1 () A (h a0 a0))
   (def r2 () A (h r1 r1) (hint regular 7))
   (def op () A (h r2 r2) (hint opaque))
   (def ab2 () A (h r2 ab) (hint abbrev))
   (def op2 () A (h a0 a0) (hint opaque))
   (theorem th () (P a0) (pa a0))"
  "Constants of every delta class (ADR-019): abbreviations at two heights,
regular definitions at two heights (r2 with a hint height that differs from
its computed height), opaque-hint definitions at two heights, a theorem.")

(deftest kc-kernel-delta-order-follows-hints ()
  ;; ADR-019 in KC (WP-KC-HINTS), white box: for every ordered pair of
  ;; constants, KC delta-order (compiled and reference) takes the decision
  ;; of the CL kernel's delta-order: (GT) = :a, (LT) = :b, (EQ) = :both.
  (let* ((names '("ab" "r1" "r2" "op" "ab2" "op2" "th"))
         (env (fixture-env)))
    (check-all (decls *delta-order-source*) :env env)
    (dolist (engine '(:kc :kc-ref))
      (let* ((session (lean4lisp::make-kc-session engine))
             (prog (if (eq engine :kc) (lean4lisp::kc-compiled-program) (lean4lisp::kc-reference-program))))
        (dolist (d (append (fixture-decls) (decls *delta-order-source*)))
          (check (eq :accepted (verdict-status (check-one (make-empty-environment) d :engine session)))))
        (flet ((kc-info (s)
                 (lean4lisp::kc-env-lookup
                  session (lean4lisp::kc-session-env session)
                  (svref (lean4lisp::kc-encode-expr (ex s) (make-hash-table :test 'eq)) 1))))
          (dolist (x names)
            (dolist (y names)
              (let* ((want (lean4lisp.kernel::delta-order (env-lookup env (nm x)) (env-lookup env (nm y))))
                     (r (if (eq engine :kc)
                            (lean4lisp.kc:kc-compiled-run prog "delta-order" (list (kc-info x) (kc-info y)))
                            (lean4lisp.kc:kc-run prog "delta-order" (list (kc-info x) (kc-info y)))))
                     (got (and (eq (first r) :value)
                               (cdr (assoc (lean4lisp::kc-ctor-name (second r))
                                           '(("GT" . :a) ("LT" . :b) ("EQ" . :both)) :test #'equal)))))
                (check (eq want got) "~A: delta-order ~A ~A: CL ~S, KC ~S" engine x y want r)))))))))

(deftest kc-kernel-lazy-delta-follows-hints ()
  ;; ADR-019 [PERF], both kernels, KC compiled and reference.  Each theorem
  ;; is cheap in the reference order and exhausts the fuel in another one.
  ;; slow x unfolds to a recursor on Nat.sub x 1000000: whnf-core puts the
  ;; major premise in whnf, and iota expands the literal one Nat.succ at a
  ;; time.
  ;; t-cong: the same abbreviation k2 on both sides: no argument
  ;; congruence (it would compare Nat.sub x 1000000 with Nat.sub x 1000001,
  ;; the same expansion); both unfold to 0.
  ;; t-abbrev: the abbreviation fast unfolds first, to slow x; regular slow
  ;; first would expand.  t-opaque: the regular reg unfolds before the
  ;; opaque-hint opq.
  ;; With *use-hints* NIL (height only, congruence for every class) t-cong
  ;; exhausts the fuel in the CL kernel: the hint makes the difference.
  (let* ((prelude (loop for src in (list *lit-nat-bool-eq* *lit-add* *lit-ops*) append (decls src)))
         (src "(def k2 () (-> Nat Nat Nat) (fun ((p Nat) (q Nat)) p) (hint abbrev))
               (def slow () (-> Nat Nat)
                 (fun ((z Nat)) ((const Nat.rec 1) (fun ((n Nat)) Nat) Nat.zero
                                  (fun ((n Nat) (ih Nat)) n) (Nat.sub z 1000000))))
               (def fast () (-> Nat Nat) (fun ((z Nat)) (slow z)) (hint abbrev))
               (def opq () (-> Nat Nat) (fun ((z Nat)) (slow z)) (hint opaque))
               (def reg () (-> Nat Nat) (fun ((z Nat)) (opq z)))
               (theorem t-cong ()
                 (pi ((x Nat)) ((const Eq 1) Nat (k2 0 (Nat.sub x 1000000)) (k2 0 (Nat.sub x 1000001))))
                 (fun ((x Nat)) ((const Eq.refl 1) Nat (k2 0 (Nat.sub x 1000000)))))
               (theorem t-abbrev ()
                 (pi ((x Nat)) ((const Eq 1) Nat (slow x) (fast x)))
                 (fun ((x Nat)) ((const Eq.refl 1) Nat (slow x))))
               (theorem t-opaque ()
                 (pi ((x Nat)) ((const Eq 1) Nat (opq x) (reg x)))
                 (fun ((x Nat)) ((const Eq.refl 1) Nat (opq x))))")
         (items (append prelude (decls src))))
    (destructuring-bind (cl &rest others) (run-engines items :engines '(:kc :kc-ref) :fuel 20000)
      (loop for (engine . vs) in (cons (cons :cl cl) others)
            do (check (every (lambda (v) (eq (verdict-status v) :accepted)) vs)
                      "~A: ~S" engine
                      (mapcar (lambda (v) (list (and (verdict-name v) (name-to-string (verdict-name v)))
                                                (verdict-status v)))
                              (last vs 3)))))
    (let ((off (let ((*use-hints* nil))
                 (check-all items :env (make-empty-environment) :fuel 20000))))
      (check (equal (mapcar #'verdict-status (last off 3)) '(:unknown :accepted :accepted))
             "no hints: ~S" (mapcar #'verdict-status (last off 3))))))

(deftest kc-kernel-iota-k-before-whnf ()
  ;; ADR-032 [PERF], both kernels, KC compiled and reference: R-IOTA-K runs
  ;; on the major premise before its whnf, as the reference kernel
  ;; (inductive.h).  slowp is a proof of 0 = 0 whose whnf runs Nat.rec on
  ;; 1000000 (one Nat.succ per step, beyond the fuel); K replaces it by
  ;; Eq.refl from its type alone.  Found on Std.Time (decide +kernel over
  ;; Rat: Nat.eq_of_beq_eq_true on 10^9 under Eq.rec).  The index check of
  ;; K (R-K-5) still runs: t-bad, whose major premise has type 0 = 1, is
  ;; not reduced by K and stays UNKNOWN or REJECTED, never ACCEPTED.
  (let* ((prelude (decls *lit-nat-bool-eq*))
         (src "(def slowp () ((const Eq 1) Nat 0 0)
                 ((const Nat.rec 0) (fun ((n Nat)) ((const Eq 1) Nat 0 0)) ((const Eq.refl 1) Nat 0)
                                    (fun ((n Nat) (ih ((const Eq 1) Nat 0 0))) ih) 1000000))
               (theorem t-k () ((const Eq 1) Nat
                                ((const Eq.rec 1 1) Nat 0 (fun ((b Nat) (h ((const Eq 1) Nat 0 b))) Nat) 5 0 slowp)
                                5)
                 ((const Eq.refl 1) Nat 5))")
         (items (append prelude (decls src))))
    (destructuring-bind (cl &rest others) (run-engines items :engines '(:kc :kc-ref) :fuel 20000)
      (loop for (engine . vs) in (cons (cons :cl cl) others)
            do (check (every (lambda (v) (eq (verdict-status v) :accepted)) vs)
                      "~A: ~S" engine
                      (mapcar (lambda (v) (list (and (verdict-name v) (name-to-string (verdict-name v)))
                                                (verdict-status v)))
                              (last vs 2)))))
    (let* ((bad "(axiom h01 () ((const Eq 1) Nat 0 1))
                 (theorem t-bad () ((const Eq 1) Nat
                                    ((const Eq.rec 1 1) Nat 0 (fun ((b Nat) (h ((const Eq 1) Nat 0 b))) Nat) 5 1 h01)
                                    5)
                   ((const Eq.refl 1) Nat 5))")
           (vs (check-all (append prelude (decls bad)) :env (make-empty-environment) :fuel 20000)))
      (check (not (eq (verdict-status (car (last vs))) :accepted))
             "t-bad: ~S" (verdict-status (car (last vs)))))))

;;; ------------------------------------------------------------------
;;; NATOP-DIV, NATOP-MOD, NATOP-SHR (ADR-025): div, mod and shiftRight;
;;; NATOP-GCD, NATOP-BW (ADR-027): gcd, land, lor and xor.
;;; The inputs of the natop tests of test-literal.lisp (the prelude
;;; fixtures, their forgeries, the dependency splits, the ill-typed lemma,
;;; the helpers as axioms or checked with an extension),
;;; recorded by wrappers around NATOP-PRELUDE-ENV (a new environment) and
;;; CHECK-ALL with :ENV (later items and theorems in that environment, with
;;; their mode).  Each input is replayed in the three trust modes, with
;;; probe theorems that compute with the operations appended.  The
;;; verdicts (and in the mode assume the extension IDs, which name exactly
;;; the operations that are not validated) and the validated flags of the
;;; operations must agree.  What runs where, and why, is chosen from
;;; measurements: see kc-kernel-natop-corpus-agrees.

(defparameter *natop-probes*
  '(("(Nat.div 7 2)" "3") ("(Nat.mod 7 3)" "1") ("(Nat.shiftRight 12 2)" "3")
    ("(Nat.div 7 0)" "0") ("(Nat.mod 7 0)" "7") ("(Nat.div 7 2)" "2"))
  "Probe theorems (the last is false), appended to the real prelude (the
first input) in every mode and to every forged input in the mode assume.
In the mode assume the extension IDs of a probe name exactly the operations
that are not validated.  On the real prelude they compute in every mode.
The inputs of the gcd and bitwise tests use *gcd-bw-probes* instead.")

(defparameter *gcd-bw-probes*
  '(("(Nat.gcd 12 18)" "6") ("(Nat.land 12 10)" "8") ("(Nat.lor 12 10)" "14")
    ("(Nat.xor 12 10)" "6") ("(Nat.gcd 7 0)" "7") ("(Nat.xor 12 10)" "7"))
  "As *natop-probes*, for the inputs of the prelude prelude-gcd-bitwise.")

(defparameter *gcd-bw-theorem-fuel* 200000
  "Fuel of a recorded theorem of the real prelude-gcd-bitwise (among them a
gcd and an xor of 30000-bit literals).  Validated acceleration decides each
one with far less on both kernels; a KC kernel that does not validate an
operation (a bug, or a mutant such as kc-natop-bw-rows-ignore-op) unfolds
it and must run out of fuel quickly, not after an hour (unfolding the xor
of 4000-bit literals took 583 s on KC, ADR-027).")

(defparameter *gcd-bw-forged-probes* '(("(Nat.gcd 12 18)" "6") ("(Nat.lor 12 10)" "14"))
  "As *natop-forged-probes*, for the forged inputs of prelude-gcd-bitwise:
gcd and a bitwise operation (forged lor is bitwise and: 8, not 14).")

(defparameter *natop-forged-probes* '(("(Nat.div 7 2)" "3"))
  "The probe appended to a forged input (every input but the first) in the
modes validated and off.  There an operation that is not validated unfolds
the forged definitions: more probes test only unfolding (measured: 0.2 to
0.5 s of KC time per input and mode, mostly (Nat.shiftRight 12 2), which
the forged dite makes run out of fuel), and the validated flags are compared
without probes.  One probe still separates a KC kernel that computes an
operation that is not validated (on 4 of the forged inputs the forged div
gives another value, so the CL kernel rejects it).")

(defparameter *natop-forged-fuel* 2000
  "CL fuel of a probe on a forged input in the modes validated and off, and
of a recorded theorem in the mode off or on a forged input in the mode
validated.  There an operation that is not validated unfolds, and the KC
kernel is much slower than the CL kernel on large stuck terms: with the
normal fuel the recorded theorem (Nat.div 4 5) = 0 on the forged dite
(dite always takes the then branch) took 44 s in the KC kernel (it rejects,
as the CL kernel does in 0.04 s); with *literal-other-mode-fuel* the
recorded theorems of the real prelude in the mode off took 6 s and all ran
out of fuel on both engines.")

(defun record-natop-corpus ()
  "Run the natop tests once with the recording wrappers.  Return the
inputs, each a list of segments (items mode), in order."
  (let ((records (make-hash-table :test 'eq)) (order '()))
    (sb-int:encapsulate 'natop-prelude-env 'record-natop
                        (lambda (f items &rest keys)
                          (let ((env (apply f items keys)))
                            (setf (gethash env records) (list (list items (getf keys :mode :validated))))
                            (push env order)
                            env)))
    (sb-int:encapsulate 'check-all 'record-natop
                        (lambda (f items &rest keys)
                          (let ((env (getf keys :env)))
                            (when (and env (gethash env records))
                              (setf (gethash env records)
                                    (append (gethash env records)
                                            (list (list items (getf keys :nat-extension *nat-extension*)))))))
                          (apply f items keys)))
    (unwind-protect
         (let ((*standard-output* (make-broadcast-stream))
               (*failures* 0) (*checks* 0) (*image-tainted* nil)
               (*natop-prelude-env* nil) (*gcd-bw-env* nil))
           (dolist (entry (reverse *tests*))
             (let ((name (symbol-name (car entry))))
               (when (some (lambda (p) (eql 0 (search p name)))
                           '("LITERAL-NATOP-" "R-LIT-7-" "LITERAL-GCD-BITWISE-" "R-LIT-8-"))
                 (handler-case (funcall (cdr entry)) (serious-condition () nil))))))
      (sb-int:unencapsulate 'natop-prelude-env 'record-natop)
      (sb-int:unencapsulate 'check-all 'record-natop))
    (mapcar (lambda (env) (gethash env records)) (nreverse order))))

(defvar *natop-corpus* nil)
(defun natop-corpus () (or *natop-corpus* (setf *natop-corpus* (record-natop-corpus))))

(defparameter *natop-names* '("Nat.ble" "Nat.sub" "Nat.div" "Nat.mod" "Nat.shiftRight"
                               "Nat.beq" "Nat.add" "Nat.gcd" "Nat.land" "Nat.lor" "Nat.xor"))

(defun gcd-bw-input-p (recorded)
  "RECORDED (a natop input) is built on prelude-gcd-bitwise: its first
segment declares Nat.gcd."
  (some (lambda (d) (and (decl-p d) (string= "Nat.gcd" (name-to-string (decl-name d)))))
        (first (first recorded))))

(defun kc-validated-flag (session name)
  "The NATOP-VALID flag of NAME in the KC environment of SESSION: T, NIL,
or :ABSENT."
  (let* ((args (list (lean4lisp::kc-session-env session) (lean4lisp::kc-encode-name (nm name))))
         (r (if (eq (lean4lisp::kc-session-engine session) :kc)
                (lean4lisp.kc:kc-compiled-run (lean4lisp::kc-compiled-program) "env-lookup" args)
                (lean4lisp.kc:kc-run (lean4lisp::kc-reference-program) "env-lookup" args))))
    (if (equal (lean4lisp::kc-ctor-name (second r)) "Some")
        (equal (lean4lisp::kc-ctor-name (svref (svref (second r) 1) 9)) "True")
        :absent)))

(defun cl-validated-flag (env name)
  (let ((info (env-lookup env (nm name))))
    (if info (and (natop-validated-p info) t) :absent)))

(defun natop-theorems-p (items)
  "ITEMS are theorems: a recorded probe of a natop test."
  (every (lambda (d) (and (decl-p d) (eq (lean4lisp.kernel::decl-kind d) :theorem))) items))

(defun natop-fingerprint (v memo)
  "A hash of the KC value V (integers and constructed values), linear in the
size of its DAG (MEMO: an EQ table)."
  (if (simple-vector-p v)
      (or (gethash v memo)
          (setf (gethash v memo)
                (let ((h (sxhash (svref v 0))))
                  (loop for i from 1 below (length v)
                        do (setf h (logand most-positive-fixnum (+ (* 31 h) (natop-fingerprint (svref v i) memo)))))
                  h)))
      (sxhash v)))

(defun natop-failed-copy (failed)
  (let ((copy (make-hash-table :test 'eq)))
    (maphash (lambda (k v) (setf (gethash k copy) v)) failed)
    copy))

(defun natop-replay (segments mode engine &key (theorem-fuel +default-fuel+) (probe-fuel +default-fuel+) runs)
  "Check SEGMENTS (items mode) in one environment on ENGINE (:CL, :KC or
:KC-REF).  A segment recorded in the mode off stays off; the others run in
MODE.  A segment of recorded theorems gets THEOREM-FUEL, the segment of
probes (recorded mode :probe) PROBE-FUEL, the others the normal fuel.

RUNS (KC engines only): a cons whose car lists the earlier replays on
ENGINE in MODE.  The KC kernel is a function of the environment, the item,
the trust mode and the fuel, so the replay starts after the longest prefix
of steps (item as KC value, trust mode, fuel) that it shares with an earlier
replay, from the KC environment and the failed names after that prefix (the
inputs share 27 to 164 of their 140 to 164 items).  A fingerprint selects
the earlier replay; KC-EQUAL confirms the prefix.  Return the verdicts of
the steps after that prefix (all of them on the CL kernel) and a function of
a name to its validated flag at the end of the input, the fuel of each
returned verdict, and the session (:CL on the CL kernel)."
  (let* ((kc (not (eq engine :cl)))
         (session (if kc (lean4lisp::make-kc-session engine) :cl))
         (env (make-empty-environment))
         (failed (make-hash-table :test 'eq))
         (fp-memo (make-hash-table :test 'eq))
         (steps (loop for (items seg-mode) in segments
                      append (let ((ext (if (eq seg-mode :off) :off mode))
                                   (fuel (cond ((eq seg-mode :probe) probe-fuel)
                                               ;; Recorded in the mode off: nothing
                                               ;; accelerates (literal-gcd-bitwise-validated
                                               ;; checks that a 30000-bit gcd does not compute).
                                               ((and (eq seg-mode :off) (natop-theorems-p items))
                                                *natop-forged-fuel*)
                                               ((natop-theorems-p items) theorem-fuel)
                                               (t +default-fuel+))))
                               (mapcar (lambda (d)
                                         (let ((enc (and kc (lean4lisp::kc-encode-decl d (lean4lisp::kc-session-memo session)))))
                                           (list d ext fuel enc (and kc (natop-fingerprint enc fp-memo)))))
                                       items))))
         (start 0) (from '()))
    (when kc
      (dolist (run (car runs))
        (let ((n (or (mismatch steps run :test (lambda (s r)
                                                 (and (eq (second s) (second r)) (eql (third s) (third r))
                                                      (eql (fifth s) (fifth r)))))
                     (length steps))))
          (when (> n start) (setf start n from run))))
      (setf start (or (mismatch steps from :end1 start :end2 start
                                           :test (lambda (s r)
                                                   (lean4lisp.kc::kc-equal (fourth s) (fourth r))))
                      start))
      (when (plusp start)
        (destructuring-bind (tree failed-after) (nthcdr 5 (nth (1- start) from))
          (setf (lean4lisp::kc-session-tree session) tree
                failed (natop-failed-copy failed-after)))))
    (let* ((new '())
           (verdicts (loop for step in (nthcdr start steps)
                           collect (destructuring-bind (d ext fuel &rest enc) step
                                     (declare (ignore enc))
                                     (prog1 (let ((*nat-extension* ext))
                                              (check-one env d :failed failed :fuel fuel :engine session))
                                       (when kc
                                         (push (append step (list (lean4lisp::kc-session-tree session)
                                                                  (natop-failed-copy failed)))
                                               new)))))))
      (when kc (push (append (subseq from 0 start) (nreverse new)) (car runs)))
      (values verdicts
              (lambda (name) (if kc
                                 (let ((*nat-extension* :off)) (kc-validated-flag session name))
                                 (cl-validated-flag env name)))
              (mapcar #'third (nthcdr start steps))
              session))))

(defvar *natop-runs* nil
  "The KC replays of kc-kernel-natop-corpus-agrees, by (engine mode), until
kc-kernel-natop-fix-parts-and-equations reuses the replay of the prelude
prelude-gcd-bitwise (4 s) and drops them.")

(defun natop-probe-segment (probes)
  (list (loop for (lhs rhs) in probes append (decls (eq-thm "probe" lhs rhs lhs))) :probe))

(deftest kc-kernel-natop-corpus-agrees ()
  ;; Every input in every mode: the verdicts (axioms, extension IDs) of all
  ;; its declarations and recorded theorems, and the validated flags of
  ;; *natop-names*.  Probes: *natop-probes* on the real prelude in every
  ;; mode and on the forged inputs in the mode assume; *natop-forged-probes*
  ;; on the forged inputs in the modes validated and off.  Little fuel
  ;; (*natop-forged-fuel*) where an operation that is not validated unfolds.
  ;; KC reference kernel: the mode validated on inputs 0 (the real
  ;; prelude), 8 (Nat.div in a later segment) and 24 (Nat.sub declared in
  ;; the mode off).
  ;; Measured (compiled KC kernel; the CL kernel takes about 0.01 s per
  ;; replay): the test took 111 s.  The KC prelude alone costs 0.3 to 0.8 s
  ;; per input and mode (75 replays, 35 s), KC-ref 2 s per input: hence
  ;; the shared prefixes (natop-replay; 19 s of KC time remain, 4 s KC-ref).
  ;; Input 15 (forged dite) in the mode validated took 44 s (one recorded
  ;; theorem, see *natop-forged-fuel*), the six probes on it 1.2 s and 1.7 s
  ;; (validated, off) with every verdict a resource verdict on both
  ;; engines; the recorded theorems of input 0 in the mode off 6 s, all
  ;; resource verdicts.  Then the test took about 25 s; with the gcd and
  ;; bitwise inputs below about 50 s.
  ;; The inputs on prelude-gcd-bitwise (ADR-027) follow, recorded from
  ;; literal-gcd-bitwise-* and r-lit-8-*: the first is the real prelude
  ;; (with the theorems of literal-gcd-bitwise-validated, among them a gcd
  ;; and an xor of 30000-bit literals), the others are forged (forgeries,
  ;; dependency splits, lemmas as axioms, the helper variants).  They use
  ;; *gcd-bw-probes*.  Their modes are chosen from measurements (compiled
  ;; KC kernel): the prelude costs 2.4 s per mode, a forged input 0.2 to
  ;; 2 s per mode after the shared prefix.  None runs in the mode off: there
  ;; NATOP-VALID never runs (make-constant) and the probes only unfold
  ;; (1.2 s each for land, lor and xor on the real prelude); the segments
  ;; recorded in the mode off (the 30000-bit gcd and xor that must not
  ;; compute) stay off in every replay.  A forged input runs in the mode
  ;; validated (validated flags, probes), and in the mode assume only if it
  ;; was recorded in that mode (the helper checked with an extension, where
  ;; checked-value decides); the real prelude runs in both.
  (let* ((stats (make-diff-stats)) (inputs (natop-corpus)) (excluded 0)
         (runs (setf *natop-runs* (make-hash-table :test 'equal)))
         (gcd-start (position-if #'gcd-bw-input-p inputs)))
    (check (>= (length inputs) 12) "only ~D natop inputs recorded" (length inputs))
    (check (and gcd-start (>= (- (length inputs) gcd-start) 12)) "only ~D gcd/bitwise inputs recorded"
           (and gcd-start (- (length inputs) gcd-start)))
    (loop
      for recorded in inputs for i from 0
      for gcd-bw = (and gcd-start (>= i gcd-start))
      for forged = (not (eql i (if gcd-bw gcd-start 0)))
      do (dolist (mode (cond ((not gcd-bw) '(:validated :assume :off))
                             ((or (not forged) (find :assume recorded :key #'second)) '(:validated :assume))
                             (t '(:validated))))
           (let* ((little-probes (and forged (not (eq mode :assume))))
                  (little-theorems (or (eq mode :off) (and forged (eq mode :validated))))
                  (probes (cond ((and gcd-bw little-probes) *gcd-bw-forged-probes*)
                                (gcd-bw *gcd-bw-probes*)
                                (little-probes *natop-forged-probes*)
                                (t *natop-probes*)))
                  (segments (append recorded (list (natop-probe-segment probes))))
                  (fuels (list :theorem-fuel (cond (little-theorems *natop-forged-fuel*)
                                                   (gcd-bw *gcd-bw-theorem-fuel*)
                                                   (t +default-fuel+))
                               :probe-fuel (if little-probes *natop-forged-fuel* +default-fuel+)))
                  (label (format nil "natop input ~D (~(~A~))" i mode))
                  (before (ds-excluded stats)))
             (multiple-value-bind (cl cl-flag cl-fuels) (apply #'natop-replay segments mode :cl fuels)
               (dolist (e (if (and (eq mode :validated) (member i '(0 8 24))) '(:kc :kc-ref) '(:kc)))
                 (multiple-value-bind (kc kc-flag kc-fuels)
                     (apply #'natop-replay segments mode e
                            :runs (or (gethash (list e mode) runs) (setf (gethash (list e mode) runs) (list '())))
                            fuels)
                   (compare-verdict-lists label (last cl (length kc)) kc stats e)
                   ;; Only a step with little fuel may exhaust it: the
                   ;; probes of the real prelude compute in every mode, and
                   ;; so do the recorded theorems of the real gcd prelude.
                   (loop for v in (append cl kc) for fuel in (append cl-fuels kc-fuels)
                         do (check (not (and (resource-verdict-p v) (>= fuel *gcd-bw-theorem-fuel*)))
                                   "~A: ~A ran out of resources: ~A" label
                                   (and (verdict-name v) (name-to-string (verdict-name v)))
                                   (verdict-message v)))
                   (dolist (n *natop-names*)
                     (check (eq (funcall cl-flag n) (funcall kc-flag n))
                            "~A: ~A validated: CL ~S, ~A ~S" label n (funcall cl-flag n) e
                            (funcall kc-flag n))))))
             (incf excluded (- (ds-excluded stats) before)))))
    (check (> (ds-compared stats) 3000))
    (format t "~&  kc-kernel-natop-corpus: ~D inputs, ~D verdicts compared, ~D resource excluded~%"
            (length inputs) (ds-compared stats) excluded)))

;;; NATOP-TERM on the KC kernel: each premise of the checked-term builder
;;; (as literal-natop-checked-term-premises for the CL kernel).

(defun kc-fn (engine fn &rest args)
  "Run the KC function FN on ARGS; it must return a value."
  (let ((r (if (eq engine :kc)
               (lean4lisp.kc:kc-compiled-run (lean4lisp::kc-compiled-program) fn args)
               (lean4lisp.kc:kc-run (lean4lisp::kc-reference-program) fn args))))
    (check (eq (first r) :value) "~A ~A: ~S" engine fn r)
    (second r)))

(defun kc-natop-scope (items engine)
  "The KC scope (Scope env () ·) after ITEMS, in the mode off."
  (let ((session (lean4lisp::make-kc-session engine)) (env (make-empty-environment)))
    (dolist (d items)
      (check (eq :accepted (verdict-status (check-one env d :engine session)))))
    (let ((*nat-extension* :off))
      (lean4lisp::kc-value "Scope" (lean4lisp::kc-session-env session) (lean4lisp.kc:kc-list '())
                           (lean4lisp::kc-value "Ctx" 0 (lean4lisp.kc:kc-list '()))))))

(defun kc-some-p (v) (equal (lean4lisp::kc-ctor-name v) "Some"))
(defun kc-true-p (v) (equal (lean4lisp::kc-ctor-name v) "True"))

(deftest kc-kernel-natop-checked-term-premises ()
  (dolist (e '(:kc :kc-ref))
    (let* ((s (kc-natop-scope (natop-prelude-items) e))
           (none (lean4lisp::kc-value "None"))
           (zero-l (lean4lisp.kc:kc-list (list (lean4lisp::kc-value "Zero"))))
           (one-l (lean4lisp.kc:kc-list (list (lean4lisp::kc-value "Succ" (lean4lisp::kc-value "Zero")))))
           (nil-l (lean4lisp.kc:kc-list '())))
      (labels ((name (n) (lean4lisp::kc-encode-name (nm n)))
               (const (n &optional (ls nil-l)) (kc-fn e "t-const" s (name n) ls))
               (app (f &rest args) (kc-fn e "t-app" s f (lean4lisp.kc:kc-list args))))
        (let ((zero (const "Nat.zero")) (true (const "Bool.true")) (succ (const "Nat.succ")))
          ;; T-CONST: the number of levels; an unknown constant.
          (check (not (kc-some-p (const "Nat.succ" zero-l))))
          (check (kc-some-p (const "dite" one-l)))
          (check (not (kc-some-p (const "dite"))))
          (check (not (kc-some-p (const "No.such.constant"))))
          ;; T-APP: the domain, and a function type.
          (check (kc-some-p (app succ zero)))
          (check (not (kc-some-p (app succ true))))
          (check (not (kc-some-p (app zero zero))))
          (check (not (kc-some-p (app succ none))))
          ;; An equation needs convertible types.
          (check (kc-true-p (kc-fn e "t-equation?" s zero zero)))
          (check (not (kc-true-p (kc-fn e "t-equation?" s zero true))))
          ;; T-PROJ: field 0 of Decidable is Bool; not of Nat (not a
          ;; structure), not of And (a proposition).
          (let ((d (kc-fn e "t-proj0" s (app (const "Nat.decLe") zero zero))))
            (check (and (kc-some-p d)
                        (lean4lisp.kc::kc-equal (svref (svref d 1) 2)
                                                (lean4lisp::kc-value "Const" (name "Bool") nil-l)))))
          (check (not (kc-some-p (kc-fn e "t-proj0" s zero))))
          (let* ((prop (lean4lisp::kc-value "Sort" (lean4lisp::kc-value "Zero")))
                 (and-pq (lean4lisp::kc-value "App" (lean4lisp::kc-value "App" (lean4lisp::kc-value "Const" (name "And") nil-l)
                                                                           (lean4lisp::kc-value "FVar" 0))
                                              (lean4lisp::kc-value "FVar" 1)))
                 (s3 (kc-fn e "push-locals" s (lean4lisp.kc:kc-list (list prop prop and-pq)))))
            (check (not (kc-some-p (kc-fn e "t-proj0" s3
                                          (lean4lisp::kc-value "Some" (lean4lisp::kc-value "MkPair" (lean4lisp::kc-value "FVar" 2)
                                                                                         and-pq)))))))
          ;; The equations of SPEC §7.3, all of them, and each one holds for
          ;; the real operations (as literal-natop-fuel-equations-are-well-typed).
          (let ((sxy (kc-fn e "push-locals" s (lean4lisp.kc:kc-list
                                                (list (lean4lisp::kc-value "Const" (name "Nat") nil-l)
                                                      (lean4lisp::kc-value "Const" (name "Nat") nil-l))))))
            (dolist (c '(("OpDiv" "Nat.div" "EqBLe" "EqBLt" "EqDT" "EqDF" "EqWDiv" "EqGDiv")
                         ("OpMod" "Nat.mod" "EqBLe" "EqBLt" "EqDT" "EqDF" "EqIT" "EqIF" "EqWMod" "EqGMod" "EqM0" "EqM1")
                         ("OpShiftRight" "Nat.shiftRight" "EqS0" "EqS1")))
              (let ((tags (kc-fn e "natop-fuel-equations" (lean4lisp::kc-value (first c)))))
                (check (and (kc-some-p tags)
                            (equal (mapcar #'lean4lisp::kc-ctor-name (lean4lisp::kc-list-items (svref tags 1)))
                                   (cddr c)))
                       "~A: the equations of ~A" e (second c))
                (dolist (tag (cddr c))
                  (check (kc-true-p (kc-fn e "fuel-equation-holds?" sxy (name (second c)) (lean4lisp::kc-value tag)))
                         "~A: ~A ~A does not hold" e (second c) tag)))))
          ;; The constructor of Decidable is found from the type.
          (let ((c (kc-fn e "t-decidable-ctor" s)))
            (check (and (kc-some-p c)
                        (lean4lisp.kc::kc-equal (svref (svref (svref c 1) 1) 1) (name "Decidable.intro")))))))
      ;; Decidable with another type: no proposition and no constructor.
      (let* ((s (kc-natop-scope
                 (append (decls *lit-nat-bool-eq*)
                         (decls "(inductive () 1 ((Decidable (-> Type Type) ((Decidable.mk (pi ((a Type)) (Decidable a)))))))"))
                 e))
             (dec-nat (lean4lisp::kc-value "App" (lean4lisp::kc-value "Const" (name* "Decidable") nil-l)
                                           (lean4lisp::kc-value "Const" (name* "Nat") nil-l)))
             (s1 (kc-fn e "push-locals" s (lean4lisp.kc:kc-list (list dec-nat)))))
        (check (not (kc-some-p (kc-fn e "t-decidable-prop" s1
                                      (lean4lisp::kc-value "Some" (lean4lisp::kc-value "MkPair" (lean4lisp::kc-value "FVar" 0)
                                                                                     dec-nat))))))
        (check (not (kc-some-p (kc-fn e "t-decidable-ctor" s))))
        ;; No equation can be built here (no dite, Nat.decLe, …): each one
        ;; fails, it never holds vacuously.
        (let ((sxy (kc-fn e "push-locals" s (lean4lisp.kc:kc-list
                                              (list (lean4lisp::kc-value "Const" (name* "Nat") nil-l)
                                                    (lean4lisp::kc-value "Const" (name* "Nat") nil-l))))))
          (dolist (tag '("EqBLe" "EqBLt" "EqDT" "EqDF" "EqIT" "EqIF" "EqWDiv" "EqGDiv" "EqWMod" "EqGMod"))
            (check (not (kc-true-p (kc-fn e "fuel-equation-holds?" sxy (name* "Nat.div") (lean4lisp::kc-value tag))))
                   "~A: ~A holds without its constants" e tag)))))))

(defun name* (n) (lean4lisp::kc-encode-name (nm n)))

;;; NATOP-GCD, NATOP-BW on the KC kernel: the extraction of the parts of
;;; WellFounded.Nat.fix (T-APP inversion, checked-value) and the equations
;;; (as r-lit-8-fix-parts-by-inversion and
;;; literal-gcd-bitwise-equations-are-well-typed for the CL kernel).  The
;;; compiled engine only: the prelude costs 10 s on the reference
;;; interpreter, which kc-kernel-export-fixtures-agree runs on the same
;;; prelude (prelude-gcd-bitwise-thms).  The environment is the replay of
;;; the prelude by kc-kernel-natop-corpus-agrees when that test ran before
;;; (*natop-runs*), else a new replay.

(defun gcd-bw-kc-scope ()
  "The KC scope (Scope env () ·) after prelude-gcd-bitwise, in the mode off;
the four operations must be validated."
  (multiple-value-bind (verdicts flag fuels session)
      (natop-replay (list (list (gcd-bw-items) :validated)) :validated :kc
                    :runs (or (and *natop-runs* (gethash (list :kc :validated) *natop-runs*)) (list '())))
    (declare (ignore fuels))
    (setf *natop-runs* nil)
    (dolist (v verdicts)
      (check (eq :accepted (verdict-status v))))
    (dolist (n '("Nat.gcd" "Nat.land" "Nat.lor" "Nat.xor"))
      (check (eq t (funcall flag n)) "~A is not validated" n))
    (let ((*nat-extension* :off))
      (lean4lisp::kc-value "Scope" (lean4lisp::kc-session-env session) (lean4lisp.kc:kc-list '())
                           (lean4lisp::kc-value "Ctx" 0 (lean4lisp.kc:kc-list '()))))))

(deftest kc-kernel-natop-fix-parts-and-equations ()
  (let* ((e :kc)
         (s (gcd-bw-kc-scope))
         (nil-l (lean4lisp.kc:kc-list '()))
         (none (lean4lisp::kc-value "None"))
         (env (svref s 1)))
    (labels ((kv (&rest args) (apply #'lean4lisp::kc-value args))
             (const (n) (kv "Const" (name* n) nil-l))
             (some-of (v) (kv "Some" v))
             (typed (term ty) (some-of (kv "MkPair" term ty)))
             (value-of (n)              ; the value of a constant of env
               (let ((c (kc-fn e "env-lookup" env (name* n))))
                 (svref (svref c 1) 5)))
             (parts (helper fn) (kc-fn e "fix-parts" s (name* helper) fn))
             (inversion (v head n) (kc-fn e "t-app-inversion" s v (name* head) n))
             (items-of (r) (lean4lisp::kc-list-items (svref (svref r 1) 1))))
      (let* ((bool (const "Bool"))
             (and-fn (typed (const "Bool.and") (kv "Pi" bool (kv "Pi" bool bool))))
             (gcd-parts (parts "Nat.gcd._unary" none)))
        ;; The four parts of fix, typed by the domains of its type; levels 1 1.
        (check (kc-some-p gcd-parts))
        (when (kc-some-p gcd-parts)
          (check (= 4 (length (items-of gcd-parts))))
          (check (lean4lisp.kc::kc-equal (svref (svref gcd-parts 1) 2)
                                         (lean4lisp.kc:kc-list (list (kv "Succ" (kv "Zero")) (kv "Succ" (kv "Zero"))))))
          (dolist (p (items-of gcd-parts))
            (check (kc-true-p (kc-fn e "defeq" s (kc-fn e "infer" s (svref (svref p 1) 1)) (svref (svref p 1) 2))))))
        (check (= 4 (length (items-of (parts "Nat.bitwise._unary" and-fn)))))
        ;; The bitwise helper is a λ: without fn, or with fn of another type.
        (check (not (kc-some-p (parts "Nat.bitwise._unary" none))))
        (check (not (kc-some-p (parts "Nat.bitwise._unary" (typed (const "Nat.zero") (const "Nat"))))))
        ;; The gcd helper is not a λ; Nat.land is not fix applied; Nat has
        ;; no value; No.such is not declared.
        (check (not (kc-some-p (parts "Nat.gcd._unary" and-fn))))
        (check (not (kc-some-p (parts "Nat.land" none))))
        (check (not (kc-some-p (parts "Nat" none))))
        (check (not (kc-some-p (parts "No.such" none))))
        ;; T-APP inversion: the head, the number of arguments, a Π type.
        (let ((land-v (value-of "Nat.land")) (gcd-v (value-of "Nat.gcd._unary")))
          (check (= 1 (length (items-of (inversion land-v "Nat.bitwise" 1)))))
          (check (not (kc-some-p (inversion land-v "Nat.gcd" 1))))
          (check (not (kc-some-p (inversion gcd-v "WellFounded.Nat.fix" 3))))
          (check (not (kc-some-p (inversion (some-of (kv "App" (svref gcd-v 1) (kv "NatLit" 0))) "WellFounded.Nat.fix" 4))))
          (check (not (kc-some-p (inversion (some-of (kv "App" (const "Nat.zero") (kv "NatLit" 0))) "Nat.zero" 1))))
          (check (not (kc-some-p (inversion none "Nat.zero" 0)))))
        ;; checked-value: a helper whose assumption set has an extension ID
        ;; gives no parts; the same constant with only an axiom gives them.
        (flet ((helper-with (ax)
                 (let* ((c (svref (kc-fn e "env-lookup" env (name* "Nat.gcd._unary")) 1))
                        (copy (copy-seq c)))
                   (setf (svref copy 1) (name* "Test.helper") (svref copy 8) (lean4lisp.kc:kc-list ax))
                   (kv "Scope" (kc-fn e "env-insert" env (name* "Test.helper") copy) nil-l (svref s 3)))))
          (check (not (kc-some-p (kc-fn e "fix-parts" (helper-with (list (kv "Ext" (name* "Nat.pow"))))
                                        (name* "Test.helper") none))))
          (check (kc-some-p (kc-fn e "fix-parts" (helper-with (list (name* "propext")))
                                   (name* "Test.helper") none)))))
      ;; The equations of NATOP-GCD and NATOP-BW, all of them, and each one
      ;; holds for the real operations.
      (let ((sxy (kc-fn e "push-locals" s (lean4lisp.kc:kc-list (list (const "Nat") (const "Nat")))))
            (fix '("EqBEqN" "EqBEqB" "EqDT" "EqDF" "EqIT" "EqEDef" "EqWFix" "EqGFix")))
        (dolist (c '(("OpGcd" "Nat.gcd") ("OpLand" "Nat.land") ("OpLor" "Nat.lor") ("OpXor" "Nat.xor")))
          (let ((tags (lean4lisp::kc-list-items (svref (kc-fn e "natop-fuel-equations" (kv (first c))) 1)))
                (want (if (string= (second c) "Nat.gcd") fix (append fix '("EqRow" "EqRow" "EqRow" "EqRow")))))
            (check (equal (mapcar #'lean4lisp::kc-ctor-name tags) want) "the equations of ~A" (second c))
            (dolist (tag tags)
              (check (kc-true-p (kc-fn e "fuel-equation-holds?" sxy (name* (second c)) tag))
                     "~A ~A does not hold" (second c) (lean4lisp::kc-ctor-name tag)))))))
    ;; A fix with no universe level: the inversion reads the parts (levels
    ;; ()), fix-parts refuses them (exactly two levels), and W-FIX and the
    ;; step give (False), never a term at a missing level.
    (let* ((s0 (kc-natop-scope (append (decls *lit-nat-bool-eq*)
                                       (decls "(axiom WellFounded.Nat.fix () (-> Nat Nat Nat Nat Nat))
                                               (def Nat.gcd._unary () Nat
                                                 (WellFounded.Nat.fix Nat.zero Nat.zero Nat.zero Nat.zero))"))
                               e))
           (parts (kc-fn e "fix-inversion" s0 (name* "Nat.gcd._unary") (lean4lisp::kc-value "None")))
           (nat (lean4lisp::kc-value "Const" (name* "Nat") (lean4lisp.kc:kc-list '())))
           (sxy (kc-fn e "push-locals" s0 (lean4lisp.kc:kc-list (list nat nat)))))
      (check (and (kc-some-p parts)
                  (= 4 (length (lean4lisp::kc-list-items (svref (svref parts 1) 1))))
                  (null (lean4lisp::kc-list-items (svref (svref parts 1) 2)))))
      (check (not (kc-some-p (kc-fn e "fix-parts" s0 (name* "Nat.gcd._unary") (lean4lisp::kc-value "None")))))
      (dolist (tag '("EqWFix" "EqGFix"))
        (check (not (kc-true-p (kc-fn e "fuel-equation-holds?" sxy (name* "Nat.gcd") (lean4lisp::kc-value tag))))
               "~A holds for a fix with no level" tag)))))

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
    (check (= (ds-compared stats) (* 2 12 11)))))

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
  "Every fixture, except X.ndjson when X-thms.ndjson exists: the natop
preludes, whose -thms variant is the same export with theorems appended
(the same verdicts, and more).  Each costs 4 to 15 s on the KC engines."
  (let ((all (directory (merge-pathnames (make-pathname :directory '(:relative :wild-inferiors)
                                                        :name :wild :type "ndjson")
                                         (asdf:system-relative-pathname "lean4lisp" "test/data/export/")))))
    (remove-if (lambda (p)
                 (find (concatenate 'string (pathname-name p) "-thms") all
                       :key #'pathname-name :test #'string=))
               all)))

(defun export-verdicts (path engine &optional (mode :validated))
  (with-open-file (in path :external-format :utf-8)
    (values (check-input (lambda () (read-export in)) :engine engine :nat-extension mode))))

(deftest kc-kernel-export-fixtures-agree ()
  ;; Every fixture on both KC engines in the mode validated, and on the
  ;; compiled engine in the mode assume.  Any difference fails.  The natop
  ;; preludes (natop/*-thms) run on the reference interpreter only:
  ;; kc-kernel-natop-corpus-agrees replays the same preludes on the
  ;; compiled engine in these modes, with theorems that compute with the
  ;; operations (5 s saved).
  (let ((stats (make-diff-stats)) (paths (export-fixture-paths)))
    (check (> (length paths) 10))
    ;; A fixture left out (export-fixture-paths) is a prefix of its -thms
    ;; variant, byte for byte.
    (dolist (p (set-difference (all-fixtures) paths :test #'equal))
      (let ((a (lean4lisp.kc:kc-read-octets p))
            (b (lean4lisp.kc:kc-read-octets (make-pathname :name (concatenate 'string (pathname-name p) "-thms")
                                                           :defaults p))))
        (check (and (< (length a) (length b)) (null (mismatch a b :end2 (length a))))
               "~A is not a prefix of its -thms variant" (file-namestring p))))
    (dolist (p paths)
      (dolist (run (if (search "/natop/" (namestring p)) '((:validated :kc-ref)) '((:validated :kc :kc-ref) (:assume :kc))))
        (let ((cl (handler-case (export-verdicts p :cl (first run)) (serious-condition () :error))))
          (unless (eq cl :error)            ; unreadable fixtures are reader tests
            (dolist (e (rest run))
              (compare-verdict-lists (format nil "~A (~(~A~))" (file-namestring p) (first run))
                                     cl (export-verdicts p e (first run)) stats e))))))
    (check (plusp (ds-compared stats)))
    (format t "~&  kc-kernel-export-fixtures: ~D files, ~D verdicts compared~%"
            (length paths) (ds-compared stats))))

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

;;; ------------------------------------------------------------------
;;; R-KC-9 (SOUNDNESS.md): the judgment memo keys hold the context cut to
;;; the free variables of the term (scope-truncate, fvar-bound), and
;;; instantiate-at returns a subterm with no loose index at or above the
;;; offset unchanged (bvars-below?).  ADR-036, CORRECTNESS.md O-STR-1 and
;;; O-SUB-3.  KC values are built directly; the environment is the fixture
;;; of test/gen.lisp plus a structure PAB.mk : A -> B -> PAB.

(defparameter *r-kc-9-source* "(inductive () 0 ((PAB Type ((PAB.mk (-> A B PAB))))))")

(defun kv (ctor &rest fields) (apply #'lean4lisp::kc-value ctor fields))
(defun kl (&rest items) (lean4lisp.kc:kc-list items))
(defun kconst (n) (kv "Const" (name* n) (kl)))
(defun kfv (k) (kv "FVar" k))
(defun kbv (i) (kv "BVar" i))
(defun kapp (f &rest args) (reduce (lambda (acc a) (kv "App" acc a)) args :initial-value f))
(defun klam (d b) (kv "Lam" d b))
(defun kpi (d b) (kv "Pi" d b))
(defun klet (ty v b) (kv "Let" ty v b))
(defun kproj (s i x) (kv "Proj" (name* s) i x))
(defun kdecl (ty) (kv "LocalDecl" ty))
(defun kdef (ty v) (kv "LocalDef" ty v))

(defvar *r-kc-9-env* nil)
(defun r-kc-9-env ()
  "The KC environment after the fixture and *R-KC-9-SOURCE* (plain data, so
both engines and every program can use it)."
  (or *r-kc-9-env*
      (setf *r-kc-9-env*
            (let ((session (lean4lisp::make-kc-session :kc)) (env (make-empty-environment)))
              (dolist (d (append (fixture-decls) (decls *r-kc-9-source*)))
                (check (eq :accepted (verdict-status (check-one env d :engine session)))))
              (lean4lisp::kc-session-env session)))))

(defun r-kc-9-scope (&rest locals)
  "The scope E; ·; x_0 : locals_0, …: LOCALS are KC Local values, oldest first."
  (kv "Scope" (r-kc-9-env) (kl)
      (kv "Ctx" (length locals) (apply #'kl (reverse locals)))))

(defun kc-same (a b) (lean4lisp.kc::kc-equal a b))

(defun r-kc-9-run (prog fn args &key (fuel 100000000))
  "Run FN on ARGS with PROG (compiled or reference).  Values: the result
string, and on the compiled path the fuel used."
  (if (typep prog 'hash-table)
      (lean4lisp.kc:kc-result-string (lean4lisp.kc:kc-run prog fn args :fuel fuel))
      (multiple-value-bind (r used) (lean4lisp.kc:kc-compiled-run prog fn args :fuel fuel)
        (values (lean4lisp.kc:kc-result-string r) used))))

(defmacro r-kc-9-expect ((engine fn &rest args) want)
  "FN on ARGS on ENGINE returns a value KC-equal to WANT."
  (let ((r (gensym)))
    `(let ((,r (kc-fn ,engine ,fn ,@args)))
       (check (kc-same ,r ,want) "~A ~A: ~A, expected ~A" ,engine ,fn
              (lean4lisp.kc:kc-result-string (list :value ,r))
              (lean4lisp.kc:kc-result-string (list :value ,want))))))

(deftest r-kc-9-outer-fvar-under-deep-binders ()
  ;; A term that mentions only an outer local, under binders: the cut keeps
  ;; that local (level 0 or 1), and the fresh variables of the binders
  ;; (levels 1, 2, … in the cut context) never take its place.
  (let ((a (kconst "A")) (b (kconst "B")) (c (kconst "C")))
    (dolist (e '(:kc :kc-ref))
      (let ((s (r-kc-9-scope (kdecl a) (kdecl b) (kdecl c))))
        ;; λ (y1 : B) (y2 : C) (y3 : A), x0  :  B → C → A → A
        (r-kc-9-expect (e "infer" s (klam b (klam c (klam a (kfv 0)))))
                       (kpi b (kpi c (kpi a a))))
        ;; λ (y : A) (z : A), x1  :  A → A → B
        (r-kc-9-expect (e "infer" s (klam a (klam a (kfv 1)))) (kpi a (kpi a b)))
        ;; λ (y : B), f x0  :  B → B, and its application to b0
        (r-kc-9-expect (e "infer" s (kapp (klam b (kapp (kconst "f") (kfv 0))) (kconst "b0"))) b)
        ;; whnf ((λ (y : C), x0) c0) = x0; whnf-core the same
        (r-kc-9-expect (e "whnf" s (kapp (klam c (kfv 0)) (kconst "c0"))) (kfv 0))
        (r-kc-9-expect (e "whnf-core" s (kapp (klam c (kfv 1)) (kconst "c0"))) (kfv 1))
        ;; λ (y : A), y = λ (z : A), z under the context; λ y, x0 ≠ λ y, y
        (check (kc-true-p (kc-fn e "defeq" s (klam a (kbv 0)) (klam a (kbv 0)))))
        (check (not (kc-true-p (kc-fn e "defeq" s (klam a (kfv 0)) (klam a (kbv 0)))))
               "~A: λ y, x0 ≡ λ y, y" e)
        ;; The judgment in the full scope equals the judgment in the cut
        ;; scope, called directly on the -in function.
        (let ((term (klam b (klam c (kapp (kconst "h") (kfv 0) (kfv 0))))))
          (check (kc-same (kc-fn e "infer" s term)
                          (kc-fn e "infer-in" (r-kc-9-scope (kdecl a)) term))))))))

(deftest r-kc-9-let-value-mentions-earlier-fvar ()
  ;; x0 : A, x1 : A := h x0 x0, x2 : B.  The cut for a term that mentions
  ;; x1 keeps x0, which the value of x1 mentions (R-ZETA-FVAR).
  (let* ((a (kconst "A")) (b (kconst "B")) (h (kconst "h")) (p (kconst "P"))
         (hx0 (kapp h (kfv 0) (kfv 0))))
    (dolist (e '(:kc :kc-ref))
      (let ((s (r-kc-9-scope (kdecl a) (kdef a hx0) (kdecl b))))
        (r-kc-9-expect (e "whnf" s (kfv 1)) hx0)
        (r-kc-9-expect (e "whnf-core" s (kfv 1)) hx0)
        (r-kc-9-expect (e "infer" s (kfv 1)) a)
        (check (kc-true-p (kc-fn e "defeq" s (kapp p (kfv 1)) (kapp p hx0))))
        (check (kc-true-p (kc-fn e "defeq" s hx0 (kfv 1))))
        (check (not (kc-true-p (kc-fn e "defeq" s (kfv 1) (kfv 0)))) "~A: x1 ≡ x0" e)
        (r-kc-9-expect (e "infer" s (kapp (kconst "pa") (kfv 1))) (kapp p (kfv 1)))
        ;; (λ (y : A), x1) a0 ≡ h x0 x0
        (check (kc-true-p (kc-fn e "defeq" s (kapp (klam a (kfv 1)) (kconst "a0")) hx0)))
        ;; The only free variable is in a let value: let y : A := x1; h y y
        (let ((term (klet a (kfv 1) (kapp h (kbv 0) (kbv 0)))))
          (r-kc-9-expect (e "infer" s term) a)
          (r-kc-9-expect (e "whnf-core" s term) (kapp h (kfv 1) (kfv 1))))
        ;; A let in a binder body whose value mentions x1: λ (z : B), let y := x1; y
        (r-kc-9-expect (e "infer" s (klam b (klet a (kfv 1) (kbv 0)))) (kpi b a))
        ;; ... and a type annotation that mentions x0 only through a let type.
        (r-kc-9-expect (e "infer" s (klet (kapp p (kfv 0)) (kapp (kconst "pa") (kfv 0)) (kconst "a0"))) a)
        ;; The newest local only in a let type: let y : (λ (z : B), A) x2 := a0; y
        (r-kc-9-expect (e "infer" s (klet (kapp (klam b a) (kfv 2)) (kconst "a0") (kbv 0)))
                       (kapp (klam b a) (kfv 2)))))))

(deftest r-kc-9-proj-app-arg-and-defeq-sides ()
  ;; The free variable only in a projection, only in an application
  ;; argument, only on the second side of defeq, only in a binder body.
  (let ((a (kconst "A")) (b (kconst "B")) (pab (kconst "PAB")))
    (dolist (e '(:kc :kc-ref))
      (let ((s (r-kc-9-scope (kdecl pab) (kdecl a) (kdef a (kconst "a0")))))
        (r-kc-9-expect (e "infer" s (kproj "PAB" 1 (kfv 0))) b)
        (r-kc-9-expect (e "infer" s (kproj "PAB" 0 (kfv 0))) a)
        (r-kc-9-expect (e "whnf" s (kproj "PAB" 0 (kapp (kconst "PAB.mk") (kfv 1) (kconst "b0")))) (kfv 1))
        (r-kc-9-expect (e "infer" s (kapp (kconst "f") (kfv 1))) b)
        (r-kc-9-expect (e "infer" s (kpi a (kapp (kconst "P") (kfv 1)))) (kv "Sort" (kv "IMax" (kv "Succ" (kv "Zero")) (kv "Zero"))))
        (check (kc-true-p (kc-fn e "defeq" s (kconst "a0") (kfv 2))))
        (check (kc-true-p (kc-fn e "defeq" s (kfv 2) (kconst "a0"))))
        (check (not (kc-true-p (kc-fn e "defeq" s (kconst "a0") (kfv 1)))) "~A: a0 ≡ x1" e)))))

(deftest r-kc-9-scope-truncate-keeps-the-oldest-locals ()
  (let* ((tys (mapcar #'kconst '("A" "B" "C" "A")))
         (s (apply #'r-kc-9-scope (mapcar #'kdecl tys))))
    (dolist (e '(:kc :kc-ref))
      (r-kc-9-expect (e "scope-truncate" s 2) (apply #'r-kc-9-scope (mapcar #'kdecl (subseq tys 0 2))))
      (r-kc-9-expect (e "scope-truncate" s 0) (r-kc-9-scope))
      (r-kc-9-expect (e "scope-truncate" s 4) s)
      (r-kc-9-expect (e "scope-truncate" s 6) s)
      (r-kc-9-expect (e "fvar-bound" (klam (kfv 3) (kapp (kfv 0) (kfv 2)))) 4)
      (r-kc-9-expect (e "fvar-bound" (klet (kconst "A") (kfv 5) (kbv 0))) 6)
      (r-kc-9-expect (e "fvar-bound" (kproj "PAB" 0 (kfv 7))) 8)
      (r-kc-9-expect (e "fvar-bound" (kapp (kconst "f") (kfv 1))) 2)
      (r-kc-9-expect (e "fvar-bound" (kpi (kconst "A") (kfv 0))) 1)
      (r-kc-9-expect (e "fvar-bound" (klam (kbv 0) (kbv 9))) 0))))

(deftest r-kc-9-instantiate-at-offset-boundary ()
  ;; Loose indices below, at and above the offset (O-SUB-1, O-SUB-3).
  (let ((v (kconst "a0")) (a (kconst "A")))
    (dolist (e '(:kc :kc-ref))
      (r-kc-9-expect (e "instantiate-at" (kbv 2) v 2) v)
      (r-kc-9-expect (e "instantiate-at" (kbv 1) v 2) (kbv 1))
      (r-kc-9-expect (e "instantiate-at" (kbv 3) v 2) (kbv 2))
      (r-kc-9-expect (e "instantiate-at" (klam a (kbv 2)) v 1) (klam a v))
      (r-kc-9-expect (e "instantiate-at" (klam a (kbv 1)) v 1) (klam a (kbv 1)))
      (r-kc-9-expect (e "instantiate-at" (klam a (kbv 3)) v 1) (klam a (kbv 2)))
      (r-kc-9-expect (e "instantiate-at" (kapp (kbv 0) (klam a (kbv 0))) v 0) (kapp v (klam a (kbv 0))))
      (r-kc-9-expect (e "instantiate-at" (klet a (kbv 0) (kapp (kbv 0) (kbv 1))) v 0) (klet a v (kapp (kbv 0) v)))
      (r-kc-9-expect (e "instantiate-at" (kproj "PAB" 0 (kbv 1)) v 1) (kproj "PAB" 0 v))
      (r-kc-9-expect (e "instantiate" (kapp (kconst "h") (kconst "a0") (kfv 3)) v) (kapp (kconst "h") (kconst "a0") (kfv 3)))
      (r-kc-9-expect (e "bvars-below?" (kbv 2) 2) (kv "False"))
      (r-kc-9-expect (e "bvars-below?" (kbv 1) 2) (kv "True"))
      (r-kc-9-expect (e "bvars-below?" (klam a (kbv 1)) 0) (kv "False"))
      (r-kc-9-expect (e "bvars-below?" (klam a (kbv 0)) 0) (kv "True"))
      (r-kc-9-expect (e "bvars-below?" (klam a (kbv 1)) 1) (kv "True")))))

;;; Cost: the reason for ADR-036.  Each judgment is the same with or
;;; without the cut, so only fuel shows it.  The extra cost of a second,
;;; equal judgment must not grow with the size of the term.

(defun r-kc-9-chain (n)
  "K_n: a0 for n = 0, else h K_{n-1} a0 (n distinct nodes)."
  (if (= n 0) (kconst "a0") (kapp (kconst "h") (r-kc-9-chain (1- n)) (kconst "a0"))))

(defun r-kc-9-id-type (n)
  "G_n: A for n = 0, else (λ (t : Type), t) G_{n-1}: a closed type ≡ A."
  (if (= n 0) (kconst "A") (kapp (klam (kv "Sort" (kv "Succ" (kv "Zero"))) (kbv 0)) (r-kc-9-id-type (1- n)))))

(defun r-kc-9-fuel (fn args)
  "The fuel of FN on ARGS: from the compiled path; the reference interpreter
gives the same value with that fuel and OutOfFuel with one less."
  (multiple-value-bind (r used) (r-kc-9-run (lean4lisp::kc-compiled-program) fn args)
    (check (eql 0 (search "(value" r)) "~A: ~A" fn r)
    (let ((ref (lean4lisp::kc-reference-program)))
      (check (string= (r-kc-9-run ref fn args :fuel used) r) "~A: reference at ~D" fn used)
      (check (string= (r-kc-9-run ref fn args :fuel (1- used)) "(abort (OutOfFuel) 0)")
             "~A: reference at ~D" fn (1- used)))
    used))

(deftest r-kc-9-closed-judgment-shared-across-contexts ()
  ;; h ((λ (y : A), K) a0) ((λ (y : B), K) b0): K is judged under y : A and
  ;; again under y : B.  With the cut, both judgments have the key
  ;; (E; ·, K), so the second is a memo hit, as with the CL cache keyed by
  ;; the term (ADR-018).  Without the cut the second costs as much as the
  ;; first, which grows with the size of K.
  (let ((s (r-kc-9-scope)) (a (kconst "A")) (b (kconst "B")) (diffs '()))
    (dolist (n '(8 32))
      (let* ((k (r-kc-9-chain n))
             (one (kapp (klam a k) (kconst "a0")))
             (two (kapp (klam b k) (kconst "b0")))
             (f-two (r-kc-9-fuel "infer" (list s (kapp (kconst "h") one two))))
             (f-one (r-kc-9-fuel "infer" (list s (kapp (kconst "h") one one)))))
        (push (- f-two f-one) diffs)))
    (check (= (first diffs) (second diffs))
           "the second judgment of K costs ~D steps for |K| = 32, ~D for |K| = 8"
           (first diffs) (second diffs))))

(deftest r-kc-9-closed-subterm-not-substituted-again ()
  ;; u = λ (y : A) (z : G), z has the type Π (y : A), G → G with G closed.
  ;; T-APP instantiates the codomain G → G with each argument of u.  With
  ;; the shortcut, the walk of G (bvars-below?) is done once and does not
  ;; depend on the argument; without it, each new argument walks G again.
  (let ((s (r-kc-9-scope)) (a (kconst "A")) (diffs '()))
    (dolist (n '(8 32))
      (let* ((g (r-kc-9-id-type n))
             (u (klam a (klam g (kbv 0))))
             (gg (kpi g g))
             (pair (klam gg (klam gg (kconst "a0"))))
             (x (kapp u (kconst "a0")))
             (y (kapp u (kapp (kconst "h") (kconst "a0") (kconst "a0"))))
             (f-two (r-kc-9-fuel "infer" (list s (kapp pair x y))))
             (f-one (r-kc-9-fuel "infer" (list s (kapp pair x x)))))
        (push (- f-two f-one) diffs)))
    (check (= (first diffs) (second diffs))
           "the second substitution into G costs ~D steps for |G| = 32, ~D for |G| = 8"
           (first diffs) (second diffs))))

;;; Cache transparency (CLAUDE.md): the kernel against a variant without
;;; the cut and without the shortcut.  The variant is the kernel source with
;;; the whole definition of scope-truncate replaced by the identity and the
;;; whole definition of instantiate-at by the plain walk, so it is the
;;; kernel before ADR-036 up to fuel.  Values must be equal on random
;;; contexts (declarations and let chains) and random terms over them, and
;;; equal again when unused locals are pushed after them (weakening).

(defun r-kc-9-replace-definition (text head new)
  "TEXT with the top-level form that starts with HEAD (up to the next blank
line) replaced by NEW.  HEAD must occur exactly once."
  (let ((start (search head text)))
    (check (and start (not (search head text :start2 (1+ start)))) "~A: not exactly once" head)
    (let ((end (or (search (format nil "~%~%") text :start2 start) (length text))))
      (concatenate 'string (subseq text 0 start) new (subseq text end)))))

(defvar *r-kc-9-variant* nil "(compiled reference) programs of the variant kernel.")
(defun r-kc-9-variant ()
  (or *r-kc-9-variant*
      (setf *r-kc-9-variant*
            (let* ((dir (uiop:ensure-directory-pathname
                         (merge-pathnames (format nil "l4l-r-kc-9-~D-~D/" (get-universal-time) (random 1000000000 (make-random-state t)))
                                          (uiop:temporary-directory))))
                   (paths '()))
              (ensure-directories-exist dir)
              (unwind-protect
                   (progn
                     (dolist (p (lean4lisp::kc-kernel-pathnames))
                       (let* ((text (uiop:read-file-string p))
                              (name (pathname-name p))
                              (out (merge-pathnames (format nil "~A.kc" name) dir)))
                         (cond ((string= name "context")
                                (setf text (r-kc-9-replace-definition text "(define (scope-truncate s k)"
                                                                      "(define (scope-truncate s k) s)")))
                               ((string= name "subst")
                                (setf text (r-kc-9-replace-definition text "(define-memo (instantiate-at e v off)"
                                                                      "(define-memo (instantiate-at e v off) (instantiate-at-node e v off))"))))
                         (with-open-file (o out :direction :output :if-exists :supersede :external-format :utf-8)
                           (write-string text o))
                         (push (namestring out) paths)))
                     (setf paths (nreverse paths))
                     (list (lean4lisp.kc:kc-compile-program paths) (lean4lisp.kc:kc-load-program paths)))
                (uiop:delete-directory-tree dir :validate t :if-does-not-exist :ignore))))))

;;; Random simply typed terms over the fixture, as KC values.  A type is a
;;; base name ("A" "B" "C") or (:arrow X Y), as in test/gen.lisp.

(defun r-kc-9-type (ty)
  (if (consp ty) (kpi (r-kc-9-type (second ty)) (r-kc-9-type (third ty))) (kconst ty)))

(defparameter *r-kc-9-constants*
  '(("a0" . "A") ("b0" . "B") ("c0" . "C") ("f" . (:arrow "A" "B")) ("g" . (:arrow "B" "C"))
    ("h" . (:arrow "A" (:arrow "A" "A")))))

(defun r-kc-9-term (g ty locals binders depth)
  "A KC term of simple type TY.  LOCALS: (level . type) of the context;
BINDERS: the types of the enclosing binders, innermost first."
  (let ((atoms (append (loop for (k . ty2) in locals when (equal ty ty2) collect (kfv k))
                       (loop for ty2 in binders for i from 0 when (equal ty ty2) collect (kbv i))
                       (loop for (c . ty2) in *r-kc-9-constants* when (equal ty ty2) collect (kconst c)))))
    (flet ((sub (ty2 &optional (bs binders)) (r-kc-9-term g ty2 locals bs (1- depth))))
      (if (or (<= depth 0) (and atoms (rand-bool g 1 3)))
          (if atoms
              (rand-elt g atoms)
              ;; an arrow type with no atom: a lambda
              (klam (r-kc-9-type (second ty)) (r-kc-9-term g (third ty) locals (cons (second ty) binders) 0)))
          (case (rand-below g 5)
            (0 (if (consp ty)                                       ; λ
                   (klam (r-kc-9-type (second ty)) (sub (third ty) (cons (second ty) binders)))
                   (sub ty)))
            (1 (let ((x (gen-type g 1)))                            ; application
                 (kapp (sub (list :arrow x ty)) (sub x))))
            (2 (let ((x (gen-type g 1)))                            ; let
                 (klet (r-kc-9-type x) (sub x) (sub ty (cons x binders)))))
            (3 (let ((x (gen-type g 1)))                            ; β-redex
                 (kapp (klam (r-kc-9-type x) (sub ty (cons x binders))) (sub x))))
            (t (cond ((equal ty "A")                                ; projection
                      (kproj "PAB" 0 (kapp (kconst "PAB.mk") (sub "A") (sub "B"))))
                     ((equal ty "B")
                      (kproj "PAB" 1 (kapp (kconst "PAB.mk") (sub "A") (sub "B"))))
                     (t (sub ty)))))))))

(defun r-kc-9-context (g n)
  "N random locals, oldest first: (values locals-for-the-generator kc-locals)."
  (let ((locals '()) (kc '()))
    (dotimes (k n)
      (let* ((ty (gen-type g 1))
             (entry (if (rand-bool g)
                        (kdef (r-kc-9-type ty) (r-kc-9-term g ty locals '() 2))
                        (kdecl (r-kc-9-type ty)))))
        (push (cons k ty) locals)
        (setf kc (append kc (list entry)))))
    (values locals kc)))

(defun r-kc-9-transparency (g engine-index)
  (destructuring-bind (actual variant)
      (if (= engine-index 0)
          (list (lean4lisp::kc-compiled-program) (first (r-kc-9-variant)))
          (list (lean4lisp::kc-reference-program) (second (r-kc-9-variant))))
    (multiple-value-bind (locals kc) (r-kc-9-context g (rand-below g 5))
      (let* ((ty (gen-type g 2))
             (e1 (r-kc-9-term g ty locals '() 4))
             (e2 (r-kc-9-term g ty locals '() 4))
             (s (apply #'r-kc-9-scope kc))
             (junk (loop repeat (1+ (rand-below g 3)) collect (kdecl (r-kc-9-type (gen-type g 1)))))
             (s+ (apply #'r-kc-9-scope (append kc junk))))
        (dolist (call (list (list "infer" e1) (list "whnf" e1) (list "whnf-core" e1)
                            (list "defeq" e1 e2) (list "infer" e2) (list "whnf" (kapp (r-kc-9-term g (list :arrow ty ty) locals '() 3) e1))))
          (let ((want (r-kc-9-run variant (first call) (cons s (rest call)))))
            (check (eql 0 (search "(value" want)) "variant ~A: ~A" (first call) want)
            (check (string= (r-kc-9-run actual (first call) (cons s (rest call))) want)
                   "~A in the scope: the kernel and the variant differ" (first call))
            (check (string= (r-kc-9-run actual (first call) (cons s+ (rest call))) want)
                   "~A in the scope with ~D unused locals: differs" (first call) (length junk))))))))

(deftest r-kc-9-truncation-is-transparent ()
  (for-all (g) (r-kc-9-transparency g 0)))

(deftest r-kc-9-truncation-is-transparent-reference ()
  (for-all (g :cases 20) (r-kc-9-transparency g 1)))
