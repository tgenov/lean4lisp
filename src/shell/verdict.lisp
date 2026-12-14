;;;; verdict.lisp -- the verification contract.
;;;;
;;;; This file is part of the TCB (SOUNDNESS.md §2).  Its obligations:
;;;;   V-1  ACCEPTED is constructed at exactly one place: the normal return of
;;;;        %KERNEL-AXIOMS inside CHECK-ONE (ADD-INPUT, or (Ok env') from a KC
;;;;        engine), followed by a passed axiom policy.  An input item is a
;;;;        DECL or an INDUCTIVE-DECL (kernel input.lisp).
;;;;   V-2  Every SERIOUS-CONDITION (errors, stack and heap exhaustion) maps
;;;;        to REJECTED or UNKNOWN, never to ACCEPTED.
;;;;   V-3  After a STORAGE-CONDITION the image may be damaged.  Every later
;;;;        declaration in the run gets UNKNOWN.
;;;;   V-4  A declaration that refers to a constant that failed (or was never
;;;;        added) is not accepted.
;;;;   V-6  A declaration that refers to an unsafe or partial constant (a
;;;;        pending item marked unsafe) is REJECTED, as in the reference
;;;;        kernel (SPECIFICATION.md §7.8).
;;;;
;;;; Status / category table:
;;;;   kernel-rejection        REJECTED  :kernel-rule
;;;;   malformed-input         REJECTED  :malformed
;;;;   axiom policy failure    REJECTED  :axiom-policy  (axioms or extension IDs)
;;;;   unsupported-construct   UNKNOWN   :unsupported
;;;;   resource-exhausted      UNKNOWN   :resource
;;;;   depends on a failure    UNKNOWN   :dependency
;;;;   uses unsafe or partial  REJECTED  :kernel-rule  (V-6)
;;;;   any other condition     UNKNOWN   :internal
;;;;   PENDING-ITEM            UNKNOWN   :unsupported  (export.lisp; V-4 applies)
;;;; KC engines (doc/design/calculus.md §5).  A KC kernel run ends in (Ok env')
;;;; or in an abort with a tag.  *KC-ABORT-CONDITIONS* maps each tag to the
;;;; condition class of the CL kernel, and %KERNEL-AXIOMS signals it, so both
;;;; engines go through the same handlers and the same table above:
;;;;   (Ok env')                ACCEPTED (subject to the axiom policy)
;;;;   Reject                   kernel-rejection        REJECTED  :kernel-rule
;;;;   Malformed                malformed-input         REJECTED  :malformed
;;;;   Unsupported              unsupported-construct   UNKNOWN   :unsupported
;;;;   OutOfFuel                resource-exhausted      UNKNOWN   :resource
;;;;   MatchFailure, TypeError  invariant violation     UNKNOWN   :internal
;;;;   any other result         invariant violation     UNKNOWN   :internal
;;;; Certification (CHECK-ALL :CERTIFY T): after the chosen engine, every item
;;;; is checked again on the KC reference interpreter, with its own
;;;; environment.  For an export file (CHECK-INPUT :REFERENCE-READ), the
;;;; reference run first reads the file again with kernel/export.kc on the
;;;; reference interpreter (ADR-024), so it does not use the items of the
;;;; engine run.  The input is CERTIFIED iff both runs give the same number of
;;;; verdicts and each position has the same name, status and category.  So every ACCEPTED declaration is
;;;; (Ok env') on the reference interpreter.  A difference (also OutOfFuel on
;;;; the reference side) means "not certified": CERTIFY-REPORT lists it.
;;;; For a whole input (CHECK-INPUT), a failure while reading gives one verdict:
;;;;   malformed-input         REJECTED  :malformed
;;;;   unsupported-construct   UNKNOWN   :unsupported  (for example, a format version)
;;;;   storage-condition       UNKNOWN   :resource

(in-package #:lean4lisp)

(defvar *image-tainted* nil
  "Set after a STORAGE-CONDITION.  When true, nothing is accepted.")

(defstruct (verdict (:constructor %make-verdict (status category name message axioms
                                                 &optional extensions)))
  (status nil :type (member :accepted :rejected :unknown) :read-only t)
  (category nil :type keyword :read-only t)
  (name nil :read-only t)
  (message "" :read-only t)
  (axioms nil :read-only t)
  ;; Extension IDs (strings, for example "ext:Nat.div") that the accepted
  ;; constant assumes (SPECIFICATION.md §9.5).  ACCEPTED means: valid
  ;; relative to the reported axioms and the reported extensions.
  (extensions nil :read-only t))

(defstruct (axiom-policy (:constructor make-axiom-policy
                                         (&key (allowed :any) (extensions :any)
                                               (standard-axioms nil))))
  "ALLOWED is :ANY, or a list of axiom NAMEs that a declaration may use
(name-only allowlist unless STANDARD-AXIOMS is true).
EXTENSIONS is :ANY, or a list of extension IDs (strings) that a declaration
may assume.
STANDARD-AXIOMS, when true, additionally requires every axiom named propext,
Quot.sound or Classical.choice to match its canonical Lean 4 universe
parameters, type and prerequisite primitive provenance."
  (allowed :any :read-only t)
  (extensions :any :read-only t)
  (standard-axioms nil :read-only t))

(defun %std-axiom-type (name us)
  "Canonical type of a standard Lean 4 axiom (propext, Quot.sound,
Classical.choice) with universe parameter names US, or NIL if NAME/US do not
match."
  (let ((n (name-to-string name))
        (a (anonymous-name))
        (prop (mk-sort (level-zero))))
    (cond
      ((and (string= n "propext") (null us))
       ;; Π (a b : Prop), Iff a b → Eq.{1} Prop a b
       (mk-pi a prop
         (mk-pi a prop
           (mk-pi a (mk-app (mk-app (mk-const (name-from-string "Iff") nil) (mk-bvar 1)) (mk-bvar 0))
             (mk-app (mk-app (mk-app (mk-const (name-from-string "Eq") (list (level-of-nat 1)))
                                     prop)
                             (mk-bvar 2))
                     (mk-bvar 1))))))
      ((and (string= n "Classical.choice") (= (length us) 1))
       ;; Π (α : Sort u), Nonempty.{u} α → α
       (let ((u (mk-param (first us))))
         (mk-pi a (mk-sort u)
           (mk-pi a (mk-app (mk-const (name-from-string "Nonempty") (list u)) (mk-bvar 0))
             (mk-bvar 1)))))
      ((and (string= n "Quot.sound") (= (length us) 1))
       ;; Π (α : Sort u) (r : α → α → Prop) (a b : α), r a b →
       ;;   Eq.{u} (Quot.{u} α r) (Quot.mk.{u} α r a) (Quot.mk.{u} α r b)
       (let* ((u (mk-param (first us)))
              (q (lambda (al rel) (mk-app (mk-app (mk-const (name-from-string "Quot") (list u)) al) rel)))
              (qmk (lambda (al rel x)
                     (mk-app (mk-app (mk-app (mk-const (name-from-string "Quot.mk") (list u)) al) rel) x))))
         (mk-pi a (mk-sort u)
           (mk-pi a (mk-pi a (mk-bvar 0) (mk-pi a (mk-bvar 1) prop))
             (mk-pi a (mk-bvar 1)
               (mk-pi a (mk-bvar 2)
                 (mk-pi a (mk-app (mk-app (mk-bvar 2) (mk-bvar 1)) (mk-bvar 0))
                   (mk-app (mk-app (mk-app (mk-const (name-from-string "Eq") (list u))
                                           (funcall q (mk-bvar 4) (mk-bvar 3)))
                                   (funcall qmk (mk-bvar 4) (mk-bvar 3) (mk-bvar 2)))
                           (funcall qmk (mk-bvar 4) (mk-bvar 3) (mk-bvar 1))))))))))
      (t nil))))

(defun %std-inductive-types (name us ctor-us)
  "Return (values IND-TYPE CTOR-TYPE) for a standard prerequisite inductive
(Eq, Iff, Nonempty) using the constant's universe parameter names US and
constructor's CTOR-US, or NIL if the arity does not match."
  (let ((a (anonymous-name))
        (prop (mk-sort (level-zero))))
    (cond
      ((and (string= name "Eq") (= (length us) 1) (= (length ctor-us) 1))
       (let ((w (mk-param (first us))) (w2 (mk-param (first ctor-us))))
         (values (mk-pi a (mk-sort w) (mk-pi a (mk-bvar 0) (mk-pi a (mk-bvar 1) prop)))
                 (mk-pi a (mk-sort w2)
                   (mk-pi a (mk-bvar 0)
                     (mk-app (mk-app (mk-app (mk-const (name-from-string "Eq") (list w2)) (mk-bvar 1))
                                     (mk-bvar 0))
                             (mk-bvar 0)))))))
      ((and (string= name "Nonempty") (= (length us) 1) (= (length ctor-us) 1))
       (let ((w (mk-param (first us))) (w2 (mk-param (first ctor-us))))
         (values (mk-pi a (mk-sort w) prop)
                 (mk-pi a (mk-sort w2)
                   (mk-pi a (mk-bvar 0)
                     (mk-app (mk-const (name-from-string "Nonempty") (list w2)) (mk-bvar 1)))))))
      ((and (string= name "Iff") (null us) (null ctor-us))
       (values (mk-pi a prop (mk-pi a prop prop))
               (mk-pi a prop
                 (mk-pi a prop
                   (mk-pi a (mk-pi a (mk-bvar 1) (mk-bvar 1))
                     (mk-pi a (mk-pi a (mk-bvar 1) (mk-bvar 3))
                       (mk-app (mk-app (mk-const (name-from-string "Iff") nil) (mk-bvar 3))
                               (mk-bvar 2))))))))
      (t (values nil nil)))))

(defun %cl-inductive-shape-p (env name np ni ctor-name)
  (let ((c (env-lookup env (name-from-string name)))
        (ct (env-lookup env (name-from-string ctor-name))))
    (when (and c (eq (constant-kind c) :inductive)
               ct (eq (constant-kind ct) :constructor))
      (let ((iv (constant-extra c)))
        (when (and (= (inductive-val-num-params iv) np)
                   (= (inductive-val-num-indices iv) ni)
                   (equal (inductive-val-all iv) (list (name-from-string name)))
                   (equal (inductive-val-ctors iv) (list (name-from-string ctor-name))))
          (multiple-value-bind (ind-ty ctor-ty)
              (%std-inductive-types name (constant-level-params c) (constant-level-params ct))
            (and ind-ty ctor-ty
                 (expr-equal (constant-type c) ind-ty)
                 (expr-equal (constant-type ct) ctor-ty))))))))

(defun %kc-lookup-raw (session name)
  (let* ((args (list (kc-session-env session) (kc-encode-name (name-from-string name))))
         (r (if (eq (kc-session-engine session) :kc)
                (lean4lisp.kc:kc-compiled-run (kc-compiled-program) "env-lookup" args)
                (lean4lisp.kc:kc-run (kc-reference-program) "env-lookup" args))))
    (when (and (eq (first r) :value) (equal (kc-ctor-name (second r)) "Some"))
      (svref (second r) 1))))

(defun %kc-inductive-shape-p (session name np ni ctor-name)
  (let ((c (%kc-lookup-raw session name))
        (ct (%kc-lookup-raw session ctor-name)))
    (when (and c ct)
      (let ((k (svref c 2)) (ck (svref ct 2)))
        (when (and (equal (kc-ctor-name k) "InductiveK")
                   (equal (kc-ctor-name ck) "CtorK")
                   (= (svref k 1) np) (= (svref k 2) ni)
                   (let ((all (kc-list-items (svref k 3))))
                     (and (= (length all) 1)
                          (eq (kc-decode-name (first all)) (name-from-string name))))
                   (let ((ctors (kc-list-items (svref k 4))))
                     (and (= (length ctors) 1)
                          (eq (kc-decode-name (first ctors)) (name-from-string ctor-name)))))
          (let ((us (mapcar #'kc-decode-name (kc-list-items (svref c 3))))
                (cus (mapcar #'kc-decode-name (kc-list-items (svref ct 3)))))
            (multiple-value-bind (ind-ty ctor-ty) (%std-inductive-types name us cus)
              (and ind-ty ctor-ty
                   (%kc-val-equal (svref c 4) (kc-encode-expr ind-ty (make-hash-table :test 'eq)))
                   (%kc-val-equal (svref ct 4) (kc-encode-expr ctor-ty (make-hash-table :test 'eq)))))))))))

(defun %kc-quot-kind-p (session name expected-tag)
  (let ((c (%kc-lookup-raw session name)))
    (when c
      (let ((k (svref c 2)))
        (and (equal (kc-ctor-name k) "QuotK")
             (equal (kc-ctor-name (svref k 1)) expected-tag))))))

(defun %standard-axiom-prereqs-p (name engine env)
  (let ((n (name-to-string name)))
    (if (not (kc-session-p engine))
        (cond
          ((string= n "propext")
           (and (%cl-inductive-shape-p env "Eq" 2 1 "Eq.refl")
                (%cl-inductive-shape-p env "Iff" 2 0 "Iff.intro")))
          ((string= n "Classical.choice")
           (%cl-inductive-shape-p env "Nonempty" 1 0 "Nonempty.intro"))
          ((string= n "Quot.sound")
           (let ((qt (env-lookup env (name-from-string "Quot")))
                 (qm (env-lookup env (name-from-string "Quot.mk"))))
             (and (%cl-inductive-shape-p env "Eq" 2 1 "Eq.refl")
                  qt (eq (constant-kind qt) :quot) (eq (constant-extra qt) :type)
                  qm (eq (constant-kind qm) :quot) (eq (constant-extra qm) :ctor))))
          (t nil))
        (cond
          ((string= n "propext")
           (and (%kc-inductive-shape-p engine "Eq" 2 1 "Eq.refl")
                (%kc-inductive-shape-p engine "Iff" 2 0 "Iff.intro")))
          ((string= n "Classical.choice")
           (%kc-inductive-shape-p engine "Nonempty" 1 0 "Nonempty.intro"))
          ((string= n "Quot.sound")
           (and (%kc-inductive-shape-p engine "Eq" 2 1 "Eq.refl")
                (%kc-quot-kind-p engine "Quot" "QType")
                (%kc-quot-kind-p engine "Quot.mk" "QCtor")))
          (t nil)))))

(defun %kc-val-equal (a b)
  (or (eql a b)
      (and (stringp a) (stringp b) (string= a b))
      (and (simple-vector-p a) (simple-vector-p b)
           (= (length a) (length b))
           (loop for i below (length a)
                 always (%kc-val-equal (svref a i) (svref b i))))))

(defun %standard-axiom-violation (policy decl engine env)
  "When POLICY has STANDARD-AXIOMS enabled and DECL is an axiom declaration,
return NIL if it matches its canonical Lean 4 statement and primitive
provenance, or a reason string if it does not."
  (when (axiom-policy-standard-axioms policy)
    (cond
      ((and (decl-p decl) (eq (decl-kind decl) :axiom))
       (let* ((name (decl-name decl))
              (expected (%std-axiom-type name (decl-level-params decl))))
         (unless (and expected
                      (expr-equal (decl-type decl) expected)
                      (%standard-axiom-prereqs-p name engine env))
           (format nil "axiom ~A does not match its canonical standard statement"
                   (name-to-string name)))))
      ((kc-item-p decl)
       (let ((v (kc-item-value decl)))
         (when (and (equal (kc-ctor-name v) "Declaration")
                    (equal (kc-ctor-name (svref v 1)) "AxiomK"))
           (let* ((name (kc-decode-name (svref v 2)))
                  (us (mapcar #'kc-decode-name (kc-list-items (svref v 3))))
                  (expected (%std-axiom-type name us)))
             (unless (and expected
                          (%kc-val-equal (svref v 4) (kc-encode-expr expected (make-hash-table :test 'eq)))
                          (%standard-axiom-prereqs-p name engine env))
               (format nil "axiom ~A does not match its canonical standard statement"
                       (name-to-string name))))))))))

(defun %policy-violations (policy axioms)
  (let ((allowed (axiom-policy-allowed policy)))
    (if (eq allowed :any)
        '()
        (remove-if (lambda (a) (member a allowed :test #'eq)) axioms))))

(defun %extension-violations (policy extensions)
  (let ((allowed (axiom-policy-extensions policy)))
    (if (eq allowed :any)
        '()
        (remove-if (lambda (x) (member x allowed :test #'string=)) extensions))))

(defun %fail (status category decl fmt &rest args)
  (%make-verdict status category (and decl (item-name decl))
                 (apply #'format nil fmt args) nil))

(defparameter *kc-abort-conditions*
  '(("Reject" . kernel-rejection)
    ("Malformed" . malformed-input)
    ("Unsupported" . unsupported-construct)
    ("OutOfFuel" . resource-exhausted)
    ("MatchFailure" . kernel-invariant-violation)
    ("TypeError" . kernel-invariant-violation))
  "calculus.md §5: KC abort tag -> condition class.  A tag that is not here
maps to KERNEL-INVARIANT-VIOLATION (UNKNOWN :internal).")

(defun %signal-kc-abort (tag message)
  (let ((class (or (cdr (assoc tag *kc-abort-conditions* :test #'string=))
                   'kernel-invariant-violation)))
    (error class :rule (intern (string-upcase tag) '#:keyword) :message message)))

(defun %copy-verdict (v)
  "A detached snapshot of V so an observer callback cannot mutate the stored
verdict or the kernel environment's assumption lists."
  (%make-verdict (verdict-status v) (verdict-category v) (verdict-name v)
                 (copy-seq (verdict-message v))
                 (copy-list (verdict-axioms v))
                 (mapcar #'copy-seq (verdict-extensions v))))

(defun %kernel-axioms (engine env decl fuel)
  "Run the kernel on DECL.  On success, add the constant to ENV (engine :CL)
or to the KC session ENGINE, and return fresh copies of the axiom set and
extension set of the new constant.
On failure, signal the condition of the CL kernel or of *KC-ABORT-CONDITIONS*."
  (cond ((not (kc-session-p engine))
         (let ((info (add-input env decl :fuel fuel)))
           (values (copy-list (constant-axioms info))
                   (mapcar #'copy-seq (constant-extensions info)))))
        (t (multiple-value-bind (status axioms-or-tag message-or-extensions)
               (kc-session-check engine decl fuel)
             (if (eq status :ok)
                 (values (copy-list axioms-or-tag)
                         (mapcar #'copy-seq message-or-extensions))
                 (%signal-kc-abort axioms-or-tag message-or-extensions))))))

(defun check-one (env decl &key (policy (make-axiom-policy)) (failed (make-hash-table :test 'eq))
                                (fuel +default-fuel+) (engine :cl))
  "Check DECL (an input item: a DECL or an INDUCTIVE-DECL) and, on success,
add it to ENV.  Return a VERDICT.  FAILED is a table of the names that did
not enter ENV earlier in this run.  ENGINE is :CL (the CL kernel, ENV is its
environment) or a KC-SESSION."
  (when *image-tainted*
    (return-from check-one
      (%fail :unknown :internal decl "image is unreliable after resource exhaustion")))
  ;; V-5: a name used by an earlier item of this input that did not enter ENV
  ;; (failed, pending or unsupported) cannot be declared again.  Lean rejects
  ;; such a file in every case: if the earlier item is valid, this is a
  ;; duplicate (D-FRESH); if it is invalid, the file is already invalid.
  (let ((reused (find-if (lambda (n) (gethash n failed)) (item-names decl))))
    (when reused
      (mark-failed decl failed)
      (return-from check-one
        (%fail :rejected :kernel-rule decl "the name ~A is already used by an earlier declaration"
               (name-to-string reused)))))
  ;; V-6: a safe declaration must not use an unsafe or partial constant
  ;; (SPECIFICATION.md §7.8).  The reference kernel rejects it.
  (let ((unsafe-deps (remove-if-not (lambda (c) (eq (gethash c failed) :unsafe))
                                    (item-constants decl))))
    (when unsafe-deps
      (mark-failed decl failed)
      (return-from check-one
        (%fail :rejected :kernel-rule decl "a safe declaration uses the unsafe or partial constant ~{~A~^, ~}"
               (mapcar #'name-to-string unsafe-deps)))))
  (let ((bad-deps (remove-if-not (lambda (c)
                                   (let ((v (gethash c failed)))
                                     (and v (not (eq v :policy)))))
                                 (item-constants decl))))
    (when bad-deps
      (mark-failed decl failed)
      (return-from check-one
        (%fail :unknown :dependency decl "depends on a declaration that was not accepted: ~{~A~^, ~}"
               (mapcar #'name-to-string bad-deps)))))
  (let ((result
          (handler-case
              (multiple-value-bind (axioms extensions) (%kernel-axioms engine env decl fuel)
               (let ((violations (%policy-violations policy axioms))
                     (ext-violations (%extension-violations policy extensions))
                     (std-violation (%standard-axiom-violation policy decl engine env))
                     (policy-deps (remove-if-not (lambda (c) (eq (gethash c failed) :policy))
                                                 (item-constants decl))))
                (cond
                  (violations
                   (%make-verdict :rejected :axiom-policy (item-name decl)
                                  (format nil "uses axioms outside the policy: ~{~A~^, ~}"
                                          (mapcar #'name-to-string violations))
                                  axioms extensions))
                  (ext-violations
                   (%make-verdict :rejected :axiom-policy (item-name decl)
                                  (format nil "uses extensions outside the policy: ~{~A~^, ~}"
                                          ext-violations)
                                  axioms extensions))
                  (std-violation
                   (%make-verdict :rejected :axiom-policy (item-name decl)
                                  std-violation axioms extensions))
                  (policy-deps
                   (%make-verdict :rejected :axiom-policy (item-name decl)
                                  (format nil "references a declaration rejected by the axiom policy: ~{~A~^, ~}"
                                          (mapcar #'name-to-string policy-deps))
                                  axioms extensions))
                  ;; V-1: the only construction of an ACCEPTED verdict.
                  (t (%make-verdict :accepted :ok (item-name decl) "" axioms extensions)))))
            (kernel-rejection (c) (%fail :rejected :kernel-rule decl "~A" c))
            (malformed-input (c) (%fail :rejected :malformed decl "~A" c))
            (unsupported-construct (c) (%fail :unknown :unsupported decl "~A" c))
            (resource-exhausted (c) (%fail :unknown :resource decl "~A" c))
            (storage-condition (c)
              (setf *image-tainted* t)
              (%fail :unknown :resource decl "storage exhausted: ~A" (type-of c)))
            (serious-condition (c)
              (%fail :unknown :internal decl "internal error: ~A" c)))))
    (unless (eq (verdict-status result) :accepted)
      ;; A policy rejection leaves the constant in ENV, so dependents that
      ;; inherit its axioms get REJECTED [axiom-policy]; marking its names
      ;; :POLICY also catches export claims (e.g. inductive recursor claims)
      ;; that reference a policy-rejected axiom without inheriting it.
      (if (eq (verdict-category result) :axiom-policy)
          (dolist (n (item-names decl)) (setf (gethash n failed) :policy))
          (mark-failed decl failed)))
    result))

(defun mark-failed (item failed)
  "Record every name that ITEM declares or claims as not accepted (V-4, V-5).
More failed names can only give fewer ACCEPTED verdicts."
  (dolist (n (item-names item))
    (setf (gethash n failed) t)))

(defun %check-items (decls env policy fuel engine &optional on-verdict)
  "Check DECLS in order and return their verdicts.  ON-VERDICT, if non-NIL,
is called with a detached snapshot of each verdict as soon as it is decided
(incremental output).  It only observes a verdict; it cannot change one."
  (let ((failed (make-hash-table :test 'eq))
        (engine (if (eq engine :cl) :cl (make-kc-session engine))))
    (mapcar (lambda (d)
              (let ((v (if (pending-item-p d)
                           (%pending-verdict d failed)
                           (check-one env d :policy policy :failed failed :fuel fuel
                                            :engine engine))))
                (when on-verdict (funcall on-verdict (%copy-verdict v)))
                v))
            decls)))

(defun check-all (decls &key (env (make-empty-environment)) (policy (make-axiom-policy))
                             (fuel +default-fuel+) (engine :cl) certify
                             (nat-extension *nat-extension*) on-verdict)
  "Check DECLS in order.  Return the list of verdicts and the environment.
ENGINE is :CL, :KC (compiled KC kernel) or :KC-REF (KC kernel on the
reference interpreter).  ENV is the CL environment; a KC engine starts from
the empty KC environment.  If CERTIFY is true, a third value is the
certification report (CERTIFY-REPORT), and a fourth value is the number of
declarations that the reference interpreter checked (pending items are not
checked).  NAT-EXTENSION is the trust mode of the accelerated Nat
operations (:VALIDATED, :ASSUME or :OFF; doc/design/literals.md §4).
ON-VERDICT, if non-NIL, is called with each verdict of the engine run as soon
as it is decided."
  (check-type nat-extension (member :validated :assume :off))
  (let* ((*nat-extension* nat-extension)
         (verdicts (%check-items decls env policy fuel engine on-verdict)))
    (if certify
        (values verdicts env
                (certify-report verdicts (%check-items decls (make-empty-environment)
                                                       policy fuel :kc-ref))
                (count-if-not #'pending-item-p decls))
        (values verdicts env))))

(defun %same-set-p (a b test)
  "True iff the lists A and B have the same elements under TEST."
  (and (subsetp a b :test test) (subsetp b a :test test)))

(defun certify-report (verdicts reference)
  "Compare the verdicts of an engine with those of the KC reference
interpreter.  Return NIL if both lists have the same length and every
position has the same name, status, category, axiom set and extension set
(CERTIFIED), else a list of strings, one per difference."
  (append
   (unless (= (length verdicts) (length reference))
     (list (format nil "the engine has ~D verdicts, the reference ~D" (length verdicts) (length reference))))
   (loop for v in verdicts for r in reference
         unless (and (eq (verdict-name v) (verdict-name r))
                     (eq (verdict-status v) (verdict-status r))
                     (eq (verdict-category v) (verdict-category r))
                     ;; The axioms and extensions printed under CERTIFIED must
                     ;; also come out of the reference run (ADR-024).  Each
                     ;; is a set: equal iff each is a subset of the other.
                     (%same-set-p (verdict-axioms v) (verdict-axioms r) #'eq)
                     (%same-set-p (verdict-extensions v) (verdict-extensions r) #'string=))
           collect (format nil "~A: engine ~A ~(~A~), reference ~A ~A ~(~A~)~@[ (~A)~]"
                           (if (verdict-name v) (name-to-string (verdict-name v)) "?")
                           (verdict-status v) (verdict-category v)
                           (if (verdict-name r) (name-to-string (verdict-name r)) "?")
                           (verdict-status r) (verdict-category r)
                           (let ((m (verdict-message r))) (and (plusp (length m)) m))))))

(defun %pending-verdict (item failed)
  "A PENDING-ITEM is never checked.  Its verdict is UNKNOWN, and all its
names are marked failed, so no dependent is accepted (V-4)."
  (dolist (n (pending-item-names item))
    (setf (gethash n failed) (if (pending-item-unsafe item) :unsafe t)))
  (%make-verdict :unknown :unsupported (first (pending-item-names item))
                 (format nil "~A (declares ~{~A~^, ~})" (pending-item-reason item)
                         (mapcar #'name-to-string (pending-item-names item)))
                 nil))

(defun %read-items (read-items)
  "Call READ-ITEMS.  Return its items, or NIL and one verdict for the whole
input if reading fails (SPECIFICATION.md §8.6)."
  (flet ((whole-input (status category c)
           (return-from %read-items
             (values nil (%make-verdict status category nil (princ-to-string c) nil)))))
    (handler-case (values (funcall read-items) nil)
      (malformed-input (c) (whole-input :rejected :malformed c))
      (unsupported-construct (c) (whole-input :unknown :unsupported c))
      ;; The KC reader (kc-read-export): OutOfFuel, or a reader bug.
      (resource-exhausted (c) (whole-input :unknown :resource c))
      (kernel-invariant-violation (c) (whole-input :unknown :internal c))
      (storage-condition (c)
        (setf *image-tainted* t)
        (whole-input :unknown :resource (type-of c))))))

(defun check-input (read-items &key (env (make-empty-environment)) (policy (make-axiom-policy))
                                    (fuel +default-fuel+) (engine :cl) certify reference-read
                                    (nat-extension *nat-extension*) on-verdict)
  "Call READ-ITEMS, a function of no arguments that returns the items of one
input, then check the items with CHECK-ALL.  Return the verdicts and ENV.
If reading fails, return one verdict for the whole input and check nothing.
Other conditions from READ-ITEMS are not handled here: the caller reports
them as unreadable input (exit code 4).
With CERTIFY and REFERENCE-READ (a function like READ-ITEMS: the KC reader
on the reference interpreter), the reference run reads the input again with
REFERENCE-READ and checks its items on the KC reference interpreter.  So a
certified verdict depends on the reference interpreter, its JSON step and
kernel/*.kc only, not on READ-ITEMS (ADR-024).  A third value is the
certification report (CERTIFY-REPORT; a reader outcome that differs is a
difference), a fourth the number of declarations that the reference run
checked."
  (multiple-value-bind (items whole) (%read-items read-items)
    (cond
      ((and certify reference-read)
       (let ((verdicts (if whole
                           (list whole)
                           (check-all items :env env :policy policy :fuel fuel :engine engine
                                            :nat-extension nat-extension :on-verdict on-verdict))))
         (multiple-value-bind (ref-items ref-whole) (%read-items reference-read)
           (let ((reference (if ref-whole
                                (list ref-whole)
                                (let ((*nat-extension* nat-extension))
                                  (%check-items ref-items (make-empty-environment) policy fuel :kc-ref)))))
             (values verdicts env (certify-report verdicts reference)
                     (if ref-whole 0 (count-if-not #'pending-item-p ref-items)))))))
      (whole (values (list whole) env))
      (t (check-all items :env env :policy policy :fuel fuel :engine engine :certify certify
                          :nat-extension nat-extension :on-verdict on-verdict)))))

(defun aggregate-status (verdicts)
  "One status for a whole input: REJECTED if any declaration is rejected,
else UNKNOWN if any is unknown, else ACCEPTED.  An empty input is UNKNOWN."
  (cond ((null verdicts) :unknown)
        ((some (lambda (v) (eq (verdict-status v) :rejected)) verdicts) :rejected)
        ((some (lambda (v) (eq (verdict-status v) :unknown)) verdicts) :unknown)
        (t :accepted)))

(defun status-exit-code (status &optional category)
  "Process exit codes, compatible with the Lean Kernel Arena (0/1/2).
3 = internal error, 4 = the input file could not be read or parsed."
  (ecase status
    (:accepted 0)
    (:rejected 1)
    (:unknown (case category
                (:internal 3)
                (:input 4)
                (t 2)))))
