;;;; verdict.lisp -- the verification contract.
;;;;
;;;; This file is part of the TCB (SOUNDNESS.md §2).  Its obligations:
;;;;   V-1  ACCEPTED is constructed at exactly one place: the normal return of
;;;;        ADD-INPUT inside CHECK-ONE, followed by a passed axiom policy.
;;;;        An input item is a DECL or an INDUCTIVE-DECL (kernel input.lisp).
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

(defstruct (axiom-policy (:constructor make-axiom-policy (&key (allowed :any) (extensions :any))))
  "ALLOWED is :ANY, or a list of axiom NAMEs that a declaration may use.
EXTENSIONS is :ANY, or a list of extension IDs (strings) that a declaration
may assume."
  (allowed :any :read-only t)
  (extensions :any :read-only t))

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
  (%make-verdict status category (and decl (input-name decl))
                 (apply #'format nil fmt args) nil))

(defun check-one (env decl &key (policy (make-axiom-policy)) (failed (make-hash-table :test 'eq))
                                (fuel +default-fuel+))
  "Check DECL (an input item: a DECL or an INDUCTIVE-DECL) and, on success,
add it to ENV.  Return a VERDICT.  FAILED is a table of the names that did
not enter ENV earlier in this run."
  (when *image-tainted*
    (return-from check-one
      (%fail :unknown :internal decl "image is unreliable after resource exhaustion")))
  ;; V-5: a name used by an earlier item of this input that did not enter ENV
  ;; (failed, pending or unsupported) cannot be declared again.  Lean rejects
  ;; such a file in every case: if the earlier item is valid, this is a
  ;; duplicate (D-FRESH); if it is invalid, the file is already invalid.
  (let ((reused (find-if (lambda (n) (gethash n failed)) (input-names decl))))
    (when reused
      (mark-failed decl failed)
      (return-from check-one
        (%fail :rejected :kernel-rule decl "the name ~A is already used by an earlier declaration"
               (name-to-string reused)))))
  ;; V-6: a safe declaration must not use an unsafe or partial constant
  ;; (SPECIFICATION.md §7.8).  The reference kernel rejects it.
  (let ((unsafe-deps (remove-if-not (lambda (c) (eq (gethash c failed) :unsafe))
                                    (input-constants decl))))
    (when unsafe-deps
      (mark-failed decl failed)
      (return-from check-one
        (%fail :rejected :kernel-rule decl "a safe declaration uses the unsafe or partial constant ~{~A~^, ~}"
               (mapcar #'name-to-string unsafe-deps)))))
  (let ((bad-deps (remove-if-not (lambda (c) (gethash c failed)) (input-constants decl))))
    (when bad-deps
      (mark-failed decl failed)
      (return-from check-one
        (%fail :unknown :dependency decl "depends on a declaration that was not accepted: ~{~A~^, ~}"
               (mapcar #'name-to-string bad-deps)))))
  (let ((result
          (handler-case
              (let* ((info (add-input env decl :fuel fuel))
                     (axioms (constant-axioms info))
                     (extensions (constant-extensions info))
                     (violations (%policy-violations policy axioms))
                     (ext-violations (%extension-violations policy extensions)))
                (cond
                  (violations
                   (%make-verdict :rejected :axiom-policy (input-name decl)
                                  (format nil "uses axioms outside the policy: ~{~A~^, ~}"
                                          (mapcar #'name-to-string violations))
                                  axioms extensions))
                  (ext-violations
                   (%make-verdict :rejected :axiom-policy (input-name decl)
                                  (format nil "uses extensions outside the policy: ~{~A~^, ~}"
                                          ext-violations)
                                  axioms extensions))
                  ;; V-1: the only construction of an ACCEPTED verdict.
                  (t (%make-verdict :accepted :ok (input-name decl) "" axioms extensions))))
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
      ;; A policy rejection leaves the constant in ENV, but dependents must
      ;; not be accepted either; their own axiom sets carry the violation.
      (unless (eq (verdict-category result) :axiom-policy)
        (mark-failed decl failed)))
    result))

(defun mark-failed (item failed)
  "Record every name that ITEM declares or claims as not accepted (V-4, V-5).
More failed names can only give fewer ACCEPTED verdicts."
  (dolist (n (input-names item))
    (setf (gethash n failed) t)))

(defun check-all (decls &key (env (make-empty-environment)) (policy (make-axiom-policy))
                             (fuel +default-fuel+) (nat-extension *nat-extension*))
  "Check DECLS in order.  Return the list of verdicts and the environment.
NAT-EXTENSION is the trust mode of the accelerated Nat operations
(:VALIDATED, :ASSUME or :OFF; doc/design/literals.md §4)."
  (check-type nat-extension (member :validated :assume :off))
  (let ((failed (make-hash-table :test 'eq))
        (*nat-extension* nat-extension))
    (values (mapcar (lambda (d)
                      (if (pending-item-p d)
                          (%pending-verdict d failed)
                          (check-one env d :policy policy :failed failed :fuel fuel)))
                    decls)
            env)))

(defun %pending-verdict (item failed)
  "A PENDING-ITEM is never checked.  Its verdict is UNKNOWN, and all its
names are marked failed, so no dependent is accepted (V-4)."
  (dolist (n (pending-item-names item))
    (setf (gethash n failed) (if (pending-item-unsafe item) :unsafe t)))
  (%make-verdict :unknown :unsupported (first (pending-item-names item))
                 (format nil "~A (declares ~{~A~^, ~})" (pending-item-reason item)
                         (mapcar #'name-to-string (pending-item-names item)))
                 nil))

(defun check-input (read-items &key (env (make-empty-environment)) (policy (make-axiom-policy))
                                    (fuel +default-fuel+) (nat-extension *nat-extension*))
  "Call READ-ITEMS, a function of no arguments that returns the items of one
input, then check the items with CHECK-ALL.  Return the verdicts and ENV.
If reading fails, return one verdict for the whole input and check nothing.
Other conditions from READ-ITEMS are not handled here: the caller reports
them as unreadable input (exit code 4)."
  (flet ((whole-input (status category c)
           (return-from check-input
             (values (list (%make-verdict status category nil (princ-to-string c) nil)) env))))
    (let ((items (handler-case (funcall read-items)
                   (malformed-input (c) (whole-input :rejected :malformed c))
                   (unsupported-construct (c) (whole-input :unknown :unsupported c))
                   (storage-condition (c)
                     (setf *image-tainted* t)
                     (whole-input :unknown :resource (type-of c))))))
      (check-all items :env env :policy policy :fuel fuel :nat-extension nat-extension))))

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
