;;;; env.lisp -- the global environment of checked constants.
;;;;
;;;; Invariant ENV-1 (validated vs unvalidated): the environment holds only
;;;; CONSTANT-INFO objects.  Only decl.lisp constructs them, and only after the
;;;; full check of a declaration succeeds.  Input declarations are DECLARATION
;;;; objects (decl.lisp), a different type, so an unchecked declaration cannot
;;;; enter the environment by accident.
;;;;
;;;; Invariant ENV-2 (monotone): constants are added, never removed or
;;;; replaced.  A judgment established in environment E stays valid in every
;;;; extension of E, because no rule looks at the absence of a constant
;;;; except the name-freshness check of a new declaration.
;;;;
;;;; The table is keyed by interned NAME objects with EQ.

(in-package #:lean4lisp.kernel)

(defstruct (constant-info (:constructor %make-constant-info
                              (name kind level-params type value height hint axioms))
                          (:conc-name constant-) (:copier nil))
  (name nil :type name :read-only t)
  (kind nil :type (member :axiom :definition :theorem :opaque) :read-only t)
  (level-params nil :type list :read-only t)
  (type nil :type expr :read-only t)
  (value nil :type (or null expr) :read-only t)  ; NIL for axioms
  (height 0 :type (integer 0) :read-only t)      ; definitional height (delta order)
  (hint nil :read-only t)                        ; recorded reducibility hint; no rule reads it
  (axioms nil :type list :read-only t))          ; transitive axiom dependencies

(defmethod print-object ((c constant-info) stream)
  (print-unreadable-object (c stream :type t)
    (format stream "~A ~A" (constant-kind c) (name-to-string (constant-name c)))))

(defstruct (environment (:constructor %make-environment ()) (:copier nil))
  (table (make-hash-table :test 'eq) :read-only t)
  (order '()))                           ; names, most recent first

(defun make-empty-environment () (%make-environment))

(defun env-lookup (env name)
  "The CONSTANT-INFO for NAME, or NIL."
  (values (gethash name (environment-table env))))

(defun env-constants (env)
  "All constants, in the order they were added."
  (mapcar (lambda (n) (env-lookup env n)) (reverse (environment-order env))))

(defun env-size (env) (hash-table-count (environment-table env)))

(defun %env-add (env info)
  "Internal.  Only decl.lisp calls this, after a successful check."
  (check-type info constant-info)
  (let ((name (constant-name info)))
    (when (gethash name (environment-table env))
      (invariant "constant ~A added twice" (name-to-string name)))
    (setf (gethash name (environment-table env)) info)
    (push name (environment-order env))
    env))
