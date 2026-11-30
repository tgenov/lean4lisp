;;;; conditions.lisp -- the failure vocabulary of the kernel.
;;;;
;;;; The kernel never returns "false" for a failed check.  It signals one of
;;;; these conditions.  The shell maps each condition class to a verdict
;;;; (src/shell/verdict.lisp).  Only a normal return from the full check path
;;;; can produce ACCEPTED.

(in-package #:lean4lisp.kernel)

(define-condition kernel-condition (error)
  ((rule    :initarg :rule    :initform nil :reader condition-rule)
   (message :initarg :message :initform ""  :reader condition-message)
   (detail  :initarg :detail  :initform nil :reader condition-detail))
  (:report (lambda (c s)
             (format s "~@[[~A] ~]~A" (condition-rule c) (condition-message c)))))

(define-condition kernel-rejection (kernel-condition) ()
  (:documentation "The input violates a kernel rule.  Verdict: REJECTED."))

(define-condition malformed-input (kernel-condition) ()
  (:documentation "The input is not a well-formed object (loose bound variable,
free variable in input, bad index).  Verdict: REJECTED, category MALFORMED."))

(define-condition unsupported-construct (kernel-condition) ()
  (:documentation "The kernel does not implement this construct yet.
Verdict: UNKNOWN."))

(define-condition resource-exhausted (kernel-condition) ()
  (:documentation "A fuel or size limit was reached.  Verdict: UNKNOWN."))

(define-condition kernel-invariant-violation (kernel-condition) ()
  (:documentation "An internal invariant is false.  This is a kernel bug.
Verdict: UNKNOWN, category INTERNAL."))

(defvar *current-rules* '()
  "Stack of the names of the inference rules that are active.  Used only for
diagnostics.")

(defun %signal (class fmt args &optional detail)
  (error class :rule (first *current-rules*)
               :message (apply #'format nil fmt args)
               :detail detail))

(defun reject (fmt &rest args)
  "Signal that the input violates a kernel rule."
  (%signal 'kernel-rejection fmt args))

(defun malformed (fmt &rest args)
  "Signal that the input is not well formed."
  (%signal 'malformed-input fmt args))

(defun unsupported (fmt &rest args)
  "Signal that the kernel does not support this construct."
  (%signal 'unsupported-construct fmt args))

(defun invariant (fmt &rest args)
  "Signal a kernel bug (an internal invariant is false)."
  (%signal 'kernel-invariant-violation fmt args))
