;;;; name.lisp -- hierarchical Lean names, interned.
;;;;
;;;; A name is ANONYMOUS, or STR(prefix, string), or NUM(prefix, natural).
;;;; Names are interned: two names are equal if and only if they are EQ.
;;;;
;;;; Invariant N-1: the intern table key is (prefix . component), compared with
;;;; EQUAL.  EQUAL compares strings case-sensitively and structs by identity, so
;;;; "Foo" and "foo" give different names.  Never use EQUALP here
;;;; (SOUNDNESS.md, R-CL-2).

(in-package #:lean4lisp.kernel)

(defstruct (name (:constructor %make-name
                    (prefix component
                     &aux (hash (logand (+ (* 31 (if prefix (name-hash prefix) 17))
                                           (sxhash component))
                                        most-positive-fixnum))))
                 (:copier nil) (:predicate name-p))
  (prefix nil :read-only t)              ; NAME or NIL (for anonymous)
  (component nil :read-only t)           ; STRING, (INTEGER 0), or NIL
  ;; [PERF] A hash of the components (SXHASH of strings and integers, so it
  ;; does not depend on addresses).  Only EXPR-HASH (expr.lisp) uses it.
  (hash 0 :type fixnum :read-only t))

(defmethod print-object ((n name) stream)
  (if *print-readably*
      (call-next-method)
      (format stream "#<name ~A>" (name-to-string n))))

(defvar *anonymous-name* (%make-name nil nil))
(defvar *name-table* (make-hash-table :test 'equal :synchronized t))

(defun anonymous-name () *anonymous-name*)

(defun %intern-name (prefix component)
  (let ((key (cons prefix component)))
    (or (gethash key *name-table*)
        (sb-ext:with-locked-hash-table (*name-table*)
          (or (gethash key *name-table*)
              (setf (gethash key *name-table*) (%make-name prefix component)))))))

(defun name-str (prefix string)
  (check-type prefix name)
  (check-type string string)
  ;; Copy to a fresh simple string so later mutation of the caller's string
  ;; cannot change an interned name.
  (%intern-name prefix (coerce (copy-seq string) 'simple-string)))

(defun name-num (prefix n)
  (check-type prefix name)
  (check-type n (integer 0))
  (%intern-name prefix n))

(defun name-from-string (string)
  "Parse \"A.B.C\" into a hierarchical name.  Numeric components are not
recognised.  Used by the surface reader only, not by the export reader."
  (let ((result (anonymous-name)) (start 0))
    (loop for pos = (position #\. string :start start)
          do (setf result (name-str result (subseq string start pos)))
             (if pos (setf start (1+ pos)) (return)))
    result))

(defun name-to-string (n)
  (labels ((walk (n)
             (cond ((eq n *anonymous-name*) nil)
                   (t (let ((p (walk (name-prefix n)))
                            (c (princ-to-string (name-component n))))
                        (if p (concatenate 'string p "." c) c))))))
    (or (walk n) "[anonymous]")))
