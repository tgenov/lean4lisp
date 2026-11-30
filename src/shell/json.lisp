;;;; json.lisp -- a small strict JSON parser (RFC 8259) for the export reader.
;;;;
;;;; This file is part of the TCB for "what was checked" (SOUNDNESS.md §2.1,
;;;; R-READ-1).  A parser bug can make the kernel check a term that is not
;;;; the term in the file.
;;;;
;;;; Value representation:
;;;;   object  -> (:OBJECT . ALIST)  keys are strings, in file order.  Key
;;;;              comparison is STRING= (case-sensitive).  A duplicate key
;;;;              is an error.
;;;;   array   -> a SIMPLE-VECTOR
;;;;   string  -> a STRING
;;;;   number  -> an INTEGER
;;;;   true    -> :TRUE,  false -> :FALSE,  null -> :NULL
;;;;
;;;; Deliberate restrictions (each one gives JSON-ERROR):
;;;;   * A number with a fraction or an exponent.  The export format has
;;;;     only integers.
;;;;   * A lone UTF-16 surrogate, as an escape or as a raw character.  A
;;;;     Lean string is a sequence of Unicode scalar values.
;;;;   * Nesting deeper than +JSON-MAX-DEPTH+.
;;;; Digits are ASCII only.  We do not use DIGIT-CHAR-P or PARSE-INTEGER on
;;;; unchecked text, because in SBCL they also accept non-ASCII digits such
;;;; as U+0661.

(in-package #:lean4lisp)

(define-condition json-error (error)
  ((message :initarg :message :reader json-error-message))
  (:report (lambda (c s) (format s "JSON error: ~A" (json-error-message c)))))

(defconstant +json-max-depth+ 512)

(defun %json-fail (fmt &rest args)
  (error 'json-error :message (apply #'format nil fmt args)))

(defun ascii-digit-p (c) (char<= #\0 c #\9))

(defun ascii-digits-to-integer (s)
  "S is a non-empty string of ASCII digits.  Return its exact value."
  (unless (and (plusp (length s)) (every #'ascii-digit-p s))
    (%json-fail "~S is not a string of ASCII digits" s))
  (parse-integer s))

(defun %hex-value (c)
  (cond ((char<= #\0 c #\9) (- (char-code c) 48))
        ((char<= #\a c #\f) (- (char-code c) 87))
        ((char<= #\A c #\F) (- (char-code c) 55))
        (t (%json-fail "bad hex digit ~S" c))))

(defun %surrogate-p (code) (<= #xD800 code #xDFFF))

(defun json-parse (text)
  "Parse TEXT, a string that holds exactly one JSON value with optional
whitespace around it.  Return the value, or signal JSON-ERROR."
  (let ((pos 0) (end (length text)))
    (labels ((peek () (if (< pos end) (char text pos) nil))
             (next ()
               (when (>= pos end) (%json-fail "unexpected end of input"))
               (prog1 (char text pos) (incf pos)))
             (expect (c)
               (let ((got (next)))
                 (unless (char= got c) (%json-fail "expected ~S at ~D, got ~S" c (1- pos) got))))
             (skip-ws ()
               (loop while (member (peek) '(#\Space #\Tab #\Newline #\Return)) do (incf pos)))
             (literal (word value)
               (loop for c across word do (expect c))
               value)
             (hex4 ()
               (let ((v 0)) (dotimes (i 4 v) (setf v (+ (* 16 v) (%hex-value (next)))))))
             (str ()
               (expect #\")
               (with-output-to-string (out)
                 (loop
                   (let ((c (next)))
                     (cond
                       ((char= c #\") (return))
                       ((char= c #\\)
                        (let ((e (next)))
                          (case e
                            (#\" (write-char #\" out)) (#\\ (write-char #\\ out))
                            (#\/ (write-char #\/ out))
                            (#\b (write-char (code-char 8) out))
                            (#\f (write-char (code-char 12) out))
                            (#\n (write-char (code-char 10) out))
                            (#\r (write-char (code-char 13) out))
                            (#\t (write-char (code-char 9) out))
                            (#\u
                             (let ((hi (hex4)))
                               (cond
                                 ((<= #xD800 hi #xDBFF)
                                  (expect #\\) (expect #\u)
                                  (let ((lo (hex4)))
                                    (unless (<= #xDC00 lo #xDFFF)
                                      (%json-fail "high surrogate without low surrogate"))
                                    (write-char (code-char (+ #x10000 (ash (- hi #xD800) 10)
                                                              (- lo #xDC00)))
                                                out)))
                                 ((%surrogate-p hi) (%json-fail "lone low surrogate"))
                                 (t (write-char (code-char hi) out)))))
                            (t (%json-fail "bad escape \\~A" e)))))
                       ((< (char-code c) #x20) (%json-fail "control character in string"))
                       ((%surrogate-p (char-code c)) (%json-fail "surrogate character in string"))
                       (t (write-char c out)))))))
             (num ()
               (let ((start pos))
                 (when (eql (peek) #\-) (incf pos))
                 (let ((dstart pos))
                   (cond ((eql (peek) #\0) (incf pos))
                         ((and (peek) (char<= #\1 (peek) #\9))
                          (loop while (and (peek) (ascii-digit-p (peek))) do (incf pos)))
                         (t (%json-fail "bad number at ~D" start)))
                   (when (member (peek) '(#\. #\e #\E))
                     (%json-fail "non-integer number at ~D" start))
                   (let ((v (ascii-digits-to-integer (subseq text dstart pos))))
                     (if (= dstart start) v (- v))))))
             (value (depth)
               (when (> depth +json-max-depth+) (%json-fail "nesting too deep"))
               (skip-ws)
               (let ((c (peek)))
                 (prog1
                     (case c
                       (#\{ (object (1+ depth)))
                       (#\[ (array (1+ depth)))
                       (#\" (str))
                       (#\t (literal "true" :true))
                       (#\f (literal "false" :false))
                       (#\n (literal "null" :null))
                       (t (if (or (eql c #\-) (and c (ascii-digit-p c)))
                              (num)
                              (%json-fail "unexpected ~S at ~D" c pos))))
                   (skip-ws))))
             (object (depth)
               (expect #\{) (skip-ws)
               (let ((pairs '()))
                 (unless (eql (peek) #\})
                   (loop
                     (skip-ws)
                     (unless (eql (peek) #\") (%json-fail "expected a key at ~D" pos))
                     (let ((k (str)))
                       (when (assoc k pairs :test #'string=) (%json-fail "duplicate key ~S" k))
                       (skip-ws) (expect #\:)
                       (push (cons k (value depth)) pairs))
                     (if (eql (peek) #\,) (incf pos) (return))))
                 (expect #\})
                 (cons :object (nreverse pairs))))
             (array (depth)
               (expect #\[) (skip-ws)
               (let ((items '()))
                 (unless (eql (peek) #\])
                   (loop (push (value depth) items)
                         (if (eql (peek) #\,) (incf pos) (return))))
                 (expect #\])
                 (coerce (nreverse items) 'simple-vector))))
      (let ((v (value 0)))
        (when (< pos end) (%json-fail "trailing characters at ~D" pos))
        v))))

(defun json-object-p (x) (and (consp x) (eq (car x) :object)))
