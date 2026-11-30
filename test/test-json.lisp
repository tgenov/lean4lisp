;;;; test-json.lisp -- the strict JSON parser (src/shell/json.lisp).

(in-package #:lean4lisp.test)

(defun js (&rest codes)
  "A string from character codes."
  (map 'string #'code-char codes))

(deftest json-values ()
  (check (eql (json-parse "0") 0))
  (check (eql (json-parse " -12 ") -12))
  (check (eql (json-parse "123456789012345678901234567890") 123456789012345678901234567890))
  (check (eq (json-parse "true") :true))
  (check (eq (json-parse "false") :false))
  (check (eq (json-parse "null") :null))
  (check (equal (json-parse "\"abc\"") "abc"))
  (check (equalp (json-parse "[1, [2], []]") (vector 1 (vector 2) (vector))))
  (check (equal (json-parse "{}") '(:object)))
  (check (equal (json-parse "{\"a\":1,\"A\":2}") '(:object ("a" . 1) ("A" . 2))))
  (check (json-object-p (json-parse " {\"x\" : {\"y\":[null]}} "))))

(deftest json-string-escapes ()
  (check (string= (json-parse "\"\\\" \\\\ \\/ \\b \\f \\n \\r \\t\"")
                  (js 34 32 92 32 47 32 8 32 12 32 10 32 13 32 9)))
  (check (string= (json-parse "\"\\u0041\\u00e9\\u00E9\"") (js 65 #xE9 #xE9)))
  ;; A surrogate pair gives one character outside the BMP.
  (check (string= (json-parse "\"\\ud83d\\ude00\"") (js #x1F600)))
  (check (= (length (json-parse "\"\\uD834\\uDD1E\"")) 1))
  ;; Raw non-ASCII characters pass through unchanged.
  (check (string= (json-parse (concatenate 'string "\"" (js #x3B1 #x1F600) "\""))
                  (js #x3B1 #x1F600))))

(deftest json-rejections ()
  (dolist (bad (list "" " " "{" "[1,]" "[,1]" "{\"a\":1,}" "{\"a\" 1}" "{a:1}"
                     "01" "-" "1.5" "1e3" "1E3" "-0.0" "+1" "tru" "nul" "True"
                     "\"abc" "\"\\x\"" "\"\\u12\"" "\"\\u12G4\""
                     ;; lone surrogates, as escapes and as a raw character
                     "\"\\ud800\"" "\"\\udc00\"" "\"\\ud800\\u0041\"" "\"\\ud800x\""
                     (concatenate 'string "\"" (js #xD800) "\"")
                     ;; unescaped control characters
                     (concatenate 'string "\"" (js 10) "\"")
                     (concatenate 'string "\"" (js 0) "\"")
                     ;; trailing garbage
                     "1 2" "{} x" "[] ]" "\"a\"\"b\""
                     ;; duplicate keys, including in nested objects
                     "{\"a\":1,\"a\":2}" "{\"x\":{\"b\":1,\"b\":1}}"
                     ;; non-ASCII digits (SBCL's PARSE-INTEGER accepts them)
                     (js #x661) (concatenate 'string "1" (js #x661))))
    (check-signals json-error (json-parse bad))))

(deftest json-depth-limit ()
  (check (json-parse (concatenate 'string (make-string 500 :initial-element #\[)
                                  (make-string 500 :initial-element #\]))))
  (check-signals json-error
                 (json-parse (concatenate 'string (make-string 600 :initial-element #\[)
                                          (make-string 600 :initial-element #\])))))

;;; Round-trip property: an independent encoder in the test writes a random
;;; value, with random choices between raw characters and \u escapes (with
;;; surrogate pairs above U+FFFF).  The parser must give the value back.

(defun gen-json-char (g)
  (code-char (case (rand-below g 4)
               (0 (+ 32 (rand-below g 95)))           ; printable ASCII
               (1 (rand-below g 32))                  ; control characters
               (2 (+ #x80 (rand-below g (- #xD800 #x80))))
               (t (+ #x10000 (rand-below g #x100000))))))

(defun gen-json-string (g)
  (let ((s (make-string (rand-below g 6))))
    (dotimes (i (length s) s) (setf (char s i) (gen-json-char g)))))

(defun gen-json (g depth)
  (case (rand-below g (if (zerop depth) 4 6))
    (0 (- (rand-below g (expt 2 70)) (expt 2 69)))
    (1 (rand-elt g '(:true :false :null)))
    (2 (gen-json-string g))
    (3 (rand-below g 10))
    (4 (coerce (loop repeat (rand-below g 4) collect (gen-json g (1- depth))) 'simple-vector))
    (t (let ((pairs '()))
         (loop repeat (rand-below g 4)
               do (let ((k (gen-json-string g)))
                    (unless (assoc k pairs :test #'string=)
                      (push (cons k (gen-json g (1- depth))) pairs))))
         (cons :object (nreverse pairs))))))

(defun encode-json (g x out)
  (labels ((ws () (when (rand-bool g 1 4)
                    (write-string (rand-elt g (list " " "  " (js 9) (js 13 10))) out)))
           (u16 (code) (format out "\\u~4,'0X" code))
           (str (s)
             (write-char #\" out)
             (loop for c across s
                   for code = (char-code c)
                   do (cond ((char= c #\") (write-string "\\\"" out))
                            ((char= c #\\) (write-string "\\\\" out))
                            ((< code 32) (u16 code))
                            ((rand-bool g) (write-char c out))
                            ((< code #x10000) (u16 code))
                            (t (let ((v (- code #x10000)))
                                 (u16 (+ #xD800 (ash v -10)))
                                 (u16 (+ #xDC00 (logand v #x3FF)))))))
             (write-char #\" out)))
    (ws)
    (cond ((integerp x) (format out "~D" x))
          ((eq x :true) (write-string "true" out))
          ((eq x :false) (write-string "false" out))
          ((eq x :null) (write-string "null" out))
          ((stringp x) (str x))
          ((vectorp x)
           (write-char #\[ out)
           (loop for i from 0 for e across x
                 do (when (plusp i) (write-char #\, out)) (encode-json g e out))
           (ws) (write-char #\] out))
          (t (write-char #\{ out)
             (loop for i from 0 for (k . v) in (cdr x)
                   do (when (plusp i) (write-char #\, out))
                      (ws) (str k) (ws) (write-char #\: out) (encode-json g v out))
             (ws) (write-char #\} out)))
    (ws)))

(defun json-equal (a b)
  (cond ((stringp a) (and (stringp b) (string= a b)))
        ((vectorp a) (and (vectorp b) (= (length a) (length b)) (every #'json-equal a b)))
        ((consp a) (and (consp b) (eq (car a) :object) (eq (car b) :object)
                        (= (length a) (length b))
                        (every (lambda (p q) (and (string= (car p) (car q)) (json-equal (cdr p) (cdr q))))
                               (cdr a) (cdr b))))
        (t (eql a b))))

(deftest prop-json-round-trip ()
  (for-all (g)
    (let* ((x (gen-json g 4))
           (text (with-output-to-string (out) (encode-json g x out))))
      (check (json-equal (json-parse text) x) "round trip failed for ~S" text))))
