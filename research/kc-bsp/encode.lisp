;;;; Offline adapter. Output name, declared names, references and KC value for each item.
(load (merge-pathnames "../../scripts/sbcl-env.lisp" *load-truename*))
(asdf:load-system "lean4lisp" :verbose nil)

(in-package #:lean4lisp)

(destructuring-bind (input output) (cdr sb-ext:*posix-argv*)
  (call-with-large-stack
   (lambda ()
     (let ((items (with-open-file (stream input :external-format :utf-8)
                    (read-export stream)))
           (memo (make-hash-table :test 'eq)))
       (with-open-file (stream output :direction :output :if-exists :supersede
                                     :external-format :utf-8)
         (dolist (item items)
           ;; Keep names on one line even for unusual inputs.
           (let ((*print-pretty* nil))
             (write (map 'list #'char-code (name-to-string (input-name item))) :stream stream))
           (terpri stream)
           (dolist (names (list (input-names item) (input-constants item)))
             (lean4lisp.kc:kc-print-value (lean4lisp.kc:kc-list (mapcar #'kc-encode-name names))
                                          stream)
             (terpri stream))
           (lean4lisp.kc:kc-print-value (kc-encode-decl item memo) stream)
           (terpri stream)))))))
