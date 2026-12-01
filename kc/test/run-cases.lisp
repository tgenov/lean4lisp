;;;; kc/test/run-cases.lisp -- run KC test cases on the two Lisp paths.
;;;;
;;;; Usage: sbcl --script kc/test/run-cases.lisp CASES.tsv OUT.tsv
;;;; Each input line: ID <tab> FILE|FILE.. <tab> FN <tab> ARGS <tab> FUEL [<tab> JSON]
;;;; JSON, if present and not empty, is a file whose line values (calculus.md
;;;; §10 C-14) are one more, last argument.
;;;; Each output line: ID <tab> REFERENCE-RESULT <tab> COMPILED-RESULT
;;;; kc/test/diff.py writes the input and compares the output with the
;;;; Python reference interpreter.

(load (merge-pathnames "../../scripts/sbcl-env.lisp" *load-truename*))
(asdf:load-system "lean4lisp/kc" :verbose nil)

(defun split (string char)
  (loop with start = 0
        for pos = (position char string :start start)
        collect (subseq string start pos)
        while pos do (setf start (1+ pos))))

(let ((in-path (second sb-ext:*posix-argv*)) (out-path (third sb-ext:*posix-argv*)))
  (lean4lisp.kc:kc-call-with-large-stack
   (lambda ()
     (with-open-file (in in-path :external-format :utf-8)
       (with-open-file (out out-path :direction :output :if-exists :supersede :external-format :utf-8)
         (loop for line = (read-line in nil) while line
               do (destructuring-bind (id files fn args fuel &optional json) (split line #\Tab)
                    (let ((paths (split files #\|)) (fuel (parse-integer fuel))
                          (json (and json (plusp (length json)) json)))
                      (format out "~A~C~A~C~A~%" id #\Tab
                              (lean4lisp.kc:kc-run-text paths fn args :fuel fuel :json json) #\Tab
                              (lean4lisp.kc:kc-compiled-run-text paths fn args :fuel fuel :json json))
                      (finish-output out)))))))))
