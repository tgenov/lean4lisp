;;;; scripts/meta-export-lean.lisp -- export KC semantics, kernel/*.kc AST,
;;;; and obligations to a Lean 4 file.
;;;;
;;;; Usage:
;;;;   sbcl --script scripts/meta-export-lean.lisp [OUTPUT.lean] [file1.kc ...]
;;;; Default output: build/KCModel.lean (all kernel/*.kc files).

(load (merge-pathnames "sbcl-env.lisp" *load-truename*))
(handler-case (asdf:load-system "lean4lisp/meta")
  (serious-condition (c)
    (format t "META BUILD FAILED: ~A~%" c)
    (sb-ext:exit :code 2)))

(let* ((args (rest sb-ext:*posix-argv*))
       (out-path (or (first args) "build/KCModel.lean"))
       (files (rest args))
       (model (uiop:symbol-call :lean4lisp.meta :load-meta-model)))
  (ensure-directories-exist out-path)
  (with-open-file (out out-path :direction :output :if-exists :supersede
                                :external-format :utf-8)
    (uiop:symbol-call :lean4lisp.meta :export-model->lean model
                      :files files :stream out))
  (format t "wrote ~A~@[ (files: ~{~A~^, ~})~]~%" out-path files)
  (sb-ext:exit :code 0))
