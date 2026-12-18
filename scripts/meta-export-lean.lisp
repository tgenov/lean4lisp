;;;; scripts/meta-export-lean.lisp -- export KC semantics, kernel/*.kc AST,
;;;; and obligations to a Lean 4 file.
;;;;
;;;; Usage:
;;;;   sbcl --script scripts/meta-export-lean.lisp --kc-base OUTPUT.lean
;;;;   sbcl --script scripts/meta-export-lean.lisp [--import-base] [--namespace NS] [OUTPUT.lean] [file1.kc ...]
;;;; Default output: build/KCModel.lean (all kernel/*.kc files).

(load (merge-pathnames "sbcl-env.lisp" *load-truename*))
(handler-case (asdf:load-system "lean4lisp/meta")
  (serious-condition (c)
    (format t "META BUILD FAILED: ~A~%" c)
    (sb-ext:exit :code 2)))

(let ((args (rest sb-ext:*posix-argv*))
      (kc-base-only nil)
      (import-base nil)
      (defs-only nil)
      (import-defs nil)
      (namespace "Lean4Lisp.Kernel")
      (positional '()))
  (loop while args
        for a = (pop args)
        do (cond ((string= a "--kc-base")
                  (setf kc-base-only t))
                 ((string= a "--import-base")
                  (setf import-base t))
                 ((string= a "--defs-only")
                  (setf defs-only t))
                 ((string= a "--import-defs")
                  (setf import-defs t))
                 ((string= a "--namespace")
                  (setf namespace (pop args)))
                 (t (push a positional))))
  (setf positional (nreverse positional))
  (let* ((out-path (or (first positional)
                       (if kc-base-only "build/KCBase.lean" "build/KCModel.lean")))
         (files (rest positional)))
    (ensure-directories-exist out-path)
    (if kc-base-only
        (progn
          (with-open-file (out out-path :direction :output :if-exists :supersede
                                        :external-format :utf-8)
            (uiop:symbol-call :lean4lisp.meta :export-kc-base->lean :stream out))
          (format t "wrote ~A (KCBase)~%" out-path))
        (let* ((model (uiop:symbol-call :lean4lisp.meta :load-meta-model))
               (prefix "Lean4Lisp.Kernel.")
               (ob-ns (if (and (> (length namespace) (length prefix))
                               (string= namespace prefix :end1 (length prefix)))
                          (concatenate 'string "Lean4Lisp.Obligations."
                                       (subseq namespace (length prefix)))
                          "Lean4Lisp.Obligations")))
          (with-open-file (out out-path :direction :output :if-exists :supersede
                                        :external-format :utf-8)
            (uiop:symbol-call :lean4lisp.meta :export-model->lean model
                              :files files :stream out
                              :import-base import-base
                              :defs-only defs-only
                              :import-defs import-defs
                              :namespace namespace
                              :ob-namespace ob-ns))
          (format t "wrote ~A~@[ (ns: ~A)~]~@[ (files: ~{~A~^, ~})~]~%"
                  out-path namespace files))))
  (sb-ext:exit :code 0))
