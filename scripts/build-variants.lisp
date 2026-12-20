;;;; scripts/build-variants.lisp -- Emit standalone KC source files for all
;;;; standard type-theory kernel variants in `meta/variant.lisp` (OP-7).
;;;;
;;;; Usage:
;;;;   sbcl --dynamic-space-size 4096 --script scripts/build-variants.lisp

(load (merge-pathnames "sbcl-env.lisp" *load-truename*))
(handler-case (asdf:load-system "lean4lisp/meta")
  (serious-condition (c)
    (format *error-output* "META BUILD FAILED: ~A~%" c)
    (sb-ext:exit :code 2)))

(let* ((root (uiop:pathname-parent-directory-pathname
              (uiop:pathname-directory-pathname *load-truename*)))
       (out-dir (merge-pathnames "build/variants/" root))
       (model (uiop:symbol-call :lean4lisp.meta :load-meta-model))
       (variants (symbol-value (find-symbol "*STANDARD-VARIANTS*" :lean4lisp.meta))))
  (ensure-directories-exist out-dir)
  (dolist (v variants)
    (let* ((name (uiop:symbol-call :lean4lisp.meta :kernel-variant-name v))
           (src (uiop:symbol-call :lean4lisp.meta :emit-variant-program model v))
           (kc-path (merge-pathnames (format nil "~A.kc" name) out-dir)))
      ;; Statically check emitted KC source before writing.
      (uiop:with-temporary-file (:pathname tmp :type "kc" :stream ts)
        (write-string src ts)
        (finish-output ts)
        (uiop:symbol-call :lean4lisp.kc :kc-load-program (list (namestring tmp))))
      (if (and (probe-file kc-path)
               (string= (uiop:read-file-string kc-path :external-format :utf-8) src))
          (format t "[build-variants] up-to-date ~A (~D chars)~%" (namestring kc-path) (length src))
          (progn
            (with-open-file (out kc-path :direction :output :if-exists :supersede
                                 :external-format :utf-8)
              (write-string src out))
            (format t "[build-variants] wrote ~A (~D chars)~%" (namestring kc-path) (length src)))))))
