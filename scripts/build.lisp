;;;; scripts/build.lisp -- compile a system and print only the first error.
;;;; Usage: sbcl --script scripts/build.lisp SYSTEM
(load (merge-pathnames "sbcl-env.lisp" *load-truename*))
(let ((system (or (second sb-ext:*posix-argv*) "lean4lisp")))
  (handler-case
      (handler-bind ((warning (lambda (w)
                                (unless (typep w 'style-warning)
                                  (format t "WARNING: ~A~%" w)))))
        (asdf:load-system system :force t)
        (format t "BUILD OK: ~A~%" system))
    (serious-condition (c)
      (format t "BUILD FAILED: ~A~%" c)
      (sb-ext:exit :code 1))))
