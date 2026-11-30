;;;; scripts/sbcl-env.lisp -- load ASDF and register this checkout.
;;;; Run SBCL with --no-userinit --no-sysinit so that no local configuration
;;;; (for example Quicklisp) becomes a hidden dependency.
(require :asdf)
(asdf:initialize-source-registry
 `(:source-registry (:directory ,(uiop:pathname-directory-pathname
                                  (or *load-truename* *default-pathname-defaults*)))
                    :ignore-inherited-configuration))
(push (uiop:pathname-parent-directory-pathname
       (uiop:pathname-directory-pathname *load-truename*))
      asdf:*central-registry*)
