;;;; input.lisp -- the kinds of kernel input, and the one entry point that
;;;; adds an input item to the environment.
;;;;
;;;; An input item is a DECL (decl.lisp), an INDUCTIVE-DECL (inductive.lisp)
;;;; or a QUOT-DECL (quot.lisp).  verdict.lisp uses only the functions below, so that one
;;;; code path (ADD-INPUT) produces every ACCEPTED verdict (V-1).

(in-package #:lean4lisp.kernel)

(defun input-item-p (x) (or (decl-p x) (inductive-decl-p x) (quot-decl-p x)))

(defun input-name (item)
  "The name that the verdict for ITEM reports."
  (etypecase item
    (decl (decl-name item))
    (inductive-decl (ind-type-spec-name (first (inductive-decl-types item))))
    (quot-decl (quot-decl-name item))))

(defun input-names (item)
  "Every name that ITEM declares (or claims to declare)."
  (etypecase item
    (decl (list (decl-name item)))
    (inductive-decl (inductive-decl-names item))
    (quot-decl (list (quot-decl-name item)))))

(defun input-constants (item)
  "The names of the constants that the expressions of ITEM use, including the
constants that its literals abbreviate (EXPR-DEPENDENCIES, literal.lisp)."
  (etypecase item
    (decl (let ((acc (expr-dependencies (decl-type item))))
            (when (decl-value item)
              (dolist (c (expr-dependencies (decl-value item))) (pushnew c acc :test #'eq)))
            acc))
    (inductive-decl (inductive-decl-constants item))
    (quot-decl (expr-dependencies (quot-decl-type item)))))

(defun add-input (env item &key (fuel +default-fuel+))
  "Check ITEM and add its constants to ENV.  Return the CONSTANT-INFO that
the verdict reports (its axiom set is the axiom set of the item)."
  (etypecase item
    (decl (add-declaration env item :fuel fuel))
    (inductive-decl (add-inductive env item :fuel fuel))
    (quot-decl (add-quot env item :fuel fuel))))
