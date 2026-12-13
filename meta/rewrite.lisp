;;;; meta/rewrite.lisp -- generic KC core AST rewriter and KC source printer.
;;;;
;;;; Operates on the checked core AST produced by lean4lisp.kc:kc-load-program
;;;; and prints transformed programs back to pure KC syntax so they can be run
;;;; on any KC engine (reference CL, compiled SBCL, or Python reference).

(in-package #:lean4lisp.meta)

;;; ------------------------------------------------------------------
;;; Generic bottom-up AST rewriter

(defun kc-ast-map (fn node)
  "Bottom-up functional rewrite of a checked KC core AST NODE.
First rewrites all child expressions, then calls (FUNCALL FN rebuilt-node)."
  (if (not (consp node))
      node
      (let ((rebuilt
              (case (car node)
                ((:int :var) node)
                ((:con :global :prim)
                 (list* (car node) (second node)
                        (mapcar (lambda (a) (kc-ast-map fn a)) (cddr node))))
                (:lam
                 (list :lam (second node) (kc-ast-map fn (third node))))
                (:call
                 (list* :call (mapcar (lambda (a) (kc-ast-map fn a)) (cdr node))))
                (:let
                 (list :let (second node)
                       (kc-ast-map fn (third node))
                       (kc-ast-map fn (fourth node))))
                (:abort
                 (list :abort
                       (kc-ast-map fn (second node))
                       (kc-ast-map fn (third node))))
                (:match
                 (list* :match
                        (kc-ast-map fn (second node))
                        (mapcar (lambda (cl)
                                  (if (eq (car cl) :default)
                                      (list :default (kc-ast-map fn (second cl)))
                                      (list (first cl) (second cl)
                                            (kc-ast-map fn (third cl)))))
                                (cddr node))))
                (t node))))
        (funcall fn rebuilt))))

;;; ------------------------------------------------------------------
;;; KC core AST -> pure KC source text

(defun kc-ast->source (node &optional stream)
  "Write checked KC core AST NODE as valid KC source text to STREAM
(or return a string if STREAM is NIL)."
  (if (null stream)
      (with-output-to-string (out) (kc-ast->source node out))
      (ecase (car node)
        (:int (format stream "~D" (second node)))
        (:var (write-string (symbol-name (second node)) stream))
        ((:con :global :prim)
         (write-char #\( stream)
         (write-string (symbol-name (second node)) stream)
         (dolist (arg (cddr node))
           (write-char #\Space stream)
           (kc-ast->source arg stream))
         (write-char #\) stream))
        (:lam
         (write-string "(lambda (" stream)
         (loop for (x . rest) on (second node)
               do (write-string (symbol-name x) stream)
                  (when rest (write-char #\Space stream)))
         (write-string ") " stream)
         (kc-ast->source (third node) stream)
         (write-char #\) stream))
        (:call
         (write-string "(call" stream)
         (dolist (arg (cdr node))
           (write-char #\Space stream)
           (kc-ast->source arg stream))
         (write-char #\) stream))
        (:let
         (write-string "(let " stream)
         (write-string (symbol-name (second node)) stream)
         (write-char #\Space stream)
         (kc-ast->source (third node) stream)
         (write-char #\Space stream)
         (kc-ast->source (fourth node) stream)
         (write-char #\) stream))
        (:abort
         (write-string "(abort " stream)
         (kc-ast->source (second node) stream)
         (write-char #\Space stream)
         (kc-ast->source (third node) stream)
         (write-char #\) stream))
        (:match
         (write-string "(match " stream)
         (kc-ast->source (second node) stream)
         (dolist (cl (cddr node))
           (write-string " (" stream)
           (if (eq (car cl) :default)
               (progn
                 (write-string "_ " stream)
                 (kc-ast->source (second cl) stream))
               (progn
                 (write-char #\( stream)
                 (write-string (symbol-name (first cl)) stream)
                 (dolist (x (second cl))
                   (write-char #\Space stream)
                   (write-string (symbol-name x) stream))
                 (write-string ") " stream)
                 (kc-ast->source (third cl) stream)))
           (write-char #\) stream))
         (write-char #\) stream)))))

;;; ------------------------------------------------------------------
;;; Extracting (data ...) declarations & emitting full KC programs

(defun read-data-decls (kc-paths)
  "Read all top-level (data ...) forms from KC-PATHS using the KC reader.
Returns a list of strings, each a valid KC (data ...) declaration."
  (let ((decls '()))
    (dolist (p kc-paths)
      (dolist (form (lean4lisp.kc::read-file p))
        (when (and (consp form)
                   (symbolp (car form))
                   (string= (symbol-name (car form)) "data"))
          (push (with-output-to-string (out)
                  (write-string "(data " out)
                  (write-string (symbol-name (second form)) out)
                  (dolist (c (cddr form))
                    (write-string " (" out)
                    (loop for (s . rest) on c
                          do (write-string (symbol-name s) out)
                             (when rest (write-char #\Space out)))
                    (write-char #\) out))
                  (write-char #\) out))
                decls))))
    (nreverse decls)))

(defun kc-program->source (model &key (kc-paths (lean4lisp:kc-kernel-pathnames))
                                      extra-data
                                      body-overrides)
  "Emit a complete, standalone KC program string from MODEL.
EXTRA-DATA is an optional list of raw '(data ...)' strings.
BODY-OVERRIDES is an optional hash-table (string name -> core AST) replacing
the bodies of selected functions."
  (let ((data-decls (read-data-decls kc-paths))
        (fns (meta-model-functions model))
        (names '()))
    (maphash (lambda (k v) (declare (ignore v)) (push k names)) fns)
    (setf names (sort names #'string<))
    (with-output-to-string (out)
      (format out "; Generated by lean4lisp/meta (UNTRUSTED)~%")
      (dolist (d data-decls)
        (write-string d out)
        (terpri out))
      (dolist (d extra-data)
        (write-string d out)
        (terpri out))
      (terpri out)
      (dolist (name names)
        (let* ((info (gethash name fns))
               (body (or (and body-overrides (gethash name body-overrides))
                         (fn-info-body info))))
          (format out "(~A (~A~{ ~A~}) "
                  (if (fn-info-memo-p info) "define-memo" "define")
                  name
                  (fn-info-params info))
          (kc-ast->source body out)
          (write-line ")" out))))))
