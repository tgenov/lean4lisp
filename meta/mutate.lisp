;;;; meta/mutate.lisp -- AST-level soundness mutator for KC programs.
;;;;
;;;; Systematically mutates a KC function's checked core AST to generate
;;;; single-site semantic mutants (dropped guards, flipped branches, flipped
;;;; integer comparisons/arithmetic) and emits standalone KC source for testing.

(in-package #:lean4lisp.meta)

(defstruct kc-mutant
  (id "" :type string)
  (fn-name "" :type string)
  (kind :unknown :type keyword)     ; :guard-drop, :branch-swap, :prim-flip
  (description "" :type string)
  (mutated-body nil))

(defun abort-node-p (node)
  (and (consp node) (eq (car node) :abort)))

(defun bool-match-clauses (node)
  "If NODE is a 2-branch boolean match on True/False, return (values true-body false-body)."
  (when (and (consp node) (eq (car node) :match) (= (length (cddr node)) 2))
    (let ((c1 (first (cddr node)))
          (c2 (second (cddr node))))
      (when (and (consp c1) (consp c2)
                 (symbolp (first c1)) (symbolp (first c2))
                 (not (eq (first c1) :default))
                 (not (eq (first c2) :default)))
        (let ((n1 (symbol-name (first c1)))
              (n2 (symbol-name (first c2))))
          (cond ((and (string= n1 "True") (string= n2 "False"))
                 (values (third c1) (third c2)))
                ((and (string= n1 "False") (string= n2 "True"))
                 (values (third c2) (third c1)))))))))

(defun node-mutations (node)
  "Return a list of (kind description replacement-node) for a single AST NODE."
  (let ((muts '()))
    ;; 1. Boolean match mutations (if/and/or/cond desugar to True/False match)
    (multiple-value-bind (t-body f-body) (bool-match-clauses node)
      (when t-body
        (cond
          ((abort-node-p f-body)
           (push (list :guard-drop "drop False-branch abort guard (always take True branch)" t-body) muts))
          ((abort-node-p t-body)
           (push (list :guard-drop "drop True-branch abort guard (always take False branch)" f-body) muts))
          (t
           (let ((true-sym (lean4lisp.kc:kc-sym "True"))
                 (false-sym (lean4lisp.kc:kc-sym "False")))
             (push (list :branch-swap "swap True/False match branches"
                         (list :match (second node)
                               (list true-sym nil f-body)
                               (list false-sym nil t-body)))
                   muts))))))
    ;; 2. Primitive comparison / arithmetic flips
    (when (and (consp node) (eq (car node) :prim))
      (let* ((pname (symbol-name (second node)))
             (flip (cond ((string= pname "=") "<")
                         ((string= pname "<") "=")
                         ((string= pname "+") "-")
                         ((string= pname "-") "+"))))
        (when flip
          (push (list :prim-flip
                      (format nil "flip primitive ~A -> ~A" pname flip)
                      (list* :prim (lean4lisp.kc:kc-sym flip) (cddr node)))
                muts))))
    (nreverse muts)))

(defun replace-at-path (node path replacement)
  "Return a copy of AST NODE with the subnode at PATH (list of child indices)
replaced by REPLACEMENT."
  (if (null path)
      replacement
      (let ((idx (car path))
            (rest (cdr path)))
        (case (car node)
          ((:con :global :prim)
           (list* (car node) (second node)
                  (loop for arg in (cddr node)
                        for i from 0
                        collect (if (= i idx) (replace-at-path arg rest replacement) arg))))
          (:lam
           (list :lam (second node) (replace-at-path (third node) rest replacement)))
          (:call
           (list* :call
                  (loop for arg in (cdr node)
                        for i from 0
                        collect (if (= i idx) (replace-at-path arg rest replacement) arg))))
          (:let
           (if (= idx 0)
               (list :let (second node) (replace-at-path (third node) rest replacement) (fourth node))
               (list :let (second node) (third node) (replace-at-path (fourth node) rest replacement))))
          (:abort
           (if (= idx 0)
               (list :abort (replace-at-path (second node) rest replacement) (third node))
               (list :abort (second node) (replace-at-path (third node) rest replacement))))
          (:match
           (if (= idx 0)
               (list* :match (replace-at-path (second node) rest replacement) (cddr node))
               (list* :match (second node)
                      (loop for cl in (cddr node)
                            for i from 1
                            collect (if (= i idx)
                                        (if (eq (car cl) :default)
                                            (list :default (replace-at-path (second cl) rest replacement))
                                            (list (first cl) (second cl)
                                                  (replace-at-path (third cl) rest replacement)))
                                        cl)))))
          (t node)))))

(defun collect-mutation-sites (node &optional (path '()))
  "Return a list of (path kind description replacement) for all mutation sites in NODE."
  (let ((sites '()))
    (dolist (m (node-mutations node))
      (push (cons (reverse path) m) sites))
    (when (consp node)
      (case (car node)
        ((:con :global :prim)
         (loop for arg in (cddr node) for i from 0
               do (setf sites (nconc (nreverse (collect-mutation-sites arg (cons i path))) sites))))
        (:lam
         (setf sites (nconc (nreverse (collect-mutation-sites (third node) (cons 0 path))) sites)))
        (:call
         (loop for arg in (cdr node) for i from 0
               do (setf sites (nconc (nreverse (collect-mutation-sites arg (cons i path))) sites))))
        (:let
         (setf sites (nconc (nreverse (collect-mutation-sites (third node) (cons 0 path))) sites))
         (setf sites (nconc (nreverse (collect-mutation-sites (fourth node) (cons 1 path))) sites)))
        (:abort
         (setf sites (nconc (nreverse (collect-mutation-sites (second node) (cons 0 path))) sites))
         (setf sites (nconc (nreverse (collect-mutation-sites (third node) (cons 1 path))) sites)))
        (:match
         (setf sites (nconc (nreverse (collect-mutation-sites (second node) (cons 0 path))) sites))
         (loop for cl in (cddr node) for i from 1
               for body = (if (eq (car cl) :default) (second cl) (third cl))
               do (setf sites (nconc (nreverse (collect-mutation-sites body (cons i path))) sites))))))
    (nreverse sites)))

(defun generate-ast-mutants (model fn-names)
  "Generate all single-site AST mutants for FN-NAMES (a string or list of strings)
in MODEL.  Returns a list of KC-MUTANT structs."
  (let ((names (if (listp fn-names) fn-names (list fn-names)))
        (fns (meta-model-functions model))
        (mutants '())
        (seq 0))
    (dolist (name names)
      (let ((info (gethash name fns)))
        (unless info (error "generate-ast-mutants: unknown KC function ~A" name))
        (let ((body (fn-info-body info)))
          (dolist (site (collect-mutation-sites body))
            (destructuring-bind (path kind desc repl) site
              (incf seq)
              (push (make-kc-mutant
                     :id (format nil "M-~A-~D" name seq)
                     :fn-name name
                     :kind kind
                     :description desc
                     :mutated-body (replace-at-path body path repl))
                    mutants))))))
    (nreverse mutants)))

(defun emit-mutant-program (model mutant &key (kc-paths (lean4lisp:kc-kernel-pathnames)))
  "Emit a complete standalone KC source string with MUTANT applied."
  (let ((overrides (make-hash-table :test 'equal)))
    (setf (gethash (kc-mutant-fn-name mutant) overrides)
          (kc-mutant-mutated-body mutant))
    (kc-program->source model :kc-paths kc-paths :body-overrides overrides)))

(defun test-mutant (model mutant oracle-fn &key (kc-paths (lean4lisp:kc-kernel-pathnames)))
  "Write MUTANT to a temporary .kc file, call (FUNCALL ORACLE-FN pathname),
and return :KILLED if ORACLE-FN returns NIL (or signals an error), else :SURVIVED."
  (let ((src (emit-mutant-program model mutant :kc-paths kc-paths)))
    (uiop:with-temporary-file (:pathname path :type "kc" :stream out)
      (write-string src out)
      (finish-output out)
      (handler-case
          (if (funcall oracle-fn (namestring path)) :survived :killed)
        (error () :killed)))))
