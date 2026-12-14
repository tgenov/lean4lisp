;;;; meta/ast.lisp -- KC AST loader, call-graph extractor, and CONTRACT parser.
;;;;
;;;; Uses lean4lisp.kc:kc-load-program directly so there is never a second KC
;;;; parser or desugarer (doc/design/meta.md §1).

(in-package #:lean4lisp.meta)

(defstruct fn-info
  (name "" :type string)
  (file "" :type string)
  (params nil :type list)
  (memo-p nil :type boolean)
  (body nil)
  (callees nil :type list)          ; sorted list of distinct non-self KC global names
  (self-recursive-p nil :type boolean)
  (prims nil :type list)            ; sorted list of primitive names used
  (ctors nil :type list)            ; sorted list of constructor names used
  (contract-pre "" :type string)
  (contract-post "" :type string)
  (contract-rules nil :type list)
  (contract-uses nil :type list))   ; list of declared uses tokens (strings)

(defstruct meta-model
  (program nil)                     ; raw hash-table from kc-load-program
  (functions nil :type hash-table)  ; string name -> fn-info
  (obligations nil :type list)      ; list of obligation structs
  (invariants nil :type list)       ; list of invariant structs
  (contracts nil :type list))       ; list of structured contract overrides

;;; ------------------------------------------------------------------
;;; Core KC AST traversal

(defun kc-ast-walk (node fn)
  "Walk a checked KC core AST node (from kc/ref/interp.lisp) calling FN on
every node."
  (when (consp node)
    (funcall fn node)
    (case (car node)
      ((:int :var) nil)
      ((:con :global :prim)
       (dolist (arg (cddr node)) (kc-ast-walk arg fn)))
      (:lam
       (kc-ast-walk (third node) fn))
      (:call
       (dolist (arg (cdr node)) (kc-ast-walk arg fn)))
      (:let
       (kc-ast-walk (third node) fn)
       (kc-ast-walk (fourth node) fn))
      (:abort
       (kc-ast-walk (second node) fn)
       (kc-ast-walk (third node) fn))
      (:match
       (kc-ast-walk (second node) fn)
       (dolist (cl (cddr node))
         (if (eq (car cl) :default)
             (kc-ast-walk (second cl) fn)
             (kc-ast-walk (third cl) fn)))))))

(defun kc-ast-collect-callees (body &optional self-name)
  "Return (values non-self-callees self-recursive-p prims ctors) for BODY."
  (let ((callees (make-hash-table :test 'equal))
        (prims (make-hash-table :test 'equal))
        (ctors (make-hash-table :test 'equal))
        (self-rec nil))
    (kc-ast-walk
     body
     (lambda (node)
       (case (car node)
         (:global
          (let ((name (symbol-name (second node))))
            (if (and self-name (string= name self-name))
                (setf self-rec t)
                (setf (gethash name callees) t))))
         (:prim
          (setf (gethash (symbol-name (second node)) prims) t))
         (:con
          (setf (gethash (symbol-name (second node)) ctors) t)))))
    (flet ((sorted-keys (ht)
             (let ((out '()))
               (maphash (lambda (k v) (declare (ignore v)) (push k out)) ht)
               (sort out #'string<))))
      (values (sorted-keys callees) self-rec (sorted-keys prims) (sorted-keys ctors)))))

;;; ------------------------------------------------------------------
;;; Source file scanning: function -> file and ;; CONTRACT headers

(defun read-file-lines (path)
  (with-open-file (in path :external-format :utf-8)
    (loop for line = (read-line in nil) while line collect line)))

(defun trim-ws (s)
  (string-trim '(#\Space #\Tab #\Return #\Newline) s))

(defun strip-parens-notes (s)
  "Remove parenthetical annotations such as '(O-ENV-1)' or '(self)' from a
uses: field before splitting on commas."
  (with-output-to-string (out)
    (let ((depth 0))
      (loop for c across s
            do (cond ((char= c #\() (incf depth))
                     ((char= c #\)) (when (> depth 0) (decf depth)))
                     ((zerop depth) (write-char c out)))))))

(defun split-uses-tokens (text)
  "Split a CONTRACT uses: string into a list of KC identifier strings.
Strips parenthetical notes and stops before trailing prose commentary (';' or '. ')."
  (let* ((cleaned (strip-parens-notes text))
         (cut (or (position #\; cleaned)
                  (search ". " cleaned)
                  (length cleaned)))
         (head (subseq cleaned 0 cut))
         (parts '())
         (start 0)
         (n (length head)))
    (loop for i from 0 to n
          when (or (= i n) (char= (char head i) #\,))
            do (let ((tok (trim-ws (subseq head start i))))
                 (when (and (plusp (length tok))
                            (not (string-equal tok "none"))
                            (not (string= tok "-"))
                            (not (string= tok "—")))
                   ;; Take first whitespace-delimited word if trailing prose remains
                   (let* ((sp (position-if (lambda (c) (member c '(#\Space #\Tab))) tok))
                          (ident (string-right-trim '(#\.) (if sp (subseq tok 0 sp) tok))))
                     (when (plusp (length ident))
                       (push ident parts)))))
               (setf start (1+ i)))
    (nreverse parts)))

(defun parse-contract-block (lines)
  "Parse a contiguous list of ';;' comment lines (top-to-bottom) into
(values pre post rules uses)."
  (let ((sections (make-hash-table :test 'equal))
        (current nil))
    (dolist (line lines)
      (let ((body (if (and (>= (length line) 2) (string= (subseq line 0 2) ";;"))
                      (subseq line 2)
                      line)))
        (cond
          ((eql 0 (search "   pre:" body))
           (setf current "pre")
           (push (trim-ws (subseq body 7)) (gethash "pre" sections)))
          ((eql 0 (search "   post:" body))
           (setf current "post")
           (push (trim-ws (subseq body 8)) (gethash "post" sections)))
          ((eql 0 (search "   rule:" body))
           (setf current "rule")
           (push (trim-ws (subseq body 8)) (gethash "rule" sections)))
          ((eql 0 (search "   uses:" body))
           (setf current "uses")
           (push (trim-ws (subseq body 8)) (gethash "uses" sections)))
          ((eql 0 (search " CONTRACT" body))
           (setf current nil))
          ((and current (>= (length body) 4) (string= (subseq body 0 4) "    "))
           (push (trim-ws body) (gethash current sections)))
          (t
           (setf current nil)))))
    (flet ((join-sec (k)
             (let ((ls (nreverse (gethash k sections))))
               (format nil "~{~A~^ ~}" ls))))
      (values (join-sec "pre")
              (join-sec "post")
              (remove-if (lambda (s) (zerop (length s)))
                         (split-uses-tokens (join-sec "rule")))
              (split-uses-tokens (join-sec "uses"))))))

(defun scan-kc-file-metadata (path)
  "Scan a .kc file for top-level define / define-memo headers and their
immediately preceding ';;' CONTRACT comment blocks.
Returns a list of (name file-namestring pre post rules uses)."
  (let ((lines (read-file-lines path))
        (fname (file-namestring path))
        (results '()))
    (loop for line in lines
          for i from 0
          for prefix = (cond ((eql 0 (search "(define (" line)) 9)
                             ((eql 0 (search "(define-memo (" line)) 14))
          when prefix
            do (let* ((end (position-if (lambda (c) (member c '(#\Space #\)))) line :start prefix))
                      (name (subseq line prefix end))
                      (block (nreverse
                              (loop for j downfrom (1- i) to 0
                                    for l = (nth j lines)
                                    while (eql 0 (search ";;" l))
                                    collect l))))
                 (multiple-value-bind (pre post rules uses) (parse-contract-block block)
                   (push (list name fname pre post rules uses) results))))
    (nreverse results)))
