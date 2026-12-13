;;;; meta/theory.lisp -- loader for explicit meta-theory S-expressions
;;;; (meta/theory/*.sexp).

(in-package #:lean4lisp.meta)

(defstruct obligation
  (id "" :type string)
  (status :open :type keyword)     ; :proved, :sketched, :tested, :open
  (proof nil)                      ; relative path string or nil
  (functions nil :type list)       ; list of KC function name strings
  (depends nil :type list)         ; list of obligation ID strings (strict DAG)
  (mutual nil :type list)          ; list of simultaneous-induction peer obligation IDs
  (doc "" :type string))

(defstruct invariant
  (id "" :type string)
  (params nil :type list)
  (doc "" :type string)
  (source "" :type string)
  (pred nil))

(defun sym->str (x)
  "Preserve case for strings; lowercase symbols except uppercase IDs."
  (etypecase x
    (string x)
    (symbol (symbol-name x))))

(defun kc-name-str (x)
  "Convert a symbol or string naming a KC function to its lowercase KC name."
  (etypecase x
    (string x)
    (symbol (string-downcase (symbol-name x)))))

(defun read-sexp-file (path)
  "Read all top-level S-expressions from PATH with *READ-EVAL* disabled."
  (let ((*read-eval* nil)
        (*package* (find-package '#:lean4lisp.meta)))
    (with-open-file (in path :external-format :utf-8)
      (loop for form = (read in nil :eof)
            until (eq form :eof)
            collect form))))

(defun parse-theory-forms (forms)
  "Parse definv, defobligation, and defcontract forms.
Returns (values obligations invariants contracts)."
  (let ((obligations '())
        (invariants '())
        (contracts '()))
    (dolist (form forms)
      (unless (and (consp form) (symbolp (car form)))
        (error "Bad meta-theory form: ~S" form))
      (let ((head (symbol-name (car form))))
        (cond
          ((string-equal head "DEFOBLIGATION")
           (destructuring-bind (id &key (status :open) proof functions depends mutual (doc "")) (cdr form)
             (push (make-obligation
                    :id (sym->str id)
                    :status (if (keywordp status)
                                status
                                (intern (string-upcase (sym->str status)) '#:keyword))
                    :proof proof
                    :functions (mapcar #'kc-name-str functions)
                    :depends (mapcar #'sym->str depends)
                    :mutual (mapcar #'sym->str mutual)
                    :doc doc)
                   obligations)))
          ((string-equal head "DEFINV")
           (destructuring-bind (id &key params (doc "") (source "") pred) (cdr form)
             (push (make-invariant
                    :id (sym->str id)
                    :params (mapcar #'kc-name-str params)
                    :doc doc
                    :source source
                    :pred pred)
                   invariants)))
          ((string-equal head "DEFCONTRACT")
           (push (cdr form) contracts))
          (t
           (error "Unknown meta-theory form head: ~A" head)))))
    (values (nreverse obligations) (nreverse invariants) (nreverse contracts))))

(defun default-theory-files ()
  (let ((dir (asdf:system-relative-pathname "lean4lisp" "meta/theory/")))
    (sort (directory (merge-pathnames "*.sexp" dir))
          #'string< :key #'namestring)))

(defun load-meta-model (&key (kc-paths (lean4lisp:kc-kernel-pathnames))
                             (theory-paths (default-theory-files)))
  "Load the complete Phase 1 meta-model from KC kernel files and
meta/theory/*.sexp files."
  (let ((prog (lean4lisp.kc:kc-load-program kc-paths))
        (fns (make-hash-table :test 'equal))
        (file-meta (make-hash-table :test 'equal)))
    ;; 1. Scan source files for defining file + ;; CONTRACT headers.
    (dolist (p kc-paths)
      (dolist (rec (scan-kc-file-metadata p))
        (setf (gethash (first rec) file-meta) rec)))
    ;; 2. Walk every global function in the checked KC AST.
    (maphash
     (lambda (sym entry)
       (when (and (consp entry) (eq (car entry) :global))
         (let* ((name (symbol-name sym))
                (params (mapcar #'symbol-name (second entry)))
                (body (third entry))
                (memo-p (not (null (fourth entry))))
                (rec (gethash name file-meta)))
           (multiple-value-bind (callees self-rec prims ctors)
               (kc-ast-collect-callees body name)
             (setf (gethash name fns)
                   (make-fn-info
                    :name name
                    :file (if rec (second rec) "")
                    :params params
                    :memo-p memo-p
                    :body body
                    :callees callees
                    :self-recursive-p self-rec
                    :prims prims
                    :ctors ctors
                    :contract-pre (if rec (third rec) "")
                    :contract-post (if rec (fourth rec) "")
                    :contract-rules (if rec (fifth rec) nil)
                    :contract-uses (if rec (sixth rec) nil)))))))
     prog)
    ;; 3. Load explicit meta-theory S-expressions.
    (let ((all-forms (mapcan #'read-sexp-file theory-paths)))
      (multiple-value-bind (obligations invariants contracts)
          (parse-theory-forms all-forms)
        (make-meta-model
         :program prog
         :functions fns
         :obligations obligations
         :invariants invariants
         :contracts contracts)))))
