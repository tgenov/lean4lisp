;;;; test-tcb.lisp -- static checks on the trusted computing base.
;;;;
;;;; These tests read the kernel source and enforce the package rules
;;;; (SOUNDNESS.md §4).  They are cheap, so they run on every test run.

(in-package #:lean4lisp.test)

(defun kernel-files ()
  (directory (asdf:system-relative-pathname "lean4lisp" "src/kernel/*.lisp")))

(defun tcb-files ()
  "The kernel, verdict.lisp, and the export reader (SOUNDNESS.md §2.1)."
  (append (kernel-files)
          (mapcar (lambda (f) (asdf:system-relative-pathname "lean4lisp" f))
                  '("src/shell/verdict.lisp" "src/shell/json.lisp" "src/shell/export.lisp"))))

(defun code-lines (path)
  "Lines of PATH with ;-comments removed (approximate: ignores ; inside strings)."
  (with-open-file (in path :external-format :utf-8)
    (loop for line = (read-line in nil) while line
          collect (let ((p (position #\; line))) (if p (subseq line 0 p) line)))))

(defun file-contains-code-p (path needle)
  (some (lambda (l) (search needle (string-downcase l))) (code-lines path)))

(deftest tcb-no-safety-0 ()
  (dolist (f (tcb-files))
    (check (not (file-contains-code-p f "safety 0")) "~A uses (safety 0)" f)))

(deftest tcb-no-equalp ()
  (dolist (f (tcb-files))
    (check (not (file-contains-code-p f "equalp")) "~A uses EQUALP" f)))

(deftest tcb-no-ignore-errors ()
  (dolist (f (tcb-files))
    (check (not (file-contains-code-p f "ignore-errors")) "~A uses IGNORE-ERRORS" f)))

(deftest tcb-kernel-has-no-handlers ()
  ;; The kernel signals; it never catches.  Only verdict.lisp maps
  ;; conditions to outcomes.
  (dolist (f (kernel-files))
    (check (not (file-contains-code-p f "handler-case")) "~A uses HANDLER-CASE" f)
    (check (not (file-contains-code-p f "handler-bind")) "~A uses HANDLER-BIND" f)))

(deftest tcb-every-rule-has-spec-reference ()
  (let ((rules (list-rules)))
    (check (> (length rules) 10))
    (dolist (r rules)
      (check (and (stringp (rule-info-spec r)) (search "SPEC §" (rule-info-spec r)))
             "rule ~A has no spec reference" (rule-info-name r))
      (check (plusp (length (rule-info-judgment r)))
             "rule ~A has no judgment" (rule-info-name r)))))

(deftest tcb-rule-expansion-is-plain ()
  ;; DEFRULE must expand to destructuring + LET*, with no hidden control flow.
  (let* ((form '(lean4lisp.kernel::defrule demo
                 (:kind :infer :form (pi x A B) :judgment "j" :spec "SPEC §0")
                 :premises ((sort-of A => u))
                 :conclusion u))
         (text (string-downcase (prin1-to-string (macroexpand-1 form)))))
    (check (search "let*" text))
    (dolist (bad '("handler-case" "handler-bind" "ignore-errors" "catch" "throw" "loop"))
      (check (not (search bad text)) "expansion contains ~A" bad))))

(defun spec-tags (ref)
  "All tags such as T-APP or C-PI in a rule's spec reference: maximal runs
of uppercase letters and digits joined by hyphens, with at least one hyphen."
  (let ((tags '()) (i 0) (n (length ref)))
    (flet ((tag-char-p (c) (or (upper-case-p c) (digit-char-p c) (char= c #\-))))
      (loop while (< i n)
            do (if (upper-case-p (char ref i))
                   (let ((j (or (position-if-not #'tag-char-p ref :start i) n)))
                     (let ((tok (string-right-trim "-" (subseq ref i j))))
                       (when (find #\- tok) (push tok tags)))
                     (setf i j))
                   (incf i))))
    (nreverse tags)))

(deftest tcb-spec-tag-extraction ()
  (check (equal (spec-tags "SPEC §6 C-PI, C-LAM") '("C-PI" "C-LAM")))
  (check (equal (spec-tags "SPEC §5.1 R-ZETA-FVAR") '("R-ZETA-FVAR"))))

(deftest tcb-spec-references-exist ()
  ;; Every tag in every rule's SPEC reference occurs in SPECIFICATION.md.
  (let ((spec (uiop:read-file-string
               (asdf:system-relative-pathname "lean4lisp" "SPECIFICATION.md"))))
    (dolist (r (list-rules))
      (let ((tags (spec-tags (rule-info-spec r))))
        (check tags "rule ~A: no tag in ~A" (rule-info-name r) (rule-info-spec r))
        (dolist (tag tags)
          (check (search tag spec) "rule ~A: tag ~A not found in SPECIFICATION.md"
                 (rule-info-name r) tag))))))
