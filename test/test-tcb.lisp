;;;; test-tcb.lisp -- static checks on the trusted computing base.
;;;;
;;;; These tests read the kernel source and enforce the package rules
;;;; (SOUNDNESS.md §4).  They are cheap, so they run on every test run.

(in-package #:lean4lisp.test)

(defun kernel-files ()
  (directory (asdf:system-relative-pathname "lean4lisp" "src/kernel/*.lisp")))

(defun tcb-files ()
  "The kernel, verdict.lisp, the export reader (SOUNDNESS.md §2.1), and the
KC input translation (SOUNDNESS.md §2.4)."
  (append (kernel-files)
          (mapcar (lambda (f) (asdf:system-relative-pathname "lean4lisp" f))
                  '("src/shell/verdict.lisp" "src/shell/json.lisp" "src/shell/export.lisp"
                    "src/shell/kc-driver.lisp" "src/shell/kc-bridge.lisp"))))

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

;;; ------------------------------------------------------------------
;;; KC kernel (kernel/*.kc): every function has a contract (CORRECTNESS.md §3)

(defun kc-kernel-files ()
  (mapcar (lambda (f) (asdf:system-relative-pathname "lean4lisp" (format nil "kernel/~A.kc" f)))
          *kc-kernel-files*))

(defun file-lines (path)
  (with-open-file (in path :external-format :utf-8)
    (loop for line = (read-line in nil) while line collect line)))

(defun kc-defined-functions (lines)
  "For each top-level (define (g ...) or (define-memo (g ...) line: g and
the contiguous block of ';;' comment lines just above it."
  (loop for (line . rest) on lines
        for i from 0
        for prefix = (cond ((eql 0 (search "(define (" line)) 9)
                           ((eql 0 (search "(define-memo (" line)) 14))
        when prefix
          collect (let* ((end (position-if (lambda (c) (member c '(#\Space #\)))) line :start prefix))
                         (block (loop for j downfrom (1- i) to 0
                                      for l = (nth j lines)
                                      while (eql 0 (search ";;" l)) collect l)))
                    (list (subseq line prefix end) block))))

(deftest tcb-kc-every-function-has-contract ()
  ;; Each KC kernel function has a CONTRACT block with pre, post, rule and
  ;; uses lines (CORRECTNESS.md §3).
  (let ((count 0))
    (dolist (f (kc-kernel-files))
      (dolist (d (kc-defined-functions (file-lines f)))
        (incf count)
        (destructuring-bind (name block) d
          (check (some (lambda (l) (string= l (format nil ";; CONTRACT  ~A" name))) block)
                 "~A: ~A has no CONTRACT header" (file-namestring f) name)
          (dolist (key '(";;   pre:" ";;   post:" ";;   rule:" ";;   uses:"))
            (check (some (lambda (l) (eql 0 (search key l))) block)
                   "~A: the contract of ~A has no ~A line" (file-namestring f) name key)))))
    (check (> count 100) "only ~D KC kernel functions found" count)))

(deftest tcb-kc-contract-rule-tags-exist ()
  ;; Every tag in a 'rule:' line of a contract occurs in SPECIFICATION.md,
  ;; CORRECTNESS.md, SOUNDNESS.md or kernel/encoding.md.
  (let ((docs (apply #'concatenate 'string
                     (mapcar (lambda (f) (uiop:read-file-string
                                          (asdf:system-relative-pathname "lean4lisp" f)))
                             '("SPECIFICATION.md" "CORRECTNESS.md" "SOUNDNESS.md" "kernel/encoding.md"))))
        (tags 0))
    (dolist (f (kc-kernel-files))
      (dolist (l (file-lines f))
        (when (eql 0 (search ";;   rule:" l))
          (dolist (tag (spec-tags l))
            (incf tags)
            (check (search tag docs) "~A: rule tag ~A is not defined in the documents"
                   (file-namestring f) tag)))))
    (check (> tags 40) "only ~D rule tags found" tags)))

(deftest tcb-kc-reference-interpreter-size ()
  ;; calculus.md §7: each reference interpreter has at most 460 lines,
  ;; comments included, without its JSON step (part i, C-14, and its two
  ;; marker lines); its strategy part (S-1, S-2) has at most 50 lines and its
  ;; JSON step at most 90 lines between their start and end marker lines.
  ;; The header of each file states the measured counts; they must be correct.
  (flet ((between (lines start end)
           (let ((a (position-if (lambda (l) (search start l)) lines))
                 (b (position-if (lambda (l) (search end l)) lines)))
             (and a b (- b a 1)))))
    (dolist (f '("kc/ref/interp.lisp" "kc/ref/interp.py"))
      (let* ((lines (file-lines (asdf:system-relative-pathname "lean4lisp" f)))
             (strategy (between lines "Strategies S-1 and S-2 (documented in the header): start"
                                "Strategies S-1 and S-2: end"))
             (json (between lines "---- (i) JSON step, C-14" "---- (i) JSON step: end"))
             (claim (format nil "this file has ~D lines; part (g) has ~D lines; part (i) has ~D lines"
                            (length lines) strategy json)))
        (check (and json (<= 0 json 90)) "~A: JSON step has ~A lines (at most 90)" f json)
        (check (and json (<= (- (length lines) json 2) 460))
               "~A has ~D lines without the JSON step (at most 460)" f (- (length lines) (or json 0) 2))
        (check (and strategy (<= 0 strategy 50)) "~A: strategy part has ~A lines (at most 50)" f strategy)
        (check (some (lambda (l) (search claim l)) lines)
               "~A: the header does not say ~S" f claim)))))

;;; ------------------------------------------------------------------
;;; Declarative type theory (meta/proofs/DeclTT.lean): every judgment
;;; constructor has a SPEC §… TAG annotation (SOUNDNESS.md R-DECLTT-1).

(defun decltt-judgment-constructors (path)
  "Return a list of (judgment ctor spec-line-or-nil) for every constructor of
DeclHasType, DeclReduces, and DeclDefEq in meta/proofs/DeclTT.lean."
  (let ((current-judgment nil)
        (last-spec nil)
        (out '()))
    (dolist (line (file-lines path))
      (let ((trimmed (string-left-trim '(#\Space #\Tab) line)))
        (cond
          ((some (lambda (j) (eql 0 (search (format nil "inductive ~A " j) trimmed)))
                 '("DeclHasType" "DeclReduces" "DeclDefEq"))
           (setf current-judgment (subseq trimmed 10 (position #\Space trimmed :start 10))
                 last-spec nil))
          ((and current-judgment
                (or (string= trimmed "end")
                    (and (eql 0 (search "inductive " trimmed))
                         (not (some (lambda (j) (eql 0 (search (format nil "inductive ~A " j) trimmed)))
                                    '("DeclHasType" "DeclReduces" "DeclDefEq"))))))
           (setf current-judgment nil last-spec nil))
          ((and current-judgment (eql 0 (search "-- SPEC " trimmed)))
           (setf last-spec (string-trim '(#\Space #\Tab) (subseq trimmed 3))))
          ((and current-judgment (eql 0 (search "| " trimmed)))
           (let* ((rest (subseq trimmed 2))
                  (end (or (position-if (lambda (c) (member c '(#\Space #\Tab #\: #\{ #\())) rest)
                           (length rest)))
                  (ctor (subseq rest 0 end)))
             (push (list current-judgment ctor last-spec) out)
             (setf last-spec nil))))))
    (nreverse out)))

(deftest tcb-decltt-spec-tags-exist ()
  ;; Every constructor of DeclHasType, DeclReduces, and DeclDefEq has a
  ;; `-- SPEC §... TAG` annotation, and every tag occurs in SPECIFICATION.md
  ;; or CORRECTNESS.md (same discipline as DEFRULE and kernel/*.kc).
  (let* ((path (asdf:system-relative-pathname "lean4lisp" "meta/proofs/DeclTT.lean"))
         (entries (decltt-judgment-constructors path))
         (docs (concatenate 'string
                            (uiop:read-file-string
                             (asdf:system-relative-pathname "lean4lisp" "SPECIFICATION.md"))
                            (uiop:read-file-string
                             (asdf:system-relative-pathname "lean4lisp" "CORRECTNESS.md")))))
    (check (>= (length entries) 40) "only ~D DeclTT constructors found" (length entries))
    (dolist (e entries)
      (destructuring-bind (j ctor spec) e
        (check (and (stringp spec) (search "SPEC §" spec))
               "DeclTT.~A.~A has no `-- SPEC §...` annotation" j ctor)
        (when (stringp spec)
          (let ((tags (spec-tags spec)))
            (check tags "DeclTT.~A.~A: no rule tag in ~S" j ctor spec)
            (dolist (tag tags)
              (check (search tag docs)
                     "DeclTT.~A.~A: tag ~A not found in SPECIFICATION.md / CORRECTNESS.md"
                     j ctor tag))))))))
