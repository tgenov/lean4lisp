;;;; test-export.lisp -- the export format 3.1.0 reader (src/shell/export.lisp)
;;;; and its verdicts.
;;;;
;;;; Data files are in test/data/export/.  The files in arena/ are unchanged
;;;; copies of static tests of the Lean Kernel Arena (leanprover/lean-kernel-arena
;;;; at e38a7d3: tests/other, tests/bugs, tests/corner-cases).

(in-package #:lean4lisp.test)

;;;; Every fixture is a standalone file with a sidecar NAME.expect that holds
;;;; one word: accept, reject or unknown (the aggregate status that we expect
;;;; now).  The fixtures can be reused by other readers.  Files in malformed/
;;;; are named NAME-L<n>.ndjson, where n is the line of the first error.

(defun export-dir () (asdf:system-relative-pathname "lean4lisp" "test/data/export/"))

(defun export-path (file)
  (namestring (merge-pathnames file (export-dir))))

(defun read-export-file (file)
  (with-open-file (in (export-path file) :external-format :utf-8) (read-export in)))

(defun file-verdicts (file)
  (values (check-input (lambda () (read-export-file file)))))

(defun all-fixtures ()
  "Every .ndjson file under test/data/export/, as a pathname."
  (directory (merge-pathnames "**/*.ndjson" (export-dir))))

(defun fixture-expectation (path)
  "The status in the sidecar .expect file of PATH, or NIL if there is none."
  (let ((expect (make-pathname :type "expect" :defaults path)))
    (when (probe-file expect)
      (let ((word (string-trim '(#\Space #\Newline #\Return) (uiop:read-file-string expect))))
        (cond ((string= word "accept") :accepted)
              ((string= word "reject") :rejected)
              ((string= word "unknown") :unknown)
              (t (error "bad expectation ~S in ~A" word expect)))))))

(defun fixture-line (path)
  "N from a file name NAME-L<n>.ndjson."
  (let* ((name (pathname-name path))
         (pos (search "-L" name :from-end t)))
    (and pos (parse-integer name :start (+ pos 2)))))

(defun verdict-summary (verdicts)
  "A list of (NAME-STRING STATUS CATEGORY), one per verdict."
  (mapcar (lambda (v) (list (and (verdict-name v) (name-to-string (verdict-name v)))
                            (verdict-status v) (verdict-category v)))
          verdicts))

(defun malformed-at-p (verdicts line)
  "True iff VERDICTS is one whole-input REJECTED [malformed] verdict for LINE."
  (and (= (length verdicts) 1)
       (eq (verdict-status (first verdicts)) :rejected)
       (eq (verdict-category (first verdicts)) :malformed)
       (search (format nil "line ~D:" line) (verdict-message (first verdicts)))))

;;; ------------------------------------------------------------------
;;; Expression records

(deftest export-every-expression-kind ()
  (let* ((items (read-export-file "every-kind.ndjson"))
         (types (mapcar #'decl-type items))
         (k (mk-param (nm "k")))
         (one (mk-succ (level-zero)))
         (prop (mk-sort (level-zero)))
         (a-const (mk-const (nm "A") (list one (mk-max (level-zero) one)
                                           (mk-imax one (level-zero)) k))))
    (check (= (length items) 12))
    ;; Name records: str and num components.
    (check (eq (decl-name (first items)) (name-str (name-num (nm "A") 7) "e")))
    (check (equal (decl-level-params (first items)) (list (nm "k"))))
    (destructuring-bind (sort0 sortk bvar const app lam pi let proj nat str mdata) types
      (check (expr-equal sort0 prop))
      (check (expr-equal sortk (mk-sort k)))
      (check (and (bvar-p bvar) (= (bvar-index bvar) 0)))
      (check (expr-equal const a-const))
      (check (expr-equal app (mk-app a-const prop)))
      (check (expr-equal lam (mk-lam (nm "x") prop (mk-bvar 0))))
      (check (eq (binder-info lam) :strict-implicit))
      (check (expr-equal pi (mk-pi (nm "x") prop (mk-bvar 0))))
      (check (eq (binder-info pi) :inst-implicit))
      (check (expr-equal let (mk-let (nm "x") prop prop (mk-bvar 0))))
      (check (and (proj-p proj) (eq (proj-struct-name proj) (nm "Prod"))
                  (= (proj-index proj) 1) (eq (proj-struct proj) const)))
      ;; natVal is exact, far above 2^64.
      (check (and (nat-lit-p nat) (= (nat-lit-value nat) 123456789012345678901234567890)))
      (check (and (str-lit-p str)
                  (string= (str-lit-value str)
                           (map 'string #'code-char '(97 34 92 10 #xE9 #x1F600 47)))))
      ;; mdata is transparent, and sharing is kept: the same index gives the
      ;; same object.
      (check (eq mdata app))
      (check (eq (app-fn app) const)))))

(deftest export-sharing ()
  (let ((items (read-export-file "poly-id.ndjson")))
    ;; axiom p : P  and  theorem t : P  use expression index 8.
    (check (eq (decl-type (third items)) (decl-type (fourth items))))))

(deftest export-natval-exact ()
  ;; natVal is exact at any size.  The rejected natVal strings are fixtures
  ;; in malformed/natval-*.
  (check (equal (mapcar (lambda (d) (nat-lit-value (decl-type d)))
                        (read-export-file "nat-values.ndjson"))
                (list 0 7 (1+ (expt 2 64)) (expt 10 400)))))

;;; ------------------------------------------------------------------
;;; Index tables

(deftest export-sparse-and-out-of-order-indices ()
  ;; Arena other/sparse-name-index and other/level-index-out-of-order.
  (dolist (f '("arena/sparse-name-index.ndjson" "arena/level-index-out-of-order.ndjson"))
    (let ((vs (file-verdicts f)))
      (check (equal (verdict-summary vs) '(("foo" :accepted :ok))) "~A: ~S" f (verdict-summary vs))))
  (let ((items (read-export-file "arena/level-index-out-of-order.ndjson")))
    (check (expr-equal (decl-type (first items)) (mk-sort (level-of-nat 2))))))

(deftest export-expected-outcomes ()
  ;; Every fixture has a sidecar, and the aggregate status matches it.
  (let ((files (all-fixtures)))
    (check (> (length files) 80) "only ~D fixtures found" (length files))
    (dolist (f files)
      (let ((expected (fixture-expectation f)))
        (check expected "~A has no .expect file" f)
        (let* ((vs (values (check-input (lambda ()
                                          (with-open-file (in f :external-format :utf-8)
                                            (read-export in))))))
               (status (aggregate-status vs)))
          (check (eq status expected) "~A: expected ~A, got ~A ~S"
                 (enough-namestring f (export-dir)) expected status (verdict-summary vs))
          (check (notany (lambda (v) (eq (verdict-category v) :internal)) vs)
                 "~A: internal error" f))))))

(deftest export-malformed-fixtures ()
  ;; Each file in malformed/ gives one REJECTED [malformed] verdict for the
  ;; whole file, at the line in its name.  This covers duplicate indices
  ;; (including index 0), undefined indices and uses before definition, bad
  ;; enumerations, missing and extra fields, unknown record kinds, bad
  ;; natVal strings, JSON errors and header errors.
  (let ((files (directory (merge-pathnames "malformed/*.ndjson" (export-dir)))))
    (check (> (length files) 50))
    (dolist (f files)
      (let ((line (fixture-line f)))
        (check line "~A: no -L<n> in the name" f)
        (check (malformed-at-p (file-verdicts f) line) "~A: ~S" (pathname-name f)
               (mapcar #'verdict-message (file-verdicts f))))))
  (check (malformed-at-p (file-verdicts "duplicate-index.ndjson") 4))
  (check (malformed-at-p (file-verdicts "undefined-index.ndjson") 4))
  (check (malformed-at-p (file-verdicts "bad-binder-info.ndjson") 4)))

(deftest export-invalid-utf8 ()
  ;; An invalid byte must not be replaced silently: that could merge names.
  (check (malformed-at-p (file-verdicts "bad-utf8.ndjson") 2)))

(deftest export-header-version ()
  ;; An unsupported version gives one UNKNOWN [unsupported] verdict for the
  ;; whole file, and nothing is checked.
  (dolist (f (cons (export-path "version-3-0-0.ndjson")
                   (directory (merge-pathnames "version/unsupported-*.ndjson" (export-dir)))))
    (let ((vs (file-verdicts f)))
      (check (equal (verdict-summary vs) '((nil :unknown :unsupported))) "~A" f))))

;;; ------------------------------------------------------------------
;;; Declarations and verdicts

(deftest export-axiom-def-theorem-accepted ()
  (let ((vs (file-verdicts "poly-id.ndjson")))
    (check (equal (verdict-summary vs)
                  '(("id" :accepted :ok) ("P" :accepted :ok) ("p" :accepted :ok)
                    ("t" :accepted :ok))))
    (check (eq (aggregate-status vs) :accepted)))
  (let ((vs (file-verdicts "poly-id-bad.ndjson")))
    (check (equal (fourth (verdict-summary vs)) '("t" :rejected :kernel-rule)))
    (check (eq (aggregate-status vs) :rejected))))

(deftest export-unsafe-and-partial-are-unknown ()
  (let ((vs (file-verdicts "unsafe-decls.ndjson")))
    (check (equal (verdict-summary vs)
                  '(("U" :unknown :unsupported) ("q" :rejected :kernel-rule)
                    ("V" :unknown :unsupported) ("W" :unknown :unsupported)
                    ("r" :rejected :kernel-rule)))
           "~S" (verdict-summary vs))
    (check (search "unsafe/partial declarations are outside proof checking"
                   (verdict-message (first vs))))
    ;; V-6: a safe declaration that uses an unsafe or partial constant is
    ;; rejected (arena tutorial/140_falseFromUnsafe, 141_falseFromPartial).
    (check (search "uses the unsafe or partial constant" (verdict-message (second vs))))
    (check (eq (aggregate-status vs) :rejected))))

(deftest export-unsupported-declarations ()
  (let ((vs (file-verdicts "unsupported-decls.ndjson")))
    ;; MyTrue is an unsafe inductive, so it is a pending item.  t and the safe
    ;; opaque O (M-4) use it directly: REJECTED (V-6).  s uses O, which failed
    ;; but is not unsafe: UNKNOWN [dependency] (V-4).
    (check (equal (verdict-summary vs)
                  '(("MyTrue" :unknown :unsupported) ("t" :rejected :kernel-rule)
                    ("O" :rejected :kernel-rule)
                    ("s" :unknown :dependency) ("free" :accepted :ok)))
           "~S" (verdict-summary vs))
    (check (eq (aggregate-status vs) :rejected)))
  (let ((ind (first (read-export-file "unsupported-decls.ndjson"))))
    (check (pending-item-p ind))
    (check (eq (pending-item-kind ind) :inductive))
    (check (equal (mapcar #'name-to-string (pending-item-names ind))
                  '("MyTrue" "MyTrue.intro" "MyTrue.rec")))
    ;; The raw record is kept for a later milestone.
    (let* ((data (pending-item-data ind))
           (rec (first (getf data :recs))))
      (check (= (length (getf data :types)) 1))
      (check (eq (getf (first (getf data :ctors)) :induct) (nm "MyTrue")))
      (check (eq (getf rec :k) t))
      (check (= (getf (first (getf rec :rules)) :nfields) 0)))))

(deftest export-opaque-declarations ()
  ;; M-4: a safe opaque record is a kernel opaque declaration.  An unsafe one
  ;; is a pending item (M-5).
  (let ((vs (file-verdicts "opaque-decls.ndjson")))
    (check (equal (verdict-summary vs)
                  '(("A" :accepted :ok) ("a" :accepted :ok) ("O" :accepted :ok)
                    ("U" :unknown :unsupported)))
           "~S" (verdict-summary vs)))
  (check (eq (decl-kind (third (read-export-file "opaque-decls.ndjson"))) :opaque)))

(deftest export-arena-static-tests ()
  ;; Expected: :accepted, :rejected (we saw the kernel reject it), or
  ;; :not-accepted (an arena reject test that we cannot decide yet).
  (dolist (row '(("arena/sparse-name-index.ndjson" :accepted)
                 ("arena/level-index-out-of-order.ndjson" :accepted)
                 ("arena/pi-closure-context.ndjson" :rejected)
                 ("arena/closure-level-subst.ndjson" :rejected)
                 ("arena/extra-rec.ndjson" :not-accepted)
                 ("arena/orphan-ctor.ndjson" :not-accepted)
                 ("arena/inductive-undeclared-universe.ndjson" :not-accepted)
                 ;; arena outcome "either": we check the let annotation.
                 ("arena/let-value-type-mismatch.ndjson" :rejected)))
    (destructuring-bind (file expected) row
      (let* ((vs (file-verdicts file))
             (status (aggregate-status vs)))
        (check (not (some (lambda (v) (eq (verdict-category v) :internal)) vs)) "~A: internal" file)
        (check (if (eq expected :not-accepted)
                   (not (eq status :accepted))
                   (eq status expected))
               "~A: expected ~A, got ~A" file expected status)))))

;;; ------------------------------------------------------------------
;;; CLI

(deftest export-cli-exit-codes ()
  (flet ((code (path &rest args)
           (let ((out (make-string-output-stream)))
             (apply #'check-file path :stream out args))))
    (check (= 0 (code (export-path "poly-id.ndjson"))))
    (check (= 1 (code (export-path "poly-id-bad.ndjson"))))
    (check (= 1 (code (export-path "duplicate-index.ndjson"))))
    (check (= 1 (code (export-path "bad-utf8.ndjson"))))
    (check (= 2 (code (export-path "version-3-0-0.ndjson"))))
    (check (= 1 (code (export-path "unsupported-decls.ndjson"))))
    (check (= 2 (code (export-path "opaque-decls.ndjson"))))
    (check (= 4 (code (export-path "no-such-file.ndjson"))))
    (check (= 0 (code (export-path "poly-id.ndjson") :format "ndjson")))
    ;; Without --format, only the .ndjson extension selects the reader.
    (check (= 4 (code (export-path "poly-id.ndjson") :format "sexp")))
    (check (= 2 (code (export-path "poly-id.ndjson") :format "json")))))

(deftest export-def-hints-reach-the-kernel ()
  ;; ADR-019: the reader passes the hint of a def to the kernel (only the
  ;; unfolding order reads it).  The fixture has abbrev and regular hints.
  (let* ((items (read-export-file "arena/rec-type-proof-irrel.ndjson"))
         (hints (loop for d in items
                      when (and (decl-p d) (eq (decl-kind d) :definition))
                        collect (decl-hint d))))
    (check (member :abbrev hints))
    (check (some (lambda (h) (and (consp h) (eq (first h) :regular))) hints))))
