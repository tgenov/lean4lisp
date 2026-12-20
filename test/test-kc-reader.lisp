;;;; test-kc-reader.lisp -- the KC export reader (kernel/export.kc), its JSON
;;;; step (calculus.md §10 C-14) and the driver (kc-read-export,
;;;; ARCHITECTURE.md ADR-024).
;;;;
;;;; The CL reader (src/shell/export.lisp) with the bridge
;;;; (src/shell/kc-bridge.lisp) is the differential oracle: on every input
;;;; both readers must give the same outcome (items, malformed or
;;;; unsupported), and the same items: the same KC declaration value
;;;; (kc-equal), the same reported name, the same declared names in the same
;;;; order, the same set of used constants, and the same pending items.

(in-package #:lean4lisp.test)

(defun octets-of (text)
  (sb-ext:string-to-octets text :external-format :utf-8))

(defun names-key (names) (mapcar #'name-to-string names))
(defun names-set (names) (cl:sort (remove-duplicates (names-key names) :test #'string=) #'string<))

(defun reader-item-key (item &optional memo)
  "A comparable view of one input item of either reader."
  (cond ((pending-item-p item)
         (list :pending (names-key (pending-item-names item)) (pending-item-unsafe item)))
        ((kc-item-p item)
         (list :check (kc-item-value item) (name-to-string (kc-item-name item))
               (names-key (kc-item-names item)) (names-set (kc-item-constants item))))
        (t (list :check (lean4lisp::kc-encode-decl item (or memo (make-hash-table :test 'eq)))
                 (name-to-string (input-name item))
                 (names-key (input-names item)) (names-set (input-constants item))))))

(defun message-line (c)
  "N from the text \"line N:\" in the message of the condition C, or NIL."
  (let* ((text (princ-to-string c)) (p (search "line " text)))
    (and p (parse-integer text :start (+ p 5) :junk-allowed t))))

(defun reader-outcome (thunk)
  "(:ok keys) or (:malformed line) / (:unsupported) / (:resource) / (:internal msg)."
  (handler-case (let ((memo (make-hash-table :test 'eq)))
                  (list :ok (mapcar (lambda (it) (reader-item-key it memo)) (funcall thunk))))
    (malformed-input (c) (list :malformed (message-line c)))
    (unsupported-construct () (list :unsupported))
    (resource-exhausted () (list :resource))
    (kernel-invariant-violation (c) (list :internal (princ-to-string c)))))

(defun cl-reader-outcome (octets) (reader-outcome (lambda () (read-export-octets octets))))
(defun kc-reader-outcome (octets engine) (reader-outcome (lambda () (kc-read-export octets engine))))

(defun outcomes-agree-p (a b)
  (and (eq (first a) (first b))
       (or (not (eq (first a) :malformed)) (eql (second a) (second b)))
       (or (not (eq (first a) :ok))
           (and (= (length (second a)) (length (second b)))
                (every (lambda (x y)
                         (and (eq (first x) (first y))
                              (if (eq (first x) :pending)
                                  (equal (rest x) (rest y))
                                  (and (lean4lisp.kc::kc-equal (second x) (second y))
                                       (equal (cddr x) (cddr y))))))
                       (second a) (second b))))))

(defun outcome-label (o)
  (if (eq (first o) :ok) (format nil "~D items" (length (second o))) (format nil "~{~A~^ ~}" o)))

(defun check-readers-agree (label octets &key (engines '(:kc :kc-ref)) expect)
  "Both readers agree on OCTETS, on each KC engine; EXPECT, if given, is the outcome class."
  (let ((cl (cl-reader-outcome octets)))
    (when expect
      (check (eq (first cl) expect) "~A: CL reader gives ~A, want ~A" label (outcome-label cl) expect))
    (dolist (e engines)
      (let ((kc (kc-reader-outcome octets e)))
        (check (outcomes-agree-p cl kc) "~A (~(~A~)): CL reader ~A, KC reader ~A"
               label e (outcome-label cl) (outcome-label kc))))
    cl))

;;; ------------------------------------------------------------------
;;; Fixtures
;;;
;;; The fixtures in natop/ are Lean exports of Init cones of 300 to 800 KB
;;; (the four largest, 340 to 350 declarations each).  Their records are of
;;; the kinds of the other Lean exports (names, levels, expressions, def,
;;; thm, inductive), so the readers are compared on them only on the
;;; compiled engine: the reference interpreter reads them in 2 to 5 s each,
;;; and re-checking them with --certify (kc-reader-certify-fixtures) or
;;; twice per mode (kc-reader-verdicts-agree) cost 70 s of the test time.
;;; What those suites add on top of kc-reader-fixtures-agree (the same
;;; items from both readers, so the same verdicts) is covered for these
;;; fixtures by kc-kernel-export-fixtures-agree (the KC kernel on both
;;; engines against the CL kernel) and by make kc-reader-diff (the arena
;;; corpus, files up to 1 MB on the reference interpreter).

(defun large-fixture-p (path)
  (search "/natop/" (namestring path)))

(defun reader-suite-fixtures ()
  "The fixtures of the reader suites that run a kernel: all but the large ones."
  (remove-if #'large-fixture-p (all-fixtures)))

(defun reader-fixtures ()
  "Every fixture, except a large one that is a prefix of its -thms variant
(export-fixture-paths; kc-kernel-export-fixtures-agree checks the prefix):
the reader reads the same lines first."
  (let ((kept (export-fixture-paths)))
    (remove-if (lambda (p) (and (large-fixture-p p) (not (member p kept :test #'equal))))
               (all-fixtures))))

(deftest kc-reader-fixtures-agree ()
  ;; O-READ-1, evidence: every export fixture, on both KC engines (the
  ;; large ones on the compiled engine only, and not the prefixes of their
  ;; -thms variants, see above).
  (let ((paths (reader-fixtures)) (ok 0))
    (check (> (length paths) 100))
    (check (>= (count-if #'large-fixture-p paths) 2))
    (dolist (p paths)
      (when (eq :ok (first (check-readers-agree (file-namestring p) (lean4lisp.kc:kc-read-octets p)
                                                :engines (if (large-fixture-p p) '(:kc) '(:kc :kc-ref)))))
        (incf ok)))
    (check (> ok 40))
    (format t "~&  kc-reader-fixtures: ~D files, ~D read without error~%" (length paths) ok)))

(defun reader-verdict-keys (octets reader &key (mode :validated) certify)
  (multiple-value-bind (vs env report count)
      (check-input (if (eq reader :kc)
                       (lambda () (kc-read-export octets :kc))
                       (lambda () (read-export-octets octets)))
                   :engine :kc :nat-extension mode :certify certify
                   :reference-read (lambda () (kc-read-export octets :kc-ref)))
    (declare (ignore env))
    (values (mapcar (lambda (v) (list (and (verdict-name v) (name-to-string (verdict-name v)))
                                      (verdict-status v) (verdict-category v)
                                      (mapcar #'name-to-string (verdict-axioms v)) (verdict-extensions v)))
                    vs)
            report count)))

(deftest kc-reader-verdicts-agree ()
  ;; The verdicts with --reader kc equal those with --reader cl (engine kc),
  ;; in the modes validated and assume, with axioms and extension IDs
  ;; (not on the large fixtures, see above).
  (dolist (p (reader-suite-fixtures))
    (let ((octets (lean4lisp.kc:kc-read-octets p)))
      (dolist (mode '(:validated :assume))
        (let ((a (reader-verdict-keys octets :cl :mode mode))
              (b (reader-verdict-keys octets :kc :mode mode)))
          (check (equal a b) "~A (~(~A~)): reader cl ~S~%  reader kc ~S" (file-namestring p) mode a b))))))

(deftest kc-reader-certify-fixtures ()
  ;; --certify reads every fixture again with the KC reader on the reference
  ;; interpreter: each one that the readers decode is CERTIFIED (not the
  ;; large fixtures, see above).
  (let ((certified 0))
    (dolist (p (reader-suite-fixtures))
      (multiple-value-bind (keys report count)
          (reader-verdict-keys (lean4lisp.kc:kc-read-octets p) :cl :certify t)
        (declare (ignore keys))
        (check (null report) "~A: certify report ~S" (file-namestring p) report)
        (when (plusp count) (incf certified))))
    (check (> certified 40) "only ~D fixtures certified" certified)))

(deftest kc-reader-certify-detects-reader-difference ()
  ;; A reference reader that gives another outcome, fewer items or other
  ;; names is a certification failure (never CERTIFIED).
  (let* ((octets (octets-of (rd-file '("{\"axiom\":{\"name\":1,\"levelParams\":[],\"type\":0,\"isUnsafe\":false}}"
                                        "{\"axiom\":{\"name\":2,\"levelParams\":[],\"type\":0,\"isUnsafe\":false}}"))))
         (good (lambda () (kc-read-export octets :kc-ref))))
    (flet ((report (reference-read)
             (nth-value 2 (check-input good :engine :kc :certify t :reference-read reference-read))))
      (check (null (report good)))
      (check (report (lambda () (lean4lisp.kernel::malformed "line 2: forced"))) "a malformed reference must differ")
      (check (report (lambda () (butlast (funcall good)))) "fewer reference items must differ")
      (check (report (lambda () (reverse (funcall good)))) "reordered reference items must differ"))
    (let ((ok (lean4lisp::%make-verdict :accepted :ok (nm "a") "" nil)))
      (check (= 1 (length (certify-report (list ok ok) (list ok)))))
      (check (= 1 (length (certify-report (list ok) (list (lean4lisp::%make-verdict :accepted :ok (nm "b") "" nil))))))
      ;; The axioms and extensions are certified too, as sets.
      (flet ((v (axioms extensions) (lean4lisp::%make-verdict :accepted :ok (nm "a") "" axioms extensions)))
        (check (null (certify-report (list (v (list (nm "x") (nm "y")) '("ext:a" "ext:b")))
                                     (list (v (list (nm "y") (nm "x")) '("ext:b" "ext:a"))))))
        (check (= 1 (length (certify-report (list (v (list (nm "x")) nil)) (list (v nil nil)))))
               "an axiom missing on the reference side must differ")
        (check (= 1 (length (certify-report (list (v nil nil)) (list (v (list (nm "x")) nil)))))
               "an extra reference axiom must differ")
        (check (= 1 (length (certify-report (list (v nil '("ext:a"))) (list (v nil nil)))))
               "an extension missing on the reference side must differ")))))

;;; ------------------------------------------------------------------
;;; One negative case (at least) for each reader rule (SPEC §8.7)

(defparameter *rd-header* "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}")

(defparameter *rd-prefix*
  '("{\"in\":1,\"str\":{\"pre\":0,\"str\":\"A\"}}"
    "{\"ie\":0,\"sort\":0}"
    "{\"in\":2,\"str\":{\"pre\":0,\"str\":\"x\"}}")
  "Name 1 = A, expression 0 = Prop, name 2 = x.")

(defun rd-file (lines &key (header *rd-header*) (prefix *rd-prefix*))
  (format nil "~A~%~{~A~%~}" header (append prefix lines)))

(defparameter *rd-negative-cases*
  ;; (rule expected-outcome file-text)
  (append
   (mapcar (lambda (h) (list "RD-1" :malformed (rd-file '() :header h)))
           '("[]" "{\"meta\":{},\"x\":1}" "{\"x\":{\"format\":{\"version\":\"3.1.0\"}}}"
             "{\"meta\":{\"format\":{\"version\":3}}}" "{\"meta\":{\"format\":{}}}" "{\"meta\":[]}" ""
             ;; A valid meta beside another key, in either order.
             "{\"meta\":{\"format\":{\"version\":\"3.1.0\"}},\"x\":1}"
             "{\"x\":1,\"meta\":{\"format\":{\"version\":\"3.1.0\"}}}"))
   (list (list "RD-1" :malformed ""))
   (mapcar (lambda (v) (list "RD-2" :unsupported
                             (rd-file '() :header (format nil "{\"meta\":{\"format\":{\"version\":~S}}}" v))))
           '("3.0.0" "3.3.0" "3.3.7" "4.1.0" "2.1.0" "3.1" "3" "3.a.0" "3.1.0.0" "3..0" "3.1." "" "3.0" "03.0.1" "3.-1.0"))
   (mapcar (lambda (l) (list "RD-3" :malformed (rd-file (list l))))
           '("[1]" "" "\"x\"" "{" "{\"in\":3,\"str\":{\"pre\":0,\"str\":\"y\"}} x" "  " "null" "7"))
   (mapcar (lambda (l) (list "RD-4" :malformed (rd-file (list l))))
           '("{\"in\":3,\"str\":{\"pre\":0,\"str\":\"y\"},\"z\":1}" "{\"in\":3}" "{}"
             "{\"axiom\":{},\"thm\":{}}" "{\"in\":3,\"ie\":4}" "{\"il\":3,\"in\":4}"
             ;; Two kind fields, the first a valid declaration.
             "{\"axiom\":{\"name\":1,\"levelParams\":[],\"type\":0,\"isUnsafe\":false},\"thm\":{}}"))
   (mapcar (lambda (l) (list "RD-5" :malformed (rd-file (list l))))
           '("{\"in\":3,\"bad\":{}}" "{\"ie\":1,\"fvar\":0}" "{\"ie\":1,\"mvar\":0}" "{\"weird\":{}}"
             "{\"il\":1,\"zero\":0}" "{\"ie\":1,\"Sort\":0}" "{\"defn\":{}}" "{\"ie\":1,\"lit\":0}"))
   (mapcar (lambda (l) (list "RD-6" :malformed (rd-file (list l))))
           '("{\"in\":3,\"str\":{\"pre\":0}}" "{\"in\":3,\"str\":{\"pre\":0,\"str\":\"y\",\"i\":1}}"
             "{\"ie\":1,\"app\":{\"fn\":0}}" "{\"ie\":1,\"app\":{\"fn\":0,\"arg\":0,\"x\":0}}"
             "{\"axiom\":{\"name\":1,\"levelParams\":[],\"type\":0}}"
             "{\"ie\":1,\"const\":{\"name\":1,\"us\":[],\"levels\":[]}}"))
   (mapcar (lambda (l) (list "RD-7" :malformed (rd-file (list l))))
           '("{\"in\":3,\"num\":{\"pre\":0,\"i\":-1}}" "{\"in\":3,\"num\":{\"pre\":0,\"i\":\"1\"}}"
             "{\"in\":3,\"str\":{\"pre\":0,\"str\":5}}"
             "{\"ie\":1,\"letE\":{\"name\":2,\"type\":0,\"value\":0,\"body\":0,\"nondep\":1}}"
             "{\"axiom\":{\"name\":1,\"levelParams\":0,\"type\":0,\"isUnsafe\":false}}"
             "{\"axiom\":{\"name\":1,\"levelParams\":[],\"type\":0,\"isUnsafe\":null}}"
             "{\"ie\":1,\"mdata\":{\"expr\":0,\"data\":[]}}" "{\"il\":1,\"max\":[0]}" "{\"il\":1,\"max\":[0,0,0]}"
             "{\"ie\":1,\"const\":{\"name\":1,\"us\":0}}"))
   (mapcar (lambda (l) (list "RD-8" :malformed (rd-file (list l))))
           '("{\"in\":-1,\"str\":{\"pre\":0,\"str\":\"y\"}}" "{\"in\":\"3\",\"str\":{\"pre\":0,\"str\":\"y\"}}"
             "{\"ie\":1,\"sort\":-1}" "{\"ie\":1,\"sort\":true}" "{\"in\":null,\"str\":{\"pre\":0,\"str\":\"y\"}}"))
   (mapcar (lambda (l) (list "RD-9" :malformed (rd-file (list l))))
           '("{\"in\":1,\"str\":{\"pre\":0,\"str\":\"B\"}}" "{\"in\":0,\"str\":{\"pre\":0,\"str\":\"B\"}}"
             "{\"il\":0,\"succ\":0}" "{\"ie\":0,\"sort\":0}" "{\"in\":-0,\"str\":{\"pre\":0,\"str\":\"B\"}}"))
   (mapcar (lambda (l) (list "RD-10" :malformed (rd-file (list l))))
           '("{\"ie\":1,\"app\":{\"fn\":0,\"arg\":1}}" "{\"ie\":1,\"sort\":7}" "{\"in\":3,\"str\":{\"pre\":3,\"str\":\"y\"}}"
             "{\"axiom\":{\"name\":9,\"levelParams\":[],\"type\":0,\"isUnsafe\":false}}"
             "{\"ie\":1,\"const\":{\"name\":1,\"us\":[5]}}"
             "{\"ie\":1,\"sort\":100000000000000000000000000000000000000000}"))
   (mapcar (lambda (l) (list "RD-11" :malformed (rd-file (list l))))
           '("{\"ie\":1,\"lam\":{\"name\":2,\"type\":0,\"body\":0,\"binderInfo\":\"auto\"}}"
             "{\"ie\":1,\"lam\":{\"name\":2,\"type\":0,\"body\":0,\"binderInfo\":\"Default\"}}"
             "{\"def\":{\"name\":1,\"levelParams\":[],\"type\":0,\"value\":0,\"hints\":\"opaque\",\"safety\":\"Safe\",\"all\":[]}}"
             "{\"def\":{\"name\":1,\"levelParams\":[],\"type\":0,\"value\":0,\"hints\":\"regular\",\"safety\":\"safe\",\"all\":[]}}"
             "{\"def\":{\"name\":1,\"levelParams\":[],\"type\":0,\"value\":0,\"hints\":{\"regular\":-1},\"safety\":\"safe\",\"all\":[]}}"
             "{\"def\":{\"name\":1,\"levelParams\":[],\"type\":0,\"value\":0,\"hints\":{\"regular\":1,\"x\":1},\"safety\":\"safe\",\"all\":[]}}"
             "{\"def\":{\"name\":1,\"levelParams\":[],\"type\":0,\"value\":0,\"hints\":7,\"safety\":\"safe\",\"all\":[]}}"
             "{\"quot\":{\"name\":1,\"levelParams\":[],\"type\":0,\"kind\":\"Type\"}}"))
   (mapcar (lambda (v) (list "RD-12" :malformed (rd-file (list (format nil "{\"ie\":1,\"natVal\":~A}" v)))))
           '("\"01\"" "\"\"" "\"+1\"" "\"-1\"" "\"1.0\"" "\"1e3\"" "\"\\u0661\"" "\"0x1\"" "12" "null" "\" 1\""))
   (mapcar (lambda (l) (list "RD-13" :malformed (rd-file (list l))))
           (list "{\"ie\":1,\"mdata\":{\"expr\":0,\"data\":{\"a\":1,\"a\":2}}}"
                 "{\"ie\":1,\"mdata\":{\"expr\":0,\"data\":{\"a\":{\"b\":1,\"\\u0062\":2}}}}"
                 "{\"ie\":1,\"mdata\":{\"expr\":0,\"data\":{\"a\":1.5}}}"
                 "{\"ie\":1,\"strVal\":\"\\ud800\"}" "{\"ie\":1,\"strVal\":\"\\udc00\\ud800\"}"
                 "{\"ie\":1,\"strVal\":\"\\udc00\"}" "{\"ie\":1,\"strVal\":\"a\\udfffb\"}"
                 "{\"in\":3,\"str\":{\"pre\":0,\"str\":\"\\udc00\"}}"
                 "{\"ie\":1,\"strVal\":\"\\ud800\\u0041\"}" "{\"ie\":1,\"strVal\":\"a\\x\"}"
                 (format nil "{\"ie\":1,\"strVal\":\"a~Cb\"}" (code-char 9))
                 (format nil "{\"ie\":1,\"mdata\":{\"expr\":0,\"data\":{\"a\":~A1~A}}}"
                         (make-string 520 :initial-element #\[) (make-string 520 :initial-element #\]))
                 "{\"ie\":1,\"sort\":01}" "{\"ie\":1,\"sort\":0,}" "{\"ie\":1,'sort':0}"))))

(deftest kc-reader-rd-negatives ()
  ;; Every reader rule RD-1 … RD-13 has negative cases; the KC reader (both
  ;; engines) and the CL reader give the expected outcome on each.
  (let ((rules (remove-duplicates (mapcar #'first *rd-negative-cases*) :test #'string=)))
    (check (= (length rules) 13) "rules with cases: ~S" rules)
    (loop for (rule expect text) in *rd-negative-cases* for k from 0
          do (check-readers-agree (format nil "~A case ~D" rule k) (octets-of text) :expect expect))))

(deftest kc-reader-positive-edges ()
  ;; Inputs at the edge of a rule that both readers accept.
  (dolist (lines (list
                  '("{\"in\":-0,\"num\":{\"pre\":0,\"i\":0}}")        ; -0 is 0: a duplicate of index 0
                  '("{\"in\":3,\"str\":{\"str\":\"y\",\"pre\":0}}")   ; key order is not significant
                  '("{\"ie\":1,\"natVal\":\"0\"}")
                  (list (format nil "{\"ie\":1,\"natVal\":\"~A\"}" (make-string 3000 :initial-element #\7)))
                  '("{\"ie\":1,\"strVal\":\"\\ud83d\\ude00\\u0000\\/\\b\"}")
                  (list (format nil "{\"ie\":1,\"mdata\":{\"expr\":0,\"data\":{\"a\":~A~A}}}"
                                (make-string 510 :initial-element #\[) (make-string 510 :initial-element #\])))
                  '("{\"in\":100000000000000000000000000000000000000000,\"str\":{\"pre\":0,\"str\":\"y\"}}"
                    "{\"in\":3,\"str\":{\"pre\":100000000000000000000000000000000000000000,\"str\":\"z\"}}")
                  '("{\"axiom\":{\"name\":1,\"levelParams\":[],\"type\":0,\"isUnsafe\":false}}")
                  '("{\"axiom\":{\"name\":1,\"levelParams\":[],\"type\":0,\"isUnsafe\":true}}")
                  '("{\"inductive\":{\"types\":[],\"ctors\":[],\"recs\":[]}}")))
    (check-readers-agree (format nil "~S" (first lines)) (octets-of (rd-file lines))
                         :expect (if (search "-0" (first lines)) :malformed :ok)))
  ;; RD-2 accepts 3.1.p and 3.2.p; the other header fields are not examined.
  (dolist (h '("{\"meta\":{\"format\":{\"version\":\"3.1.7\"},\"x\":[1,{}]}}"
               "{\"meta\":{\"format\":{\"version\":\"3.2.0\"},\"x\":[1,{}]}}"
               "{\"meta\":{\"format\":{\"version\":\"3.2.7\"},\"x\":[1,{}]}}"
               "{\"meta\":{\"format\":{\"version\":\"3.01.0\",\"y\":null}}}"))
    (check-readers-agree h (octets-of (rd-file '() :header h)) :expect :ok)))

(deftest kc-reader-utf8-edges ()
  ;; Strict UTF-8 per line (C-14): overlong forms, encoded surrogates, code
  ;; points above U+10FFFF and cut sequences are malformed; CR is whitespace;
  ;; a BOM is malformed; a missing final newline is allowed.
  (flet ((with-bytes (bytes)
           (concatenate '(vector (unsigned-byte 8)) (octets-of (format nil "~A~%{\"in\":3,\"str\":{\"pre\":0,\"str\":\"" *rd-header*))
                        bytes (octets-of (format nil "\"}}~%")))))
    (loop for (bytes expect) in '((#(#xC0 #x80) :malformed) (#(#xED #xA0 #x80) :malformed)
                                  (#(#xF4 #x90 #x80 #x80) :malformed) (#(#xE2 #x82) :malformed)
                                  (#(#xFF) :malformed) (#(#x80) :malformed) (#(#xF8 #x88 #x80 #x80 #x80) :malformed)
                                  (#(#xF0 #x9F #x98 #x80) :ok) (#(#xEF #xBF #xBF) :ok) (#(#x7F) :ok)
                                  (#(#xE0 #xA0 #x80) :ok) (#(#xE0 #x9F #xBF) :malformed))
          do (check-readers-agree (format nil "bytes ~S" bytes) (with-bytes (coerce bytes 'list)) :expect expect)))
  (check-readers-agree "CRLF" (octets-of (format nil "~A~C~%" *rd-header* (code-char 13))) :expect :ok)
  (check-readers-agree "no final newline" (octets-of *rd-header*) :expect :ok)
  (check-readers-agree "BOM" (concatenate '(vector (unsigned-byte 8)) #(#xEF #xBB #xBF) (octets-of *rd-header*))
                       :expect :malformed))

(defun rd-type-json (name all &key (unsafe t))
  (format nil "{\"name\":~D,\"levelParams\":[],\"type\":0,\"numParams\":0,\"numIndices\":0,\"all\":~A,\"ctors\":[],\"numNested\":0,\"isRec\":false,\"isReflexive\":false,\"isUnsafe\":~:[false~;true~]}"
          name all unsafe))

(deftest kc-reader-pending-names ()
  ;; M-5: the names of an unsafe inductive record are its type names, their
  ;; ctors lists and their all lists, then the ctor and rec record names.
  ;; Here x (name 2) occurs only in the all list of A.
  (let* ((text (rd-file (list (format nil "{\"inductive\":{\"types\":[~A],\"ctors\":[],\"recs\":[]}}"
                                      (rd-type-json 1 "[1,2]")))))
         (cl (check-readers-agree "unsafe inductive, all list" (octets-of text) :expect :ok)))
    (check (equal (second cl) '((:pending ("A" "x") t))) "CL reader: ~S" cl)
    (dolist (e '(:kc :kc-ref))
      (let ((items (kc-read-export (octets-of text) e)))
        (check (and (= 1 (length items)) (pending-item-p (first items))
                    (equal (names-key (pending-item-names (first items))) '("A" "x")))
               "~(~A~): ~S" e (mapcar #'reader-item-key items))))))

(deftest kc-reader-chunk-line-numbers ()
  ;; The driver gives read-lines the lines in chunks; the line number of a
  ;; malformed record is its line in the file whatever the chunk size.
  (let ((text (rd-file '("{\"in\":4,\"str\":{\"pre\":0,\"str\":\"y\"}}"
                         "{\"ie\":1,\"sort\":0}"
                         "{\"ie\":2,\"sort\":0}"
                         "{\"ie\":3,\"sort\":0}"
                         "{\"weird\":{}}"))))
    ;; header, 3 prefix lines, 4 good lines: the bad record is line 9.
    (check (equal (cl-reader-outcome (octets-of text)) '(:malformed 9)))
    (dolist (size '(1 2 3 4 7 8 20000))
      (let ((lean4lisp::*kc-read-chunk-lines* size))
        (dolist (e '(:kc :kc-ref))
          (let ((o (kc-reader-outcome (octets-of text) e)))
            (check (equal o '(:malformed 9)) "chunk size ~D (~(~A~)): ~S" size e o)))))))

(deftest kc-reader-chunked-json-step ()
  ;; R-DRIVER-1: the driver runs the JSON step on the bytes of each chunk
  ;; (KC-LINES-END).  The lines of the chunks, in order, are the lines of the
  ;; whole file: random files with empty lines, a byte 10 at the start or
  ;; the end or none at the end, invalid UTF-8 and bad JSON, any chunk size.
  (for-all (g)
    (let* ((parts '("{\"a\":1}" "" "[1,2]" "\"x\"" "{" "null" " " "7"))
           (octets (coerce (loop repeat (rand-below g 12)
                                 append (if (rand-bool g 1 8)
                                            (list (rand-elt g '(10 #xC0 #xFF 34)))
                                            (append (map 'list #'char-code (rand-elt g parts)) (list 10))))
                           '(vector (unsigned-byte 8))))
           (octets (if (and (plusp (length octets)) (rand-bool g)) (subseq octets 0 (1- (length octets))) octets))
           (k (1+ (rand-below g 4)))
           (whole (lean4lisp::kc-list-items (lean4lisp.kc:kc-json-lines octets)))
           (chunked (loop with start = 0
                          while (< start (length octets))
                          append (let ((end (lean4lisp::kc-lines-end octets start k)))
                                   (check (and (< start end) (or (= end (length octets)) (= 10 (aref octets (1- end)))))
                                          "chunk ~D..~D of ~S" start end octets)
                                   (prog1 (lean4lisp::kc-list-items
                                           (lean4lisp.kc:kc-json-lines (subseq octets start end)))
                                     (setf start end))))))
      (check (and (= (length whole) (length chunked)) (every #'lean4lisp.kc::kc-equal whole chunked))
             "k=~D ~S: ~D lines whole, ~D chunked" k octets (length whole) (length chunked)))))

(deftest kc-reader-chunks-hold-whole-lines ()
  ;; KC-LINES-END on fixed inputs: K lines from START, each ends at a byte 10.
  (let ((o (octets-of (format nil "ab~%~%c~%d"))))   ; a b 10 10 c 10 d
    (check (equal (list (lean4lisp::kc-lines-end o 0 1) (lean4lisp::kc-lines-end o 0 2)
                        (lean4lisp::kc-lines-end o 3 1) (lean4lisp::kc-lines-end o 4 5)
                        (lean4lisp::kc-lines-end o 7 1))
                  '(3 4 4 7 7)))))

;;; ------------------------------------------------------------------
;;; Mutated exports (fuzzing)

(defun split-lines (text)
  (loop with start = 0 for pos = (position #\Newline text :start start)
        collect (subseq text start pos) while pos do (setf start (1+ pos))))

(defun mutate-export (g text)
  "One random mutation of the export TEXT: a bit flip, a deleted, duplicated
or moved line, a deleted or renamed field, or a changed index."
  (let* ((lines (remove "" (split-lines text) :test #'string=))
         (n (length lines))
         (k (rand-below g n))
         (line (nth k lines)))
    (labels ((join (ls) (format nil "~{~A~%~}" ls))
           (replace-line (new) (join (append (subseq lines 0 k) (list new) (nthcdr (1+ k) lines)))))
      (ecase (rand-below g 7)
        (0 (let* ((o (copy-seq (octets-of text))) (i (rand-below g (length o))))
             (setf (aref o i) (logxor (aref o i) (ash 1 (rand-below g 8))))
             (return-from mutate-export o)))
        (1 (join (append (subseq lines 0 k) (nthcdr (1+ k) lines))))
        (2 (join (append (subseq lines 0 (1+ k)) (list line) (nthcdr (1+ k) lines))))
        (3 (let ((j (rand-below g n)) (v (coerce lines 'vector)))
             (rotatef (aref v j) (aref v k))
             (join (coerce v 'list))))
        (4 (let ((p (search ",\"" line :start2 (rand-below g (max 1 (length line))))))
             (if p (replace-line (concatenate 'string (subseq line 0 p) ",\"x" (subseq line (+ p 2))))
                 (join lines))))
        (5 (let* ((p (position #\: line)) (q (and p (position #\, line :start p))))
             (if q (replace-line (concatenate 'string (subseq line 0 p) ":" (subseq line (1+ q)))) (join lines))))
        (6 (let ((p (position-if #'digit-char-p line)))
             (if p (replace-line (concatenate 'string (subseq line 0 p) (princ-to-string (rand-below g 40))
                                              (subseq line (1+ p))))
                 (join lines))))))))

(deftest kc-reader-mutated-exports-agree ()
  ;; Fuzzing: seeded mutations of the small fixtures; the readers agree on
  ;; every mutant (compiled KC reader; every 8th mutant also on the
  ;; reference interpreter).
  (let* ((g (make-prng (base-seed)))
         (sources (loop for p in (all-fixtures)
                        for o = (lean4lisp.kc:kc-read-octets p)
                        for text = (and (<= (length o) 20000)
                                        (handler-case (sb-ext:octets-to-string o :external-format :utf-8)
                                          (error () nil)))
                        when (and text (plusp (length text))) collect (cons p text)))
         (count (env-int "L4L_CASES" 300))
         (classes (make-hash-table)))
    (dotimes (i count)
      (let* ((source (rand-elt g sources))
             (p (car source))
             (m (mutate-export g (cdr source)))
             (octets (if (stringp m) (octets-of m) m))
             (o (check-readers-agree (format nil "mutant ~D of ~A (seed ~D)" i (file-namestring p) (base-seed))
                                     octets :engines (if (zerop (mod i 8)) '(:kc :kc-ref) '(:kc)))))
        (incf (gethash (first o) classes 0))))
    (format t "~&  kc-reader-mutants: ~{~A~^, ~}~%"
            (loop for k being the hash-keys of classes using (hash-value v) collect (format nil "~(~A~) ~D" k v)))))

;;; ------------------------------------------------------------------
;;; Resources

(deftest kc-reader-big-literals-finish ()
  ;; calculus.md §3: a long natVal and a huge index do not cost one big
  ;; multiplication per digit or one step per bit.
  (let* ((digits (make-string 200000 :initial-element #\9))
         (text (rd-file (list (format nil "{\"ie\":1,\"natVal\":\"~A\"}" digits)
                              (format nil "{\"in\":1~A,\"str\":{\"pre\":0,\"str\":\"y\"}}" (make-string 20000 :initial-element #\0)))))
         (t0 (get-internal-real-time)))
    (check-readers-agree "big literals" (octets-of text) :expect :ok)
    (check (< (- (get-internal-real-time) t0) (* 60 internal-time-units-per-second)))))

;;; ------------------------------------------------------------------
;;; The JSON step of the Python reference interpreter (C-14)

(defparameter *json-step-lines*
  (list "{\"a\":[1,-0,true,false,null,\"x\\u00e9\\ud83d\\ude00\\\\u0041\\/\"]}" "1.5" " 01" "[1,]"
        " [ ] " "" "\"\\ud800\"" "\"\\ud800x\"" "{} {}" "\"\\u0000\"" "{\"a\":1,\"a\":2}" "-" "1e5" "-12"
        (format nil "~A~A" (make-string 513 :initial-element #\[) (make-string 513 :initial-element #\]))
        (format nil "~A1~A" (make-string 513 :initial-element #\[) (make-string 513 :initial-element #\]))
        (format nil "\"~C\"" (code-char 127)) (format nil "\"~C\"" (code-char 31))
        "123456789012345678901234567890" "{\"k\" : [ 1 , { } ] }" "tru" "nul" "\"\\u12\""
        "\"\\udc00\"" "\"a\\udfffb\"" "\"\\udbff\\udfff\""))

(deftest kc-reader-python-json-step-agrees ()
  ;; interp.py --json-file gives the same line values as KC-JSON-LINES, for
  ;; text lines and for bytes that are not UTF-8.
  (let* ((program (namestring (asdf:system-relative-pathname "lean4lisp" "kc/test/json/json-id.kc")))
         (interp (namestring (asdf:system-relative-pathname "lean4lisp" "kc/ref/interp.py")))
         (octets (concatenate '(vector (unsigned-byte 8))
                              (octets-of (format nil "~{~A~%~}" *json-step-lines*))
                              #(34 #xC0 #x80 34 10 34 #xED #xA0 #x80 34 10 34 #xF0 #x9F #x98 #x80 34 10 34 #xF4 #x90 #x80 #x80 34))))
    (uiop:with-temporary-file (:pathname path :type "json" :element-type '(unsigned-byte 8) :stream out)
      (write-sequence octets out)
      (finish-output out)
      (let ((python (uiop:run-program (list "python3" "-I" interp program "--call" "id" "--json-file" (namestring path))
                                      :output :string :ignore-error-status t))
            (lisp (with-output-to-string (s)
                    (write-string "(value " s)
                    (lean4lisp.kc:kc-print-value (lean4lisp.kc:kc-json-lines octets) s)
                    (write-string ")" s))))
        (check (string= (string-trim '(#\Newline) python) lisp)
               "python: ~A~%lisp:   ~A" (subseq python 0 (min 400 (length python))) (subseq lisp 0 (min 400 (length lisp))))))))
