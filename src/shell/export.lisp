;;;; export.lisp -- reader for the Lean export format 3.1.0 (NDJSON).
;;;;
;;;; This file is part of the TCB for "what was checked" (SOUNDNESS.md §2.1,
;;;; R-READ-1).  A reader bug can make the kernel check a term that is not
;;;; the term in the file.  The grammar is in doc/research/export-and-arena.md;
;;;; the checks are in SPECIFICATION.md §8.
;;;;
;;;; READ-EXPORT returns the input items in file order.  An item is a kernel
;;;; DECL (axiom, definition, theorem), a kernel INDUCTIVE-DECL, or a
;;;; PENDING-ITEM: a declaration that the kernel cannot check yet.  verdict.lisp gives each PENDING-ITEM the
;;;; verdict UNKNOWN [unsupported] and marks its names as failed (V-4).
;;;;
;;;; Layers.  json.lisp maps text to JSON values and knows nothing about the
;;;; format.  This file resolves indices and validates records.  The rules
;;;; below are the complete list of what this file checks, so that another
;;;; implementation can port them one to one.  Test fixtures for each rule are
;;;; in test/data/export/ (malformed/ holds one file per rejection).
;;;;
;;;; Validation rules (RD = reader rule; SPECIFICATION.md §8):
;;;;   RD-1  Line 1 is a JSON object with the single key "meta".
;;;;   RD-2  meta.format.version is a string "M.m.p" of ASCII digits with
;;;;         M = 3 and m = 1.  Otherwise: UNSUPPORTED (whole file UNKNOWN).
;;;;         The other header fields are not examined.
;;;;   RD-3  Every later line is a JSON object.  An empty line is malformed.
;;;;   RD-4  A record with key "in", "il" or "ie" has exactly one other key,
;;;;         its kind.  Any other record has exactly one key, its kind.
;;;;   RD-5  The kind is one of:
;;;;           in: str {pre: name, str: string}, num {pre: name, i: nat}
;;;;           il: succ level, max [level, level], imax [level, level],
;;;;               param name
;;;;           ie: bvar nat, sort level, const {name, us: [level]},
;;;;               app {fn, arg}, lam/forallE {name, type, body, binderInfo},
;;;;               letE {name, type, value, body, nondep: bool},
;;;;               proj {typeName: name, idx: nat, struct}, natVal, strVal,
;;;;               mdata {expr, data: object}
;;;;           declarations: axiom, def, thm, opaque, quot, inductive, with
;;;;               the fields in the +...-SPEC+ parameters below.
;;;;         Any other kind (including fvar, mvar and the 3.0.0 keys) is
;;;;         malformed.
;;;;   RD-6  A payload object has exactly the fields of its kind: no missing
;;;;         field and no extra field.
;;;;   RD-7  Field types: nat = JSON integer >= 0; bool = true or false only;
;;;;         string; object; name/level/expr = an index that is defined.
;;;;   RD-8  An index (the value of "in", "il", "ie", or a reference) is a
;;;;         natural number.
;;;;   RD-9  An index is defined at most once in its table.  Name index 0
;;;;         (anonymous) and level index 0 (zero) are predefined, so a record
;;;;         that defines them is a duplicate.
;;;;   RD-10 A reference must name an index that an earlier line defined.
;;;;   RD-11 Enumerations: binderInfo in default|implicit|strictImplicit|
;;;;         instImplicit; safety in unsafe|safe|partial; hints in
;;;;         "opaque"|"abbrev"|{"regular": nat}; quot kind in
;;;;         type|ctor|lift|ind.  Comparison is case-sensitive.
;;;;   RD-12 natVal is a non-empty string of ASCII digits with no leading
;;;;         zero (except "0").  The value is exact.
;;;;   RD-13 Any other error while reading a line is malformed.
;;;; Any violation of RD-1, RD-3 .. RD-13 signals MALFORMED-INPUT with the line
;;;; number.  The verdict for the whole file is then REJECTED [malformed].
;;;;
;;;; Mapping (no check, only construction):
;;;;   M-1  One index gives one object (the DAG sharing of the file is kept).
;;;;   M-2  mdata is transparent: its index maps to the inner expression.
;;;;   M-3  binderInfo becomes a keyword; nondep is dropped.
;;;;   M-4  axiom (isUnsafe false), def (safety safe), thm and opaque
;;;;        (isUnsafe false) become kernel declarations.  all is dropped;
;;;;        the hints of a def are passed to the kernel, which uses them only
;;;;        to order unfolding (ADR-019).
;;;;   M-5  axiom or opaque with isUnsafe true, and def with safety unsafe or
;;;;        partial, become a PENDING-ITEM.  So does an inductive
;;;;        record with an unsafe type, ctor or rec, or with no types.  A
;;;;        pending item names every constant that the record declares (for
;;;;        inductive: types, ctors, recs, and the ctors and all lists of each
;;;;        type).
;;;;   M-6  Any other inductive record becomes a kernel INDUCTIVE-DECL.  The
;;;;        input is the types in record order, and for each type the ctor
;;;;        records whose induct field names it, in record order.  The level
;;;;        parameters and numParams of the first type are the input values.
;;;;        Every field of every type, ctor and rec record is passed to the
;;;;        kernel as a claim, which the kernel compares with the derived data
;;;;        (SPECIFICATION.md §7.7 I-EXPORT).
;;;;   M-7  A quot record becomes a kernel QUOT-DECL (name, levelParams, type,
;;;;        kind).  The kernel compares it with the fixed quotient types
;;;;        (SPECIFICATION.md §7.6 Q-INIT).

(in-package #:lean4lisp)

(defstruct (pending-item (:constructor make-pending-item (kind names reason data
                                                          &optional unsafe))
                         (:copier nil))
  "A declaration that the kernel does not check yet.
KIND is :AXIOM, :DEFINITION, :OPAQUE, :QUOT or :INDUCTIVE.  NAMES are all the
constant names that the record declares.  DATA is the validated record as a
plist, kept for a later milestone.  It is not used for any verdict now."
  (kind nil :type keyword :read-only t)
  (names '() :type list :read-only t)
  (reason "" :type string :read-only t)
  (data nil :read-only t)
  ;; T for an unsafe or partial declaration (SPECIFICATION.md §7.8): a safe
  ;; declaration that uses one of its names is REJECTED (verdict.lisp).
  (unsafe nil :type boolean :read-only t))

(defvar *line* 0 "Number of the line that the reader processes.")
(defvar *export-format* :v31 "Format version of the current export (:V31 or :V32).")
(defvar *names*) (defvar *levels*) (defvar *exprs*)

(defun %bad (fmt &rest args)
  (malformed "line ~D: ~?" *line* fmt args))

;;; ------------------------------------------------------------------
;;; Index tables

(defun %define (table index value what)
  "RD-8, RD-9."
  (unless (and (integerp index) (>= index 0))
    (%bad "~A index ~S is not a natural number" what index))
  (when (nth-value 1 (gethash index table))
    (%bad "duplicate definition of ~A index ~D" what index))
  (setf (gethash index table) value))

(defun %ref (table index what)
  "RD-8, RD-10."
  (unless (and (integerp index) (>= index 0))
    (%bad "~A reference ~S is not a natural number" what index))
  (multiple-value-bind (value found) (gethash index table)
    (unless found (%bad "undefined ~A index ~D" what index))
    value))

;;; ------------------------------------------------------------------
;;; Field validation
;;;
;;; A record spec is a list of (JSON-KEY PLIST-KEY TYPE).  %RECORD requires
;;; the object to have exactly these keys, and returns a plist.  TYPE is one
;;; of the keywords in %FIELD, or (:LIST SPEC) for an array of records.

(defun %field (v type key)
  (flet ((need (ok what) (unless ok (%bad "field ~S: expected ~A, got ~S" key what v))))
    (case type
      (:nat (need (and (integerp v) (>= v 0)) "a natural number") v)
      (:bool (need (member v '(:true :false)) "true or false") (eq v :true))
      (:string (need (stringp v) "a string") v)
      (:object (need (json-object-p v) "an object") v)
      (:name (%ref *names* v "name"))
      (:level (%ref *levels* v "level"))
      (:expr (%ref *exprs* v "expression"))
      ((:names :levels)
       (need (simple-vector-p v) "an array")
       (map 'list (lambda (x) (%field x (if (eq type :names) :name :level) key)) v))
      (:level-pair
       (need (and (simple-vector-p v) (= (length v) 2)) "an array of two levels")
       (map 'list (lambda (x) (%field x :level key)) v))
      (:nat-string
       ;; Decimal digits only: no sign, no leading zero, not empty.
       (need (and (stringp v) (plusp (length v)) (every #'ascii-digit-p v)
                  (or (= (length v) 1) (char/= (char v 0) #\0)))
             "a decimal natural number string")
       (ascii-digits-to-integer v))
      (:hex-bytes
       (need (and (stringp v) (evenp (length v)))
             "an even-length lowercase hexadecimal string")
       (flet ((hex-nibble (ch)
                (let ((c (char-code ch)))
                  (cond ((<= 48 c 57) (- c 48))
                        ((<= 97 c 102) (- c 87))
                        (t (%bad "field ~S: invalid lowercase hexadecimal digit ~S" key ch))))))
         (let* ((n (ash (length v) -1))
                (bytes (make-array n :element-type '(unsigned-byte 8))))
           (dotimes (i n bytes)
             (setf (aref bytes i)
                   (+ (ash (hex-nibble (char v (* 2 i))) 4)
                      (hex-nibble (char v (1+ (* 2 i))))))))))
      (:binder-info (%enum v key '(("default" . :default) ("implicit" . :implicit)
                                   ("strictImplicit" . :strict-implicit)
                                   ("instImplicit" . :inst-implicit))))
      (:safety (%enum v key '(("unsafe" . :unsafe) ("safe" . :safe) ("partial" . :partial))))
      (:quot-kind (%enum v key '(("type" . :type) ("ctor" . :ctor) ("lift" . :lift)
                                 ("ind" . :ind))))
      (:hints
       (if (stringp v)
           (%enum v key '(("opaque" . :opaque) ("abbrev" . :abbrev)))
           (list :regular (getf (%record v '(("regular" :height :nat)) "hints") :height))))
      (t
       (unless (and (consp type) (eq (first type) :list))
         (invariant "export reader: unknown field type ~S" type))
       (need (simple-vector-p v) "an array")
       (map 'list (lambda (x) (%record x (second type) key)) v)))))

(defun %enum (v key table)
  (or (and (stringp v) (cdr (assoc v table :test #'string=)))
      (%bad "field ~S: ~S is not one of ~{~S~^, ~}" key v (mapcar #'car table))))

(defun %record (obj spec what)
  "RD-6, RD-7.  Return a plist."
  (unless (json-object-p obj) (%bad "~A: expected an object, got ~S" what obj))
  (let ((pairs (cdr obj)))
    ;; JSON-PARSE rejects duplicate keys, so equal counts plus every spec key
    ;; present means the key sets are equal.
    (unless (= (length pairs) (length spec))
      (%bad "~A: expected the fields ~{~S~^, ~}, got ~{~S~^, ~}"
            what (mapcar #'first spec) (mapcar #'car pairs)))
    (loop for (key plist-key type) in spec
          for cell = (assoc key pairs :test #'string=)
          unless cell do (%bad "~A: missing field ~S" what key)
          append (list plist-key (%field (cdr cell) type key)))))

;;; ------------------------------------------------------------------
;;; Record specs

(defparameter +binder-spec+
  '(("name" :name :name) ("type" :type :expr) ("body" :body :expr)
    ("binderInfo" :info :binder-info)))

;;; Declaration specs.  Redundant data such as recursors, rules, `all`, `k`,
;;; `isRec`, `isReflexive`, `cidx`, `induct`, `hints` and the counts is
;;; UNTRUSTED (SPECIFICATION.md §8.4).  The reader only checks its shape.  A
;;; later milestone must verify or recompute it.
(defparameter +axiom-spec+
  '(("name" :name :name) ("levelParams" :level-params :names) ("type" :type :expr)
    ("isUnsafe" :unsafe :bool)))
(defparameter +def-spec+
  '(("name" :name :name) ("levelParams" :level-params :names) ("type" :type :expr)
    ("value" :value :expr) ("hints" :hints :hints) ("safety" :safety :safety)
    ("all" :all :names)))
(defparameter +thm-spec+
  '(("name" :name :name) ("levelParams" :level-params :names) ("type" :type :expr)
    ("value" :value :expr) ("all" :all :names)))
(defparameter +opaque-spec+
  '(("name" :name :name) ("levelParams" :level-params :names) ("type" :type :expr)
    ("value" :value :expr) ("isUnsafe" :unsafe :bool) ("all" :all :names)))
(defparameter +quot-spec+
  '(("name" :name :name) ("levelParams" :level-params :names) ("type" :type :expr)
    ("kind" :kind :quot-kind)))
(defparameter +inductive-val-spec+
  '(("name" :name :name) ("levelParams" :level-params :names) ("type" :type :expr)
    ("numParams" :num-params :nat) ("numIndices" :num-indices :nat) ("all" :all :names)
    ("ctors" :ctors :names) ("numNested" :num-nested :nat) ("isRec" :rec :bool)
    ("isReflexive" :reflexive :bool) ("isUnsafe" :unsafe :bool)))
(defparameter +inductive-val-spec-32+
  '(("name" :name :name) ("levelParams" :level-params :names) ("type" :type :expr)
    ("numParams" :num-params :nat) ("numIndices" :num-indices :nat) ("all" :all :names)
    ("ctors" :ctors :names) ("numNested" :num-nested :nat) ("isRec" :rec :bool)
    ("isImpredicative" :impredicative :bool) ("isK" :is-k :bool)
    ("hasProjections" :has-projections :bool) ("hasEta" :has-eta :bool)
    ("hasLargeElim" :has-large-elim :bool) ("isUnsafe" :unsafe :bool)))
(defparameter +constructor-val-spec+
  '(("name" :name :name) ("levelParams" :level-params :names) ("type" :type :expr)
    ("induct" :induct :name) ("cidx" :cidx :nat) ("numParams" :num-params :nat)
    ("numFields" :num-fields :nat) ("isUnsafe" :unsafe :bool)))
(defparameter +recursor-rule-spec+
  '(("ctor" :ctor :name) ("nfields" :nfields :nat) ("rhs" :rhs :expr)))
(defparameter +recursor-val-spec+
  `(("name" :name :name) ("levelParams" :level-params :names) ("type" :type :expr)
    ("all" :all :names) ("numParams" :num-params :nat) ("numIndices" :num-indices :nat)
    ("numMotives" :num-motives :nat) ("numMinors" :num-minors :nat)
    ("rules" :rules (:list ,+recursor-rule-spec+)) ("k" :k :bool) ("isUnsafe" :unsafe :bool)))
(defparameter +inductive-spec+
  `(("types" :types (:list ,+inductive-val-spec+))
    ("ctors" :ctors (:list ,+constructor-val-spec+))
    ("recs" :recs (:list ,+recursor-val-spec+))))
(defparameter +inductive-spec-32+
  `(("types" :types (:list ,+inductive-val-spec-32+))
    ("ctors" :ctors (:list ,+constructor-val-spec+))
    ("recs" :recs (:list ,+recursor-val-spec+))))

;;; ------------------------------------------------------------------
;;; Records

(defun %index-record (pairs index-key)
  "PAIRS has INDEX-KEY and exactly one other key.  Return the index, the
other key and its value."
  (unless (= (length pairs) 2)
    (%bad "a record with ~S must have exactly one other field" index-key))
  (let ((other (find-if (lambda (pair) (string/= (car pair) index-key)) pairs)))
    (values (cdr (assoc index-key pairs :test #'string=)) (car other) (cdr other))))

(defun %read-name (index kind v)
  (%define *names* index
           (cond ((string= kind "str")
                  (let ((r (%record v '(("pre" :pre :name) ("str" :str :string)) "str")))
                    (name-str (getf r :pre) (getf r :str))))
                 ((string= kind "num")
                  (let ((r (%record v '(("pre" :pre :name) ("i" :i :nat)) "num")))
                    (name-num (getf r :pre) (getf r :i))))
                 (t (%bad "unknown name record kind ~S" kind)))
           "name"))

(defun %read-level (index kind v)
  (%define *levels* index
           (cond ((string= kind "succ") (mk-succ (%field v :level kind)))
                 ((string= kind "max") (apply #'mk-max (%field v :level-pair kind)))
                 ((string= kind "imax") (apply #'mk-imax (%field v :level-pair kind)))
                 ((string= kind "param") (mk-param (%field v :name kind)))
                 (t (%bad "unknown level record kind ~S" kind)))
           "level"))

(defun %read-expr (index kind v)
  (flet ((rec (spec) (%record v spec kind)))
    (%define *exprs* index
             (cond
               ((string= kind "bvar") (mk-bvar (%field v :nat kind)))
               ((string= kind "sort") (mk-sort (%field v :level kind)))
               ((string= kind "const")
                (let ((r (rec '(("name" :name :name) ("us" :us :levels)))))
                  (mk-const (getf r :name) (getf r :us))))
               ((string= kind "app")
                (let ((r (rec '(("fn" :fn :expr) ("arg" :arg :expr)))))
                  (mk-app (getf r :fn) (getf r :arg))))
               ((or (string= kind "lam") (string= kind "forallE"))
                (let ((r (rec +binder-spec+)))
                  (funcall (if (string= kind "lam") #'mk-lam #'mk-pi)
                           (getf r :name) (getf r :type) (getf r :body) (getf r :info))))
               ((string= kind "letE")
                ;; NONDEP has no logical meaning.  It is validated and dropped.
                (let ((r (rec '(("name" :name :name) ("type" :type :expr) ("value" :value :expr)
                                ("body" :body :expr) ("nondep" :nondep :bool)))))
                  (mk-let (getf r :name) (getf r :type) (getf r :value) (getf r :body))))
               ((string= kind "proj")
                (let ((r (rec '(("typeName" :type-name :name) ("idx" :idx :nat)
                                ("struct" :struct :expr)))))
                  (mk-proj (getf r :type-name) (getf r :idx) (getf r :struct))))
               ((string= kind "natVal") (mk-nat-lit (%field v :nat-string kind)))
               ((string= kind "strVal") (mk-str-lit (%field v :string kind)))
               ((and (eq *export-format* :v32) (string= kind "byteArrayVal"))
                (mk-byte-array-lit (%field v :hex-bytes kind)))
               ((string= kind "mdata")
                ;; Transparent: the index maps to the inner expression.
                (getf (rec '(("expr" :expr :expr) ("data" :data :object))) :expr))
               (t (%bad "unknown expression record kind ~S" kind)))
             "expression")))

(defun %pending (kind names reason data &optional unsafe)
  (make-pending-item kind (remove-duplicates names :test #'eq :from-end t) reason data
                     (and unsafe t)))

(defun %read-decl (kind v)
  "Return one input item for the declaration record KIND with payload V."
  (cond
    ((string= kind "axiom")
     (let ((r (%record v +axiom-spec+ kind)))
       (if (getf r :unsafe)
           (%pending :axiom (list (getf r :name))
                     "unsafe/partial declarations are outside proof checking" r t)
           (make-axiom-decl (getf r :name) (getf r :level-params) (getf r :type)))))
    ((string= kind "def")
     ;; HINTS and ALL are untrusted.  ALL has no effect.  HINTS only orders
     ;; unfolding in lazy delta (ADR-019); the kernel validates its shape.
     (let ((r (%record v +def-spec+ kind)))
       (if (eq (getf r :safety) :safe)
           (make-definition-decl (getf r :name) (getf r :level-params)
                                 (getf r :type) (getf r :value) :hint (getf r :hints))
           (%pending :definition (list (getf r :name))
                     "unsafe/partial declarations are outside proof checking" r t))))
    ((string= kind "thm")
     (let ((r (%record v +thm-spec+ kind)))
       (make-theorem-decl (getf r :name) (getf r :level-params) (getf r :type) (getf r :value))))
    ((string= kind "opaque")
     ;; ALL is untrusted and has no effect on checking.
     (let ((r (%record v +opaque-spec+ kind)))
       (if (not (getf r :unsafe))
           (make-opaque-decl (getf r :name) (getf r :level-params) (getf r :type) (getf r :value))
           (%pending :opaque (list (getf r :name))
                     "unsafe/partial declarations are outside proof checking" r t))))
    ((string= kind "quot")
     ;; M-7: the kernel compares the record with the fixed quotient types.
     (let ((r (%record v +quot-spec+ kind)))
       (make-quot-decl (getf r :name) (getf r :level-params) (getf r :type) (getf r :kind))))
    ((string= kind "inductive")
     (%inductive-item (%record v (if (eq *export-format* :v32) +inductive-spec-32+ +inductive-spec+) kind)))
    (t (%bad "unknown record kind ~S" kind))))

;;; ------------------------------------------------------------------
;;; Inductive records (M-6)

(defun %inductive-item (r)
  "Map a validated inductive record R to a kernel INDUCTIVE-DECL, or to a
PENDING-ITEM when the kernel must not check it."
  (let* ((types (getf r :types)) (ctors (getf r :ctors)) (recs (getf r :recs))
         (names (append (loop for ty in types
                              append (list* (getf ty :name)
                                            (append (getf ty :ctors) (getf ty :all))))
                        (mapcar (lambda (c) (getf c :name)) ctors)
                        (mapcar (lambda (c) (getf c :name)) recs))))
    (cond
      ((some (lambda (x) (getf x :unsafe)) (append types ctors recs))
       (%pending :inductive names "unsafe/partial declarations are outside proof checking" r t))
      ((null types)
       (%pending :inductive names "an inductive record without types is not supported" r))
      (t
       ;; The checked input: the types in record order, and for each type
       ;; the constructor records whose induct field names it, in record
       ;; order.  Everything else in the record is a claim that the kernel
       ;; compares with the derived data (I-EXPORT).  A constructor record
       ;; whose induct names no type of the record is not in the input, but
       ;; it is in the claims, so the kernel rejects it (orphan-ctor).
       (make-inductive-decl
        (getf (first types) :level-params)
        (getf (first types) :num-params)
        (mapcar (lambda (ty)
                  (list (getf ty :name) (getf ty :type)
                        (loop for c in ctors
                              when (eq (getf c :induct) (getf ty :name))
                                collect (list (getf c :name) (getf c :type)))))
                types)
        :claims
        (make-inductive-claims
         :types (mapcar (lambda (ty)
                          (make-type-claim
                           :name (getf ty :name) :level-params (getf ty :level-params)
                           :type (getf ty :type) :num-params (getf ty :num-params)
                           :num-indices (getf ty :num-indices) :all (getf ty :all)
                           :ctors (getf ty :ctors) :num-nested (getf ty :num-nested)
                           :is-rec (getf ty :rec) :is-reflexive (getf ty :reflexive)
                           :flags (when (eq *export-format* :v32)
                                    (make-ind-flags
                                     :is-impredicative (getf ty :impredicative)
                                     :is-k (getf ty :is-k)
                                     :has-projections (getf ty :has-projections)
                                     :has-eta (getf ty :has-eta)
                                     :has-large-elim (getf ty :has-large-elim)))))
                        types)
         :ctors (mapcar (lambda (c)
                          (make-ctor-claim
                           :name (getf c :name) :level-params (getf c :level-params)
                           :type (getf c :type) :induct (getf c :induct) :cidx (getf c :cidx)
                           :num-params (getf c :num-params) :num-fields (getf c :num-fields)))
                        ctors)
         :recs (mapcar (lambda (rc)
                         (make-rec-claim
                          :name (getf rc :name) :level-params (getf rc :level-params)
                          :type (getf rc :type) :all (getf rc :all)
                          :num-params (getf rc :num-params) :num-indices (getf rc :num-indices)
                          :num-motives (getf rc :num-motives) :num-minors (getf rc :num-minors)
                          :k (getf rc :k)
                          :rules (mapcar (lambda (rule)
                                           (list (getf rule :ctor) (getf rule :nfields)
                                                 (getf rule :rhs)))
                                         (getf rc :rules))))
                       recs)))))))

;;; ------------------------------------------------------------------
;;; Header

(defun %check-header (obj)
  "OBJ is the parsed first line.  Signal MALFORMED-INPUT if it is not a
header, or UNSUPPORTED-CONSTRUCT if its format version is not 3.1.x or 3.2.x.
Return :V31 or :V32.  Fields of the header other than format.version have no
logical meaning and are not validated."
  (unless (and (json-object-p obj) (= (length (cdr obj)) 1)
               (string= (car (first (cdr obj))) "meta"))
    (%bad "the first line must be a {\"meta\": ...} header"))
  (let* ((meta (cdr (first (cdr obj))))
         (format (and (json-object-p meta) (cdr (assoc "format" (cdr meta) :test #'string=))))
         (version (and (json-object-p format)
                       (cdr (assoc "version" (cdr format) :test #'string=)))))
    (unless (stringp version) (%bad "the header has no format.version string"))
    (let* ((dot1 (position #\. version))
           (dot2 (and dot1 (position #\. version :start (1+ dot1))))
           (parts (and dot2 (list (subseq version 0 dot1) (subseq version (1+ dot1) dot2)
                                  (subseq version (1+ dot2))))))
      (unless (and parts (every (lambda (p) (and (plusp (length p)) (every #'ascii-digit-p p)))
                                parts)
                   (= (ascii-digits-to-integer (first parts)) 3))
        (unsupported "export format version ~A is not supported (need 3.1.x or 3.2.x)"
                     version))
      (case (ascii-digits-to-integer (second parts))
        (1 :v31)
        (2 :v32)
        (otherwise
         (unsupported "export format version ~A is not supported (need 3.1.x or 3.2.x)"
                      version))))))

;;; ------------------------------------------------------------------
;;; Entry point

(defun %read-line-checked (stream)
  (handler-case (read-line stream nil nil)
    (sb-int:character-decoding-error () (%bad "the line is not valid UTF-8"))))

(defun %octet-line-reader (octets)
  "A function that returns the next line of OCTETS (a byte vector) as a
string, or NIL after the last line.  Lines end at each byte 10, as for
READ-LINE: a last line without byte 10 counts, and no empty line follows a
last byte 10.  A line that is not UTF-8 is malformed."
  (let ((start 0) (n (length octets)))
    (lambda ()
      (when (< start n)
        (let ((end (or (position 10 octets :start start) n)))
          (prog1 (handler-case (sb-ext:octets-to-string octets :external-format :utf-8 :start start :end end)
                   (sb-int:character-decoding-error () (%bad "the line is not valid UTF-8")))
            (setf start (1+ end))))))))

(defun %read-record (obj)
  "Process one parsed line after the header.  Return an input item or NIL."
  (unless (json-object-p obj) (%bad "a record must be a JSON object"))
  (let ((pairs (cdr obj)))
    (flet ((has (k) (assoc k pairs :test #'string=)))
      (cond
        ((has "in") (multiple-value-call #'%read-name (%index-record pairs "in")) nil)
        ((has "il") (multiple-value-call #'%read-level (%index-record pairs "il")) nil)
        ((has "ie") (multiple-value-call #'%read-expr (%index-record pairs "ie")) nil)
        ((= (length pairs) 1) (%read-decl (car (first pairs)) (cdr (first pairs))))
        (t (%bad "a record must have exactly one kind field"))))))

(defun read-export (stream)
  "Read an export file in format 3.1.0 from STREAM (a character stream that
decodes UTF-8).  Return the list of input items in file order."
  (%read-export-lines (lambda () (%read-line-checked stream))))

(defun read-export-octets (octets)
  "READ-EXPORT for the bytes OCTETS of a file (a vector of (unsigned-byte 8))."
  (%read-export-lines (%octet-line-reader octets)))

(defun %read-export-lines (next-line)
  "READ-EXPORT on the lines that NEXT-LINE returns, one per call, NIL at the end."
  (let ((*line* 0)
        (*export-format* :v31)
        (*names* (make-hash-table :test 'eql))
        (*levels* (make-hash-table :test 'eql))
        (*exprs* (make-hash-table :test 'eql))
        (items '()))
    (setf (gethash 0 *names*) (anonymous-name)
          (gethash 0 *levels*) (level-zero))
    (loop for text = (progn (incf *line*) (funcall next-line))
          while text
          do (handler-case
                 (let ((obj (json-parse text)))
                   (if (= *line* 1)
                       (setf *export-format* (%check-header obj))
                       (let ((item (%read-record obj)))
                         (when item (push item items)))))
               (malformed-input (c) (error c))
               (unsupported-construct (c) (error c))
               (error (c) (%bad "~A" c))))
    (when (= *line* 1) (%bad "the file is empty; a header is required"))
    (nreverse items)))
