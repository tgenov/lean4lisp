;;;; show.lisp -- certified statement & interface inspection (CP-1 / IP-1).
;;;;
;;;; Prints the canonical core type of a verified declaration, preceded by the
;;;; transitive closure of declarations referenced by its type (omitting
;;;; theorem proof bodies), plus the checked types of all axioms in its
;;;; transitive axiom set.  Optionally emits FIPS 180-4 SHA-256 content hashes
;;;; and checks identifier names for control/bidi/invisible character spoofing.
;;;;
;;;; Soundness TCB delta: 0 LOC.  This file only reads already-checked
;;;; CONSTANT-INFO entries from an ENV returned by CHECK-INPUT.

(in-package #:lean4lisp)

;;; ------------------------------------------------------------------
;;; Name hygiene & terminal control-character escaping

(defun suspicious-codepoint-p (cp)
  "True if Unicode code point CP is a control, bidi override/isolate,
format/default-ignorable, blank-glyph, or private-use character that can
spoof terminal output or identifier identity."
  (or (<= cp #x1F)
      (<= #x7F cp #x9F)
      (= cp #x00AD) (= cp #x034F) (= cp #x061C)
      (<= #x115F cp #x1160) (<= #x17B4 cp #x17B5) (= cp #x180E)
      (<= #x200B cp #x200F) (<= #x202A cp #x202E)
      (<= #x2060 cp #x2064) (<= #x2066 cp #x2069)
      (= cp #x2800) (= cp #x3164) (= cp #xFEFF)
      (= cp #xFFA0) (= cp #xFFFC)
      (<= #xE000 cp #xF8FF)
      (<= #xF0000 cp #xFFFFD)
      (<= #x100000 cp #x10FFFD)))

(defun sanitize-display-string (s)
  "Escape ASCII control characters (0x00..0x1F, 0x7F) as \\xHH so hostile
names cannot forge newline-delimited CLI output lines."
  (with-output-to-string (out)
    (loop for ch across s
          for cp = (char-code ch)
          do (if (or (<= cp #x1F) (= cp #x7F))
                 (format out "\\x~2,'0X" cp)
                 (write-char ch out)))))

(defun name-hygiene-issues (name)
  "Return a list of suspicious Unicode code points occurring in NAME."
  (let ((issues '()))
    (labels ((walk (n)
               (when (and n (name-component n))
                 (walk (name-prefix n))
                 (let ((c (name-component n)))
                   (when (stringp c)
                     (loop for ch across c
                           for cp = (char-code ch)
                           when (suspicious-codepoint-p cp)
                             do (pushnew cp issues)))))))
      (walk name))
    (nreverse issues)))

(defun canonical-name-string (n)
  "Canonical display string for Lean NAME, matching kc_canon_name() in
kc/ref/interp.c byte-for-byte.  ASCII control characters are escaped as \\xHH."
  (with-output-to-string (out)
    (labels ((emit (x)
               (let ((c (name-component x)))
                 (cond
                   ((null c) (write-string "[anonymous]" out))
                   ((stringp c)
                    (let ((p (name-prefix x)))
                      (when (and p (name-component p))
                        (emit p)
                        (write-char #\. out)))
                    (let ((quote-p (loop for ch across c
                                         for cp = (char-code ch)
                                         thereis (or (= cp #x2E) (= cp #x2C)
                                                     (= cp #xAB) (= cp #xBB)
                                                     (<= cp #x20) (= cp #x7F)))))
                      (when quote-p (write-char (code-char #xAB) out))
                      (loop for ch across c
                            for cp = (char-code ch)
                            do (if (or (<= cp #x1F) (= cp #x7F))
                                   (format out "\\x~2,'0X" cp)
                                   (write-char ch out)))
                      (when quote-p (write-char (code-char #xBB) out))))
                   ((integerp c)
                    (let ((p (name-prefix x)))
                      (when (and p (name-component p))
                        (emit p)
                        (write-char #\. out)))
                    (format out "~D" c))))))
      (emit n))))

;;; ------------------------------------------------------------------
;;; Zero-dependency FIPS 180-4 SHA-256

(defparameter *sha256-k*
  #(#x428a2f98 #x71374491 #xb5c0fbcf #xe9b5dba5 #x3956c25b #x59f111f1 #x923f82a4 #xab1c5ed5
    #xd807aa98 #x12835b01 #x243185be #x550c7dc3 #x72be5d74 #x80deb1fe #x9bdc06a7 #xc19bf174
    #xe49b69c1 #xefbe4786 #x0fc19dc6 #x240ca1cc #x2de92c6f #x4a7484aa #x5cb0a9dc #x76f988da
    #x983e5152 #xa831c66d #xb00327c8 #xbf597fc7 #xc6e00bf3 #xd5a79147 #x06ca6351 #x14292967
    #x27b70a85 #x2e1b2138 #x4d2c6dfc #x53380d13 #x650a7354 #x766a0abb #x81c2c92e #x92722c85
    #xa2bfe8a1 #xa81a664b #xc24b8b70 #xc76c51a3 #xd192e819 #xd6990624 #xf40e3585 #x106aa070
    #x19a4c116 #x1e376c08 #x2748774c #x34b0bcb5 #x391c0cb3 #x4ed8aa4a #x5b9cca4f #x682e6ff3
    #x748f82ee #x78a5636f #x84c87814 #x8cc70208 #x90befffa #xa4506ceb #xbef9a3f7 #xc67178f2))

(declaim (inline %u32 %rotr32))
(defun %u32 (x) (logand x #xFFFFFFFF))
(defun %rotr32 (x n)
  (logior (ash (%u32 x) (- n))
          (%u32 (ash (%u32 x) (- 32 n)))))

(defun sha256-octets (octets)
  "Compute the lowercase 64-character hex SHA-256 digest of OCTETS."
  (let* ((len (length octets))
         (bit-len (* len 8))
         (pad-len (let ((rem (mod (+ len 9) 64)))
                    (+ len 9 (if (zerop rem) 0 (- 64 rem)))))
         (buf (make-array pad-len :element-type '(unsigned-byte 8) :initial-element 0))
         (h (make-array 8 :element-type '(unsigned-byte 32)
                          :initial-contents '(#x6a09e667 #xbb67ae85 #x3c6ef372 #xa54ff53a
                                              #x510e527f #x9b05688c #x1f83d9ab #x5be0cd19)))
         (w (make-array 64 :element-type '(unsigned-byte 32) :initial-element 0)))
    (replace buf octets)
    (setf (aref buf len) #x80)
    (loop for i below 8
          do (setf (aref buf (- pad-len 1 i))
                   (logand (ash bit-len (* -8 i)) #xFF)))
    (loop for off from 0 below pad-len by 64 do
      (loop for i below 16
            for p = (+ off (* i 4))
            do (setf (aref w i)
                     (logior (ash (aref buf p) 24)
                             (ash (aref buf (+ p 1)) 16)
                             (ash (aref buf (+ p 2)) 8)
                             (aref buf (+ p 3)))))
      (loop for i from 16 below 64 do
        (let* ((w15 (aref w (- i 15)))
               (w2 (aref w (- i 2)))
               (s0 (logxor (%rotr32 w15 7) (%rotr32 w15 18) (ash w15 -3)))
               (s1 (logxor (%rotr32 w2 17) (%rotr32 w2 19) (ash w2 -10))))
          (setf (aref w i) (%u32 (+ (aref w (- i 16)) s0 (aref w (- i 7)) s1)))))
      (let ((a (aref h 0)) (b (aref h 1)) (c (aref h 2)) (d (aref h 3))
            (e (aref h 4)) (f (aref h 5)) (g (aref h 6)) (hh (aref h 7)))
        (loop for i below 64 do
          (let* ((s1 (logxor (%rotr32 e 6) (%rotr32 e 11) (%rotr32 e 25)))
                 (ch (logxor (logand e f) (logand (%u32 (lognot e)) g)))
                 (t1 (%u32 (+ hh s1 ch (aref *sha256-k* i) (aref w i))))
                 (s0 (logxor (%rotr32 a 2) (%rotr32 a 13) (%rotr32 a 22)))
                 (maj (logxor (logand a b) (logand a c) (logand b c)))
                 (t2 (%u32 (+ s0 maj))))
            (setf hh g g f f e e (%u32 (+ d t1)) d c c b b a a (%u32 (+ t1 t2)))))
        (setf (aref h 0) (%u32 (+ (aref h 0) a))
              (aref h 1) (%u32 (+ (aref h 1) b))
              (aref h 2) (%u32 (+ (aref h 2) c))
              (aref h 3) (%u32 (+ (aref h 3) d))
              (aref h 4) (%u32 (+ (aref h 4) e))
              (aref h 5) (%u32 (+ (aref h 5) f))
              (aref h 6) (%u32 (+ (aref h 6) g))
              (aref h 7) (%u32 (+ (aref h 7) hh)))))
    (with-output-to-string (out)
      (loop for x across h do (format out "~(~8,'0X~)" x)))))

(defun sha256-utf8-hex (string)
  (sha256-octets (sb-ext:string-to-octets string :external-format :utf-8)))

;;; ------------------------------------------------------------------
;;; Canonical alpha-invariant serialization (matches kc/ref/interp.c)

(defun %emit-canon-level (l out)
  (etypecase l
    (lean4lisp.kernel::level-zero (write-char #\0 out))
    (lean4lisp.kernel::level-succ
     (write-string "(S " out)
     (%emit-canon-level (lean4lisp.kernel::level-succ-of l) out)
     (write-char #\) out))
    (lean4lisp.kernel::level-max
     (write-string "(max " out)
     (%emit-canon-level (lean4lisp.kernel::level-max-lhs l) out)
     (write-char #\Space out)
     (%emit-canon-level (lean4lisp.kernel::level-max-rhs l) out)
     (write-char #\) out))
    (lean4lisp.kernel::level-imax
     (write-string "(imax " out)
     (%emit-canon-level (lean4lisp.kernel::level-imax-lhs l) out)
     (write-char #\Space out)
     (%emit-canon-level (lean4lisp.kernel::level-imax-rhs l) out)
     (write-char #\) out))
    (lean4lisp.kernel::level-param
     (write-string "(param " out)
     (write-string (canonical-name-string (lean4lisp.kernel::level-param-name l)) out)
     (write-char #\) out))))

(defun %emit-canon-str (s out)
  (write-char #\" out)
  (loop for ch across s
        for cp = (char-code ch)
        do (cond
             ((and (>= cp #x20) (<= cp #x7E) (/= cp #x22) (/= cp #x5C))
              (write-char ch out))
             (t (format out "\\u{~(~X~)}" cp))))
  (write-char #\" out))

(defun %emit-canon-expr (e out)
  (etypecase e
    (bvar (format out "#~D" (bvar-index e)))
    (fvar (format out "$~D" (fvar-id e)))
    (sort (write-string "(Sort " out) (%emit-canon-level (sort-level e) out) (write-char #\) out))
    (const (write-string "(const " out)
           (write-string (canonical-name-string (const-name e)) out)
           (dolist (l (const-levels e))
             (write-char #\Space out)
             (%emit-canon-level l out))
           (write-char #\) out))
    (app (write-char #\( out)
         (%emit-canon-expr (app-fn e) out)
         (write-char #\Space out)
         (%emit-canon-expr (app-arg e) out)
         (write-char #\) out))
    (lam (write-string "(lam " out)
         (%emit-canon-expr (binder-type e) out)
         (write-char #\Space out)
         (%emit-canon-expr (binder-body e) out)
         (write-char #\) out))
    (pi (write-string "(pi " out)
        (%emit-canon-expr (binder-type e) out)
        (write-char #\Space out)
        (%emit-canon-expr (binder-body e) out)
        (write-char #\) out))
    (let-expr (write-string "(let " out)
              (%emit-canon-expr (let-type e) out)
              (write-char #\Space out)
              (%emit-canon-expr (let-value e) out)
              (write-char #\Space out)
              (%emit-canon-expr (let-body e) out)
              (write-char #\) out))
    (nat-lit (format out "(nat ~D)" (nat-lit-value e)))
    (str-lit (write-string "(str " out) (%emit-canon-str (str-lit-value e) out) (write-char #\) out))
    (proj (write-string "(proj " out)
          (write-string (canonical-name-string (proj-struct-name e)) out)
          (format out " ~D " (proj-index e))
          (%emit-canon-expr (proj-struct e) out)
          (write-char #\) out))))

(defun canonical-constant-string (info)
  "Canonical single-line representation of checked CONSTANT-INFO.
Proof bodies of theorems and opaques are never emitted."
  (with-output-to-string (out)
    (let ((kind (constant-kind info))
          (name (canonical-name-string (constant-name info)))
          (ups (constant-level-params info)))
      (write-string (ecase kind
                      (:axiom "axiom")
                      (:theorem "theorem")
                      (:opaque "opaque")
                      (:definition "def")
                      (:inductive "inductive")
                      (:constructor "ctor")
                      (:recursor "recursor")
                      (:quot "quot"))
                    out)
      (write-char #\Space out)
      (write-string name out)
      (when ups
        (write-string " [" out)
        (loop for u in ups for i from 0
              do (when (> i 0) (write-char #\Space out))
                 (write-string (canonical-name-string u) out))
        (write-char #\] out))
      (case kind
        (:inductive
         (let ((iv (constant-extra info)))
           (format out " (params=~D indices=~D)"
                   (inductive-val-num-params iv) (inductive-val-num-indices iv))))
        (:constructor
         (let ((cv (constant-extra info)))
           (format out " (induct=~A cidx=~D params=~D fields=~D)"
                   (canonical-name-string (constructor-val-induct cv))
                   (constructor-val-cidx cv)
                   (constructor-val-num-params cv)
                   (constructor-val-num-fields cv))))
        (:recursor
         (let ((rv (constant-extra info)))
           (format out " (induct=~A)" (canonical-name-string (recursor-val-induct rv))))))
      (write-string " : " out)
      (%emit-canon-expr (constant-type info) out)
      (when (and (eq kind :definition) (constant-value info))
        (write-string " := " out)
        (%emit-canon-expr (constant-value info) out)))))

;;; ------------------------------------------------------------------
;;; Transitive type-closure collection (deterministic post-order DFS)

(defun find-constant-by-string (env target-str)
  "Find a checked constant in ENV matching TARGET-STR by exact name or
canonical/display string."
  (let* ((nm (name-from-string target-str))
         (direct (env-lookup env nm)))
    (or direct
        (loop for n in (lean4lisp.kernel::environment-order env)
              when (or (string= (name-to-string n) target-str)
                       (string= (canonical-name-string n) target-str))
                return (env-lookup env n)))))

(defun collect-type-closure (env target-name)
  "Return (VALUES closure-infos target-info axiom-infos) for TARGET-NAME in ENV.
CLOSURE-INFOS is the transitive type-closure of TARGET-NAME (excluding TARGET-NAME
itself) in deterministic post-order DFS; theorem and opaque bodies are never walked."
  (let ((visited (make-hash-table :test 'eq))
        (order '())
        (target-info (env-lookup env target-name)))
    (unless target-info
      (return-from collect-type-closure (values nil nil nil)))
    (labels ((walk-expr (e)
               (etypecase e
                 ((or bvar fvar sort nat-lit str-lit) nil)
                 (const (visit (const-name e)))
                 (app (walk-expr (app-fn e)) (walk-expr (app-arg e)))
                 ((or lam pi) (walk-expr (binder-type e)) (walk-expr (binder-body e)))
                 (let-expr (walk-expr (let-type e))
                           (walk-expr (let-value e))
                           (walk-expr (let-body e)))
                 (proj (visit (proj-struct-name e)) (walk-expr (proj-struct e)))))
             (visit (n)
               (when (gethash n visited) (return-from visit))
               (setf (gethash n visited) t)
               (let ((info (env-lookup env n)))
                 (unless info (return-from visit))
                 (walk-expr (constant-type info))
                 (case (constant-kind info)
                   (:definition (when (constant-value info) (walk-expr (constant-value info))))
                   (:inductive
                    (let ((iv (constant-extra info)))
                      (dolist (m (inductive-val-all iv)) (visit m))
                      (dolist (c (inductive-val-ctors iv)) (visit c))))
                   (:constructor
                    (visit (constructor-val-induct (constant-extra info))))
                   (:recursor
                    (visit (recursor-val-induct (constant-extra info)))))
                 (push info order))))
      (visit target-name)
      (let* ((ordered (nreverse order))
             (closure (remove target-info ordered :test #'eq))
             (ax-names (cl:sort (copy-list (constant-axioms target-info))
                                #'string< :key #'canonical-name-string))
             (ax-infos (loop for a in ax-names
                             for ai = (env-lookup env a)
                             when ai collect ai)))
        (values closure target-info ax-infos)))))

(defun %standard-axiom-name-p (name)
  (let ((s (name-to-string name)))
    (or (string= s "propext")
        (string= s "Quot.sound")
        (string= s "Classical.choice"))))

(defun show-declaration (env target-str &key (stream *standard-output*) (err *error-output*)
                                             hashes strict-names)
  "Print the certified statement closure, target signature, and transitive
axioms for TARGET-STR in checked ENV.  Returns 0 on success, 1 if TARGET-STR
is missing or STRICT-NAMES fails."
  (let ((tinfo (find-constant-by-string env target-str)))
    (unless tinfo
      (format err "error: declaration ~A not found in checked environment~%"
              (sanitize-display-string target-str))
      (return-from show-declaration 1))
    (multiple-value-bind (closure target axioms)
        (collect-type-closure env (constant-name tinfo))
      (let ((hygiene-hit nil)
            (canon-lines '()))
        (flet ((check-hygiene (info)
                 (let ((bad (name-hygiene-issues (constant-name info))))
                   (when bad
                     (setf hygiene-hit t)
                     (format err "WARNING [name-hygiene]: suspicious character~P~{ U+~4,'0X~} in name ~A~%"
                             (length bad) bad (canonical-name-string (constant-name info)))))))
          (format stream "=== CLOSURE (~D declarations) ===~%" (length closure))
          (dolist (info closure)
            (check-hygiene info)
            (let ((line (canonical-constant-string info)))
              (push line canon-lines)
              (write-line line stream)
              (when hashes
                (format stream "  sha256: ~A~%" (sha256-utf8-hex line)))))
          (format stream "=== TARGET ===~%")
          (check-hygiene target)
          (let ((tline (canonical-constant-string target)))
            (push tline canon-lines)
            (write-line tline stream)
            (when hashes
              (format stream "  sha256: ~A~%" (sha256-utf8-hex tline))))
          (format stream "=== AXIOMS (~D) ===~%" (length axioms))
          (dolist (ainfo axioms)
            (check-hygiene ainfo)
            (let ((aline (canonical-constant-string ainfo))
                  (std-p (%standard-axiom-name-p (constant-name ainfo))))
              (push aline canon-lines)
              (format stream "~A [~A]~%" aline (if std-p "standard" "non-standard"))
              (when hashes
                (format stream "  sha256: ~A~%" (sha256-utf8-hex aline)))))
          (when hashes
            (let ((block (with-output-to-string (s)
                           (loop for l in (nreverse canon-lines)
                                 do (write-line l s)))))
              (format stream "STATEMENT_SHA256: ~A~%" (sha256-utf8-hex block)))))
        (if (and strict-names hygiene-hit) 1 0)))))
