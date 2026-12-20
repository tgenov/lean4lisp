;;;; kc-driver.lisp -- the KC engines: the driver that runs the KC kernel
;;;; and the KC reader, one run at a time, and threads their results.
;;;;
;;;; Trust: this file is part of the certified path (SOUNDNESS.md §2.4, item
;;;; 6): it passes values between KC runs.  It gives every run its arguments
;;;; unchanged: the line values of the JSON step to read-header and
;;;; read-lines (the JSON step runs on the bytes of one chunk of whole lines
;;;; at a time, ADR-038), the state of one reader run to the next, each declaration
;;;; value of the reader to check-declaration, and the environment tree of
;;;; one check to the next.  It builds no term.  It decodes names (for the
;;;; verdict layer) and the assumption list of an accepted constant (for the
;;;; axiom policy).  ARCHITECTURE.md ADR-024.
;;;;
;;;; Engines (lean4lisp check --engine):
;;;;   :kc      the KC kernel compiled to CL by kc/compile.lisp (not trusted)
;;;;   :kc-ref  the KC kernel on the reference interpreter kc/ref/interp.lisp
;;;; A KC run returns (:value (Ok env')) or (:abort tag payload).  This file
;;;; does not interpret the tag: verdict.lisp maps it (calculus.md §5).  The
;;;; one exception is (NeedExtension) in the mode assume: the session runs
;;;; the check again with the extension ID allowed (see "Sessions").
;;;;   MODE    *NAT-EXTENSION* :validated :assume :off -> (NatValidated)
;;;;           (NatAssume allowed) (NatOff), the second field of (Env tree
;;;;           mode).  ASSUMPTIONS of a constant: CL names, and (Ext op) ->
;;;;           the extension ID "ext:<op>".
;;;; KC values are simple vectors #(C v1 .. vk) of the reference
;;;; interpreter (calculus.md §1); both engines accept them.

(in-package #:lean4lisp)

(defparameter *kc-kernel-files*
  '("level" "name" "expr" "subst" "context" "env" "reduce" "defeq" "infer" "decl"
    "literal" "inductive" "nested" "quot" "export")
  "The KC kernel, kernel/<name>.kc.  This is the only list of kernel files.")

(defparameter *kc-fuel-per-cl-tick* 100
  "KC fuel counts KC calls (calculus.md §4).  The CL fuel unit of --fuel is
one kernel step.  A KC run gets this many KC steps per CL unit, so the
default CL fuel 10^8 gives the default KC fuel 10^10 (C-9, ADR-034).")

(defvar *kc-reference-program* nil "The checked KC kernel program (reference interpreter).")
(defvar *kc-compiled-program* nil "The compiled KC kernel program.")

(defun kc-kernel-pathnames ()
  (mapcar (lambda (f) (namestring (asdf:system-relative-pathname
                                   "lean4lisp" (format nil "kernel/~A.kc" f))))
          *kc-kernel-files*))

(defun kc-reference-program ()
  (or *kc-reference-program*
      (setf *kc-reference-program* (lean4lisp.kc:kc-load-program (kc-kernel-pathnames)))))

(defun kc-compiled-program ()
  (or *kc-compiled-program*
      (setf *kc-compiled-program* (lean4lisp.kc:kc-compile-program (kc-kernel-pathnames)))))

(defun kc-prepare-kernel ()
  "Load and compile the KC kernel now (for example before an image is saved)."
  (kc-reference-program)
  (kc-compiled-program)
  t)

;;; ------------------------------------------------------------------
;;; Values

(defun kc-value (ctor &rest fields)
  (coerce (cons (lean4lisp.kc:kc-sym ctor) fields) 'simple-vector))

(defun kc-ctor-name (v)
  "The constructor name of a constructed KC value, or NIL."
  (and (simple-vector-p v) (plusp (length v)) (symbol-name (svref v 0))))

;;; ------------------------------------------------------------------
;;; Decoding results

(defun kc-list-items (v)
  "The elements of a KC list value."
  (loop while (equal (kc-ctor-name v) "Cons") collect (svref v 1) do (setf v (svref v 2))))

(defun kc-decode-name (v)
  (let ((c (kc-ctor-name v)))
    (cond ((equal c "Anon") (anonymous-name))
          ((equal c "Str") (name-str (kc-decode-name (svref v 1))
                                     (map 'string #'code-char (kc-list-items (svref v 2)))))
          ((equal c "Num") (name-num (kc-decode-name (svref v 1)) (svref v 2)))
          (t (error "KC result: not a name: ~S" v)))))

(defun kc-payload-message (payload)
  "A short text for an abort payload: a code point list as a string,
anything else in the printed form of calculus.md §11, cut to 300 characters."
  (let ((items (and (member (kc-ctor-name payload) '("Cons" "Nil") :test #'equal)
                    (kc-list-items payload))))
    (if (and items (every (lambda (c) (and (integerp c) (< -1 c char-code-limit))) items))
        (map 'string #'code-char items)
        (let ((s (with-output-to-string (o) (lean4lisp.kc:kc-print-value payload o))))
          (if (> (length s) 300) (concatenate 'string (subseq s 0 300) "...") s)))))

;;; ------------------------------------------------------------------
;;; Sessions: one KC environment threaded through one input
;;;
;;; The KC environment is (Env tree mode) (kernel/encoding.md §5).  The
;;; session keeps the tree.  Before each declaration it builds the
;;; environment with the mode of *NAT-EXTENSION*: (NatValidated), (NatOff),
;;; or (NatAssume allowed).  In the mode assume, the kernel aborts with
;;; (NeedExtension) and payload (Ext op) when R-NATOP needs an unvalidated
;;; operation whose ID is not in allowed.  The session then runs the check
;;; again with the ID added (at most once per operation).  Each run is
;;; deterministic and identical to the previous one up to the abort, so the
;;; final allowed list is the set of IDs that the check uses.  The kernel
;;; records allowed in the assumption set of the new constants, so the
;;; report does not depend on this loop for soundness.

(defstruct (kc-session (:constructor %make-kc-session (engine)))
  (engine :kc :type (member :kc :kc-ref) :read-only t)
  (tree (kc-value "Leaf"))
  (memo (make-hash-table :test 'eq) :read-only t))

(defun make-kc-session (engine)
  "A new session with the empty KC environment.  ENGINE is :KC or :KC-REF."
  (if (eq engine :kc) (kc-compiled-program) (kc-reference-program))
  (%make-kc-session engine))

(defun kc-mode-value (allowed)
  "The KC value of the trust mode *NAT-EXTENSION*.  ALLOWED: the extension
IDs (KC values (Ext op)) that the mode assume may use."
  (ecase *nat-extension*
    (:validated (kc-value "NatValidated"))
    (:off (kc-value "NatOff"))
    (:assume (kc-value "NatAssume" (lean4lisp.kc:kc-list allowed)))))

(defun kc-session-env (session &optional allowed)
  "The KC environment of SESSION with the current trust mode."
  (kc-value "Env" (kc-session-tree session) (kc-mode-value allowed)))

(defun kc-run-check-declaration (session env decl-value fuel)
  "Run (check-declaration env decl) on the session's engine."
  (let ((args (list env decl-value)))
    (if (eq (kc-session-engine session) :kc)
        (lean4lisp.kc:kc-compiled-run (kc-compiled-program) "check-declaration" args :fuel fuel)
        (lean4lisp.kc:kc-run (kc-reference-program) "check-declaration" args :fuel fuel))))

(defun kc-run-with-extensions (session decl-value fuel)
  "Run the check; in the mode assume, run it again for each (NeedExtension)
abort with a new ID (see the section header)."
  (loop with allowed = '()
        for r = (kc-run-check-declaration session (kc-session-env session allowed) decl-value fuel)
        do (if (and (eq *nat-extension* :assume)
                    (eq (first r) :abort)
                    (equal (kc-ctor-name (second r)) "NeedExtension")
                    (equal (kc-ctor-name (third r)) "Ext")
                    (not (member (third r) allowed :test #'lean4lisp.kc::kc-equal)))
               (push (third r) allowed)
               (return r))))

(defun kc-decode-assumptions (v)
  "The axioms (CL names) and the extension IDs (strings \"ext:Nat.div\", ...)
of the KC assumption list V (kernel/encoding.md §5)."
  (let ((axioms '()) (extensions '()))
    (dolist (item (kc-list-items v))
      (if (equal (kc-ctor-name item) "Ext")
          (push (concatenate 'string "ext:" (name-to-string (kc-decode-name (svref item 1)))) extensions)
          (push (kc-decode-name item) axioms)))
    (values (nreverse axioms) (cl:sort extensions #'string<))))

(defun kc-session-check (session decl fuel)
  "Check DECL (an input item: DECL, INDUCTIVE-DECL or QUOT-DECL) with the KC kernel.  FUEL is in CL units.
On (Ok env'): store the tree of env' in SESSION and return :OK, the axiom
set of the new constant (a list of CL names) and its extension IDs (a list
of strings).  On an abort: return :ABORT, the tag name (a string, for
example \"Reject\") and a message.  The verdict layer maps the tag
(verdict.lisp)."
  (let* ((kc-fuel (* fuel *kc-fuel-per-cl-tick*))
         ;; A KC-ITEM (the KC reader) is checked as the reader built it: no
         ;; translation and no decoding is between the file and the kernel.
         (value (if (kc-item-p decl) (kc-item-value decl) (kc-encode-decl decl (kc-session-memo session))))
         (r (kc-run-with-extensions session value kc-fuel)))
    (if (and (eq (first r) :value) (equal (kc-ctor-name (second r)) "Ok")
             (equal (kc-ctor-name (svref (second r) 1)) "Env"))
        (let* ((env (svref (second r) 1))
               (constant (kc-env-lookup session env (if (kc-item-p decl)
                                                        (kc-item-kc-name decl)
                                                        (kc-encode-name (input-name decl))))))
          (setf (kc-session-tree session) (svref env 1))
          (multiple-value-bind (axioms extensions) (kc-decode-assumptions (svref constant 8))
            (values :ok axioms extensions)))
        (values :abort
                (if (eq (first r) :abort) (or (kc-ctor-name (second r)) "?") "BadResult")
                (if (eq (first r) :abort) (kc-payload-message (third r)) "the kernel returned no (Ok env)")))))

(defun kc-env-lookup (session env name)
  "The constant for NAME (a KC name value) in the KC environment ENV, read
with the kernel's own env-lookup on the session's engine.  Used only to
report the axiom set of the constant just added."
  (let* ((args (list env name))
         (r (if (eq (kc-session-engine session) :kc)
                (lean4lisp.kc:kc-compiled-run (kc-compiled-program) "env-lookup" args)
                (lean4lisp.kc:kc-run (kc-reference-program) "env-lookup" args))))
    (if (and (eq (first r) :value) (equal (kc-ctor-name (second r)) "Some"))
        (svref (second r) 1)
        (error "KC result: ~A is not in the environment" (name-to-string (kc-decode-name name))))))

;;; ------------------------------------------------------------------
;;; The KC reader (kernel/export.kc, ARCHITECTURE.md ADR-024)
;;;
;;; KC-READ-EXPORT runs (read-export lines) once, on the compiled path or on
;;; the reference interpreter.  lines comes from the JSON step of the
;;; reference interpreter (KC-JSON-LINES, calculus.md §10 C-14).  Each
;;; (Check name names decl) item becomes a KC-ITEM: the driver gives
;;; decl, unchanged, to check-declaration (one run per item, because an
;;; abort ends a KC run: KC has no construct that catches it).  The names
;;; are decoded to CL names only for the bookkeeping of the verdict layer
;;; (V-4, V-5, V-6, messages).  The names that an item declares (V-5) come
;;; from the reader; the constants that it uses (V-4, V-6) are computed here
;;; from decl (KC-DECL-CONSTANTS).
;;; A (Pending names unsafe) item becomes a PENDING-ITEM.  A reader abort
;;; signals the condition of its tag (*KC-ABORT-CONDITIONS*), so CHECK-INPUT
;;; gives one verdict for the whole file (SPECIFICATION.md §8.6).

(defstruct (kc-item (:constructor make-kc-item (value kc-name name names constants)))
  "One (Check name names decl) item of the KC reader.  VALUE is decl
and KC-NAME is name, as KC values.  NAME, NAMES and CONSTANTS are CL names."
  (value nil :read-only t)
  (kc-name nil :read-only t)
  (name nil :read-only t)
  (names '() :read-only t)
  (constants '() :read-only t))

(defun item-name (item)
  "The name that the verdict for ITEM reports."
  (if (kc-item-p item) (kc-item-name item) (input-name item)))

(defun item-names (item)
  "Every name that ITEM declares or claims (V-5, MARK-FAILED)."
  (if (kc-item-p item) (kc-item-names item) (input-names item)))

(defun item-constants (item)
  "The constants that ITEM uses, with the constants of its literals (V-4, V-6)."
  (if (kc-item-p item) (kc-item-constants item) (input-constants item)))

(defparameter *kc-read-fuel-per-line* 1000000
  "KC fuel of each reader run, per line of the run.  The reader takes some
thousand steps for a line; OutOfFuel gives UNKNOWN [resource] for the
whole file.")

(defparameter *kc-read-chunk-lines* 20000
  "Lines per read-lines run.  One very large argument is slow on the
reference interpreter: its hash-consing table (calculus.md C-13 S-1) has a
memory bound, and a value larger than the bound is walked again after each
clear.  So the driver gives the lines in chunks (kernel/export.kc
read-export: the same result).  The JSON step also runs per chunk, so only
the line values of one chunk are in memory (WP-CERTIFY: the line values of
all of Init need more than 11 GB).")

(defun kc-lines-end (octets start k)
  "The index in OCTETS just after the K-th byte 10 at or after START, or the
length of OCTETS if there are fewer.  Each chunk of the reader is the bytes
from one such index to the next, so it holds whole lines (KC-READ-EXPORT)."
  (let ((n (length octets)))
    (loop repeat k
          while (< start n)
          do (setf start (1+ (or (position 10 octets :start start) (1- n)))))
    start))

(defun kc-read-export (octets engine)
  "Read the export file OCTETS (a byte vector) with kernel/export.kc on
ENGINE (:KC compiled, :KC-REF reference interpreter).  Return the list of
input items (KC-ITEMs and PENDING-ITEMs) in file order.  A reader abort
signals the condition of its tag.
The runs are read-header on line 1, read-lines on each chunk of the later
lines in file order, then read-items; the state that one run returns is the
argument of the next run, unchanged.  By the contract of read-lines this is
(read-export lines).  An empty file runs read-export itself.
lines is the JSON step of the whole file: (kc-json-lines octets).  The driver
runs the JSON step on the bytes of each chunk instead: a chunk starts at the
start of the file or just after a byte 10 and ends just after a byte 10 or
at the end of the file (KC-LINES-END).  The JSON step splits at each byte 10
and drops only an empty last line, so the lines of the chunks, in order, are
the lines of the file (test kc-reader-chunked-json-step)."
  (labels ((run (name args nlines)
             (let* ((fuel (* *kc-read-fuel-per-line* (max 1 nlines)))
                    (r (if (eq engine :kc)
                           (lean4lisp.kc:kc-compiled-run (kc-compiled-program) name args :fuel fuel)
                           (lean4lisp.kc:kc-run (kc-reference-program) name args :fuel fuel))))
               (unless (eq (first r) :value)
                 (%signal-kc-abort (or (kc-ctor-name (second r)) "?") (kc-payload-message (third r))))
               (second r)))
           (lines (start end) (lean4lisp.kc:kc-json-lines (subseq octets start end))))
    (let* ((size (length octets))
           (result
             (if (zerop size)
                 (run "read-export" (list (lean4lisp.kc:kc-list '())) 1)
                 (let* ((end (kc-lines-end octets 0 1))
                        (st (run "read-header" (list (first (kc-list-items (lines 0 end)))) 1))
                        (n 2))
                   (loop while (< end size)
                         do (let* ((start end)
                                   (chunk (lines start (setf end (kc-lines-end octets start *kc-read-chunk-lines*))))
                                   (count (length (kc-list-items chunk))))
                              (setf st (run "read-lines" (list chunk n st) count)
                                    n (+ n count))))
                   (run "read-items" (list st) 1)))))
      (unless (equal (kc-ctor-name result) "Items")
        (%signal-kc-abort "BadResult" "the reader returned no (Items)"))
      (mapcar #'kc-input-item (kc-list-items (svref result 1))))))

(defun kc-input-item (v)
  "The KC-ITEM or PENDING-ITEM of the reader item V."
  (flet ((names (list) (mapcar #'kc-decode-name (kc-list-items list))))
    (cond ((equal (kc-ctor-name v) "Check")
           (make-kc-item (svref v 3) (svref v 1) (kc-decode-name (svref v 1))
                         (names (svref v 2)) (kc-decl-constants (svref v 3))))
          ((equal (kc-ctor-name v) "Pending")
           (let ((unsafe (equal (kc-ctor-name (svref v 2)) "True")))
             (make-pending-item :kc (names (svref v 1))
                                (if unsafe
                                    "unsafe/partial declarations are outside proof checking"
                                    "an inductive record without types is not supported")
                                nil unsafe)))
          (t (error "KC result: not a reader item: ~S" v)))))

(defparameter *literal-constant-names*
  '((:nat "Nat" "Nat.zero" "Nat.succ")
    (:str "Char" "Char.ofNat" "List.nil" "List.cons" "String.ofList")
    (:ba "List.nil" "List.cons" "Array.mk" "UInt8" "UInt8.ofNat" "ByteArray" "ByteArray.mk"))
  "The constants that a literal abbreviates (EXPR-LITERAL-CONSTANTS).")

(defun kc-decl-constants (decl)
  "The CL names of the constants that the KC declaration DECL uses, with the
constants that its literals abbreviate: the same set as INPUT-CONSTANTS of
the CL item (for an inductive block: the types, the constructor types, the
rec claim types and the rule right-hand sides).  Bookkeeping for V-4 and
V-6 only: a missing name can give REJECTED instead of UNKNOWN, never
ACCEPTED, because a constant that failed is not in the KC environment."
  (let ((seen (make-hash-table :test 'eq)) (names (make-hash-table :test 'eq))
        (todo '()) (nat nil) (str nil) (ba nil))
    (flet ((add (e) (push e todo))
           (field (v i) (svref v i)))
      (let ((c (kc-ctor-name decl)))
        (cond ((equal c "Declaration")
               (add (field decl 4))
               (when (equal (kc-ctor-name (field decl 5)) "Some") (add (field (field decl 5) 1))))
              ((equal c "QuotDecl") (add (field decl 3)))
              ((equal c "InductiveDecl")
               (dolist (ty (kc-list-items (field decl 3)))
                 (add (field ty 2))
                 (dolist (ctor (kc-list-items (field ty 3))) (add (field ctor 2))))
               (let ((claims (field decl 4)))
                 (when (equal (kc-ctor-name claims) "Claims")
                   (dolist (rc (kc-list-items (field claims 3)))
                     (add (field rc 3))
                     (dolist (rule (kc-list-items (field rc 9))) (add (field rule 3)))))))))
      (loop while todo
            do (let ((e (pop todo)))
                 (unless (gethash e seen)
                   (setf (gethash e seen) t)
                   (let ((c (kc-ctor-name e)))
                     (cond ((equal c "Const") (setf (gethash (kc-decode-name (field e 1)) names) t))
                           ((equal c "NatLit") (setf nat t))
                           ((equal c "StrLit") (setf str t))
                           ((equal c "ByteArrayLit") (setf ba t))
                           ((member c '("App" "Lam" "Pi") :test #'equal) (add (field e 1)) (add (field e 2)))
                           ((equal c "Let") (add (field e 1)) (add (field e 2)) (add (field e 3)))
                           ((equal c "Proj") (add (field e 3))))))))
      (dolist (group *literal-constant-names*)
        (when (ecase (first group)
                (:nat (or nat str ba))
                (:str str)
                (:ba (or ba str)))
          (dolist (n (rest group)) (setf (gethash (name-from-string n) names) t))))
      (loop for n being the hash-keys of names collect n))))
