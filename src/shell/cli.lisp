;;;; cli.lisp -- command-line interface.
;;;;
;;;;   lean4lisp check [options] FILE
;;;;     FILE                a path, or - for standard input
;;;;     --format F          input syntax: sexp or ndjson (export format 3.1.0).
;;;;                         Default: ndjson if FILE ends in .ndjson, else sexp.
;;;;     --allow-axioms A,B  axiom policy: only these axioms may be used
;;;;     --no-axioms         axiom policy: no axioms may be used
;;;;     --allow-extensions X,Y  extension policy: only these extension IDs
;;;;                         (for example ext:Nat.div) may be assumed
;;;;     --no-extensions     extension policy: no extension may be assumed
;;;;     --nat-extension M   trust mode of the accelerated Nat operations:
;;;;                         validated (default), assume or off
;;;;                         (doc/design/literals.md §4)
;;;;     --fuel N            reduction fuel per declaration
;;;;     --jobs N            worker threads for the CL engine (1 = serial,
;;;;                         0 = auto-detect online CPUs; default 1) (CL kernel steps,
;;;;                         default +DEFAULT-FUEL+ = 10^8, ADR-034; a
;;;;                         KC engine gets N * *KC-FUEL-PER-CL-TICK* KC steps)
;;;;     --engine E          the kernel: cl (CL kernel, default), kc (KC kernel,
;;;;                         compiled), kc-ref (KC kernel on the reference
;;;;                         interpreter kc/ref/interp.lisp)
;;;;     --reader R          the export reader of the engine run (ndjson only):
;;;;                         cl (src/shell/export.lisp, default) or kc
;;;;                         (kernel/export.kc on the engine; needs --engine kc
;;;;                         or kc-ref).  ARCHITECTURE.md ADR-024.
;;;;     --certify           after the engine, check every declaration again on
;;;;                         the KC reference interpreter; for ndjson, the
;;;;                         reference run also reads the file again with
;;;;                         kernel/export.kc on the reference interpreter.
;;;;                         Print CERTIFIED iff both runs give the same
;;;;                         verdict for every declaration; else print each
;;;;                         difference and exit 3 (doc/design/calculus.md §8,
;;;;                         item 3)
;;;;     --certify-c         like --certify (ndjson only), but runs the
;;;;                         standalone C11 reference interpreter
;;;;                         (build/kc-interp, kc/ref/interp.c) in a separate
;;;;                         OS process (no SBCL in the certified trust chain)
;;;;     --certify-c-native  like --certify-c, but runs the KC-to-C compiled
;;;;                         native kernel (build/kc-native) for fast
;;;;                         C-runtime cross-checking
;;;;     --quiet             print only the final status
;;;;     --no-infer-cache    check without the inference cache (ADR-018); for
;;;;                         the transparency comparison on real input
;;;;     --no-whnf-cache     check without the reduction cache (ADR-020)
;;;;     --no-hints          order lazy delta by computed height only, without
;;;;                         the reducibility hints (ADR-019); for comparison.
;;;;                         CL engine only: the KC kernel always reads the
;;;;                         hints (so --certify still uses them in KC)
;;;;   lean4lisp rules       print the registered inference rules
;;;;
;;;; Exit codes: 0 accepted, 1 rejected, 2 unknown, 3 internal error,
;;;; 4 unreadable input.  See SPECIFICATION.md §9.

(in-package #:lean4lisp)

(defun %split-commas (s)
  (loop with start = 0
        for pos = (position #\, s :start start)
        collect (subseq s start pos)
        while pos do (setf start (1+ pos))))

(defun %print-verdict (v stream)
  (format stream "~A ~A~@[ [~(~A~)]~]~@[ ~A~]~%"
          (string-upcase (symbol-name (verdict-status v)))
          (if (verdict-name v) (sanitize-display-string (name-to-string (verdict-name v))) "?")
          (unless (eq (verdict-category v) :ok) (verdict-category v))
          (let ((m (verdict-message v))) (and (plusp (length m)) (sanitize-display-string m))))
  (when (and (eq (verdict-status v) :accepted) (verdict-axioms v))
    (format stream "  axioms: ~{~A~^, ~}~%"
            (mapcar (lambda (n) (sanitize-display-string (name-to-string n))) (verdict-axioms v))))
  (when (and (eq (verdict-status v) :accepted) (verdict-extensions v))
    (format stream "  extensions: ~{~A~^, ~}~%" (verdict-extensions v))))

(defun %stdin-utf-8 ()
  "A character stream that decodes standard input as UTF-8, whatever the
locale of the process is."
  (sb-sys:make-fd-stream 0 :input t :external-format :utf-8 :buffering :full))

(defun %ndjson-path-p (path)
  (let ((n (length path)))
    (and (> n 7) (string= ".ndjson" path :start2 (- n 7)))))

(defun %read-octets (path)
  "The bytes of PATH (\"-\" means standard input), as a vector of (unsigned-byte 8)."
  (if (string= path "-")
      (let ((in (sb-sys:make-fd-stream 0 :input t :element-type '(unsigned-byte 8) :buffering :full))
            (out (make-array 0 :element-type '(unsigned-byte 8) :adjustable t :fill-pointer 0))
            (buf (make-array 65536 :element-type '(unsigned-byte 8))))
        (loop for n = (read-sequence buf in)
              while (plusp n)
              do (loop for i below n do (vector-push-extend (aref buf i) out)))
        (coerce out '(simple-array (unsigned-byte 8) (*))))
      (lean4lisp.kc:kc-read-octets path)))

(defun %find-kc-c-interp ()
  "Locate the standalone C11 KC reference interpreter (build/kc-interp)."
  (let ((candidates
          (remove nil
                  (list (sb-ext:posix-getenv "L4L_KC_C_INTERP")
                        (and sb-ext:*runtime-pathname*
                             (namestring (merge-pathnames "kc-interp" sb-ext:*runtime-pathname*)))
                        "build/kc-interp"
                        (handler-case
                            (namestring (asdf:system-relative-pathname "lean4lisp" "build/kc-interp"))
                          (error () nil))))))
    (find-if #'probe-file candidates)))

(defun %find-kc-c-native ()
  "Locate the KC-to-C compiled native kernel (build/kc-native)."
  (let ((candidates
          (remove nil
                  (list (sb-ext:posix-getenv "L4L_KC_C_NATIVE")
                        (and sb-ext:*runtime-pathname*
                             (namestring (merge-pathnames "kc-native" sb-ext:*runtime-pathname*)))
                        "build/kc-native"
                        (handler-case
                            (namestring (asdf:system-relative-pathname "lean4lisp" "build/kc-native"))
                          (error () nil))))))
    (find-if #'probe-file candidates)))

(defun %find-kc-kernel-files ()
  "Locate kernel/*.kc for the external C11 reference interpreter."
  (or (handler-case
          (let ((ps (kc-kernel-pathnames)))
            (and (every #'probe-file ps) ps))
        (error () nil))
      (let ((ps (mapcar (lambda (f) (format nil "kernel/~A.kc" f)) *kc-kernel-files*)))
        (and (every #'probe-file ps) ps))))

(defun %split-tabs (line)
  (loop with start = 0
        for pos = (position #\Tab line :start start)
        collect (subseq line start pos)
        while pos do (setf start (1+ pos))))

(defun %name-to-key (n)
  "Injective ASCII key for structured Lean names, matching kc_name_key() in kc/ref/interp.c."
  (let ((comp (name-component n)))
    (cond
      ((null comp) "A")
      ((stringp comp)
       (with-output-to-string (out)
         (write-char #\S out)
         (write-string (%name-to-key (name-prefix n)) out)
         (write-char #\( out)
         (loop for i below (length comp)
               do (when (> i 0) (write-char #\_ out))
                  (format out "~D" (char-code (char comp i))))
         (write-char #\) out)))
      ((integerp comp)
       (if (and (<= (- (expt 2 62)) comp) (< comp (expt 2 62)))
           (format nil "N~A[~D]" (%name-to-key (name-prefix n)) comp)
           (format nil "N~A[~:[~;-~]0x~(~X~)]" (%name-to-key (name-prefix n)) (< comp 0) (abs comp))))
      (t "?"))))

(defun %cleanup-certify-c-handle (handle)
  "Terminate any still-running C certification child and remove its temp files."
  (when (and handle (eq (first handle) :proc))
    (destructuring-bind (tag proc tmp out-tmp) handle
      (declare (ignore tag))
      (when proc
        (when (sb-ext:process-alive-p proc)
          (sb-ext:process-kill proc 15 :process)
          (sb-ext:process-wait proc))
        (sb-ext:process-close proc))
      (when (and tmp (probe-file tmp)) (delete-file tmp))
      (when (and out-tmp (probe-file out-tmp)) (delete-file out-tmp)))))

(defun %start-certify-c (octets fuel policy nat-extension &key native)
  "Launch the standalone C11 KC interpreter (or native compiled kernel when
NATIVE is true) asynchronously on OCTETS so it runs concurrently with the
primary engine.  Return a handle for %FINISH-CERTIFY-C."
  (let ((flag (if native "--certify-c-native" "--certify-c")))
    (unless (eq nat-extension :validated)
      (return-from %start-certify-c
        (list :error (format nil "~A supports --nat-extension validated only (got ~(~A~)); use --certify"
                             flag nat-extension))))
    (let* ((allowed (axiom-policy-allowed policy))
           (no-axioms (null allowed)))
      (when (or (axiom-policy-standard-axioms policy)
                (and (not (eq allowed :any)) (not no-axioms)))
        (return-from %start-certify-c
          (list :error (format nil "~A supports default policy or --no-axioms only; use --certify for custom axiom policies" flag))))
      (let ((bin (if native (%find-kc-c-native) (%find-kc-c-interp)))
            (kfiles (unless native (%find-kc-kernel-files))))
        (unless bin
          (return-from %start-certify-c
            (list :error (if native
                             "C KC native kernel not found (run `make kc-native` or set L4L_KC_C_NATIVE)"
                             "C KC reference interpreter not found (run `make kc-c` or set L4L_KC_C_INTERP)"))))
        (unless (or native kfiles)
          (return-from %start-certify-c
            (list :error "kernel/*.kc files not found for C KC reference interpreter")))
        (let* ((tmpdir (string-right-trim "/" (or (sb-ext:posix-getenv "TMPDIR") "/tmp")))
               (stamp (format nil "~36R-~36R" (get-universal-time) (random (expt 36 8) (make-random-state t))))
               (tmp (format nil "~A/lean4lisp-certc-~A.ndjson" tmpdir stamp))
               (out-tmp (format nil "~A/lean4lisp-certc-~A.tsv" tmpdir stamp))
               (kc-fuel (* fuel *kc-fuel-per-cl-tick*))
               (c-args (append kfiles (list "--certify-export" tmp
                                            "--fuel" (format nil "~D" kc-fuel)
                                            "--jobs" "0")
                               (when no-axioms (list "--no-axioms")))))
          (with-open-file (out tmp :direction :output :element-type '(unsigned-byte 8) :if-exists :supersede)
            (write-sequence octets out))
          (let ((proc (sb-ext:run-program bin c-args
                                          :output out-tmp :if-output-exists :supersede
                                          :error *error-output* :wait nil)))
            (list :proc proc tmp out-tmp)))))))

(defun %finish-certify-c (handle verdicts)
  "Wait for HANDLE (started by %START-CERTIFY-C), compare its verdicts against
VERDICTS, and clean up temp files.  Return (VALUES report count)."
  (when (and handle (eq (first handle) :error))
    (return-from %finish-certify-c (values (list (second handle)) 0)))
  (destructuring-bind (tag proc tmp out-tmp) handle
    (declare (ignore tag))
    (unwind-protect
         (progn
           (sb-ext:process-wait proc)
           (unless (eq (sb-ext:process-status proc) :exited)
             (return-from %finish-certify-c
               (values (list (format nil "C KC interpreter ended abnormally: ~A"
                                     (sb-ext:process-status proc)))
                       0)))
           (let ((c-verdicts '())
                 (c-count nil))
             (with-open-file (in out-tmp :direction :input :external-format :utf-8)
               (loop for line = (read-line in nil nil)
                     while line
                     do (let ((cols (%split-tabs line)))
                          (cond ((and (string= (first cols) "VERDICT") (= (length cols) 5))
                                 (push (rest cols) c-verdicts))
                                ((and (string= (first cols) "COUNT") (= (length cols) 2))
                                 (setf c-count (parse-integer (second cols) :junk-allowed t)))))))
             (setf c-verdicts (nreverse c-verdicts))
             (let ((diffs '()))
               (cond
                 ((null c-count)
                  (push "C KC interpreter did not finish (missing COUNT line)" diffs))
                 ((/= c-count (length c-verdicts))
                  (push (format nil "C KC interpreter count ~D /= parsed verdicts ~D"
                                c-count (length c-verdicts)) diffs))
                 ((/= (length c-verdicts) (length verdicts))
                  (push (format nil "verdict count differs: engine ~D vs C ref ~D"
                                (length verdicts) (length c-verdicts)) diffs))
                 (t
                  (loop for v in verdicts
                        for cv in c-verdicts
                        for idx from 1
                        do (let* ((ename (if (verdict-name v) (%name-to-key (verdict-name v)) "?"))
                                  (estatus (string-upcase (symbol-name (verdict-status v))))
                                  (ecat (string-upcase (symbol-name (verdict-category v))))
                                  (eax (format nil "~{~A~^,~}"
                                               (cl:sort (mapcar #'%name-to-key (verdict-axioms v)) #'string<)))
                                  (eexts (verdict-extensions v))
                                  (cname (first cv))
                                  (cstatus (second cv))
                                  (ccat (third cv))
                                  (cax (fourth cv)))
                             (unless (and (string= ename cname)
                                          (string= estatus cstatus)
                                          (string= ecat ccat)
                                          (string= eax cax)
                                          (null eexts))
                               (push (format nil "#~D: engine (~A ~A ~A ax=[~A] ext=[~{~A~^,~}]) vs C ref (~A ~A ~A ax=[~A])"
                                             idx ename estatus ecat eax eexts cname cstatus ccat cax)
                                     diffs))))))
               (values (nreverse diffs) (or c-count 0)))))
      (when proc (sb-ext:process-close proc))
      (when (and tmp (probe-file tmp)) (delete-file tmp))
      (when (and out-tmp (probe-file out-tmp)) (delete-file out-tmp)))))

(defun %certify-with-c (octets verdicts fuel policy nat-extension &key native)
  "Re-read OCTETS and re-check every declaration in the standalone C11 KC
reference interpreter (kc/ref/interp.c) or, when NATIVE is true, the KC-to-C
compiled native kernel (build/kc-native).  Compares name, status, category,
axioms, and extensions.  Return (VALUES report count)."
  (%finish-certify-c (%start-certify-c octets fuel policy nat-extension :native native) verdicts))

(defun check-file (path &key format (policy (make-axiom-policy)) (engine :cl) certify certify-c certify-c-native
                             (fuel +default-fuel+) quiet (stream *standard-output*)
                             (nat-extension :validated) (reader :cl) (jobs 1)
                             show-name hashes strict-names)
  "Check PATH (\"-\" means standard input).  Return the exit code.
FORMAT is \"sexp\" or \"ndjson\".  If it is NIL, a path that ends in
.ndjson selects ndjson, and any other path selects sexp."
  (let ((format (or format (if (%ndjson-path-p path) "ndjson" "sexp"))))
    (flet ((give-up (category fmt &rest args)
             (format stream "UNKNOWN [~(~A~)] ~?~%" category fmt args)
             (return-from check-file (status-exit-code :unknown category)))
           (call-with-input (fn)
             (if (string= path "-")
                 (funcall fn (%stdin-utf-8))
                 (with-open-file (in path :external-format :utf-8) (funcall fn in)))))
      (let* ((report nil) (certified-count 0) (c-report nil) (c-certified-count 0) (printed 0)
             (ndjson-octets nil) (checked-env nil)
             (c-handle nil) (cn-handle nil)
             ;; Incremental output: each verdict is printed as soon as it is
             ;; decided.  The RESULT line comes last, and the exit code (from
             ;; the supervised child's status file) stays authoritative.
             (on-verdict (unless quiet
                           (lambda (v)
                             (%print-verdict v stream)
                             (finish-output stream)
                             (incf printed)))))
        (unwind-protect
             (let ((verdicts
              (cond
                ((string= format "sexp")
                 (let ((decls (handler-case
                                  (call-with-input
                                   (lambda (in) (mapcar #'parse-decl (read-surface-forms in))))
                                (file-error (c) (give-up :input "cannot read ~A: ~A" path c))
                                (surface-error (c) (give-up :input "~A" c))
                                (serious-condition (c)
                                  (give-up :input "cannot parse ~A: ~A" path c)))))
                   (multiple-value-bind (vs env rep n)
                       (check-all decls :policy policy :fuel fuel :engine engine :certify certify
                                        :nat-extension nat-extension :on-verdict on-verdict :jobs jobs)
                     (setf checked-env env report rep certified-count (or n 0))
                     vs)))
                ((string= format "ndjson")
                 ;; CHECK-INPUT maps malformed input to REJECTED and an
                 ;; unsupported format version to UNKNOWN.  Only other
                 ;; conditions while reading (I/O errors) reach these handlers.
                 ;; When only the CL reader runs (no --certify/--certify-c),
                 ;; stream directly from the file/stdin so Mathlib-sized files
                 ;; (6+ GB) are never buffered as one byte vector in the heap.
                 (if (and (eq reader :cl) (not certify) (not certify-c) (not certify-c-native))
                     (let ((items (multiple-value-list
                                   (check-input
                                    (lambda ()
                                      (handler-case (call-with-input #'read-export)
                                        (file-error (c) (give-up :input "cannot read ~A: ~A" path c))
                                        (stream-error (c) (give-up :input "cannot read ~A: ~A" path c))))
                                    :policy policy :fuel fuel :engine engine
                                    :nat-extension nat-extension
                                    :on-verdict on-verdict :jobs jobs))))
                       (setf checked-env (second items)
                             report (third items) certified-count (or (fourth items) 0))
                       (first items))
                     ;; Otherwise read the bytes once so the engine reader and
                     ;; the reference reader of --certify/--certify-c see the
                     ;; exact same bytes.
                     (let* ((octets (handler-case (%read-octets path)
                                      (file-error (c) (give-up :input "cannot read ~A: ~A" path c))
                                      (stream-error (c) (give-up :input "cannot read ~A: ~A" path c)))))
                       (when certify-c
                         (setf c-handle (%start-certify-c octets fuel policy nat-extension :native nil)))
                       (when certify-c-native
                         (setf cn-handle (%start-certify-c octets fuel policy nat-extension :native t)))
                       (let ((items (multiple-value-list
                                     (check-input (if (eq reader :kc)
                                                      (lambda () (kc-read-export octets engine))
                                                      (lambda () (read-export-octets octets)))
                                                  :policy policy :fuel fuel
                                                  :engine engine :certify certify
                                                  :reference-read (when certify
                                                                    (lambda () (kc-read-export octets :kc-ref)))
                                                  :nat-extension nat-extension
                                                  :on-verdict on-verdict :jobs jobs))))
                         (setf ndjson-octets octets
                               checked-env (second items)
                               report (third items) certified-count (or (fourth items) 0))
                         (first items)))))
                (t (give-up :unsupported "input format ~A is not implemented" format)))))
        (let ((status (aggregate-status verdicts)))
          ;; Verdicts that the callback did not print (a whole-input verdict
          ;; when reading fails) are printed now.
          (unless quiet (dolist (v (nthcdr printed verdicts)) (%print-verdict v stream)))
          (format stream "RESULT ~A (~D declarations)~%" (string-upcase (symbol-name status))
                  (length verdicts))
          (when certify
            (cond ((and (null report) (zerop certified-count))
                   (format stream "NOT CERTIFIED: no declaration was checked~%"))
                  ((null report)
                   (format stream "CERTIFIED (KC reference interpreter, ~D declarations re-checked)~%"
                           certified-count))
                  (t (format stream "CERTIFICATION FAILED: the KC reference interpreter disagrees~%")
                     (dolist (line report) (format stream "  ~A~%" line))
                     (format *error-output* "CERTIFICATION FAILED (~D differences)~%" (length report))
                     (return-from check-file 3))))
          (when certify-c
            (if (null ndjson-octets)
                (progn
                  (format stream "CERTIFICATION FAILED: --certify-c supports ndjson exports only~%")
                  (return-from check-file 4))
                (let ((h c-handle))
                  (setf c-handle nil)
                  (multiple-value-bind (crep cn) (%finish-certify-c h verdicts)
                  (setf c-report crep c-certified-count cn)
                  (cond ((and (null c-report) (zerop c-certified-count))
                         (format stream "NOT CERTIFIED: no declaration was checked~%"))
                        ((null c-report)
                         (format stream "CERTIFIED (C KC reference interpreter, ~D declarations re-checked)~%"
                                 c-certified-count))
                        (t (format stream "CERTIFICATION FAILED: the C KC reference interpreter disagrees~%")
                           (dolist (line c-report) (format stream "  ~A~%" line))
                           (format *error-output* "CERTIFICATION FAILED (~D differences)~%" (length c-report))
                           (return-from check-file 3)))))))
          (when certify-c-native
            (if (null ndjson-octets)
                (progn
                  (format stream "CERTIFICATION FAILED: --certify-c-native supports ndjson exports only~%")
                  (return-from check-file 4))
                (let ((h cn-handle))
                  (setf cn-handle nil)
                  (multiple-value-bind (crep cn) (%finish-certify-c h verdicts)
                    (setf c-report crep c-certified-count cn)
                    (cond ((and (null c-report) (zerop c-certified-count))
                           (format stream "NOT CERTIFIED: no declaration was checked~%"))
                          ((null c-report)
                           (format stream "CERTIFIED (C KC native compiled kernel, ~D declarations re-checked)~%"
                                   c-certified-count))
                          (t (format stream "CERTIFICATION FAILED: the C KC native kernel disagrees~%")
                             (dolist (line c-report) (format stream "  ~A~%" line))
                             (format *error-output* "CERTIFICATION FAILED (~D differences)~%" (length c-report))
                             (return-from check-file 3)))))))
          (let ((code (status-exit-code status
                                        (and (eq status :unknown)
                                             (some (lambda (v) (eq (verdict-category v) :internal)) verdicts)
                                             :internal))))
            (if (and show-name (zerop code))
                (show-declaration checked-env show-name :stream stream :err *error-output*
                                                        :hashes hashes :strict-names strict-names)
                code))))
          (%cleanup-certify-c-handle c-handle)
          (%cleanup-certify-c-handle cn-handle))))))

(defun print-rules (stream)
  (dolist (r (list-rules))
    (format stream "~A  (~(~A~))  ~A~%    ~A~%"
            (rule-info-name r) (rule-info-kind r) (rule-info-spec r) (rule-info-judgment r))))

(defun usage (stream)
  (format stream "usage: lean4lisp check [--format sexp|ndjson] [--engine cl|kc|kc-ref] [--reader cl|kc] [--certify] [--certify-c] [--certify-c-native] [--allow-axioms A,B | --allow-standard-axioms | --no-axioms] [--allow-extensions X,Y | --no-extensions] [--nat-extension validated|assume|off] [--fuel N] [--max-depth N] [--jobs N] [--shelve-theorems] [--plain] [--quiet] FILE~%       lean4lisp show [check-options] [--hashes] [--strict-names] FILE NAME~%       lean4lisp grade (--problem OFFICIAL.ndjson | --pin PIN.json) [--submission CANDIDATE.ndjson] --theorem THM [options]~%       lean4lisp slice|opaque-probe|opaque-slice|propose-outline|check-outline|referee-packet|check-spec|axiom-strata|bottlenecks [args...]~%       lean4lisp census [FILE.ndjson ...] [--target THM [--opaque-prune]] [-o OUT.json] [--jobs N]~%       lean4lisp port-plan FILE.ndjson [--target THM] [--profile hott|rocq|agda|constructive|pure-mltt|no-*] [--opaque-prune] [-o OUT.json]~%       lean4lisp badge FILE.ndjson [--target THM] [--opaque-prune] [--out-dir DIR] [-o SCORECARD.json]~%       lean4lisp rules~%"))

(defun %find-comprehension-script ()
  (find-if #'probe-file
           (remove nil
                   (list (sb-ext:posix-getenv "L4L_COMPREHENSION_SCRIPT")
                         "scripts/comprehension.py"
                         (handler-case
                             (namestring (asdf:system-relative-pathname "lean4lisp" "scripts/comprehension.py"))
                           (error () nil))))))

(defun %run-comprehension-cmd (cmd args)
  (let ((script (%find-comprehension-script)))
    (unless script
      (format *error-output* "error: cannot locate scripts/comprehension.py~%")
      (return-from %run-comprehension-cmd 3))
    (let ((proc (sb-ext:run-program "python3" (list* "-I" script cmd args)
                                    :search t :input t :output t :error t :wait t)))
      (let ((code (sb-ext:process-exit-code proc)))
        (if (and (integerp code) (<= 0 code 4)) code 3)))))

(defun %find-census-script ()
  (find-if #'probe-file
           (remove nil
                   (list (sb-ext:posix-getenv "L4L_CENSUS_SCRIPT")
                         "scripts/census.py"
                         (handler-case
                             (namestring (asdf:system-relative-pathname "lean4lisp" "scripts/census.py"))
                           (error () nil))))))

(defun %run-census-cmd (args)
  (let ((script (%find-census-script)))
    (unless script
      (format *error-output* "error: cannot locate scripts/census.py~%")
      (return-from %run-census-cmd 3))
    (let ((proc (sb-ext:run-program "python3" (list* "-I" script args)
                                    :search t :input t :output t :error t :wait t)))
      (let ((code (sb-ext:process-exit-code proc)))
        (if (and (integerp code) (<= 0 code 4)) code 3)))))

(defun %find-or-build-ndjson-fast ()
  (let* ((runtime-dir (and sb-ext:*runtime-pathname*
                           (make-pathname :name nil :type nil :defaults sb-ext:*runtime-pathname*)))
         (adj-bin (and runtime-dir
                       (namestring (merge-pathnames "ndjson-fast" runtime-dir))))
         (sys-bin (handler-case
                      (namestring (asdf:system-relative-pathname "lean4lisp" "build/ndjson-fast"))
                    (error () nil)))
         (found (find-if #'probe-file
                         (remove nil
                                 (list (sb-ext:posix-getenv "L4L_NDJSON_FAST")
                                       adj-bin
                                       "build/ndjson-fast"
                                       "bin/ndjson-fast"
                                       sys-bin)))))
    (if found
        (namestring (probe-file found))
        (let ((c-src (find-if #'probe-file
                              (remove nil
                                      (list "scripts/ndjson-fast.c"
                                            (handler-case
                                                (namestring (asdf:system-relative-pathname "lean4lisp" "scripts/ndjson-fast.c"))
                                              (error () nil)))))))
          (when c-src
            (let ((out-bin (or sys-bin "build/ndjson-fast"))
                  (cc (or (sb-ext:posix-getenv "CC") "cc")))
              (ensure-directories-exist out-bin)
              (let ((proc (sb-ext:run-program cc
                                              (list "-std=c11" "-O3" "-D_POSIX_C_SOURCE=200809L"
                                                    (namestring (probe-file c-src)) "-o" out-bin)
                                              :search t :output t :error t :wait t)))
                (when (and (zerop (sb-ext:process-exit-code proc)) (probe-file out-bin))
                  (namestring (probe-file out-bin))))))))))

(defun %run-fast-subcmd (subcmd args)
  (let ((bin (%find-or-build-ndjson-fast)))
    (unless bin
      (format *error-output* "error: cannot locate or build build/ndjson-fast~%")
      (return-from %run-fast-subcmd 3))
    (let ((proc (sb-ext:run-program bin (list* subcmd args)
                                    :search t :input t :output t :error t :wait t)))
      (let ((code (sb-ext:process-exit-code proc)))
        (if (and (integerp code) (<= 0 code 4)) code 3)))))

(defun main (&optional (args (rest sb-ext:*posix-argv*)))
  "Entry point.  Return an exit code."
  (handler-case
      (let ((cmd (first args)) (args (rest args)))
        (cond
          ((equal cmd "rules") (print-rules *standard-output*) 0)
          ((equal cmd "census") (%run-census-cmd args))
          ((or (equal cmd "port-plan") (equal cmd "badge")) (%run-fast-subcmd cmd args))
          ((member cmd '("slice" "opaque-probe" "opaque-slice" "propose-outline" "check-outline" "referee-packet" "check-spec" "axiom-strata" "bottlenecks" "grade") :test #'equal)
           (%run-comprehension-cmd cmd args))
          ((or (equal cmd "check") (equal cmd "show"))
           (let ((is-show (equal cmd "show"))
                 (format nil) (allowed :any) (extensions :any) (standard-axioms nil)
                 (fuel +default-fuel+) (max-depth nil) (shelve-theorems nil)
                 (quiet nil) (file nil) (show-name nil) (hashes nil) (strict-names nil)
                 (nat-extension :validated) (engine :cl) (certify nil)
                 (certify-c nil) (certify-c-native nil) (reader :cl) (jobs 1))
             (when is-show (setf quiet t))
             (loop while args
                   do (let ((a (pop args)))
                        (cond ((equal a "--format") (setf format (pop args)))
                              ((equal a "--allow-axioms")
                               (setf allowed (mapcar #'name-from-string (%split-commas (pop args)))))
                              ((equal a "--allow-standard-axioms")
                               (setf allowed (mapcar #'name-from-string '("propext" "Quot.sound" "Classical.choice"))
                                     standard-axioms t)
                               (when (eq extensions :any) (setf extensions '())))
                              ((equal a "--no-axioms")
                               ;; No axioms means no assumptions: unvalidated
                               ;; extensions are assumptions too, unless an
                               ;; explicit --allow-extensions says otherwise.
                               (setf allowed '())
                               (when (eq extensions :any) (setf extensions '())))
                              ((equal a "--allow-extensions")
                               (setf extensions (%split-commas (pop args))))
                              ((equal a "--no-extensions") (setf extensions '()))
                              ((equal a "--nat-extension")
                               (let ((m (pop args)))
                                 (setf nat-extension
                                       (cond ((equal m "validated") :validated)
                                             ((equal m "assume") :assume)
                                             ((equal m "off") :off)
                                             (t (usage *error-output*) (return-from main 4))))))
                              ((equal a "--fuel") (setf fuel (parse-integer (pop args))))
                              ((equal a "--max-depth")
                               (let ((n (parse-integer (or (pop args) "") :junk-allowed t)))
                                 (unless (and n (>= n 1))
                                   (usage *error-output*) (return-from main 4))
                                 (setf max-depth n)))
                              ((equal a "--jobs")
                               (let ((n (parse-integer (or (pop args) "") :junk-allowed t)))
                                 (unless (and n (>= n 0))
                                   (usage *error-output*) (return-from main 4))
                                 (setf jobs n)))
                              ((equal a "--quiet") (setf quiet t))
                              ((equal a "--shelve-theorems") (setf shelve-theorems t))
                              ((equal a "--hashes") (setf hashes t))
                              ((equal a "--strict-names") (setf strict-names t))
                              ((equal a "--no-infer-cache") (setf *use-infer-cache* nil))
                              ((equal a "--no-hints") (setf *use-hints* nil))
                              ((equal a "--no-whnf-cache") (setf *use-whnf-cache* nil))
                              ((equal a "--no-defeq-cache") (setf *use-defeq-cache* nil))
                              ((equal a "--plain")
                               (setf *use-infer-cache* nil
                                     *use-whnf-cache* nil
                                     *use-defeq-cache* nil
                                     *use-hints* nil))
                              ((equal a "--certify") (setf certify t))
                              ((equal a "--certify-c") (setf certify-c t))
                              ((equal a "--certify-c-native") (setf certify-c-native t))
                              ((equal a "--engine")
                               (let ((e (pop args)))
                                 (setf engine (cond ((equal e "cl") :cl) ((equal e "kc") :kc)
                                                    ((equal e "kc-ref") :kc-ref)
                                                    (t (usage *error-output*) (return-from main 4))))))
                              ((equal a "--reader")
                               (let ((r (pop args)))
                                 (setf reader (cond ((equal r "cl") :cl) ((equal r "kc") :kc)
                                                    (t (usage *error-output*) (return-from main 4))))))
                              ((and (null file)
                                    (or (string= a "-")
                                        (and (plusp (length a)) (char/= (char a 0) #\-))))
                               (setf file a))
                              ((and is-show (null show-name)
                                    (plusp (length a)) (char/= (char a 0) #\-))
                               (setf show-name a))
                              (t (usage *error-output*) (return-from main 4)))))
             ;; The KC reader gives KC values, which only a KC engine checks.
             (when (and (eq reader :kc) (eq engine :cl))
               (usage *error-output*)
               (return-from main 4))
             (if (and file (or (not is-show) show-name))
                 (let ((*max-depth* (or max-depth *max-depth*))
                       (*theorem-shelve-hook* (if shelve-theorems #'shelve-theorem-expr *theorem-shelve-hook*)))
                   (check-file file :format format :fuel fuel :quiet quiet :reader reader
                                    :policy (make-axiom-policy :allowed allowed :extensions extensions
                                                               :standard-axioms standard-axioms)
                                    :nat-extension nat-extension :engine engine :certify certify
                                    :certify-c certify-c :certify-c-native certify-c-native :jobs jobs
                                    :show-name show-name :hashes hashes :strict-names strict-names))
                 (progn (usage *error-output*) 4))))
          (t (usage *error-output*) 4)))
    (serious-condition (c)
      (format *error-output* "internal error: ~A~%" c)
      3)))

(defparameter *checker-stack-bytes* (* 1024 1024 1024)
  "Control stack size for the checking thread.  This is reserved address
space, not committed memory.")

(defparameter *stack-bytes-per-depth* 4096
  "Control stack bytes reserved for one level of *MAX-DEPTH*.  Measured
(2026-12-01, arena perf/gf3-matrix-product): about 600 bytes for each level
of the deepest kernel recursion (whnf-core, iota, proj, whnf).  The margin
covers the term walkers that run between two levels (ADR-021).")

(defun call-with-large-stack (fn &optional (bytes *checker-stack-bytes*))
  "Call FN in a new thread whose control stack has BYTES bytes, and return
its value.  SBCL has no public API for this; we set the runtime variable
that sizes new threads.  If that fails, FN runs in the current thread with
the default depth limit, and the stack may overflow first; that is UNKNOWN or
exit 3, never ACCEPTED (SOUNDNESS.md §2.2, R-RES-1)."
  (let ((ok (handler-case
                (progn (setf (sb-alien:extern-alien "thread_control_stack_size" sb-alien:unsigned-long)
                             bytes)
                       t)
              (serious-condition () nil))))
    (if ok
        ;; The depth limit follows the stack: BYTES / *STACK-BYTES-PER-DEPTH*
        ;; (262144 levels for 1 GiB), never less than the kernel default.
        (let ((depth (max *max-depth* (floor bytes *stack-bytes-per-depth*))))
          (sb-thread:join-thread
           (sb-thread:make-thread (lambda () (let ((*max-depth* depth)) (funcall fn)))
                                  :name "lean4lisp checker")))
        (funcall fn))))

(defun %tune-gc ()
  "[PERF] Let the nursery grow to 1/8 of the dynamic space (at most 1 GiB).
A real module keeps a large live heap (the expression tables of the reader),
and with SBCL's default nursery (about 50 MB) most of the time went to
garbage collection (Init.Data.Nat.Gcd: 10 s of GC in 15 s).  This changes
only when the collector runs, never a result."
  (setf (sb-ext:bytes-consed-between-gcs)
        (min (* 1024 1024 1024) (floor (sb-ext:dynamic-space-size) 8)))
  ;; A declaration that raises the live heap by more than 1/4 of the heap,
  ;; or above 1/2 of it, gets UNKNOWN (resource), not a fatal heap
  ;; exhaustion.  The copying collector needs free space of the size of the
  ;; generation that it collects, so the cap is well below the heap size.
  (setf *heap-limit* (list (floor (sb-ext:dynamic-space-size) 4)
                           (floor (sb-ext:dynamic-space-size) 2)))
  (pushnew 'note-heap-after-gc sb-ext:*after-gc-hooks*))

(defun %run-checker-in-this-process ()
  "Run MAIN with the debugger disabled.  Return an exit code; any condition
outside MAIN gives 3, never 0."
  (sb-ext:disable-debugger)
  (%tune-gc)
  (let ((code (handler-case (call-with-large-stack #'main)
                (serious-condition (c)
                  (format *error-output* "internal error: ~A~%" c)
                  3))))
    (if (and (integerp code) (<= 0 code 4)) code 3)))

(defun %status-file-path ()
  (format nil "~A/lean4lisp-status-~36R-~36R"
          (string-right-trim "/" (or (sb-ext:posix-getenv "TMPDIR") "/tmp"))
          (get-universal-time) (random (expt 36 8) (make-random-state t))))

(defun %read-status-file (path)
  "The exit code that the child wrote, or NIL if there is none."
  (with-open-file (in path :if-does-not-exist nil)
    (when in
      (let ((line (read-line in nil "")))
        (and (= (length line) 1) (digit-char-p (char line 0))
             (let ((c (digit-char-p (char line 0)))) (and (<= c 4) c)))))))

(defun %supervise (args)
  "Run the checker as a child process of the same executable and return
the exit code that the child reported through its status file.

Exit-path guarantee R-RES-2: the SBCL runtime can terminate the process
directly, for example on heap exhaustion during garbage collection, with an
arbitrary exit status (often 1, which the Lean Kernel Arena reads as
REJECTED).  The child writes its exit code to a status file as its last
action.  If the child ends without a status, this process prints UNKNOWN
and exits 3.  So a crash can never be read as ACCEPTED or REJECTED."
  (let* ((status (%status-file-path))
         (proc (sb-ext:run-program sb-ext:*runtime-pathname* args
                                   :input t :output t :error t :wait t
                                   :environment (cons (format nil "L4L_STATUS_FILE=~A" status)
                                                      (sb-ext:posix-environ))))
         (code (%read-status-file status)))
    (when (probe-file status) (delete-file status))
    (or code
        (progn
          (finish-output *standard-output*)
          (format *standard-output* "RESULT UNKNOWN (the checker process ended abnormally: ~(~A~) ~A)~%"
                  (sb-ext:process-status proc) (sb-ext:process-exit-code proc))
          3))))

(defun toplevel ()
  "Entry point for the saved executable.
Exit-path guarantees (SOUNDNESS.md R-RES-1, R-RES-2, R-EXIT-1):
  * the debugger and LDB are disabled first, so no failure can wait on
    stdin or drop into a debugger;
  * any condition outside MAIN exits with code 3, never 0;
  * the image is saved with :SAVE-RUNTIME-OPTIONS T, so the SBCL runtime
    does not interpret arguments such as --help or --version;
  * the check runs in a supervised child process (%SUPERVISE); the exit
    code comes from the child's status file, never from a crash status."
  (sb-ext:disable-debugger)
  (let ((status-file (sb-ext:posix-getenv "L4L_STATUS_FILE")))
    (if status-file
        ;; Child: check, then record the exit code as the last action.
        (let ((code (%run-checker-in-this-process)))
          ;; Test hook for the R-RES-2 guarantee (CI step "crash is not a
          ;; verdict"): end abruptly with status 1 and no status file.
          (when (sb-ext:posix-getenv "L4L_SIMULATE_CRASH")
            (sb-ext:exit :code 1 :abort t))
          (finish-output *standard-output*)
          (finish-output *error-output*)
          (with-open-file (out status-file :direction :output :if-exists :supersede)
            (format out "~D" code))
          (sb-ext:exit :code code :abort nil))
        (sb-ext:exit :code (handler-case (%supervise (rest sb-ext:*posix-argv*))
                             (serious-condition (c)
                               (format *error-output* "internal error: ~A~%" c)
                               3))
                     :abort nil))))
