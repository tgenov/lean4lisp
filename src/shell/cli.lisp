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
;;;;     --fuel N            reduction fuel per declaration (CL kernel steps; a
;;;;                         KC engine gets N * *KC-FUEL-PER-CL-TICK* KC steps)
;;;;     --engine E          the kernel: cl (CL kernel, default), kc (KC kernel,
;;;;                         compiled), kc-ref (KC kernel on the reference
;;;;                         interpreter kc/ref/interp.lisp)
;;;;     --certify           after the engine, check every declaration again on
;;;;                         the KC reference interpreter.  Print CERTIFIED iff
;;;;                         both runs give the same verdict for every
;;;;                         declaration; else print each difference and exit 3
;;;;                         (doc/design/calculus.md §8, item 3)
;;;;     --quiet             print only the final status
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
          (if (verdict-name v) (name-to-string (verdict-name v)) "?")
          (unless (eq (verdict-category v) :ok) (verdict-category v))
          (let ((m (verdict-message v))) (and (plusp (length m)) m)))
  (when (and (eq (verdict-status v) :accepted) (verdict-axioms v))
    (format stream "  axioms: ~{~A~^, ~}~%" (mapcar #'name-to-string (verdict-axioms v))))
  (when (and (eq (verdict-status v) :accepted) (verdict-extensions v))
    (format stream "  extensions: ~{~A~^, ~}~%" (verdict-extensions v))))

(defun %stdin-utf-8 ()
  "A character stream that decodes standard input as UTF-8, whatever the
locale of the process is."
  (sb-sys:make-fd-stream 0 :input t :external-format :utf-8 :buffering :full))

(defun %ndjson-path-p (path)
  (let ((n (length path)))
    (and (> n 7) (string= ".ndjson" path :start2 (- n 7)))))

(defun check-file (path &key format (policy (make-axiom-policy)) (engine :cl) certify
                             (fuel +default-fuel+) quiet (stream *standard-output*)
                             (nat-extension :validated))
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
      (let* ((report nil) (certified-count 0)
             (verdicts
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
                                        :nat-extension nat-extension)
                     (declare (ignore env))
                     (setf report rep certified-count (or n 0))
                     vs)))
                ((string= format "ndjson")
                 ;; CHECK-INPUT maps malformed input to REJECTED and an
                 ;; unsupported format version to UNKNOWN.  Only other
                 ;; conditions while reading (I/O errors) reach these handlers.
                 (let ((items (handler-case
                                  (call-with-input
                                   (lambda (in)
                                     (multiple-value-list
                                      (check-input (lambda () (read-export in))
                                                   :policy policy :fuel fuel
                                                   :engine engine :certify certify
                                                   :nat-extension nat-extension))))
                                (file-error (c) (give-up :input "cannot read ~A: ~A" path c))
                                (stream-error (c) (give-up :input "cannot read ~A: ~A" path c)))))
                   (setf report (third items) certified-count (or (fourth items) 0))
                   (first items)))
                (t (give-up :unsupported "input format ~A is not implemented" format)))))
        (let ((status (aggregate-status verdicts)))
          (unless quiet (dolist (v verdicts) (%print-verdict v stream)))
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
          (status-exit-code status
                            (and (eq status :unknown)
                                 (some (lambda (v) (eq (verdict-category v) :internal)) verdicts)
                                 :internal)))))))

(defun print-rules (stream)
  (dolist (r (list-rules))
    (format stream "~A  (~(~A~))  ~A~%    ~A~%"
            (rule-info-name r) (rule-info-kind r) (rule-info-spec r) (rule-info-judgment r))))

(defun usage (stream)
  (format stream "usage: lean4lisp check [--format sexp|ndjson] [--engine cl|kc|kc-ref] [--certify] [--allow-axioms A,B | --no-axioms] [--allow-extensions X,Y | --no-extensions] [--nat-extension validated|assume|off] [--fuel N] [--quiet] FILE~%       lean4lisp rules~%"))

(defun main (&optional (args (rest sb-ext:*posix-argv*)))
  "Entry point.  Return an exit code."
  (handler-case
      (let ((cmd (first args)) (args (rest args)))
        (cond
          ((equal cmd "rules") (print-rules *standard-output*) 0)
          ((equal cmd "check")
           (let ((format nil) (allowed :any) (extensions :any) (fuel +default-fuel+)
                 (quiet nil) (file nil) (nat-extension :validated) (engine :cl) (certify nil))
             (loop while args
                   do (let ((a (pop args)))
                        (cond ((equal a "--format") (setf format (pop args)))
                              ((equal a "--allow-axioms")
                               (setf allowed (mapcar #'name-from-string (%split-commas (pop args)))))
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
                              ((equal a "--quiet") (setf quiet t))
                              ((equal a "--certify") (setf certify t))
                              ((equal a "--engine")
                               (let ((e (pop args)))
                                 (setf engine (cond ((equal e "cl") :cl) ((equal e "kc") :kc)
                                                    ((equal e "kc-ref") :kc-ref)
                                                    (t (usage *error-output*) (return-from main 4))))))
                              ((and (null file)
                                    (or (string= a "-")
                                        (and (plusp (length a)) (char/= (char a 0) #\-))))
                               (setf file a))
                              (t (usage *error-output*) (return-from main 4)))))
             (if file
                 (check-file file :format format :fuel fuel :quiet quiet
                                  :policy (make-axiom-policy :allowed allowed :extensions extensions)
                                  :nat-extension nat-extension :engine engine :certify certify)
                 (progn (usage *error-output*) 4))))
          (t (usage *error-output*) 4)))
    (serious-condition (c)
      (format *error-output* "internal error: ~A~%" c)
      3)))

(defparameter *checker-stack-bytes* (* 1024 1024 1024)
  "Control stack size for the checking thread.  This is reserved address
space, not committed memory.")

(defun call-with-large-stack (fn &optional (bytes *checker-stack-bytes*))
  "Call FN in a new thread whose control stack has BYTES bytes, and return
its value.  SBCL has no public API for this; we set the runtime variable
that sizes new threads.  If that fails, FN runs in the current thread; the
kernel depth limit (SOUNDNESS.md R-RES-1) still applies."
  (let ((ok (handler-case
                (progn (setf (sb-alien:extern-alien "thread_control_stack_size" sb-alien:unsigned-long)
                             bytes)
                       t)
              (serious-condition () nil))))
    (if ok
        (sb-thread:join-thread (sb-thread:make-thread fn :name "lean4lisp checker"))
        (funcall fn))))

(defun toplevel ()
  "Entry point for the saved executable.
Exit-path guarantees (SOUNDNESS.md R-RES-1, R-EXIT-1):
  * the debugger and LDB are disabled first, so no failure can wait on
    stdin or drop into a debugger;
  * any condition outside MAIN exits with code 3, never 0;
  * the image is saved with :SAVE-RUNTIME-OPTIONS T, so the SBCL runtime
    does not interpret arguments such as --help or --version."
  (sb-ext:disable-debugger)
  (let ((code (handler-case (call-with-large-stack #'main)
                (serious-condition (c)
                  (format *error-output* "internal error: ~A~%" c)
                  3))))
    (sb-ext:exit :code (if (integerp code) code 3) :abort nil)))
