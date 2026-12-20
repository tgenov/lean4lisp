;;;; scripts/kc-bootstrap-stage0.lisp
;;;;
;;;; Stage-0 Bootstrap Seed: runs the pure-KC compiler (compiler/*.kc) on the
;;;; 433-LOC reference interpreter (kc/ref/interp.lisp) to emit standalone
;;;; native Linux x86-64 static ELF64 executables directly from KC source.
;;;;
;;;; Usage:
;;;;   sbcl --script scripts/kc-bootstrap-stage0.lisp <prog.kc> <entry-expr> <out-elf> [fuel]

(require :sb-posix)
(load "kc/ref/interp.lisp")

(defparameter *compiler-files*
  '("compiler/bytes.kc"
    "compiler/elf.kc"
    "compiler/x86.kc"
    "compiler/parse.kc"
    "compiler/runtime.kc"
    "compiler/codegen.kc"))

(defun octets-to-kc-list (octets)
  (lean4lisp.kc:kc-list (coerce octets 'list)))

(defun string-to-kc-list (s)
  (lean4lisp.kc:kc-list (map 'list #'char-code s)))

(defun kc-list-to-octets (v)
  (let ((bytes '())
        (cur v))
    (loop
      (unless (simple-vector-p cur)
        (error "Expected KC List, got ~S" cur))
      (let ((tag (symbol-name (svref cur 0))))
        (cond ((string= tag "Nil") (return))
              ((string= tag "Cons")
               (push (svref cur 1) bytes)
               (setf cur (svref cur 2)))
              (t (error "Unexpected constructor ~A in byte list" tag)))))
    (coerce (nreverse bytes) '(simple-array (unsigned-byte 8) (*)))))

(defun write-elf-executable (path octets)
  (ensure-directories-exist path)
  (with-open-file (out path :direction :output :if-exists :supersede
                            :element-type '(unsigned-byte 8))
    (write-sequence octets out))
  (sb-posix:chmod path #o755))

(defun main ()
  (let ((args (cdr sb-ext:*posix-argv*)))
    (unless (>= (length args) 3)
      (format *error-output*
              "Usage: sbcl --script scripts/kc-bootstrap-stage0.lisp <prog.kc> <entry-expr> <out-elf> [fuel]~%")
      (sb-ext:exit :code 2))
    (let* ((prog-path (first args))
           (entry-str (second args))
           (out-path  (third args))
           (fuel      (if (fourth args) (parse-integer (fourth args)) 10000000000))
           (compiler  (lean4lisp.kc:kc-load-program *compiler-files*))
           (prog-bs   (octets-to-kc-list (lean4lisp.kc:kc-read-octets prog-path)))
           (entry-bs  (string-to-kc-list entry-str))
           (res       (lean4lisp.kc:kc-run compiler "compile-kc-with-entry"
                                           (list prog-bs entry-bs fuel)
                                           :fuel 10000000000)))
      (unless (and (consp res) (eq (car res) :value))
        (format *error-output* "Compiler failed: ~A~%" (lean4lisp.kc:kc-result-string res))
        (sb-ext:exit :code 1))
      (let ((elf-bytes (kc-list-to-octets (cadr res))))
        (write-elf-executable out-path elf-bytes)
        (format t "Emitted ~D-byte native x86-64 ELF64 -> ~A~%" (length elf-bytes) out-path)))))

(main)
