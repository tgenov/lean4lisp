;;;; scripts/kc-bootstrap-fixedpoint.lisp
;;;;
;;;; Stage-0 Bootstrap Seed:
;;;;   Runs compiler/*.kc on the 433-LOC reference interpreter (kc/ref/interp.lisp)
;;;;   to compile compiler/*.kc ITSELF into the standalone native x86-64 static
;;;;   ELF64 compiler binary: build/kc-cc-1.

(require :sb-posix)
(load "kc/ref/interp.lisp")

(defparameter *compiler-files*
  '("compiler/bytes.kc"
    "compiler/elf.kc"
    "compiler/x86.kc"
    "compiler/parse.kc"
    "compiler/runtime.kc"
    "compiler/codegen.kc"
    "compiler/driver.kc"))

(defun read-all-compiler-octets ()
  (let ((chunks (mapcar (lambda (p)
                          (concatenate '(vector (unsigned-byte 8))
                                       (lean4lisp.kc:kc-read-octets p)
                                       #(10)))
                        *compiler-files*)))
    (apply #'concatenate '(vector (unsigned-byte 8)) chunks)))

(defun kc-list-to-octets (v)
  (let ((bytes '()) (cur v))
    (loop
      (let ((tag (symbol-name (svref cur 0))))
        (cond ((string= tag "Nil") (return))
              ((string= tag "Cons")
               (push (svref cur 1) bytes)
               (setf cur (svref cur 2)))
              (t (error "Unexpected constructor ~A" tag)))))
    (coerce (nreverse bytes) '(simple-array (unsigned-byte 8) (*)))))

(defun main ()
  (let* ((out-path (or (second sb-ext:*posix-argv*) "build/kc-cc-1"))
         (t0 (get-internal-real-time))
         (compiler (lean4lisp.kc:kc-load-program *compiler-files*))
         (src-octets (read-all-compiler-octets))
         (src-list (lean4lisp.kc:kc-list (coerce src-octets 'list)))
         (res (lean4lisp.kc:kc-run compiler "cli-main" (list src-list) :fuel 10000000000))
         (t1 (get-internal-real-time)))
    (unless (and (consp res) (eq (car res) :value))
      (format *error-output* "Stage-0 bootstrap failed: ~A~%" (lean4lisp.kc:kc-result-string res))
      (sb-ext:exit :code 1))
    (let ((elf-bytes (kc-list-to-octets (cadr res))))
      (ensure-directories-exist out-path)
      (with-open-file (out out-path :direction :output :if-exists :supersede
                                    :element-type '(unsigned-byte 8))
        (write-sequence elf-bytes out))
      (sb-posix:chmod out-path #o755)
      (format t "Stage 0 (interp.lisp): compiled ~D bytes of compiler/*.kc -> ~D-byte native x86-64 ELF64 ~A in ~,2Fs~%"
              (length src-octets) (length elf-bytes) out-path
              (/ (- t1 t0) (float internal-time-units-per-second))))))

(main)
