;;;; scripts/kc-self-test.lisp
;;;;
;;;; End-to-end M1 conformance test for the pure-KC -> native x86-64 ELF64 compiler.
;;;; Runs compiler/*.kc via kc/ref/interp.lisp on real kc/test/programs/*.kc cases,
;;;; executes the emitted raw ELF64 binaries directly on Linux, and checks
;;;; byte-for-byte identical output against the ;;@ oracle.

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
  (let ((bytes '()) (cur v))
    (loop
      (let ((tag (symbol-name (svref cur 0))))
        (cond ((string= tag "Nil") (return))
              ((string= tag "Cons")
               (push (svref cur 1) bytes)
               (setf cur (svref cur 2)))
              (t (error "Unexpected constructor ~A" tag)))))
    (coerce (nreverse bytes) '(simple-array (unsigned-byte 8) (*)))))

(defun write-elf (path octets)
  (ensure-directories-exist path)
  (with-open-file (out path :direction :output :if-exists :supersede
                            :element-type '(unsigned-byte 8))
    (write-sequence octets out))
  (sb-posix:chmod path #o755))

(defun run-elf (path)
  (let* ((out (make-string-output-stream))
         (proc (sb-ext:run-program path nil :output out :error :stream :wait t))
         (code (sb-ext:process-exit-code proc)))
    (unless (= code 0)
      (error "ELF ~A exited with code ~D" path code))
    (string-right-trim '(#\Newline #\Return) (get-output-stream-string out))))

(defun test-case (compiler prog-path prog-bs entry-str expected &optional (fuel 10000000000))
  (let* ((entry-bs (string-to-kc-list entry-str))
         (res (lean4lisp.kc:kc-run compiler "compile-kc-with-entry"
                                   (list prog-bs entry-bs fuel)
                                   :fuel 10000000000)))
    (unless (and (consp res) (eq (car res) :value))
      (error "Compile failed for ~A ~A: ~A" prog-path entry-str (lean4lisp.kc:kc-result-string res)))
    (let* ((elf-bytes (kc-list-to-octets (cadr res)))
           (bin-path "build/kc-self-test-bin"))
      (write-elf bin-path elf-bytes)
      (let ((got (run-elf bin-path)))
        (if (string= got expected)
            (progn
              (format t "  PASS ~A ~A -> ~A (~D B)~%" prog-path entry-str got (length elf-bytes))
              t)
            (progn
              (format *error-output* "  FAIL ~A ~A~%    expected: ~A~%    got:      ~A~%"
                      prog-path entry-str expected got)
              nil))))))

(defparameter *cases*
  '(("kc/test/programs/arith.kc"
     (("(add 2 3)" "(value 5)" 10000000000)
      ("(sub 2 3)" "(value -1)" 10000000000)
      ("(divmod 7 2)" "(value (Cons 3 (Cons 1 (Nil))))" 10000000000)
      ("(divmod -7 2)" "(value (Cons -4 (Cons 1 (Nil))))" 10000000000)
      ("(divmod 7 -2)" "(value (Cons -4 (Cons -1 (Nil))))" 10000000000)
      ("(divmod -7 -2)" "(value (Cons 3 (Cons -1 (Nil))))" 10000000000)
      ("(divmod 7 0)" "(abort (TypeError) (Cons 7 (Cons 0 (Nil))))" 10000000000)
      ("(mod0 7)" "(abort (TypeError) (Cons 7 (Cons 0 (Nil))))" 10000000000)
      ("(add 1 (Nil))" "(abort (TypeError) (Cons 1 (Cons (Nil) (Nil))))" 10000000000)
      ("(cmp 1 2)" "(value (Cons (True) (Cons (False) (Nil))))" 10000000000)
      ("(cmp 2 2)" "(value (Cons (False) (Cons (True) (Nil))))" 10000000000)
      ("(isint 5)" "(value (True))" 10000000000)
      ("(isint (Nil))" "(value (False))" 10000000000)
      ("(isint-closure)" "(value (False))" 10000000000)
      ("(lt-bad)" "(abort (TypeError) (Cons (True) (Cons 1 (Nil))))" 10000000000)
      ("(add -0 007)" "(value 7)" 10000000000)
      ("(fact 19)" "(value 121645100408832000)" 10000000000)))
    ("kc/test/programs/match.kc"
     (("(first-match (Cons 1 (Nil)))" "(value 1)" 10000000000)
      ("(first-match (Nil))" "(value 0)" 10000000000)
      ("(default (True))" "(value 100)" 10000000000)
      ("(default 5)" "(value 100)" 10000000000)
      ("(partial (Nil))" "(abort (MatchFailure) (Nil))" 10000000000)
      ("(partial 3)" "(abort (MatchFailure) 3)" 10000000000)
      ("(no-clauses 4)" "(abort (MatchFailure) 4)" 10000000000)
      ("(after-default (True))" "(value 1)" 10000000000)
      ("(pair-swap (P 1 2))" "(value (P 2 1))" 10000000000)
      ("(closure-scrutinee)" "(abort (MatchFailure) #<closure 1>)" 10000000000)))
    ("kc/test/programs/abort.kc"
     (("(simple)" "(abort (Reject) 42)" 10000000000)
      ("(in-args)" "(abort (Reject) 1)" 10000000000)
      ("(deep-abort 1000)" "(abort (Reject) 0)" 10000000000)
      ("(payload-closure)" "(abort (Reject) #<closure 1>)" 10000000000)
      ("(tag-is-int)" "(abort 7 (Nil))" 10000000000)
      ("(abort-in-tag)" "(abort (Reject) 1)" 10000000000)
      ("(let-order)" "(abort (Reject) 1)" 10000000000)
      ("(fault-tag)" "(abort (OutOfFuel) 5)" 10000000000)))
    ("kc/test/programs/closures.kc"
     (("(adder-test)" "(value 15)" 10000000000)
      ("(compose-test)" "(value 21)" 10000000000)
      ("(wrong-arity)" "(abort (TypeError) #<closure 2>)" 10000000000)
      ("(not-closure)" "(abort (TypeError) 7)" 10000000000)
      ("(return-closure)" "(value #<closure 3>)" 10000000000)
      ("(closure-in-data)" "(value (Cons #<closure 0> (Nil)))" 10000000000)
      ("(shadow 1)" "(value (Cons 2 (Cons 1 (Nil))))" 10000000000)
      ("(callerr-args-first)" "(abort (Nil) 1)" 10000000000)
      ("(thunk)" "(value 42)" 10000000000)
      ("(curry)" "(value 7)" 10000000000)))
    ("kc/test/programs/sugar.kc"
     (("(classify -5)" "(value (Cons 110 (Nil)))" 10000000000)
      ("(classify 0)" "(value (Cons 122 (Nil)))" 10000000000)
      ("(classify 9)" "(value (Cons 112 (Nil)))" 10000000000)
      ("(both (True) (False))" "(value (False))" 10000000000)
      ("(either (False) (True))" "(value (True))" 10000000000)
      ("(short-and)" "(value (False))" 10000000000)
      ("(short-or)" "(value (True))" 10000000000)
      ("(seq)" "(value 6)" 10000000000)
      ("(seq-empty)" "(value 9)" 10000000000)
      ("(if-nonbool)" "(abort (MatchFailure) 3)" 10000000000)))
    ("kc/test/programs/equal.kc"
     (("(eq (T (list 1 2) 3) (T (list 1 2) 3))" "(value (True))" 10000000000)
      ("(eq (T (list 1 2) 3) (T (list 1 2) 4))" "(value (False))" 10000000000)
      ("(eq 1 (Nil))" "(value (False))" 10000000000)
      ("(eq (Nil) 1)" "(value (False))" 10000000000)
      ("(eq (Nil) (Nil))" "(value (True))" 10000000000)
      ("(eq (True) (False))" "(value (False))" 10000000000)
      ("(eq-closure-deep)" "(abort (TypeError) (Cons (Cons 1 (Cons #<closure 1> (Nil))) (Cons (Cons 2 (Nil)) (Nil))))" 10000000000)
      ("(eq-closure-second)" "(abort (TypeError) (Cons 1 (Cons #<closure 0> (Nil))))" 10000000000)
      ("(eq-strings)" "(value (True))" 10000000000)))
    ("kc/test/programs/fuel.kc"
     (("(loop 10)" "(value 0)" 11)
      ("(loop 10)" "(abort (OutOfFuel) 0)" 10)
      ("(one)" "(value 1)" 1)
      ("(one)" "(abort (OutOfFuel) 0)" 0)
      ("(via-closure)" "(value 5)" 2)
      ("(via-closure)" "(abort (OutOfFuel) 0)" 1)
      ("(callerr-free)" "(abort (TypeError) 3)" 1)
      ("(abort-before-charge)" "(abort (Nil) 0)" 1)
      ("(forever)" "(abort (OutOfFuel) 0)" 1000)
      ("(omega)" "(abort (OutOfFuel) 0)" 1000)))
    ("kc/test/programs/lists.kc"
     (("(rev (list 1 2 3))" "(value (Cons 3 (Cons 2 (Cons 1 (Nil)))))" 10000000000)
      ("(app \"ab\" \"c\")" "(value (Cons 97 (Cons 98 (Cons 99 (Nil)))))" 10000000000)
      ("(sum-range 100)" "(value 4950)" 10000000000)
      ("(mapsq (list 1 2 3))" "(value (Cons 1 (Cons 4 (Cons 9 (Nil)))))" 10000000000)
      ("(foldl-sub 100 (list 1 2 3))" "(value 94)" 10000000000)
      ("(len \"\")" "(value 0)" 10000000000)
      ("(len \"hello, world\")" "(value 12)" 10000000000)
      ("(range 0)" "(value (Nil))" 10000000000)
      ("(nested)" "(value (Cons (Cons 1 (Nil)) (Cons (Nil) (Nil))))" 10000000000)))))

(defun main ()
  (let ((compiler (lean4lisp.kc:kc-load-program *compiler-files*))
        (passed 0)
        (total 0))
    (dolist (group *cases*)
      (let* ((prog-path (first group))
             (prog-bs (octets-to-kc-list (lean4lisp.kc:kc-read-octets prog-path))))
        (dolist (tc (second group))
          (incf total)
          (when (test-case compiler prog-path prog-bs (first tc) (second tc) (third tc))
            (incf passed)))))
    (format t "~%Pure-KC -> x86-64 ELF64 M1 suite: ~D/~D passed.~%" passed total)
    (unless (= passed total)
      (sb-ext:exit :code 1))))

(main)
