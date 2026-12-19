;;;; test-show.lisp -- tests for CP-1 / IP-1 (certified show, SHA-256, name hygiene).

(in-package #:lean4lisp.test)

(deftest show-sha256-nist-vectors ()
  ;; Standard FIPS 180-4 test vectors.
  (check (string= (sha256-utf8-hex "")
                  "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"))
  (check (string= (sha256-utf8-hex "abc")
                  "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"))
  (check (string= (sha256-utf8-hex "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq")
                  "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1")))

(deftest show-closure-omits-proof-bodies-and-unrelated ()
  (multiple-value-bind (vs env)
      (check-all (decls "(axiom P () Prop)
                         (axiom Q () Prop)
                         (axiom MyAx () P)
                         (axiom Unrelated () Prop)
                         (def D () Prop P)
                         (theorem T () D MyAx)"))
    (check (every (lambda (v) (eq (verdict-status v) :accepted)) vs))
    (let* ((err (make-string-output-stream))
           (out (with-output-to-string (s)
                  (check (= 0 (show-declaration env "T" :stream s :err err :hashes t))))))
      ;; Closure includes P and D, omits Unrelated and Q.
      (check (search "axiom P : (Sort 0)" out))
      (check (search "def D : (Sort 0) := (const P)" out))
      (check (not (search "Unrelated" out)))
      (check (not (search "axiom Q" out)))
      ;; Target theorem omits its proof body (MyAx does not appear on the theorem line).
      (check (search "theorem T : (const D)" out))
      (check (not (search "theorem T : (const D) :=" out)))
      ;; Non-standard axiom appears under AXIOMS with its checked type.
      (check (search "axiom MyAx : (const P) [non-standard]" out))
      (check (search "STATEMENT_SHA256: " out))
      (check (zerop (length (get-output-stream-string err)))))))

(deftest show-name-hygiene-and-control-escaping ()
  (let* ((nl-name (name-str (anonymous-name) (format nil "Good~%RESULT ACCEPTED~%Fake")))
         (rlo-name (name-str (anonymous-name) (format nil "Safe~CName" (code-char #x202E))))
         (d1 (make-axiom-decl nl-name nil (mk-sort (level-zero))))
         (d2 (make-axiom-decl rlo-name nil (mk-sort (level-zero)))))
    (multiple-value-bind (vs env) (check-all (list d1 d2))
      (check (every (lambda (v) (eq (verdict-status v) :accepted)) vs))
      ;; Control character must be escaped (no raw newline forgery).
      (let* ((err (make-string-output-stream))
             (out (with-output-to-string (s)
                    (check (= 0 (show-declaration env (name-to-string nl-name) :stream s :err err))))))
        (check (search "\\x0ARESULT ACCEPTED\\x0A" out))
        (check (not (search (format nil "~%RESULT ACCEPTED~%") out)))
        (check (search "WARNING [name-hygiene]" (get-output-stream-string err))))
      ;; Bidi RLO triggers warning and fails under --strict-names.
      (let* ((err (make-string-output-stream))
             (code (with-output-to-string (s)
                     (declare (ignore s))
                     nil)))
        (declare (ignore code))
        (let ((rc (show-declaration env (name-to-string rlo-name)
                                    :stream (make-broadcast-stream) :err err :strict-names t)))
          (check (= rc 1))
          (check (search "U+202E" (get-output-stream-string err))))))))

(deftest show-differential-cl-vs-c11 ()
  ;; CL `show-declaration` and C11 `build/kc-interp --check-export --show --hashes`
  ;; must agree byte-for-byte on an NDJSON export.
  (let ((c-exe (lean4lisp::%find-kc-c-interp))
        (kfiles (lean4lisp::%find-kc-kernel-files))
        (ndjson (namestring (asdf:system-relative-pathname "lean4lisp" "test/data/export/inductive/lean-m3.ndjson"))))
    (when (and c-exe kfiles (probe-file ndjson))
      (multiple-value-bind (vs env)
          (check-input (lambda () (with-open-file (in ndjson :external-format :utf-8) (read-export in))))
        (check (eq (aggregate-status vs) :accepted))
        (let* ((target (name-to-string (verdict-name (car (last vs)))))
               (cl-out (with-output-to-string (s)
                         (check (= 0 (show-declaration env target :stream s :hashes t)))))
               (c-out (with-output-to-string (s)
                        (let ((proc (sb-ext:run-program
                                     c-exe (append kfiles (list "--check-export" ndjson
                                                                "--show" target "--hashes"))
                                     :output s :error nil :wait t)))
                          (check (= 0 (sb-ext:process-exit-code proc))))))
               ;; Strip C11's leading AXIOMS:/RESULT lines before "=== CLOSURE"
               (pos (search "=== CLOSURE" c-out))
               (c-show (and pos (subseq c-out pos))))
          (check (stringp c-show) "C11 output missing === CLOSURE")
          (check (string= cl-out c-show)
                 "CL and C11 --show --hashes disagree:~%CL:~%~A~%C11:~%~A" cl-out c-show))))))
