;;;; kc/test/reader-diff.lisp -- the CL reader and the KC reader on a corpus.
;;;;
;;;; Usage: sbcl --script kc/test/reader-diff.lisp DIR [MAX-REF-BYTES]
;;;; For every .ndjson file under DIR: the CL reader with the bridge
;;;; (src/shell/export.lisp, kc-bridge.lisp) and the KC reader
;;;; (kernel/export.kc, ARCHITECTURE.md ADR-024) on the compiled path must give
;;;; the same outcome and the same items (test/test-kc-reader.lisp,
;;;; OUTCOMES-AGREE-P).  Files of at most MAX-REF-BYTES (default 1000000) are
;;;; also read on the reference interpreter.  Exit 0 iff there is no difference.

(load (merge-pathnames "../../scripts/sbcl-env.lisp" *load-truename*))
(asdf:load-system "lean4lisp/test" :verbose nil)
(in-package #:lean4lisp.test)

(let* ((dir (second sb-ext:*posix-argv*))
       (max-ref (if (third sb-ext:*posix-argv*) (parse-integer (third sb-ext:*posix-argv*)) 1000000))
       (paths (directory (merge-pathnames "**/*.ndjson" (uiop:ensure-directory-pathname dir))))
       (bad 0) (ref 0) (classes (make-hash-table)))
  (lean4lisp::%tune-gc)
  (lean4lisp:kc-prepare-kernel)
  (lean4lisp:call-with-large-stack
   (lambda ()
     (dolist (p paths)
       (let* ((octets (lean4lisp.kc:kc-read-octets p))
              (cl (cl-reader-outcome octets))
              (engines (if (<= (length octets) max-ref) '(:kc :kc-ref) '(:kc))))
         (incf (gethash (first cl) classes 0))
         (dolist (e engines)
           (when (eq e :kc-ref) (incf ref))
           (let ((kc (kc-reader-outcome octets e)))
             (unless (outcomes-agree-p cl kc)
               (incf bad)
               (format t "DIFF ~A (~(~A~)): CL ~A, KC ~A~%" p e (outcome-label cl) (outcome-label kc)))))
         (finish-output)))))
  (format t "reader-diff: ~D files (~{~A~^, ~}), ~D also on the reference interpreter, ~D differences~%"
          (length paths)
          (loop for k being the hash-keys of classes using (hash-value v) collect (format nil "~(~A~) ~D" k v))
          ref bad)
  (sb-ext:exit :code (if (zerop bad) 0 1)))
