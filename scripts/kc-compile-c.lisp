;;;; scripts/kc-compile-c.lisp -- compile KC programs to standalone C11 code
;;;; included by kc/ref/interp.c (-DKC_NATIVE_GENERATED="...").
;;;;
;;;; Usage:
;;;;   sbcl --dynamic-space-size 4096 --script scripts/kc-compile-c.lisp \
;;;;        OUTPUT.c FILE1.kc FILE2.kc ...

(load (merge-pathnames "../kc/ref/interp.lisp" *load-truename*))

(in-package #:lean4lisp.kc)

(defparameter *small-int-min* (- (ash 1 62)))
(defparameter *small-int-max* (1- (ash 1 62)))

(defun c-escape-string (s)
  (with-output-to-string (out)
    (loop for ch across s do
      (case ch
        (#\\ (write-string "\\\\" out))
        (#\" (write-string "\\\"" out))
        (#\Newline (write-string "\\n" out))
        (#\Return (write-string "\\r" out))
        (#\Tab (write-string "\\t" out))
        (otherwise (write-char ch out))))))

(defun c-safe-ident (s)
  (with-output-to-string (out)
    (loop for ch across s do
      (if (or (alphanumericp ch) (char= ch #\_))
          (write-char ch out)
          (write-char #\_ out)))))

(defstruct cgen
  (tmp 0)
  (lbl 0)
  (lam-counter 0)
  (lams '())        ; list of (id fn-name body-code)
  (bigints (make-hash-table :test 'eql)) ; integer -> "BIGINT_k"
  (nbigints 0)
  (ctor-idx (make-hash-table :test 'eq)) ; sym -> (idx arity)
  (fn-idx (make-hash-table :test 'eq))   ; sym -> (idx c-name arity memo-p)
  (has-tail nil))

(defun fresh-tmp (cg)
  (format nil "t~D" (incf (cgen-tmp cg))))

(defun fresh-lbl (cg)
  (format nil "L~D" (incf (cgen-lbl cg))))

(defun intern-bigint (cg n)
  (or (gethash n (cgen-bigints cg))
      (let ((name (format nil "BIGINT_~D" (incf (cgen-nbigints cg)))))
        (setf (gethash n (cgen-bigints cg)) name)
        name)))

(defun free-vars (node bound)
  "Return ordered list of free KC variable symbols in NODE not in BOUND."
  (let ((seen (make-hash-table :test 'eq))
        (acc '()))
    (labels ((walk (e b)
               (case (car e)
                 (:int nil)
                 (:var
                  (let ((x (second e)))
                    (when (and (not (member x b :test #'eq))
                               (not (gethash x seen)))
                      (setf (gethash x seen) t)
                      (push x acc))))
                 ((:con :global :prim)
                  (dolist (a (cddr e)) (walk a b)))
                 (:call
                  (walk (second e) b)
                  (dolist (a (cddr e)) (walk a b)))
                 (:let
                  (walk (third e) b)
                  (walk (fourth e) (cons (second e) b)))
                 (:abort
                  (walk (second e) b)
                  (walk (third e) b))
                 (:lam
                  (walk (third e) (append (second e) b)))
                 (:match
                  (walk (second e) b)
                  (dolist (cl (cddr e))
                    (if (eq (car cl) :default)
                        (walk (second cl) b)
                        (walk (third cl) (append (second cl) b))))))))
      (walk node bound))
    (nreverse acc)))

(defun ctor-sym-var (cg csym)
  (format nil "SYM_~D" (first (gethash csym (cgen-ctor-idx cg)))))

(defun ctor-con0-var (cg csym)
  (format nil "CON0_~D" (first (gethash csym (cgen-ctor-idx cg)))))

(defun trivial-val-expr (cg node env)
  "If NODE is a pure constant or variable with no side effects, return its C expression; else NIL."
  (case (car node)
    (:int
     (let ((n (second node)))
       (if (and (<= *small-int-min* n) (<= n *small-int-max*))
           (format nil "VAL_SMALL(~DLL)" n)
           (intern-bigint cg n))))
    (:var
     (or (cdr (assoc (second node) env :test #'eq))
         (error "unbound variable ~A" (second node))))
    (:con
     (when (null (cddr node))
       (ctor-con0-var cg (second node))))
    (otherwise nil)))

(defun emit-eval-arg (cg node env out)
  "Evaluate NODE to a C expression (binding a fresh Val tmp if non-trivial)."
  (or (trivial-val-expr cg node env)
      (let ((tmp (fresh-tmp cg)))
        (emit-expr cg node env tmp nil nil out)
        tmp)))

(defun emit-eval-args (cg args env out)
  "Evaluate ARGS strictly left-to-right; return list of C value expressions.
If multiple arguments exist and any later one is non-trivial, bind earlier
expressions to temporaries to preserve exact left-to-right evaluation order."
  (let ((n (length args)))
    (cond
      ((= n 0) '())
      ((= n 1) (list (emit-eval-arg cg (first args) env out)))
      (t
       (loop for a in args
             collect (let ((triv (trivial-val-expr cg a env)))
                       (if triv
                           triv
                           (let ((tmp (fresh-tmp cg)))
                             (emit-expr cg a env tmp nil nil out)
                             tmp))))))))

(defun prim-c-fn (psym)
  (let ((name (symbol-name psym)))
    (cond
      ((string= name "+") "kc_add")
      ((string= name "-") "kc_sub")
      ((string= name "*") "kc_mul")
      ((string= name "div") "kc_div")
      ((string= name "mod") "kc_mod")
      ((string= name "<") "kc_lt")
      ((string= name "=") "kc_eq")
      ((string= name "equal") "kc_equal_p")
      ((string= name "int?") "kc_intp")
      (t (error "unknown primitive ~A" name)))))

(defun emit-assign-or-ret (dst expr-str out)
  (if (eq dst :return)
      (format out "  return ~A;~%" expr-str)
      (format out "  Val ~A = ~A;~%" dst expr-str)))

(defun emit-set-or-ret (dst expr-str out)
  "Like emit-assign-or-ret, but DST is already declared."
  (if (eq dst :return)
      (format out "  return ~A;~%" expr-str)
      (format out "  ~A = ~A;~%" dst expr-str)))

(defun emit-expr-into (cg node env dst tail-fn tail-params out)
  "Emit NODE storing result into already-declared variable DST, or returning if DST is :return."
  (case (car node)
    ((:int :var)
     (emit-set-or-ret dst (trivial-val-expr cg node env) out))
    (:con
     (let* ((csym (second node))
            (args (cddr node))
            (k (length args)))
       (if (= k 0)
           (emit-set-or-ret dst (ctor-con0-var cg csym) out)
           (let ((cargs (emit-eval-args cg args env out))
                 (svar (ctor-sym-var cg csym)))
             (cond
               ((= k 1)
                (emit-set-or-ret dst (format nil "mk_con1(~A, ~A)" svar (first cargs)) out))
               ((= k 2)
                (emit-set-or-ret dst (format nil "mk_con2(~A, ~A, ~A)" svar (first cargs) (second cargs)) out))
               ((= k 3)
                (emit-set-or-ret dst (format nil "mk_con3(~A, ~A, ~A, ~A)" svar (first cargs) (second cargs) (third cargs)) out))
               (t
                (let ((arr (fresh-tmp cg)))
                  (format out "  Val ~A[~D] = { ~{~A~^, ~} };~%" arr k cargs)
                  (emit-set-or-ret dst (format nil "mk_con(~A, ~D, ~A)" svar k arr) out))))))))
    (:prim
     (let* ((psym (second node))
            (cargs (emit-eval-args cg (cddr node) env out)))
       (emit-set-or-ret dst (format nil "~A(~{~A~^, ~})" (prim-c-fn psym) cargs) out)))
    (:global
     (let* ((gsym (second node))
            (cargs (emit-eval-args cg (cddr node) env out)))
       (if (and (eq dst :return) tail-fn (eq gsym tail-fn))
           (progn
             (setf (cgen-has-tail cg) t)
             (let ((tmps (loop for a in cargs collect
                               (let ((tvar (fresh-tmp cg)))
                                 (format out "  Val ~A = ~A;~%" tvar a)
                                 tvar))))
               (loop for p in tail-params for tv in tmps do
                 (format out "  ~A = ~A;~%" p tv))
               (format out "  goto _tail;~%")))
           (let ((cname (second (gethash gsym (cgen-fn-idx cg)))))
             (emit-set-or-ret dst (format nil "~A(~{~A~^, ~})" cname cargs) out)))))
    (:abort
     (let ((cargs (emit-eval-args cg (list (second node) (third node)) env out)))
       (format out "  kc_native_abort(~A, ~A);~%" (first cargs) (second cargs))))
    (:let
     (let* ((x (second node))
            (vx (fresh-tmp cg)))
       (emit-expr cg (third node) env vx nil nil out)
       (format out "  (void)~A;~%" vx)
       (emit-expr-into cg (fourth node) (cons (cons x vx) env) dst tail-fn tail-params out)))
    (:lam
     (let* ((params (second node))
            (body (third node))
            (fvs (free-vars node '()))
            (cap-exprs (mapcar (lambda (fv)
                                 (or (cdr (assoc fv env :test #'eq))
                                     (error "unbound free var ~A" fv)))
                               fvs))
            (ncaps (length fvs))
            (arity (length params))
            (lam-id (incf (cgen-lam-counter cg)))
            (lam-name (format nil "kclam_~D" lam-id))
            (lam-body
             (with-output-to-string (lout)
               (format lout "static Val ~A(const Val *_caps, const Val *_args) {~%" lam-name)
               (format lout "  (void)_caps; (void)_args;~%")
               (format lout "  KC_TICK();~%")
               (let ((lenv '()))
                 (loop for fv in fvs for i from 0 do
                   (let ((cv (fresh-tmp cg)))
                     (format lout "  Val ~A = _caps[~D]; (void)~A;~%" cv i cv)
                     (push (cons fv cv) lenv)))
                 (loop for p in params for i from 0 do
                   (let ((pv (fresh-tmp cg)))
                     (format lout "  Val ~A = _args[~D]; (void)~A;~%" pv i pv)
                     (push (cons p pv) lenv)))
                 (emit-expr-into cg body lenv :return nil nil lout))
               (format lout "}~%"))))
       (push (list lam-id lam-name lam-body) (cgen-lams cg))
       (if (= ncaps 0)
           (emit-set-or-ret dst (format nil "kc_mk_closure(~D, ~A, 0, NULL)" arity lam-name) out)
           (let ((arr (fresh-tmp cg)))
             (format out "  Val ~A[~D] = { ~{~A~^, ~} };~%" arr ncaps cap-exprs)
             (emit-set-or-ret dst (format nil "kc_mk_closure(~D, ~A, ~D, ~A)" arity lam-name ncaps arr) out)))))
    (:call
     (let* ((all (emit-eval-args cg (cons (second node) (cddr node)) env out))
            (fexpr (first all))
            (aexprs (rest all))
            (k (length aexprs)))
       (if (= k 0)
           (emit-set-or-ret dst (format nil "kc_call_closure(~A, 0, NULL)" fexpr) out)
           (let ((arr (fresh-tmp cg)))
             (format out "  Val ~A[~D] = { ~{~A~^, ~} };~%" arr k aexprs)
             (emit-set-or-ret dst (format nil "kc_call_closure(~A, ~D, ~A)" fexpr k arr) out)))))
    (:match
     (let* ((scrut (emit-eval-arg cg (second node) env out))
            (clauses (cddr node))
            (con-clauses (remove-if (lambda (c) (eq (car c) :default)) clauses))
            (def-clause (find-if (lambda (c) (eq (car c) :default)) clauses))
            (all-con0 (and con-clauses
                           (every (lambda (c) (= (second (gethash (first c) (cgen-ctor-idx cg))) 0))
                                  con-clauses))))
       (cond
         ;; Fast path: all constructor clauses are 0-arg singletons (e.g. Bool, Ordering, Mode)
         (all-con0
          (loop for cl in con-clauses for i from 0 do
            (let ((con0 (ctor-con0-var cg (first cl))))
              (format out "  ~Aif (~A == ~A) {~%" (if (= i 0) "" "else ") scrut con0)
              (emit-expr-into cg (third cl) env dst tail-fn tail-params out)
              (format out "  }~%")))
          (format out "  else {~%")
          (if def-clause
              (emit-expr-into cg (second def-clause) env dst tail-fn tail-params out)
              (format out "  kc_native_abort(g_val_matchfail, ~A);~%" scrut))
          (format out "  }~%"))
         ;; General path: constructor match + optional default via single label
         (t
          (let ((def-lbl (fresh-lbl cg))
                (end-lbl (unless (eq dst :return) (fresh-lbl cg))))
            (when con-clauses
              (let ((tagv (fresh-tmp cg)))
                (format out "  if (!val_is_con(~A)) goto ~A;~%" scrut def-lbl)
                (format out "  { uint32_t ~A = VAL_TO_OBJ(~A)->tag;~%" tagv scrut)
                (loop for cl in con-clauses for i from 0 do
                  (let* ((csym (first cl))
                         (pvars (second cl))
                         (body (third cl))
                         (svar (ctor-sym-var cg csym)))
                    (format out "  ~Aif (~A == ~A) {~%" (if (= i 0) "" "else ") tagv svar)
                    (let ((benv env))
                      (when pvars
                        (let ((cov (fresh-tmp cg)))
                          (format out "  ConObj *~A = (ConObj *)VAL_TO_OBJ(~A);~%" cov scrut)
                          (loop for pv in pvars for fi from 0 do
                            (let ((cv (fresh-tmp cg)))
                              (format out "  Val ~A = ~A->fields[~D]; (void)~A;~%" cv cov fi cv)
                              (push (cons pv cv) benv)))))
                      (emit-expr-into cg body benv dst tail-fn tail-params out))
                    (when end-lbl (format out "  goto ~A;~%" end-lbl))
                    (format out "  }~%")))
                (format out "  else goto ~A; }~%" def-lbl)))
            (format out "  ~A:~%" def-lbl)
            (if def-clause
                (emit-expr-into cg (second def-clause) env dst tail-fn tail-params out)
                (format out "  kc_native_abort(g_val_matchfail, ~A);~%" scrut))
            (when end-lbl
              (format out "  ~A:;~%" end-lbl)))))))
    (otherwise (error "unknown core node ~S" node))))

(defun emit-expr (cg node env dst tail-fn tail-params out)
  "Declare Val DST (if not :return) and emit NODE into it."
  (if (eq dst :return)
      (emit-expr-into cg node env :return tail-fn tail-params out)
      (let ((triv (trivial-val-expr cg node env)))
        (if triv
            (format out "  Val ~A = ~A;~%" dst triv)
            (progn
              (format out "  Val ~A = 0;~%" dst)
              (emit-expr-into cg node env dst nil nil out))))))

(defun compile-kc-to-c (out-path kc-paths)
  (let* ((table (kc-load-program kc-paths))
         (cg (make-cgen))
         (ctors '())
         (globals '()))
    (maphash (lambda (sym info)
               (case (car info)
                 (:ctor (push (list sym (second info)) ctors))
                 (:global (push (list sym (second info) (third info) (fourth info)) globals))))
             table)
    (setf ctors (sort ctors #'string< :key (lambda (x) (symbol-name (first x)))))
    (setf globals (sort globals #'string< :key (lambda (x) (symbol-name (first x)))))

    (loop for (csym arity) in ctors for i from 0 do
      (setf (gethash csym (cgen-ctor-idx cg)) (list i arity)))
    (loop for (gsym params nil memo-p) in globals for i from 0 do
      (setf (gethash gsym (cgen-fn-idx cg))
            (list i (format nil "kcfn_~D_~A" i (c-safe-ident (symbol-name gsym)))
                  (length params) memo-p)))

    ;; Generate all function bodies into a string first so bigints & lambdas are collected.
    (let ((fn-bodies
           (with-output-to-string (bout)
             (loop for (gsym params body memo-p) in globals do
               (let* ((finfo (gethash gsym (cgen-fn-idx cg)))
                      (fidx (first finfo))
                      (cname (second finfo))
                      (arity (third finfo))
                      (cparams (loop for i from 0 below arity collect (format nil "p~D" i)))
                      (env (loop for p in params for cp in cparams collect (cons p cp))))
                 (setf (cgen-has-tail cg) nil)
                 (let ((body-str
                        (with-output-to-string (fout)
                          (if memo-p
                              (let ((retv (fresh-tmp cg)))
                                (if (= arity 0)
                                    (format fout "  Val _margs[1] = { 0 };~%")
                                    (format fout "  Val _margs[~D] = { ~{~A~^, ~} };~%" arity cparams))
                                (format fout "  uint64_t _mh = 0; Val _mres = 0;~%")
                                (format fout "  if (memo_find(FSYM_~D, ~D, _margs, &_mh, &_mres)) return _mres;~%" fidx arity)
                                (emit-expr cg body env retv nil nil fout)
                                (format fout "  if (_mh != 0) memo_store(FSYM_~D, ~D, _margs, _mh, ~A);~%" fidx arity retv)
                                (format fout "  return ~A;~%" retv))
                              (emit-expr-into cg body env :return gsym cparams fout)))))
                   (format bout "/* ~A */~%" (symbol-name gsym))
                   (format bout "static Val ~A(~A) {~%"
                           cname
                           (if (= arity 0) "void"
                               (format nil "~{Val ~A~^, ~}" cparams)))
                   (dolist (cp cparams) (format bout "  (void)~A;~%" cp))
                   (when (cgen-has-tail cg)
                     (format bout "_tail:~%"))
                   (format bout "  KC_TICK();~%")
                   (let ((nm (symbol-name gsym)))
                     (cond
                       ((string= nm "bvar-range")
                        (format bout "  if (val_is_con(p0) && VAL_TO_OBJ(p0)->expr_flags == 1) return VAL_SMALL((int64_t)(VAL_TO_OBJ(p0)->meta & 0xFFFFU));~%"))
                       ((string= nm "bvars-below?")
                        (format bout "  if (val_is_con(p0) && VAL_TO_OBJ(p0)->expr_flags == 1 && VAL_IS_SMALL(p1)) return kc_bool(VAL_TO_SMALL(p1) >= (int64_t)(VAL_TO_OBJ(p0)->meta & 0xFFFFU));~%"))
                       ((string= nm "has-fvar?")
                        (format bout "  if (val_is_con(p0) && VAL_TO_OBJ(p0)->expr_flags == 1) return kc_bool((VAL_TO_OBJ(p0)->meta >> 16) != 0);~%"))
                       ((string= nm "fvar-bound")
                        (format bout "  if (val_is_con(p0) && VAL_TO_OBJ(p0)->expr_flags == 1) return VAL_SMALL((int64_t)(VAL_TO_OBJ(p0)->meta >> 16));~%"))
                       ((string= nm "int-compare")
                        (format bout "  if (val_is_int(p0) && val_is_int(p1)) return kc_ord_val(int_cmp(p0, p1));~%"))
                       ((string= nm "codepoints-compare")
                        (format bout "  { int _c = 0; if (kc_fast_codepoints_cmp(p0, p1, &_c)) return kc_ord_val(_c); }~%"))
                       ((string= nm "name-compare")
                        (format bout "  { int _c = 0; if (kc_fast_name_cmp(p0, p1, &_c)) return kc_ord_val(_c); }~%"))
                       ((string= nm "tree-lookup")
                        (format bout "  { Val _r = 0; if (kc_fast_tree_lookup(p0, p1, &_r)) return _r; }~%"))
                       ((string= nm "tree-insert")
                        (format bout "  { Val _r = 0; if (kc_fast_tree_insert(p0, p1, p2, &_r)) return _r; }~%"))
                       ((string= nm "instantiate-many-at")
                        (format bout "  if (val_is_con(p0)) { Obj *_o = VAL_TO_OBJ(p0); if (_o->expr_flags == 1 && VAL_IS_SMALL(p3) && VAL_TO_SMALL(p3) >= (int64_t)(_o->meta & 0xFFFFU)) return p0; if (_o->tag == S_EX_BVAR && VAL_IS_SMALL(p2) && VAL_IS_SMALL(p3)) { Val _bi = ((ConObj *)_o)->fields[0]; if (VAL_IS_SMALL(_bi)) { int64_t _i = VAL_TO_SMALL(_bi), _off = VAL_TO_SMALL(p3), _n = VAL_TO_SMALL(p2); if (_i < _off) return p0; int64_t _j = _i - _off; if (_j < _n) { Val _r = 0; if (kc_fast_nth(p1, VAL_SMALL(_j), &_r)) return _r; } else { Val _nv = VAL_SMALL(_i - _n); return mk_con(S_EX_BVAR, 1, &_nv); } } } }~%"))
                       ((string= nm "instantiate-at")
                        (format bout "  if (val_is_con(p0)) { Obj *_o = VAL_TO_OBJ(p0); if (_o->expr_flags == 1 && VAL_IS_SMALL(p2) && VAL_TO_SMALL(p2) >= (int64_t)(_o->meta & 0xFFFFU)) return p0; if (_o->tag == S_EX_BVAR && VAL_IS_SMALL(p2)) { Val _bi = ((ConObj *)_o)->fields[0]; if (VAL_IS_SMALL(_bi)) { int64_t _i = VAL_TO_SMALL(_bi), _off = VAL_TO_SMALL(p2); if (_i == _off) return p1; if (_i > _off) { Val _nv = VAL_SMALL(_i - 1); return mk_con(S_EX_BVAR, 1, &_nv); } return p0; } } }~%"))
                       ((string= nm "abstract-at")
                        (format bout "  if (val_is_con(p0) && VAL_TO_OBJ(p0)->expr_flags == 1 && (VAL_TO_OBJ(p0)->meta >> 16) == 0) return p0;~%"))
                       ((or (string= nm "whnf-core-in") (string= nm "whnf-in"))
                        (format bout "  if (val_is_con(p1)) { uint32_t _t = VAL_TO_OBJ(p1)->tag; if (_t == S_EX_SORT || _t == S_EX_PI || _t == S_EX_LAM || _t == S_EX_BVAR || _t == S_EX_NATLIT || _t == S_EX_STRLIT) return p1; }~%"))
                       ((string= nm "defeq-in")
                        (format bout "  if (p1 == p2) return g_val_true;~%"))
                       ((string= nm "length")
                        (format bout "  { Val _r = 0; if (kc_fast_length(p0, &_r)) return _r; }~%"))
                       ((string= nm "nth")
                        (format bout "  { Val _r = 0; if (kc_fast_nth(p0, p1, &_r)) return _r; }~%"))
                       ((string= nm "drop")
                        (format bout "  { Val _r = 0; if (kc_fast_drop(p0, p1, &_r)) return _r; }~%"))
                       ((string= nm "apply-args")
                        (format bout "  { Val _r = 0; if (kc_fast_apply_args(p0, p1, &_r)) return _r; }~%"))
                       ((string= nm "constant-value")
                        (format bout "  { Val _r = 0; if (kc_fast_constant_value(p0, &_r)) return _r; }~%"))))
                   (write-string body-str bout)
                   (format bout "}~%~%")))))))

      (with-open-file (out out-path :direction :output :if-exists :supersede :external-format :utf-8)
        (format out "/* Auto-generated by scripts/kc-compile-c.lisp -- DO NOT EDIT. */~%~%")
        ;; Symbols & 0-arg constructor caches
        (loop for (csym arity) in ctors for i from 0 do
          (format out "static uint32_t SYM_~D; /* ~A/~D */~%" i (symbol-name csym) arity)
          (when (= arity 0)
            (format out "static Val CON0_~D;~%" i)))
        (loop for (gsym nil nil nil) in globals for i from 0 do
          (format out "static uint32_t FSYM_~D; /* ~A */~%" i (symbol-name gsym)))
        (let ((bi-list '()))
          (maphash (lambda (n name) (push (cons name n) bi-list)) (cgen-bigints cg))
          (setf bi-list (sort bi-list #'string< :key #'car))
          (loop for (name . n) in bi-list do
            (format out "static Val ~A; /* ~D */~%" name n)))
        (format out "~%")

        ;; Forward declarations of all global functions
        (loop for (gsym nil nil nil) in globals do
          (let* ((finfo (gethash gsym (cgen-fn-idx cg)))
                 (cname (second finfo))
                 (arity (third finfo)))
            (format out "static Val ~A(~A);~%"
                    cname
                    (if (= arity 0) "void"
                        (format nil "~{Val p~D~^, ~}" (loop for k from 0 below arity collect k))))))
        (format out "~%")

        ;; Forward declarations of lifted lambdas
        (let ((all-lams (nreverse (cgen-lams cg))))
          (dolist (lam all-lams)
            (format out "static Val ~A(const Val *_caps, const Val *_args);~%" (second lam)))
          (format out "~%")
          (dolist (lam all-lams)
            (write-string (third lam) out)
            (format out "~%")))

        ;; Global function definitions
        (write-string fn-bodies out)

        ;; kc_native_init
        (format out "static void kc_native_init(void) {~%")
        (format out "  init_builtins();~%")
        (loop for (csym arity) in ctors for i from 0 do
          (format out "  SYM_~D = intern(\"~A\");~%" i (c-escape-string (symbol-name csym)))
          (format out "  { ProgEntry *e = prog_get(SYM_~D); e->kind = ENT_CTOR; e->arity = ~D; }~%" i arity)
          (when (= arity 0)
            (format out "  CON0_~D = mk_perm_con(SYM_~D);~%" i i)))
        (loop for (gsym params nil nil) in globals for i from 0 do
          (format out "  FSYM_~D = intern(\"~A\");~%" i (c-escape-string (symbol-name gsym)))
          (format out "  { ProgEntry *e = prog_get(FSYM_~D); e->kind = ENT_GLOBAL; e->arity = ~D; }~%"
                  i (length params)))
        (let ((bi-list '()))
          (maphash (lambda (n name) (push (cons name n) bi-list)) (cgen-bigints cg))
          (setf bi-list (sort bi-list #'string< :key #'car))
          (loop for (name . n) in bi-list do
            (format out "  ~A = mk_perm_bigint(\"~D\");~%" name n)))
        (format out "}~%~%")

        ;; kc_native_dispatch
        (format out "static Val kc_native_dispatch(uint32_t sym, const Val *args) {~%")
        (format out "  (void)args;~%")
        (loop for (gsym nil nil nil) in globals for i from 0 do
          (let* ((finfo (gethash gsym (cgen-fn-idx cg)))
                 (cname (second finfo))
                 (arity (third finfo)))
            (format out "  ~Aif (sym == FSYM_~D) return ~A(~{~A~^, ~});~%"
                    (if (= i 0) "" "else ")
                    i cname
                    (loop for k from 0 below arity collect (format nil "args[~D]" k)))))
        (format out "  fail(\"unknown native entry %%u\", sym);~%")
        (format out "  return 0;~%")
        (format out "}~%")))
    (format t "wrote ~A (~D ctors, ~D globals, ~D lambdas)~%"
            out-path (length ctors) (length globals) (length (cgen-lams cg)))))

(let ((argv (cdr sb-ext:*posix-argv*)))
  (when (< (length argv) 2)
    (format *error-output* "usage: kc-compile-c.lisp OUTPUT.c FILE1.kc ...~%")
    (sb-ext:exit :code 1))
  (compile-kc-to-c (first argv) (rest argv)))
