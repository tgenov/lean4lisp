;;;; meta/export-lean.lisp -- Phase 3: export KC semantics, kernel/*.kc AST,
;;;; and meta/theory/obligations.sexp to a deep embedding in Lean 4.
;;;;
;;;; See doc/design/meta.md §3 (Phase 3) and CORRECTNESS.md §6.4.
;;;; Zero TCB impact: this file is part of untrusted lean4lisp/meta.

(in-package #:lean4lisp.meta)

;;; ------------------------------------------------------------------
;;; Lean 4 identifier and string escaping

(defparameter *lean-reserved*
  '("def" "theorem" "lemma" "inductive" "structure" "class" "instance"
    "where" "match" "with" "let" "in" "if" "then" "else" "fun" "do"
    "namespace" "end" "open" "import" "variable" "universe" "axiom"
    "Type" "Prop" "Sort" "by" "sorry" "true" "false" "return" "for"))

(defun lean-ident (name)
  "Mangle a KC identifier or obligation ID into a valid Lean 4 identifier."
  (let ((raw (with-output-to-string (out)
               (loop for c across name
                     do (cond ((or (alpha-char-p c) (digit-char-p c) (char= c #\_))
                               (write-char c out))
                              ((char= c #\-) (write-char #\_ out))
                              ((char= c #\?) (write-string "_p" out))
                              ((char= c #\!) (write-string "_b" out))
                              ((char= c #\<) (write-string "_lt" out))
                              ((char= c #\>) (write-string "_gt" out))
                              ((char= c #\=) (write-string "_eq" out))
                              ((char= c #\+) (write-string "_add" out))
                              ((char= c #\*) (write-string "_mul" out))
                              (t (format out "_x~2,'0X" (char-code c))))))))
    (cond ((zerop (length raw)) "kc_empty")
          ((digit-char-p (char raw 0)) (concatenate 'string "kc_" raw))
          ((member raw *lean-reserved* :test #'string=)
           (concatenate 'string "kc_" raw))
          (t raw))))

(defun lean-string-lit (s)
  "Format Lisp string S as a Lean 4 string literal."
  (with-output-to-string (out)
    (write-char #\" out)
    (loop for c across s
          do (cond ((char= c #\\) (write-string "\\\\" out))
                   ((char= c #\") (write-string "\\\"" out))
                   ((char= c #\Newline) (write-string "\\n" out))
                   ((char= c #\Return) (write-string "\\r" out))
                   ((char= c #\Tab) (write-string "\\t" out))
                   (t (write-char c out))))
    (write-char #\" out)))

(defun lean-string-list (xs)
  (format nil "[~{~A~^, ~}]" (mapcar #'lean-string-lit xs)))

;;; ------------------------------------------------------------------
;;; KC core AST -> Lean 4 KC.Expr

(defun kc-ast->lean (node &optional stream)
  "Emit checked KC core AST NODE as a Lean 4 KC.Expr term."
  (if (null stream)
      (with-output-to-string (out) (kc-ast->lean node out))
      (ecase (car node)
        (:int
         (format stream "(Expr.int (~D))" (second node)))
        (:var
         (format stream "(Expr.var ~A)" (lean-string-lit (symbol-name (second node)))))
        (:con
         (format stream "(Expr.con ~A [" (lean-string-lit (symbol-name (second node))))
         (loop for (a . rest) on (cddr node)
               do (kc-ast->lean a stream)
                  (when rest (write-string ", " stream)))
         (write-string "])" stream))
        (:global
         (format stream "(Expr.global ~A [" (lean-string-lit (symbol-name (second node))))
         (loop for (a . rest) on (cddr node)
               do (kc-ast->lean a stream)
                  (when rest (write-string ", " stream)))
         (write-string "])" stream))
        (:prim
         (format stream "(Expr.prim ~A [" (lean-string-lit (symbol-name (second node))))
         (loop for (a . rest) on (cddr node)
               do (kc-ast->lean a stream)
                  (when rest (write-string ", " stream)))
         (write-string "])" stream))
        (:lam
         (format stream "(Expr.lam ~A "
                 (lean-string-list (mapcar #'symbol-name (second node))))
         (kc-ast->lean (third node) stream)
         (write-char #\) stream))
        (:call
         (write-string "(Expr.call " stream)
         (kc-ast->lean (second node) stream)
         (write-string " [" stream)
         (loop for (a . rest) on (cddr node)
               do (kc-ast->lean a stream)
                  (when rest (write-string ", " stream)))
         (write-string "])" stream))
        (:let
         (format stream "(Expr.letE ~A " (lean-string-lit (symbol-name (second node))))
         (kc-ast->lean (third node) stream)
         (write-char #\Space stream)
         (kc-ast->lean (fourth node) stream)
         (write-char #\) stream))
        (:abort
         (write-string "(Expr.abort " stream)
         (kc-ast->lean (second node) stream)
         (write-char #\Space stream)
         (kc-ast->lean (third node) stream)
         (write-char #\) stream))
        (:match
         (write-string "(Expr.matchE " stream)
         (kc-ast->lean (second node) stream)
         (write-string " [" stream)
         (loop for (cl . rest) on (cddr node)
               do (if (eq (car cl) :default)
                      (progn
                        (write-string "(Clause.default " stream)
                        (kc-ast->lean (second cl) stream)
                        (write-char #\) stream))
                      (progn
                        (format stream "(Clause.con ~A ~A "
                                (lean-string-lit (symbol-name (first cl)))
                                (lean-string-list (mapcar #'symbol-name (second cl))))
                        (kc-ast->lean (third cl) stream)
                        (write-char #\) stream)))
                  (when rest (write-string ", " stream)))
         (write-string "])" stream)))))

;;; ------------------------------------------------------------------
;;; Lean 4 KC big-step semantics preamble (doc/design/calculus.md §1-§4)

(defparameter *lean-kc-preamble*
  "-- Generated by lean4lisp/meta (Phase 3: KC -> Lean 4 deep embedding).
-- Semantics: doc/design/calculus.md §1-§4 (fuel-indexed big-step).
-- UNTRUSTED artifact: used for mechanising CORRECTNESS.md obligations.

namespace KC

mutual
  inductive Expr where
    | int    (n : Int)
    | var    (x : String)
    | con    (tag : String) (args : List Expr)
    | global (name : String) (args : List Expr)
    | prim   (op : String) (args : List Expr)
    | lam    (params : List String) (body : Expr)
    | call   (fn : Expr) (args : List Expr)
    | letE   (x : String) (e1 : Expr) (e2 : Expr)
    | abort  (tag : Expr) (payload : Expr)
    | matchE (scrut : Expr) (clauses : List Clause)
    deriving Repr

  inductive Clause where
    | con     (tag : String) (vars : List String) (body : Expr)
    | default (body : Expr)
    deriving Repr
end

inductive Val where
  | int     (n : Int)
  | con     (tag : String) (args : List Val)
  | closure (params : List String) (body : Expr) (env : List (String × Val))
  deriving Repr, Inhabited

abbrev Env := List (String × Val)

inductive Result where
  | val   (v : Val)
  | abort (tag : Val) (payload : Val)
  deriving Repr, Inhabited

structure FnDef where
  name   : String
  params : List String
  body   : Expr
  memo   : Bool := false
  deriving Repr

inductive Prog where
  | leaf : Prog
  | node (name : String) (fn : FnDef) (left right : Prog) : Prog
  deriving Repr

def lookupEnv (env : Env) (x : String) : Option Val :=
  match env with
  | [] => none
  | (k, v) :: rest => if k == x then some v else lookupEnv rest x

def lookupProg : Prog → String → Option FnDef
  | Prog.leaf, _ => none
  | Prog.node k d l r, g =>
      if g == k then some d
      else if g < k then lookupProg l g
      else lookupProg r g

def boolVal (b : Bool) : Val :=
  Val.con (if b then \"True\" else \"False\") []

def typeError (payload : Val) : Result :=
  Result.abort (Val.con \"TypeError\" []) payload

def hasClosure : Val → Bool
  | Val.int _ => false
  | Val.closure _ _ _ => true
  | Val.con _ args => args.any hasClosure

mutual
  def valEq : Val → Val → Option Bool
    | Val.int a, Val.int b => some (a == b)
    | Val.con t1 a1, Val.con t2 a2 =>
        if t1 != t2 || a1.length != a2.length then some false
        else valListEq a1 a2
    | Val.closure _ _ _, _ => none
    | _, Val.closure _ _ _ => none
    | _, _ => some false

  def valListEq : List Val → List Val → Option Bool
    | [], [] => some true
    | x :: xs, y :: ys =>
        match valEq x y with
        | some true => valListEq xs ys
        | other => other
    | _, _ => some false
end

def evalPrim (op : String) (args : List Val) : Result :=
  match op, args with
  | \"+\", [Val.int a, Val.int b] => Result.val (Val.int (a + b))
  | \"-\", [Val.int a, Val.int b] => Result.val (Val.int (a - b))
  | \"*\", [Val.int a, Val.int b] => Result.val (Val.int (a * b))
  | \"div\", [Val.int a, Val.int b] =>
      if b == 0 then typeError (Val.int 0) else Result.val (Val.int (Int.ediv a b))
  | \"mod\", [Val.int a, Val.int b] =>
      if b == 0 then typeError (Val.int 0) else Result.val (Val.int (Int.emod a b))
  | \"<\", [Val.int a, Val.int b] => Result.val (boolVal (a < b))
  | \"=\", [Val.int a, Val.int b] => Result.val (boolVal (a == b))
  | \"int?\", [Val.int _] => Result.val (boolVal true)
  | \"int?\", [_] => Result.val (boolVal false)
  | \"equal\", [a, b] =>
      match valEq a b with
      | some eq => Result.val (boolVal eq)
      | none => typeError a
  | _, _ => typeError (Val.con \"Nil\" [])

/-- Fuel-indexed big-step evaluator (doc/design/calculus.md §4, C-9). -/
partial def eval (prog : Prog) (fuel : Nat) (env : Env) (e : Expr) : Result :=
  let rec evalList (env : Env) : List Expr → Except (Val × Val) (List Val)
    | [] => Except.ok []
    | a :: rest =>
        match eval prog fuel env a with
        | Result.abort t p => Except.error (t, p)
        | Result.val v =>
            match evalList env rest with
            | Except.error e => Except.error e
            | Except.ok vs => Except.ok (v :: vs)
  match e with
  | Expr.int n => Result.val (Val.int n)
  | Expr.var x =>
      match lookupEnv env x with
      | some v => Result.val v
      | none => typeError (Val.int 0)
  | Expr.con tag args =>
      match evalList env args with
      | Except.error (t, p) => Result.abort t p
      | Except.ok vs => Result.val (Val.con tag vs)
  | Expr.lam params body => Result.val (Val.closure params body env)
  | Expr.prim op args =>
      match evalList env args with
      | Except.error (t, p) => Result.abort t p
      | Except.ok vs => evalPrim op vs
  | Expr.global g args =>
      match evalList env args with
      | Except.error (t, p) => Result.abort t p
      | Except.ok vs =>
          match fuel with
          | 0 => Result.abort (Val.con \"OutOfFuel\" []) (Val.int 0)
          | fuel' + 1 =>
              match lookupProg prog g with
              | some d =>
                  if d.params.length == vs.length then
                    eval prog fuel' (List.zip d.params vs) d.body
                  else typeError (Val.int 0)
              | none => typeError (Val.int 0)
  | Expr.call fn args =>
      match eval prog fuel env fn with
      | Result.abort t p => Result.abort t p
      | Result.val fv =>
          match evalList env args with
          | Except.error (t, p) => Result.abort t p
          | Except.ok vs =>
              match fv with
              | Val.closure params body cenv =>
                  if params.length == vs.length then
                    match fuel with
                    | 0 => Result.abort (Val.con \"OutOfFuel\" []) (Val.int 0)
                    | fuel' + 1 => eval prog fuel' (List.zip params vs ++ cenv) body
                  else typeError fv
              | _ => typeError fv
  | Expr.letE x e1 e2 =>
      match eval prog fuel env e1 with
      | Result.abort t p => Result.abort t p
      | Result.val v => eval prog fuel ((x, v) :: env) e2
  | Expr.abort te pe =>
      match eval prog fuel env te with
      | Result.abort t p => Result.abort t p
      | Result.val tv =>
          match eval prog fuel env pe with
          | Result.abort t p => Result.abort t p
          | Result.val pv => Result.abort tv pv
  | Expr.matchE scrut clauses =>
      match eval prog fuel env scrut with
      | Result.abort t p => Result.abort t p
      | Result.val v =>
          let rec tryClauses : List Clause → Result
            | [] => Result.abort (Val.con \"MatchFailure\" []) v
            | Clause.default body :: _ => eval prog fuel env body
            | Clause.con tag vars body :: rest =>
                match v with
                | Val.con vtag vargs =>
                    if vtag == tag && vargs.length == vars.length then
                      eval prog fuel (List.zip vars vargs ++ env) body
                    else tryClauses rest
                | _ => tryClauses rest
          tryClauses clauses

def runGlobal (prog : Prog) (fuel : Nat) (g : String) (args : List Val) : Result :=
  match fuel with
  | 0 => Result.abort (Val.con \"OutOfFuel\" []) (Val.int 0)
  | fuel' + 1 =>
      match lookupProg prog g with
      | some d =>
          if d.params.length == args.length then
            eval prog fuel' (List.zip d.params args) d.body
          else typeError (Val.int 0)
      | none => typeError (Val.int 0)

-- Big-step operational semantics relation (doc/design/calculus.md §4).
-- Total, inductive, and kernel-transparent for mechanised proofs.
mutual
  inductive Eval (prog : Prog) : Env → Expr → Result → Prop where
    | int (env : Env) (n : Int) :
        Eval prog env (Expr.int n) (Result.val (Val.int n))
    | var (env : Env) (x : String) (v : Val) :
        lookupEnv env x = some v →
        Eval prog env (Expr.var x) (Result.val v)
    | con (env : Env) (tag : String) (args : List Expr) (vs : List Val) :
        EvalList prog env args vs →
        Eval prog env (Expr.con tag args) (Result.val (Val.con tag vs))
    | lam (env : Env) (params : List String) (body : Expr) :
        Eval prog env (Expr.lam params body) (Result.val (Val.closure params body env))
    | prim (env : Env) (op : String) (args : List Expr) (vs : List Val) (r : Result) :
        EvalList prog env args vs →
        evalPrim op vs = r →
        Eval prog env (Expr.prim op args) r
    | global (env : Env) (g : String) (args : List Expr) (vs : List Val)
        (d : FnDef) (r : Result) :
        EvalList prog env args vs →
        lookupProg prog g = some d →
        d.params.length = vs.length →
        Eval prog (List.zip d.params vs) d.body r →
        Eval prog env (Expr.global g args) r
    | call (env : Env) (fn : Expr) (args : List Expr)
        (params : List String) (body : Expr) (cenv : Env) (vs : List Val) (r : Result) :
        Eval prog env fn (Result.val (Val.closure params body cenv)) →
        EvalList prog env args vs →
        params.length = vs.length →
        Eval prog (List.zip params vs ++ cenv) body r →
        Eval prog env (Expr.call fn args) r
    | letE (env : Env) (x : String) (e1 e2 : Expr) (v : Val) (r : Result) :
        Eval prog env e1 (Result.val v) →
        Eval prog ((x, v) :: env) e2 r →
        Eval prog env (Expr.letE x e1 e2) r
    | abort (env : Env) (te pe : Expr) (tv pv : Val) :
        Eval prog env te (Result.val tv) →
        Eval prog env pe (Result.val pv) →
        Eval prog env (Expr.abort te pe) (Result.abort tv pv)
    | matchE (env : Env) (scrut : Expr) (clauses : List Clause) (v : Val) (r : Result) :
        Eval prog env scrut (Result.val v) →
        MatchClause prog env v clauses r →
        Eval prog env (Expr.matchE scrut clauses) r

  inductive EvalList (prog : Prog) : Env → List Expr → List Val → Prop where
    | nil (env : Env) : EvalList prog env [] []
    | cons (env : Env) (e : Expr) (es : List Expr) (v : Val) (vs : List Val) :
        Eval prog env e (Result.val v) →
        EvalList prog env es vs →
        EvalList prog env (e :: es) (v :: vs)

  inductive MatchClause (prog : Prog) : Env → Val → List Clause → Result → Prop where
    | default (env : Env) (v : Val) (body : Expr) (rest : List Clause) (r : Result) :
        Eval prog env body r →
        MatchClause prog env v (Clause.default body :: rest) r
    | conHit (env : Env) (v : Val) (tag : String) (vars : List String) (body : Expr)
        (rest : List Clause) (vargs : List Val) (r : Result) :
        v = Val.con tag vargs →
        vars.length = vargs.length →
        Eval prog (List.zip vars vargs ++ env) body r →
        MatchClause prog env v (Clause.con tag vars body :: rest) r
    | conMiss (env : Env) (v : Val) (tag : String) (vars : List String) (body : Expr)
        (rest : List Clause) (r : Result) :
        (∀ vargs, v = Val.con tag vargs → vars.length ≠ vargs.length) →
        MatchClause prog env v rest r →
        MatchClause prog env v (Clause.con tag vars body :: rest) r
end

end KC
")

;;; ------------------------------------------------------------------
;;; Full model -> Lean 4 exporter

(defun export-kc-base->lean (&key stream)
  "Export the shared KC big-step semantics preamble to Lean 4.
If STREAM is NIL, returns a string."
  (if (null stream)
      (with-output-to-string (out)
        (export-kc-base->lean :stream out))
      (progn
        (write-string *lean-kc-preamble* stream)
        (terpri stream))))

(defun export-model->lean (model &key files stream import-base defs-only import-defs
                                   (namespace "Lean4Lisp.Kernel")
                                   (ob-namespace "Lean4Lisp.Obligations"))
  "Export MODEL (KC semantics + KC functions + matching obligations) to Lean 4.
If FILES is non-nil (list of file basenames like '(\"name.kc\" \"level.kc\")),
export only functions from those files and obligations whose functions are
all included.  If IMPORT-BASE is non-nil, emit `import KCBase` (or the string
module name) instead of inlining `*lean-kc-preamble*`.  If DEFS-ONLY is non-nil,
emit only the `def fn_*` definitions (no `prog` or obligations).  If IMPORT-DEFS
is non-nil, emit `import KCDefs` (or the string module name) and emit only `prog`
and obligations referencing the shared `Lean4Lisp.Kernel.fn_*` definitions.
NAMESPACE and OB-NAMESPACE control the emitted Lean 4 namespaces.
If STREAM is NIL, returns a string."
  (if (null stream)
      (with-output-to-string (out)
        (export-model->lean model :files files :stream out
                                  :import-base import-base
                                  :defs-only defs-only
                                  :import-defs import-defs
                                  :namespace namespace
                                  :ob-namespace ob-namespace))
      (let* ((fns (meta-model-functions model))
             (selected '())
             (selected-ht (make-hash-table :test 'equal)))
        (maphash (lambda (name info)
                   (when (or (null files)
                             (member (fn-info-file info) files :test #'string=))
                     (push info selected)
                     (setf (gethash name selected-ht) t)))
                 fns)
        (setf selected (sort selected #'string< :key #'fn-info-name))

        ;; 1. KC semantics preamble or shared base/defs import
        (cond (import-defs
               (format stream "import ~A~%~%"
                       (if (stringp import-defs) import-defs "KCDefs")))
              (import-base
               (format stream "import ~A~%~%"
                       (if (stringp import-base) import-base "KCBase")))
              (t
               (write-string *lean-kc-preamble* stream)
               (terpri stream)))

        ;; 2. Exported KC function definitions (unless IMPORT-DEFS)
        (format stream "namespace ~A~%~%open KC~A~%~%"
                namespace
                (if (and import-defs (not (string= namespace "Lean4Lisp.Kernel")))
                    " Lean4Lisp.Kernel"
                    ""))
        (unless import-defs
          (dolist (info selected)
            (let ((lid (lean-ident (fn-info-name info))))
              (format stream "/-- ~A (~A) -/~%" (fn-info-name info) (fn-info-file info))
              (format stream "def fn_~A : FnDef :=~%" lid)
              (format stream "  { name := ~A~%" (lean-string-lit (fn-info-name info)))
              (format stream "  , params := ~A~%" (lean-string-list (fn-info-params info)))
              (format stream "  , memo := ~A~%" (if (fn-info-memo-p info) "true" "false"))
              (format stream "  , body := ")
              (kc-ast->lean (fn-info-body info) stream)
              (format stream " }~%~%"))))

        ;; 3. Bundled balanced BST program (unless DEFS-ONLY)
        (unless defs-only
          (let ((vec (coerce selected 'vector)))
            (labels ((emit-bst (lo hi)
                       (if (>= lo hi)
                           (write-string "Prog.leaf" stream)
                           (let* ((mid (ash (+ lo hi) -1))
                                  (info (aref vec mid)))
                             (format stream "(Prog.node ~A fn_~A "
                                     (lean-string-lit (fn-info-name info))
                                     (lean-ident (fn-info-name info)))
                             (emit-bst lo mid)
                             (write-char #\Space stream)
                             (emit-bst (1+ mid) hi)
                             (write-char #\) stream)))))
              (write-string "def prog : Prog := " stream)
              (emit-bst 0 (length vec))
              (format stream "~%~%"))))
        (format stream "end ~A~%~%" namespace)

        ;; 4. Exported obligation stubs from meta/theory/obligations.sexp (unless DEFS-ONLY)
        (unless defs-only
          (format stream "namespace ~A~%~%open KC ~A~%~%" ob-namespace namespace)
          (dolist (ob (meta-model-obligations model))
            (when (every (lambda (f) (gethash f selected-ht)) (obligation-functions ob))
              (let ((oid (lean-ident (obligation-id ob))))
                (format stream "/-- Obligation ~A [~A]: ~A~%"
                        (obligation-id ob)
                        (string-downcase (symbol-name (obligation-status ob)))
                        (obligation-doc ob))
                (when (obligation-proof ob)
                  (format stream "    Prose proof: ~A~%" (obligation-proof ob)))
                (format stream "    Functions: ~{~A~^, ~}~%" (obligation-functions ob))
                (when (obligation-depends ob)
                  (format stream "    Depends: ~{~A~^, ~}~%" (obligation-depends ob)))
                (format stream "-/~%")
                (format stream "structure ~A_Spec : Prop where~%" oid)
                (format stream "  statement : True -- replace with formal postcondition~%~%"))))
          (format stream "end ~A~%" ob-namespace)))))
