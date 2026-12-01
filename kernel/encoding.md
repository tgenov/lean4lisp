# KC encoding of the kernel objects

Status: normative, 2026-12-01. This document defines how the KC kernel (`kernel/*.kc`) represents the objects of SPECIFICATION.md as KC values (doc/design/calculus.md §1). It also defines the decoding ⟦·⟧ from values back to mathematical objects, and the representation invariants that every value the kernel builds satisfies. CORRECTNESS.md §2 refers to this document.

Conventions:

- `⟨C v₁ … vₖ⟩` is a constructed value; this document writes it `(C v₁ … vₖ)`, as in KC source.
- A *list* is `(Nil)` or `(Cons head tail)`. A *string* is a list of Unicode code points (calculus.md §2).
- An *option* is `(None)` or `(Some v)`.

## 1. Names

```
Name ::= (Anon)                 the anonymous name
       | (Str prefix cs)        prefix.s, where cs is the list of code points of s
       | (Num prefix n)         prefix.n, where n is an integer, n ≥ 0
```

- Decoding: ⟦(Anon)⟧ = anonymous; ⟦(Str p cs)⟧ = STR(⟦p⟧, the string of cs); ⟦(Num p n)⟧ = NUM(⟦p⟧, n).
- Name equality is `equal`. Two names are equal iff they decode to the same Lean name. So `Foo` and `foo` are different (SOUNDNESS.md R-CL-2 cannot occur: there is no case folding in KC).
- Order: `name-compare` (kernel/name.kc) is a total order. It returns `(EQ)` iff the two names are `equal`. The environment tree uses it.

## 2. Universe levels

```
Level ::= (Zero) | (Succ l) | (Max a b) | (IMax a b) | (Param name)
```

Decoding: the level of SPECIFICATION.md §3.1 with the same constructor. `kernel/level.kc` implements §3.2–§3.3.

## 3. Expressions (locally nameless)

```
Expr ::= (BVar i)               bound variable, de Bruijn INDEX i ≥ 0 (0 = innermost binder)
       | (FVar k)               free variable, de Bruijn LEVEL k ≥ 0 (0 = outermost local)
       | (Sort l)
       | (Const name levels)    levels is a list of Level
       | (App fn arg)
       | (Lam domain body)      λ x : domain. body      body is under one binder
       | (Pi domain body)       Π x : domain. body      body is under one binder
       | (Let type value body)  let x : type := value; body
       | (NatLit n)             natural number literal (UNSUPPORTED, §4.8)
       | (StrLit cs)            string literal, cs a list of code points (UNSUPPORTED, §4.8)
       | (Proj sname i e)       projection of field i (from 0) of a value of the structure sname (§4.9)
```

**No binder names and no binder info.** They have no logical meaning (SPECIFICATION.md §2.4). Because they are absent, two terms are alpha-equivalent iff they are `equal`. So C-REFL is the primitive `equal`, with no auxiliary function.

**Bound and free variables.** calculus.md §6 requires that fresh variables are de Bruijn levels:

- When the kernel goes under a binder, in a context of depth d, it *opens* the body: it replaces `(BVar 0)` by `(FVar d)` (`instantiate`, kernel/subst.kc) and pushes one entry onto the context. The new variable is fresh because every free variable in scope has a level below d.
- When the kernel leaves the binder, it *abstracts*: it replaces `(FVar d)` by `(BVar 0)` (`abstract`).
- A free variable never changes its level when the context grows. So no shifting is necessary, and the kernel is deterministic: it needs no counter and no host identity.

**Decoding.** Let Γ = x₀ : A₀, …, x_{d−1} : A_{d−1} be a context (§4). The decoding ⟦e⟧_Γ of an expression with no loose bound variable is:

| Value | Decoding |
|---|---|
| `(FVar k)` | x_k (requires k < d) |
| `(Sort l)` | Sort ⟦l⟧ |
| `(Const c ls)` | ⟦c⟧.{⟦ls⟧} |
| `(App f a)` | ⟦f⟧ ⟦a⟧ |
| `(Lam A b)` | λ y : ⟦A⟧. ⟦b⟧, where y is fresh and `(BVar 0)` in b decodes to y |
| `(Pi A b)` | Π y : ⟦A⟧. ⟦b⟧, with the same convention |
| `(Let A v b)` | let y : ⟦A⟧ := ⟦v⟧; ⟦b⟧, with the same convention |
| `(NatLit n)`, `(StrLit cs)`, `(Proj S i e)` | the literal or projection of SPECIFICATION.md §1.2 |

The bound variable `(BVar i)` decodes to the variable of the i-th enclosing binder of the term. This is the standard de Bruijn decoding.

## 4. Local contexts

```
Local   ::= (LocalDecl type)          x : type
          | (LocalDef type value)     x : type := value
Context ::= (Ctx depth entries)       entries: a list of Local, NEWEST FIRST
```

- ⟦(Ctx d (Cons e_{d−1} … (Cons e₀ (Nil))))⟧ = x₀ : ⟦e₀⟧, …, x_{d−1} : ⟦e_{d−1}⟧.
- The entry of level k is at position d − 1 − k of the list (`ctx-lookup`, kernel/context.kc).

## 5. Constants and the environment

```
Kind     ::= (AxiomK) | (DefK) | (ThmK) | (OpaqueK)
           | (InductiveK nparams nindices all ctors is-rec is-reflexive level)
           | (CtorK induct cidx nparams nfields)
           | (RecK induct nparams nindices nmotives nminors rules k)
           | (QuotK qkind)
QKind    ::= (QType) | (QCtor) | (QLift) | (QInd)
Rule     ::= (Rule ctor nfields rhs)
Hint     ::= (NoHint) | (HintOpaque) | (HintAbbrev) | (HintRegular n) | (HintInvalid)
Constant ::= (Constant name kind uparams type value height hint axioms)
Env      ::= (Leaf) | (Node height left key constant right)
```

The last four kinds are the *derived data* of the constants that `kernel/inductive.kc` and `kernel/quot.kc` build (SPECIFICATION.md §7.6, §7.7). The kernel computes every field; no field comes from the input:

- `InductiveK`: the number of parameters and indices, the names of the block (`all`) and of the type's constructors, the block-wide flags isRec and isReflexive (Bools), and the result level ℓ of the block (in the type's universe parameters). T-PROJ and C-ETA-STRUCT read ℓ for the Prop test (`inductive-prop?`).
- `CtorK`: the type of the constructor (`induct`), its position `cidx`, and the numbers of parameters and fields.
- `RecK`: the type of the major premise (`induct`), the four counts of SPECIFICATION.md §5.1 R-IOTA, the rules (one `Rule` per constructor of `induct`, in order; `rhs` is closed and uses the recursor's universe parameters), and the K flag (I-K).
- `QuotK`: which of the four quotient constants it is.

For these four kinds `value` is `(None)` and `height` is 0. Only `DefK` and `ThmK` constants unfold (R-DELTA; theorems unfold, Q-3 as decided in M3).

- `uparams` is a list of names (Δ). `value` is `(None)` for an axiom and `(Some e)` otherwise.
- `height` is the definitional height (SPECIFICATION.md §7.3): for a definition, 1 + the maximum height of the definitions that occur in the value; 0 for the other kinds.
- `hint` is recorded only. No rule reads it.
- `axioms` is the transitive axiom set (SPECIFICATION.md §9.5): a list of names, strictly increasing in `name-compare` order, so it has no duplicates.
- `(HintInvalid)` stands for an input hint that has none of the valid shapes. The kernel rejects it as malformed. It exists so that the input translation never has to drop or repair an input.
- The environment is an AVL tree (kernel/env.kc). ⟦env⟧ is the finite map from each key to the decoded constant.

## 6. Declarations, judgments, results

```
Declaration ::= (Declaration kind name uparams type value hint)    kind: AxiomK DefK ThmK OpaqueK
              | (InductiveDecl uparams nparams types claims)
              | (QuotDecl name uparams type qkind)
IndType     ::= (IndType name type ctors)          ctors: a list of (IndCtor name type)
Claims      ::= (NoClaims)
              | (Claims type-claims ctor-claims rec-claims)
TypeClaim   ::= (TypeClaim name uparams type nparams nindices all ctors nnested is-rec is-reflexive)
CtorClaim   ::= (CtorClaim name uparams type induct cidx nparams nfields)
RecClaim    ::= (RecClaim name uparams type all nparams nindices nmotives nminors rules k)
RuleClaim   ::= (RuleClaim ctor nfields rhs)
Scope       ::= (Scope env uparams ctx)          the judgment parameters E; Δ; Γ
Result      ::= (Ok env)
```

- `InductiveDecl` is one mutual block (SPECIFICATION.md §7.7 *Input*). `types` is in block order; the constructors of each type are in order.
- `Claims` holds the redundant data of an export `inductive` record (doc/design/inductive.md §1, §6), one claim per record entry, in record order. `(NoClaims)` is the surface input: the recursors are generated without a comparison. The kernel uses the claims only for I-EXPORT. The environment never receives a claimed object.
- The input translation maps a claim field of the wrong shape (not a name, a list, a natural number, a Bool or an expression) to the integer `-1`, which equals no derived datum, so the kernel rejects the claim. It never repairs a claim.
- `QuotDecl` is one export `quot` record (SPECIFICATION.md §7.6).

- A declaration is *unvalidated input* (SPECIFICATION.md §7). Its value field is `(None)` or `(Some e)`.
- `(check-declaration env decl)` returns `(Ok env')` or aborts with a tag of calculus.md §5.
- Every kernel function that implements a judgment `E; Δ; Γ ⊢ …` takes one `Scope` argument. Functions that do not depend on E, Δ or Γ (substitution, level operations) do not take it.

## 7. Representation invariants

Each invariant holds for every value that a kernel function builds, provided that it holds for the arguments. The contracts in `kernel/*.kc` state them as preconditions.

| ID | Invariant |
|---|---|
| ENC-1 | A name has the shape of §1. Every code point list contains integers; every Num component is ≥ 0. |
| ENC-2 | An expression that a judgment function receives (infer, whnf, defeq) has **no loose bound variable**. Only the `body` argument of `instantiate` and the result of `abstract` contain `(BVar 0)` loose. |
| ENC-3 | Every `(FVar k)` in an expression that a judgment function receives satisfies k < depth of the scope's context. |
| ENC-4 | The type and value of each context entry of level k satisfy ENC-2 and use only free variables of level < k. |
| ENC-5 | The environment tree is a binary search tree in `name-compare` order, and AVL balanced: at every node the heights of the two subtrees differ by at most 1, and the stored height is 1 + the larger one. |
| ENC-6 | Every constant in the environment was built by `check-declaration` after all its checks passed (ENV-1). Its type and value are closed: no loose bound variable, no free variable. |
| ENC-7 | The axiom list of a constant is strictly increasing in `name-compare` order. |
| ENC-8 | In every context that `kernel/inductive.kc` builds, the parameters of the block are the locals of levels 0 … p−1. A stored telescope (the index telescope of a type, the constructor type with the parameters opened) has no loose bound variable and no free variable of level ≥ p, so `open-pis` can open it at any depth ≥ p. |

Input declarations come from the input translation (`src/shell/kc-bridge.lisp` today). The kernel does not assume ENC-2 or ENC-3 for them: D-CLOSED checks both (SPECIFICATION.md §7.1). A value of the wrong shape, for example a non-expression in an expression position, makes some `match` fail. The result is `abort((MatchFailure), …)`, so the verdict is UNKNOWN [internal], never ACCEPTED.

## 8. Abort payloads

Every kernel abort has a tag of calculus.md §5 and a payload. The payload of `(Reject)`, `(Malformed)` and `(Unsupported)` is a string (a list of code points) that describes the failure. Messages are for people only. No verdict depends on them, and the differential tests do not compare them.

An internal invariant violation (a kernel bug) aborts with tag `(MatchFailure)`, like a failed match. Its verdict is UNKNOWN [internal].

A resource bound of the kernel itself (today only the level split limit, SPECIFICATION.md §3.3) aborts with tag `(OutOfFuel)` and an integer payload. Its verdict is UNKNOWN [resource], the same as for machine fuel.
