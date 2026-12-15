import NoStepIndex.HeapLang.Laws

/-! # HeapLang: evaluation contexts by instance search

`Reshape e ctx r` splits `e` as `ctx r`, where `r` is the first subexpression to be evaluated that
is not a value (HeapLang evaluates right to left); its instances follow HeapLang's evaluation
contexts. At the first redex, at any hypotheses: `gwp_bind_reshape` focuses on it with the
hypotheses kept (`gwp_bind`); `gwp_pure_reshape` takes a pure step given by a `PureExec` instance
and `gwp_rec_reshape` β-reduces a call of a function given by name (a definition unfolding to a
`rec` value), after which the guarded hypothesis is usable at once. So a recursive call under an
evaluation context is closed by the coinduction hypothesis. For `pwp`: `pwp_bind_reshape` (the
redex at the empty hypothesis, for a redex proved by a specification at `⊥`), `pwp_pure_reshape`
and `pwp_rec_reshape` (into `pwp`), `pwp_pure_reshape_coind` (into the coinduction hypothesis,
for parameterized coinduction, `pwp_pcoind`), and a fork whose thread is in the coinduction
hypothesis (`pwp_fork_hyp_reshape`, from `gwp_fork_ctx`). For any pre-fixed point of the step
functional, a pure step at the first redex: `wpPre_fp_pure_reshape` (for `twp`, and for `gwp` at
the same hypotheses). `pureExec_binop` is a `PureExec` instance for binary operations whose
result is computed (HeapLang's own has the result only as an output and is not found by instance
search). -/

namespace NoStepIndex
open Iris BI Iris.ProofMode Registry
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State ECtxItem BinOp UnOp BaseLit Binder)
open Iris.ProgramLogic.EctxLanguage (baseStep_of_primStep_of_baseStep_reducible
  primStep_reducible_of_baseStep_reducible)
open ToVal (ofVal)

variable {PROP : Type _} [BI PROP] [BIAffine PROP] [BIUpdate PROP] {Nm K : Type _}
  [Registry PROP Nm K] [HeapG PROP Loc (Option Val)]
variable {S : NSet Nm} {d : K → PROP} {J : CallSpec PROP Nm Exp Val} {E : NSet Nm}
  {Φ : Val → PROP}

/-! ## Evaluation contexts by instance search -/

/-- `e` is `ctx r` for an evaluation context `ctx`, where `r` is the first subexpression of `e`
to be evaluated that is not a value (the whole of `e` if every subexpression in evaluation
position is a value). Found by instance search, following HeapLang's evaluation contexts
(right to left); the contexts of `resolve`'s first argument are not followed. -/
class Reshape (e : Exp) (ctx : outParam (Exp → Exp)) (r : outParam Exp) : Prop where
  /-- `ctx` is an evaluation context. -/
  context : Context ctx
  /-- Filled with `r`, the context is `e`. -/
  fill_eq : ctx r = e

/-- Extend a decomposition by one evaluation-context item. -/
theorem Reshape.item {Ki : ECtxItem} {e r : Exp} {ctx : Exp → Exp} (h : Reshape e ctx r) :
    Reshape (ECtxItem.fill Ki e) (fun x => ECtxItem.fill Ki (ctx x)) r :=
  ⟨context_comp (EctxLanguage.instContextFill [Ki]) h.context, by rw [h.fill_eq]⟩

/-- The trivial decomposition: the empty context. -/
theorem Reshape.base {e : Exp} : Reshape e (fun x => x) e := ⟨instContext_id, rfl⟩

namespace Reshape

variable {e r e₀ e₁ e₂ : Exp} {ctx : Exp → Exp} {v v₁ : Val} {op : BinOp} {uop : UnOp}

/-! The congruences, one per evaluation-context item: the recursive search fails exactly at a
value, so the first argument in evaluation order that is not a value is entered. -/

instance appR [h : Reshape e ctx r] :
    Reshape (Exp.app e₁ e) (fun x => Exp.app e₁ (ctx x)) r := h.item (Ki := .appR e₁)
instance appL [h : Reshape e ctx r] :
    Reshape (Exp.app e (ofVal v)) (fun x => Exp.app (ctx x) (ofVal v)) r :=
  h.item (Ki := .appL v)
instance unOp [h : Reshape e ctx r] :
    Reshape (Exp.unop uop e) (fun x => Exp.unop uop (ctx x)) r := h.item (Ki := .unOp uop)
instance binOpR [h : Reshape e ctx r] :
    Reshape (Exp.binop op e₁ e) (fun x => Exp.binop op e₁ (ctx x)) r :=
  h.item (Ki := .binOpR op e₁)
instance binOpL [h : Reshape e ctx r] :
    Reshape (Exp.binop op e (ofVal v)) (fun x => Exp.binop op (ctx x) (ofVal v)) r :=
  h.item (Ki := .binOpL op v)
instance if_ [h : Reshape e ctx r] :
    Reshape (Exp.if e e₁ e₂) (fun x => Exp.if (ctx x) e₁ e₂) r := h.item (Ki := .if e₁ e₂)
instance pairR [h : Reshape e ctx r] :
    Reshape (Exp.pair e₁ e) (fun x => Exp.pair e₁ (ctx x)) r := h.item (Ki := .pairR e₁)
instance pairL [h : Reshape e ctx r] :
    Reshape (Exp.pair e (ofVal v)) (fun x => Exp.pair (ctx x) (ofVal v)) r :=
  h.item (Ki := .pairL v)
instance fst [h : Reshape e ctx r] : Reshape (Exp.fst e) (fun x => Exp.fst (ctx x)) r :=
  h.item (Ki := .fst)
instance snd [h : Reshape e ctx r] : Reshape (Exp.snd e) (fun x => Exp.snd (ctx x)) r :=
  h.item (Ki := .snd)
instance injL [h : Reshape e ctx r] : Reshape (Exp.injL e) (fun x => Exp.injL (ctx x)) r :=
  h.item (Ki := .injL)
instance injR [h : Reshape e ctx r] : Reshape (Exp.injR e) (fun x => Exp.injR (ctx x)) r :=
  h.item (Ki := .injR)
instance case [h : Reshape e ctx r] :
    Reshape (Exp.case e e₁ e₂) (fun x => Exp.case (ctx x) e₁ e₂) r := h.item (Ki := .case e₁ e₂)
instance allocNR [h : Reshape e ctx r] :
    Reshape (Exp.allocN e₁ e) (fun x => Exp.allocN e₁ (ctx x)) r := h.item (Ki := .allocNR e₁)
instance allocNL [h : Reshape e ctx r] :
    Reshape (Exp.allocN e (ofVal v)) (fun x => Exp.allocN (ctx x) (ofVal v)) r :=
  h.item (Ki := .allocNL v)
instance free [h : Reshape e ctx r] : Reshape (Exp.free e) (fun x => Exp.free (ctx x)) r :=
  h.item (Ki := .free)
instance load [h : Reshape e ctx r] : Reshape (Exp.load e) (fun x => Exp.load (ctx x)) r :=
  h.item (Ki := .load)
instance storeR [h : Reshape e ctx r] :
    Reshape (Exp.store e₁ e) (fun x => Exp.store e₁ (ctx x)) r := h.item (Ki := .storeR e₁)
instance storeL [h : Reshape e ctx r] :
    Reshape (Exp.store e (ofVal v)) (fun x => Exp.store (ctx x) (ofVal v)) r :=
  h.item (Ki := .storeL v)
instance xchgR [h : Reshape e ctx r] :
    Reshape (Exp.xchg e₁ e) (fun x => Exp.xchg e₁ (ctx x)) r := h.item (Ki := .xchgR e₁)
instance xchgL [h : Reshape e ctx r] :
    Reshape (Exp.xchg e (ofVal v)) (fun x => Exp.xchg (ctx x) (ofVal v)) r :=
  h.item (Ki := .xchgL v)
instance cmpXchgR [h : Reshape e ctx r] :
    Reshape (Exp.cmpXchg e₀ e₁ e) (fun x => Exp.cmpXchg e₀ e₁ (ctx x)) r :=
  h.item (Ki := .cmpXchgR e₀ e₁)
instance cmpXchgM [h : Reshape e ctx r] :
    Reshape (Exp.cmpXchg e₀ e (ofVal v)) (fun x => Exp.cmpXchg e₀ (ctx x) (ofVal v)) r :=
  h.item (Ki := .cmpXchgM e₀ v)
instance cmpXchgL [h : Reshape e ctx r] :
    Reshape (Exp.cmpXchg e (ofVal v₁) (ofVal v))
      (fun x => Exp.cmpXchg (ctx x) (ofVal v₁) (ofVal v)) r :=
  h.item (Ki := .cmpXchgL v₁ v)
instance faaR [h : Reshape e ctx r] :
    Reshape (Exp.faa e₁ e) (fun x => Exp.faa e₁ (ctx x)) r := h.item (Ki := .faaR e₁)
instance faaL [h : Reshape e ctx r] :
    Reshape (Exp.faa e (ofVal v)) (fun x => Exp.faa (ctx x) (ofVal v)) r :=
  h.item (Ki := .faaL v)
instance resolveR [h : Reshape e ctx r] :
    Reshape (Exp.resolve e₀ e₁ e) (fun x => Exp.resolve e₀ e₁ (ctx x)) r :=
  h.item (Ki := .resolveR e₀ e₁)
instance resolveM [h : Reshape e ctx r] :
    Reshape (Exp.resolve e₀ e (ofVal v)) (fun x => Exp.resolve e₀ (ctx x) (ofVal v)) r :=
  h.item (Ki := .resolveM e₀ v)

/-! The base cases, at low priority: every expression that is not a value is its own redex
when no congruence applies. There is none for values, which stops the congruences. -/

instance (priority := low) baseVar {x : String} : Reshape (Exp.var x) (fun x => x) (Exp.var x) :=
  base
instance (priority := low) baseRec {f x : Binder} :
    Reshape (Exp.rec_ f x e) (fun x => x) (Exp.rec_ f x e) := base
instance (priority := low) baseApp : Reshape (Exp.app e₁ e₂) (fun x => x) (Exp.app e₁ e₂) := base
instance (priority := low) baseUnop : Reshape (Exp.unop uop e) (fun x => x) (Exp.unop uop e) :=
  base
instance (priority := low) baseBinop :
    Reshape (Exp.binop op e₁ e₂) (fun x => x) (Exp.binop op e₁ e₂) := base
instance (priority := low) baseIf : Reshape (Exp.if e₀ e₁ e₂) (fun x => x) (Exp.if e₀ e₁ e₂) :=
  base
instance (priority := low) basePair : Reshape (Exp.pair e₁ e₂) (fun x => x) (Exp.pair e₁ e₂) :=
  base
instance (priority := low) baseFst : Reshape (Exp.fst e) (fun x => x) (Exp.fst e) := base
instance (priority := low) baseSnd : Reshape (Exp.snd e) (fun x => x) (Exp.snd e) := base
instance (priority := low) baseInjL : Reshape (Exp.injL e) (fun x => x) (Exp.injL e) := base
instance (priority := low) baseInjR : Reshape (Exp.injR e) (fun x => x) (Exp.injR e) := base
instance (priority := low) baseCase :
    Reshape (Exp.case e₀ e₁ e₂) (fun x => x) (Exp.case e₀ e₁ e₂) := base
instance (priority := low) baseAllocN :
    Reshape (Exp.allocN e₁ e₂) (fun x => x) (Exp.allocN e₁ e₂) := base
instance (priority := low) baseFree : Reshape (Exp.free e) (fun x => x) (Exp.free e) := base
instance (priority := low) baseLoad : Reshape (Exp.load e) (fun x => x) (Exp.load e) := base
instance (priority := low) baseStore :
    Reshape (Exp.store e₁ e₂) (fun x => x) (Exp.store e₁ e₂) := base
instance (priority := low) baseCmpXchg :
    Reshape (Exp.cmpXchg e₀ e₁ e₂) (fun x => x) (Exp.cmpXchg e₀ e₁ e₂) := base
instance (priority := low) baseXchg : Reshape (Exp.xchg e₁ e₂) (fun x => x) (Exp.xchg e₁ e₂) :=
  base
instance (priority := low) baseFaa : Reshape (Exp.faa e₁ e₂) (fun x => x) (Exp.faa e₁ e₂) :=
  base
instance (priority := low) baseFork : Reshape (Exp.fork e) (fun x => x) (Exp.fork e) := base
instance (priority := low) baseNewProph : Reshape Exp.newProph (fun x => x) Exp.newProph := base
instance (priority := low) baseResolve :
    Reshape (Exp.resolve e₀ e₁ e₂) (fun x => x) (Exp.resolve e₀ e₁ e₂) := base

end Reshape

/-- A binary operation as a pure step whose result is computed (HeapLang's own instance leaves
the result as an unconstrained output, which instance search cannot return). -/
instance (priority := high) pureExec_binop {op : BinOp} {v₁ v₂ : Val} :
    PureExec ((BinOp.eval op v₁ v₂).isSome) 1 (Exp.binop op (ofVal v₁) (ofVal v₂))
      (ofVal ((BinOp.eval op v₁ v₂).getD v₁)) where
  pureExec h := by
    obtain ⟨v', hv'⟩ := Option.isSome_iff_exists.1 h
    have := (HeapLang.instPureExecBinOp (op := op) (v1 := v₁) (v2 := v₂) (v' := v')).pureExec hv'
    simpa [hv'] using this

/-! ## A pure step at the first redex, for any pre-fixed point -/

section reshapeFixedPoint

variable {e r r' : Exp} {ctx : Exp → Exp} {φ : Prop} {n : Nat}

/-- A pure step of the first redex of `e`, given by a `PureExec` instance, in its context, for any
pre-fixed point of the step functional (`wpPre_fp_pure_steps`): for `twp` (`twp_pure_reshape`),
and for `gwp S d J r g` at the same hypotheses (`gwp_seq`). -/
theorem wpPre_fp_pure_reshape {W : NSet Nm × Exp × (Val → PROP) → PROP}
    (hW : ∀ a, wpPre S d W a ⊢ W a) [h : Reshape e ctx r] [hp : PureExec φ n r r'] (hφ : φ) :
    W (E, ctx r', Φ) ⊢ W (E, e, Φ) := by
  have := h.context
  rw [← h.fill_eq]
  exact wpPre_fp_pure_steps hW ((Language.pureExec_fill ctx hp).pureExec hφ)

end reshapeFixedPoint

/-! ## Evaluation contexts and pure steps of `gwp` and `pwp`

At the first redex, at any hypotheses: `gwp_bind_reshape` focuses on it with the hypotheses kept
(`gwp_bind`), so a recursive call under an evaluation context is closed by the coinduction
hypothesis (`gwp_base`); `gwp_pure_reshape` takes a pure step and `gwp_rec_reshape` β-reduces a
call of a named function, after which the guarded hypothesis is usable at once. The forms for
`pwp` are these at `r = ⊥`: a pure step continues in `pwp` (`pwp_pure_reshape`,
`pwp_rec_reshape`: from the reduct in `pwp`, by `gwp_of_pwp`) or ends in the coinduction
hypothesis `X` (`pwp_pure_reshape_coind`: from `X`, by `gwp_base`), as Löb's hypothesis closes
a recursive call in Iris; `pwp_bind_reshape` focuses on the first redex
with a weakest precondition at the empty hypothesis inside, for a redex proved by a specification
at `⊥`. A fork at the first redex with the forked thread in `X`: `pwp_fork_hyp_reshape`. -/

section reshapeGwp

variable {X Y : NSet Nm × Exp × (Val → PROP) → PROP} {e r r' : Exp} {ctx : Exp → Exp}
  {φ : Prop} {n : Nat}

/-- Bind at the first redex of `e`, found by instance search, at any hypotheses: the redex at the
same hypotheses, with the weakest precondition of its context as postcondition (`gwp_bind`). So
a coinduction hypothesis usable at once stays usable inside an evaluation context (a recursive
call under a context, after the β-step of the call being proved). -/
theorem gwp_bind_reshape [h : Reshape e ctx r] :
    gwp S d J X Y E r (fun v => gwp S d J X Y E (ctx (ofVal v)) Φ) ⊢ gwp S d J X Y E e Φ := by
  have := h.context
  rw [← h.fill_eq]
  exact gwp_bind ctx

/-- A nonempty sequence of pure steps of the first redex of `e`, given by a `PureExec` instance,
in its context; after it the guarded hypothesis `Y` of `gwp` is usable at once. -/
theorem gwp_pure_reshape [h : Reshape e ctx r] [hp : PureExec φ (n + 1) r r'] (hφ : φ) :
    gwp S d J Y Y E (ctx r') Φ ⊢ gwp S d J X Y E e Φ := by
  have := h.context
  rw [← h.fill_eq]
  exact gwp_pure_steps ((Language.pureExec_fill ctx hp).pureExec hφ)

/-- β-reduction of a named function `fv` (a definition that unfolds to `rec f x := body`, given
by `hf`, typically `by rfl`) at the first redex of `e`, at any hypotheses; the recursive
occurrences stay folded as `fv`, and after it the guarded hypothesis `Y` is usable at once
(`gwp_pure_reshape`). This is the first step of the proof of a recursive function by
coinduction: after it, a recursive call is closed by the hypothesis (`gwp_base`) also under an
evaluation context (`gwp_bind_reshape`). -/
theorem gwp_rec_reshape {fv v : Val} {f x : Binder} {body : Exp}
    [h : Reshape e ctx (Exp.app (ofVal fv) (ofVal v))] (hf : fv = .rec_ f x body) :
    gwp S d J Y Y E (ctx ((body.subst f fv).subst x v)) Φ ⊢ gwp S d J X Y E e Φ := by
  subst hf
  exact gwp_pure_reshape (hp := HeapLang.instPureExecBeta) trivial

end reshapeGwp

section reshapePwp

variable {X : NSet Nm × Exp × (Val → PROP) → PROP} {e r r' : Exp} {ctx : Exp → Exp}
  {φ : Prop} {n : Nat}

/-- Bind at the first redex of `e`, found by instance search, with the redex at the empty
hypothesis and the weakest precondition of its context as postcondition (`gwp_bind_reshape`
after `pwp_of_bot`): for a redex proved by a specification at `⊥`. To keep the hypotheses at the
redex, `gwp_bind_reshape`. -/
theorem pwp_bind_reshape [h : Reshape e ctx r] :
    pwp S d J ⊥ E r (fun v => pwp S d J X E (ctx (ofVal v)) Φ) ⊢ pwp S d J X E e Φ :=
  pwp_of_bot.trans gwp_bind_reshape

/-- A nonempty sequence of pure steps of the first redex of `e`, given by a `PureExec` instance,
in its context, into `pwp` at the same hypothesis (`gwp_pure_reshape` from `gwp_of_pwp`). -/
theorem pwp_pure_reshape [h : Reshape e ctx r] [hp : PureExec φ (n + 1) r r'] (hφ : φ) :
    pwp S d J X E (ctx r') Φ ⊢ pwp S d J X E e Φ :=
  gwp_of_pwp.trans (gwp_pure_reshape hφ)

/-- A nonempty sequence of pure steps of the first redex of `e`, in its context, into the
coinduction hypothesis (`gwp_pure_reshape` from `gwp_base`; e.g. the step of an `if` back to the
call of a loop). -/
theorem pwp_pure_reshape_coind [h : Reshape e ctx r] [hp : PureExec φ (n + 1) r r'] (hφ : φ) :
    X (E, ctx r', Φ) ⊢ pwp S d J X E e Φ :=
  gwp_base.trans (gwp_pure_reshape hφ)

/-- β-reduction of a named function `fv` at the first redex of `e`, into `pwp` at the same
hypothesis (`gwp_rec_reshape` from `gwp_of_pwp`); the recursive occurrences stay folded as
`fv`. -/
theorem pwp_rec_reshape {fv v : Val} {f x : Binder} {body : Exp}
    [h : Reshape e ctx (Exp.app (ofVal fv) (ofVal v))] (hf : fv = .rec_ f x body) :
    pwp S d J X E (ctx ((body.subst f fv).subst x v)) Φ ⊢ pwp S d J X E e Φ :=
  gwp_of_pwp.trans (gwp_rec_reshape hf)

/-- A fork at the first redex of `e`, in its context, with the forked thread `ef` in the
coinduction hypothesis `X` or in `pwp` (`gwp_fork_ctx`, into which `X ∨ pwp X` enters by
`gwp_base` and `gwp_of_pwp`): the context continues with `#()`. -/
theorem pwp_fork_hyp_reshape {ef : Exp} [h : Reshape e ctx hl(fork(&ef))] :
    ⊢ (X (S, ef, fun _ => iprop(True)) ∨ pwp S d J X S ef (fun _ => iprop(True))) -∗
      pwp S d J X E (ctx hl_val(#())) Φ -∗ pwp S d J X E e Φ := by
  have := h.context
  rw [← h.fill_eq]
  exact (gwp_fork_ctx ctx).trans
    (wand_mono (or_elim gwp_base gwp_of_pwp) (wand_mono_left gwp_of_pwp))

end reshapePwp

/-! ## Sequencing

`hl_bind` focuses on the innermost redex, so it cannot focus on a call `f v w` of a function of
two arguments (its first redex is the partial application `f v`) to use the call's
specification. Sequencing `e₁; e₂` focuses on all of `e₁`. -/

section seq

variable {e₁ e₂ : Exp}

/-- Sequencing at all hypotheses: `e₁; e₂` runs `e₁` to a value, which is dropped, then `e₂`,
both at the hypotheses of the goal (`gwp_bind`, then the two pure steps of the sequence at the
same hypotheses, `wpPre_fp_pure_reshape`). For a `gwp` goal, or for a first expression that uses
the coinduction hypothesis; for a first expression proved by a specification at `⊥`, `pwp_seq`. -/
theorem gwp_seq {r g : NSet Nm × Exp × (Val → PROP) → PROP} :
    gwp S d J r g E e₁ (fun _ => gwp S d J r g E e₂ Φ) ⊢ gwp S d J r g E hl(&e₁; &e₂) Φ := by
  haveI := ((Reshape.base (e := e₁)).item (Ki := .appR hl(λ _, &e₂))).context
  refine Entails.trans (gwp_mono fun v => ?_) (gwp_bind (fun x => ECtxItem.fill (.appR _) x))
  simp only [ECtxItem.fill]
  refine Entails.trans ?_
    (wpPre_fp_pure_reshape (W := fun a => gwp S d J r g a.1 a.2.1 a.2.2) wpPre_gwp_fold trivial)
  refine Entails.trans ?_
    (wpPre_fp_pure_reshape (W := fun a => gwp S d J r g a.1 a.2.1 a.2.2) wpPre_gwp_fold trivial)
  exact .rfl

/-- Sequencing with the first expression at the empty hypothesis (`gwp_seq` after `pwp_of_bot`):
for a first expression proved by a specification at `⊥` (a plain specification, such as that of
a call), the common case in a `pwp` goal. To keep the hypotheses in the first expression,
`gwp_seq`. -/
theorem pwp_seq {X : NSet Nm × Exp × (Val → PROP) → PROP} :
    pwp S d J ⊥ E e₁ (fun _ => pwp S d J X E e₂ Φ) ⊢ pwp S d J X E hl(&e₁; &e₂) Φ :=
  pwp_of_bot.trans gwp_seq

end seq

end NoStepIndex
