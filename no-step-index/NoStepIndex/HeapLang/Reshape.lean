module

public import NoStepIndex.HeapLang.Laws

/-! # HeapLang: evaluation contexts by instance search

`Reshape e ctx e₁` splits `e` as `ctx e₁`, where `e₁` is the first subexpression to be evaluated
that is not a value; its instances follow HeapLang's evaluation contexts. At the first redex, at any
hypotheses: bind, a pure step and the β-step of a function given by name, after which the guarded
hypothesis is usable at once, so a recursive call under an evaluation context is closed by the
coinduction hypothesis. The `pwp` forms put the redex at the empty hypothesis `⊥`. -/

@[expose] public section

namespace NoStepIndex
open Iris BI Iris.ProofMode
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State ECtxItem BinOp UnOp Binder)
open ToVal (ofVal)

universe u v

variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)] {U : Type (max u v) → Type (max u v)} [InvIn GF U]
  [HeapG (IProp I B GF) Loc (Option Val)]
variable {β : Bound I} {d : Label I B GF U → IProp I B GF} {J : CallSpec (IProp I B GF) Exp Val}
  {E : NSet Name} {Φ : Val → IProp I B GF}

/-! ## Evaluation contexts by instance search -/

/-- `e` is `ctx e₁` for an evaluation context `ctx`, where `e₁` is the first subexpression of `e`
to be evaluated that is not a value; the contexts of `resolve`'s first argument are not followed. -/
class Reshape (e : Exp) (ctx : outParam (Exp → Exp)) (e₁ : outParam Exp) : Prop where
  /-- `ctx` is an evaluation context. -/
  context : Context ctx
  /-- Filled with `e₁`, the context is `e`. -/
  fill_eq : ctx e₁ = e

theorem Reshape.item (Ki : ECtxItem) {e e₁ : Exp} {ctx : Exp → Exp} (h : Reshape e ctx e₁) :
    Reshape (ECtxItem.fill Ki e) (fun x => ECtxItem.fill Ki (ctx x)) e₁ :=
  ⟨context_comp (EctxLanguage.instContextFill [Ki]) h.context, by rw [h.fill_eq]⟩

theorem Reshape.base {e : Exp} : Reshape e (fun x => x) e := ⟨instContext_id, rfl⟩

namespace Reshape

variable {e r e₀ e₁ e₂ : Exp} {ctx : Exp → Exp} {v v₁ : Val} {op : BinOp} {uop : UnOp}

/-! The congruences, one per evaluation-context item: the recursive search fails exactly at a
value, so the first argument in evaluation order that is not a value is entered. -/

instance appR [h : Reshape e ctx r] :
    Reshape (Exp.app e₁ e) (fun x => Exp.app e₁ (ctx x)) r := h.item (.appR e₁)
instance appL [h : Reshape e ctx r] :
    Reshape (Exp.app e (ofVal v)) (fun x => Exp.app (ctx x) (ofVal v)) r := h.item (.appL v)
instance unOp [h : Reshape e ctx r] :
    Reshape (Exp.unop uop e) (fun x => Exp.unop uop (ctx x)) r := h.item (.unOp uop)
instance binOpR [h : Reshape e ctx r] :
    Reshape (Exp.binop op e₁ e) (fun x => Exp.binop op e₁ (ctx x)) r := h.item (.binOpR op e₁)
instance binOpL [h : Reshape e ctx r] :
    Reshape (Exp.binop op e (ofVal v)) (fun x => Exp.binop op (ctx x) (ofVal v)) r :=
  h.item (.binOpL op v)
instance if_ [h : Reshape e ctx r] :
    Reshape (Exp.if e e₁ e₂) (fun x => Exp.if (ctx x) e₁ e₂) r := h.item (.if e₁ e₂)
instance pairR [h : Reshape e ctx r] :
    Reshape (Exp.pair e₁ e) (fun x => Exp.pair e₁ (ctx x)) r := h.item (.pairR e₁)
instance pairL [h : Reshape e ctx r] :
    Reshape (Exp.pair e (ofVal v)) (fun x => Exp.pair (ctx x) (ofVal v)) r := h.item (.pairL v)
instance fst [h : Reshape e ctx r] : Reshape (Exp.fst e) (fun x => Exp.fst (ctx x)) r := h.item .fst
instance snd [h : Reshape e ctx r] : Reshape (Exp.snd e) (fun x => Exp.snd (ctx x)) r := h.item .snd
instance injL [h : Reshape e ctx r] : Reshape (Exp.injL e) (fun x => Exp.injL (ctx x)) r :=
  h.item .injL
instance injR [h : Reshape e ctx r] : Reshape (Exp.injR e) (fun x => Exp.injR (ctx x)) r :=
  h.item .injR
instance case [h : Reshape e ctx r] :
    Reshape (Exp.case e e₁ e₂) (fun x => Exp.case (ctx x) e₁ e₂) r := h.item (.case e₁ e₂)
instance allocNR [h : Reshape e ctx r] :
    Reshape (Exp.allocN e₁ e) (fun x => Exp.allocN e₁ (ctx x)) r := h.item (.allocNR e₁)
instance allocNL [h : Reshape e ctx r] :
    Reshape (Exp.allocN e (ofVal v)) (fun x => Exp.allocN (ctx x) (ofVal v)) r :=
  h.item (.allocNL v)
instance free [h : Reshape e ctx r] : Reshape (Exp.free e) (fun x => Exp.free (ctx x)) r :=
  h.item .free
instance load [h : Reshape e ctx r] : Reshape (Exp.load e) (fun x => Exp.load (ctx x)) r :=
  h.item .load
instance storeR [h : Reshape e ctx r] :
    Reshape (Exp.store e₁ e) (fun x => Exp.store e₁ (ctx x)) r := h.item (.storeR e₁)
instance storeL [h : Reshape e ctx r] :
    Reshape (Exp.store e (ofVal v)) (fun x => Exp.store (ctx x) (ofVal v)) r := h.item (.storeL v)
instance xchgR [h : Reshape e ctx r] :
    Reshape (Exp.xchg e₁ e) (fun x => Exp.xchg e₁ (ctx x)) r := h.item (.xchgR e₁)
instance xchgL [h : Reshape e ctx r] :
    Reshape (Exp.xchg e (ofVal v)) (fun x => Exp.xchg (ctx x) (ofVal v)) r := h.item (.xchgL v)
instance cmpXchgR [h : Reshape e ctx r] :
    Reshape (Exp.cmpXchg e₀ e₁ e) (fun x => Exp.cmpXchg e₀ e₁ (ctx x)) r := h.item (.cmpXchgR e₀ e₁)
instance cmpXchgM [h : Reshape e ctx r] :
    Reshape (Exp.cmpXchg e₀ e (ofVal v)) (fun x => Exp.cmpXchg e₀ (ctx x) (ofVal v)) r :=
  h.item (.cmpXchgM e₀ v)
instance cmpXchgL [h : Reshape e ctx r] :
    Reshape (Exp.cmpXchg e (ofVal v₁) (ofVal v))
      (fun x => Exp.cmpXchg (ctx x) (ofVal v₁) (ofVal v)) r := h.item (.cmpXchgL v₁ v)
instance faaR [h : Reshape e ctx r] :
    Reshape (Exp.faa e₁ e) (fun x => Exp.faa e₁ (ctx x)) r := h.item (.faaR e₁)
instance faaL [h : Reshape e ctx r] :
    Reshape (Exp.faa e (ofVal v)) (fun x => Exp.faa (ctx x) (ofVal v)) r := h.item (.faaL v)
instance resolveR [h : Reshape e ctx r] :
    Reshape (Exp.resolve e₀ e₁ e) (fun x => Exp.resolve e₀ e₁ (ctx x)) r := h.item (.resolveR e₀ e₁)
instance resolveM [h : Reshape e ctx r] :
    Reshape (Exp.resolve e₀ e (ofVal v)) (fun x => Exp.resolve e₀ (ctx x) (ofVal v)) r :=
  h.item (.resolveM e₀ v)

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

/-! ## Bind at the first redex -/

section reshapeBind

variable {r g : Conf (IProp I B GF) Exp Val → IProp I B GF} {e e₁ : Exp} {ctx : Exp → Exp}

/-- Bind at the first redex, at any hypotheses: a coinduction hypothesis usable at once stays
usable inside an evaluation context. -/
theorem gwp_bind_reshape [h : Reshape e ctx e₁] :
    gwp β d J r g E e₁ (fun v => gwp β d J r g E (ctx (ofVal v)) Φ) ⊢ gwp β d J r g E e Φ := by
  have := h.context
  rw [← h.fill_eq]
  exact gwp_bind ctx

/-- Bind at the first redex with the redex at the empty hypothesis, for a redex proved by a
specification at `⊥`; `gwp_bind_reshape` keeps the hypotheses. -/
theorem pwp_bind_reshape [h : Reshape e ctx e₁] :
    pwp β d J ⊥ E e₁ (fun v => pwp β d J g E (ctx (ofVal v)) Φ) ⊢ pwp β d J g E e Φ :=
  gwp_of_pwp_bot.trans gwp_bind_reshape

end reshapeBind



/-! ## A pure step at the first redex, for any pre-fixed point -/

section reshapePreFixedPoint

variable {e e₁ e₂ : Exp} {ctx : Exp → Exp} {φ : Prop} {n : Nat}

theorem wpPre_fold_pure_reshape {W : Conf (IProp I B GF) Exp Val → IProp I B GF}
    (hW : ∀ a, wpPre β d W a ⊢ W a) [h : Reshape e ctx e₁] [hp : PureExec φ n e₁ e₂] (hφ : φ) :
    W (E, ctx e₂, Φ) ⊢ W (E, e, Φ) := by
  have := h.context
  rw [← h.fill_eq]
  exact wpPre_fold_pure_steps hW ((Language.pureExec_fill ctx hp).pureExec hφ)

end reshapePreFixedPoint

/-! ## Pure steps of `gwp` and `pwp` at the first redex

The `pwp` forms are those of `gwp` at `r = ⊥`: a pure step continues in `pwp` or ends in the
coinduction hypothesis `g` (`pwp_pure_reshape_coind`). -/

section reshapeGwp

variable {r g : Conf (IProp I B GF) Exp Val → IProp I B GF} {e e₁ e₂ : Exp} {ctx : Exp → Exp}
  {φ : Prop} {n : Nat}

theorem gwp_pure_reshape [h : Reshape e ctx e₁] [hp : PureExec φ (n + 1) e₁ e₂] (hφ : φ) :
    gwp β d J g g E (ctx e₂) Φ ⊢ gwp β d J r g E e Φ := by
  have := h.context
  rw [← h.fill_eq]
  exact gwp_pure_steps ((Language.pureExec_fill ctx hp).pureExec hφ)

/-- β-reduction of a named function `fv` at the first redex, after which the guarded hypothesis
is usable at once: the first step of the proof of a recursive function by coinduction. -/
theorem gwp_rec_reshape {fv v : Val} {f x : Binder} {body : Exp}
    [h : Reshape e ctx (Exp.app (ofVal fv) (ofVal v))] (hf : fv = .rec_ f x body) :
    gwp β d J g g E (ctx ((body.subst f fv).subst x v)) Φ ⊢ gwp β d J r g E e Φ := by
  subst hf
  exact gwp_pure_reshape (hp := HeapLang.instPureExecBeta) trivial

end reshapeGwp

/-! ## Pure steps of the expression -/

/-- A pure step at the first redex is a pure step of the expression. -/
theorem Reshape.pure_step {e e₁ e₂ : Exp} {ctx : Exp → Exp} {φ : Prop} [h : Reshape e ctx e₁]
    [hp : PureExec φ 1 e₁ e₂] (hφ : φ) : e -ᵖ-> ctx e₂ := by
  have := h.context
  rw [← h.fill_eq]
  exact PureExec.one_step (hp := Language.pureExec_fill ctx hp) hφ

/-- The first step of a call `f v₁ v₂` of a function of two arguments is the β-step of `f v₁`. -/
theorem pure_step_app2 {fv v₁ v₂ : Val} {f x : Binder} {body : Exp} (hf : fv = .rec_ f x body) :
    Exp.app (Exp.app (ofVal fv) (ofVal v₁)) (ofVal v₂) -ᵖ->
      Exp.app ((body.subst f fv).subst x v₁) (ofVal v₂) := by
  subst hf
  exact Reshape.pure_step (ctx := fun e => Exp.app e (ofVal v₂)) (hp := HeapLang.instPureExecBeta)
    trivial

section reshapePwp

variable {g : Conf (IProp I B GF) Exp Val → IProp I B GF} {e e₁ e₂ : Exp} {ctx : Exp → Exp}
  {φ : Prop} {n : Nat}

theorem pwp_pure_reshape [h : Reshape e ctx e₁] [hp : PureExec φ (n + 1) e₁ e₂] (hφ : φ) :
    pwp β d J g E (ctx e₂) Φ ⊢ pwp β d J g E e Φ :=
  gwp_of_pwp.trans (gwp_pure_reshape hφ)

theorem pwp_pure_reshape_coind [h : Reshape e ctx e₁] [hp : PureExec φ (n + 1) e₁ e₂] (hφ : φ) :
    g (E, ctx e₂, Φ) ⊢ pwp β d J g E e Φ :=
  gwp_base.trans (gwp_pure_reshape hφ)

theorem pwp_rec_reshape {fv v : Val} {f x : Binder} {body : Exp}
    [h : Reshape e ctx (Exp.app (ofVal fv) (ofVal v))] (hf : fv = .rec_ f x body) :
    pwp β d J g E (ctx ((body.subst f fv).subst x v)) Φ ⊢ pwp β d J g E e Φ :=
  gwp_of_pwp.trans (gwp_rec_reshape hf)

theorem pwp_fork_hyp_reshape {ef : Exp} [h : Reshape e ctx hl(fork(&ef))] :
    ⊢ (g (NSet.univ, ef, fun _ => iprop(True)) ∨ pwp β d J g NSet.univ ef (fun _ => iprop(True))) -∗
      pwp β d J g E (ctx hl_val(#())) Φ -∗ pwp β d J g E e Φ := by
  have := h.context
  rw [← h.fill_eq]
  exact (gwp_fork_ctx ctx).trans
    (wand_mono (or_elim gwp_base gwp_of_pwp) (wand_mono_left gwp_of_pwp))

end reshapePwp

/-! ## Sequencing

`hl_bind` focuses on the innermost redex, so it cannot focus on a call `f v₁ v₂` of a function of
two arguments to use its specification; sequencing `e₁; e₂` focuses on all of `e₁`. -/

section seq

variable {e₁ e₂ : Exp}

/-- Sequencing with both expressions at the hypotheses of the goal; for a first expression proved
by a specification at `⊥`, `pwp_seq`. -/
theorem gwp_seq {r g : Conf (IProp I B GF) Exp Val → IProp I B GF} :
    gwp β d J r g E e₁ (fun _ => gwp β d J r g E e₂ Φ) ⊢ gwp β d J r g E hl(&e₁; &e₂) Φ := by
  haveI := ((Reshape.base (e := e₁)).item (.appR hl(λ _, &e₂))).context
  refine Entails.trans (gwp_mono fun v => ?_) (gwp_bind (fun x => ECtxItem.fill (.appR _) x))
  simp only [ECtxItem.fill]
  refine Entails.trans ?_
    (wpPre_fold_pure_reshape (W := gwpConf β d J r g) wpPre_gwp_fold trivial)
  refine Entails.trans ?_
    (wpPre_fold_pure_reshape (W := gwpConf β d J r g) wpPre_gwp_fold trivial)
  exact .rfl

/-- Sequencing with the first expression at the empty hypothesis, the common case in a `pwp`
goal. -/
theorem pwp_seq {g : Conf (IProp I B GF) Exp Val → IProp I B GF} :
    pwp β d J ⊥ E e₁ (fun _ => pwp β d J g E e₂ Φ) ⊢ pwp β d J g E hl(&e₁; &e₂) Φ :=
  gwp_of_pwp_bot.trans gwp_seq

end seq

end NoStepIndex

end
