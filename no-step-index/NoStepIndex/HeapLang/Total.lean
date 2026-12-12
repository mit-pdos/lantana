module

public import NoStepIndex.HeapLang.Reshape

/-! # HeapLang: the total weakest precondition

The laws of `twp` at HeapLang: the primitive laws (`twp_alloc`, `twp_load`, `twp_store`,
`twp_free`, `twp_xchg`, `twp_faa`, `twp_cmpXchg_fail`, `twp_cmpXchg_suc`, `twp_fork`), which are
the laws of a pre-fixed point (`HeapLang/Laws.lean`) at `twp`; at the first redex
(`HeapLang/Reshape.lean`), bind (`twp_bind_reshape`), a pure step (`twp_pure_reshape`)
and the β-step of a function given by name (`twp_rec_reshape`); and sequencing (`twp_seq`). -/

@[expose] public noncomputable section

namespace NoStepIndex
open Iris BI Iris.ProofMode Registry
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State ECtxItem BinOp UnOp BaseLit Binder)
open Iris.ProgramLogic.EctxLanguage (baseStep_of_primStep_of_baseStep_reducible
  primStep_reducible_of_baseStep_reducible)
open ToVal (ofVal)

variable {PROP : Type _} [BI PROP] [BIAffine PROP] [BIUpdate PROP] {Nm K : Type _}
  [Registry PROP Nm K] [HeapG PROP Loc (Option Val)]
variable {S : NSet Nm} {d : K → PROP} {E : NSet Nm} {Φ : Val → PROP}

/-! ## Primitive laws for `twp` -/

section twp

variable {l : Loc} {v w v₁ v₂ : Val} {e : Exp}

/-- Allocation of one cell, for `twp`. -/
theorem twp_alloc :
    ⊢ (∀ l : Loc, HeapG.pointsTo l (some v) -∗ Φ hl_val(#l)) -∗
      twp S d E hl(ref(v(&v))) Φ :=
  wpPre_fp_alloc (fun _ => (lfp_unfold wpPre_mono _).2)

/-- Load, for `twp`, from any fraction of the cell. -/
theorem twp_load {q : Qp} :
    ⊢ HeapG.pointsToFrac l q (some v) -∗ (HeapG.pointsToFrac l q (some v) -∗ Φ v) -∗
      twp S d E hl(!#l) Φ :=
  wpPre_fp_load (fun _ => (lfp_unfold wpPre_mono _).2)

/-- Store, for `twp`. -/
theorem twp_store :
    ⊢ HeapG.pointsTo l (some v) -∗ (HeapG.pointsTo l (some w) -∗ Φ hl_val(#())) -∗
      twp S d E hl(#l ← v(&w)) Φ :=
  wpPre_fp_store (fun _ => (lfp_unfold wpPre_mono _).2)

/-- Free, for `twp`. -/
theorem twp_free :
    ⊢ HeapG.pointsTo l (some v) -∗ (HeapG.pointsTo l none -∗ Φ hl_val(#())) -∗
      twp S d E hl(free(#l)) Φ :=
  wpPre_fp_free (fun _ => (lfp_unfold wpPre_mono _).2)

/-- Exchange, for `twp`. -/
theorem twp_xchg :
    ⊢ HeapG.pointsTo l (some v) -∗ (HeapG.pointsTo l (some w) -∗ Φ v) -∗
      twp S d E hl(xchg(#l, v(&w))) Φ :=
  wpPre_fp_xchg (fun _ => (lfp_unfold wpPre_mono _).2)

/-- Fetch-and-add, for `twp`. -/
theorem twp_faa {i₁ i₂ : Int} :
    ⊢ HeapG.pointsTo l (some hl_val(#i₁)) -∗
      (HeapG.pointsTo l (some hl_val(#(i₁ + i₂))) -∗ Φ hl_val(#i₁)) -∗
      twp S d E hl(faa(#l, #i₂)) Φ :=
  wpPre_fp_faa (fun _ => (lfp_unfold wpPre_mono _).2)

/-- A failing compare-exchange, for `twp`, from any fraction of the cell (it only reads it). -/
theorem twp_cmpXchg_fail {q : Qp} (hne : v ≠ v₁) (hsafe : v.compareSafe v₁) :
    ⊢ HeapG.pointsToFrac l q (some v) -∗
      (HeapG.pointsToFrac l q (some v) -∗ Φ hl_val((&v, #false))) -∗
      twp S d E hl(cmpXchg(#l, v(&v₁), v(&v₂))) Φ :=
  wpPre_fp_cmpXchg_fail (fun _ => (lfp_unfold wpPre_mono _).2) hne hsafe

/-- A succeeding compare-exchange, for `twp`. -/
theorem twp_cmpXchg_suc (heq : v = v₁) (hsafe : v.compareSafe v₁) :
    ⊢ HeapG.pointsTo l (some v) -∗ (HeapG.pointsTo l (some v₂) -∗ Φ hl_val((&v, #true))) -∗
      twp S d E hl(cmpXchg(#l, v(&v₁), v(&v₂))) Φ :=
  wpPre_fp_cmpXchg_suc (fun _ => (lfp_unfold wpPre_mono _).2) heq hsafe

/-- Fork, for `twp`: the forked thread's total weakest precondition is at the mask `S`. -/
theorem twp_fork :
    ⊢ twp S d S e (fun _ => iprop(True)) -∗ Φ hl_val(#()) -∗ twp S d E hl(fork(&e)) Φ :=
  wpPre_fp_fork (fun _ => (lfp_unfold wpPre_mono _).2)

end twp

/-! ## Evaluation contexts and sequencing -/

section reshape

variable {e r r' e₁ e₂ : Exp} {ctx : Exp → Exp} {φ : Prop} {n : Nat}

/-- Bind at the first redex of `e`, for `twp`. -/
theorem twp_bind_reshape [h : Reshape e ctx r] :
    twp S d E r (fun v => twp S d E (ctx (ofVal v)) Φ) ⊢ twp S d E e Φ := by
  have := h.context
  rw [← h.fill_eq]
  exact twp_bind ctx

/-- A pure step of the first redex of `e`, in its context, for `twp`. -/
theorem twp_pure_reshape [h : Reshape e ctx r] [hp : PureExec φ n r r'] (hφ : φ) :
    twp S d E (ctx r') Φ ⊢ twp S d E e Φ :=
  wpPre_fp_pure_reshape (fun _ => (lfp_unfold wpPre_mono _).2) hφ

/-- β-reduction of a named function at the first redex of `e`, for `twp`. -/
theorem twp_rec_reshape {fv v : Val} {f x : Binder} {body : Exp}
    [h : Reshape e ctx (Exp.app (ofVal fv) (ofVal v))] (hf : fv = .rec_ f x body) :
    twp S d E (ctx ((body.subst f fv).subst x v)) Φ ⊢ twp S d E e Φ := by
  subst hf
  exact twp_pure_reshape (hp := HeapLang.instPureExecBeta) trivial

/-- Sequencing, for `twp`: `e₁; e₂` runs `e₁` to a value, which is dropped, then `e₂` (`twp_bind`,
then the two pure steps of the sequence). -/
theorem twp_seq : twp S d E e₁ (fun _ => twp S d E e₂ Φ) ⊢ twp S d E hl(&e₁; &e₂) Φ := by
  haveI := ((Reshape.base (e := e₁)).item (Ki := .appR hl(λ _, &e₂))).context
  refine Entails.trans (twp_mono fun v => ?_) (twp_bind (fun x => ECtxItem.fill (.appR _) x))
  simp only [ECtxItem.fill]
  refine Entails.trans ?_ (twp_pure_reshape trivial)
  refine Entails.trans ?_ (twp_pure_reshape trivial)
  exact .rfl

end reshape

end NoStepIndex

end
