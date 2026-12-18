module

public import NoStepIndex.HeapLang.Reshape
public import NoStepIndex.ProgramLogic.WeakestPre.TotalWeakestPre

/-! # HeapLang: the total weakest precondition

The laws of `twp` at HeapLang: the primitive laws, which are those of a pre-fixed point
(`HeapLang/Laws.lean`) at `twp`, and sequencing (`twp_seq`), as that of `gwp`
(`HeapLang/Reshape.lean`). -/

@[expose] public section

namespace NoStepIndex
open Iris BI Iris.ProofMode
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State ECtxItem BinOp UnOp Binder)
open ToVal (ofVal)
open scoped HeapLangNotation
open Ordinals (Ordinal)

variable {B : Type} [UCMRA B] {GF : Type 1 → Type 1} [∀ X, UCMRA (GF X)]
  {U : Type 1 → Type 1} [InvIn GF U] [HeapIn Loc (Option Val) B]
variable {β : Bound Ordinal.{0}} {d : Label Ordinal.{0} B GF U → iProp B GF} {E : NSet Name}
  {Φ : Val → iProp B GF}

/-! ## Primitive laws for `twp` -/

section twp

variable {l : Loc} {v v' v₁ v₂ : Val} {e : Exp}

theorem twp_alloc :
    ⊢ (∀ l : Loc, l ↦ v -∗ Φ hl_val(#l)) -∗
      twp β d E hl(ref(v(&v))) Φ :=
  wpPre_fold_alloc (fun a => (twp_unfold a).2)

theorem twp_load {q : Qp} :
    ⊢ l ↦{q} v -∗ (l ↦{q} v -∗ Φ v) -∗
      twp β d E hl(!#l) Φ :=
  wpPre_fold_load (fun a => (twp_unfold a).2)

theorem twp_store :
    ⊢ l ↦ v -∗ (l ↦ v' -∗ Φ hl_val(#())) -∗
      twp β d E hl(#l ← v(&v')) Φ :=
  wpPre_fold_store (fun a => (twp_unfold a).2)

theorem twp_free :
    ⊢ l ↦ v -∗ (pointsTo l none -∗ Φ hl_val(#())) -∗
      twp β d E hl(free(#l)) Φ :=
  wpPre_fold_free (fun a => (twp_unfold a).2)

theorem twp_xchg :
    ⊢ l ↦ v -∗ (l ↦ v' -∗ Φ v) -∗
      twp β d E hl(xchg(#l, v(&v'))) Φ :=
  wpPre_fold_xchg (fun a => (twp_unfold a).2)

theorem twp_faa {i₁ i₂ : Int} :
    ⊢ l ↦ hl_val(#i₁) -∗ (l ↦ hl_val(#(i₁ + i₂)) -∗ Φ hl_val(#i₁)) -∗
      twp β d E hl(faa(#l, #i₂)) Φ :=
  wpPre_fold_faa (fun a => (twp_unfold a).2)

theorem twp_cmpXchg_fail {q : Qp} (hne : v ≠ v₁) (hsafe : v.compareSafe v₁) :
    ⊢ l ↦{q} v -∗ (l ↦{q} v -∗ Φ hl_val((&v, #false))) -∗
      twp β d E hl(cmpXchg(#l, v(&v₁), v(&v₂))) Φ :=
  wpPre_fold_cmpXchg_fail (fun a => (twp_unfold a).2) hne hsafe

theorem twp_cmpXchg_suc (heq : v = v₁) (hsafe : v.compareSafe v₁) :
    ⊢ l ↦ v -∗ (l ↦ v₂ -∗ Φ hl_val((&v, #true))) -∗
      twp β d E hl(cmpXchg(#l, v(&v₁), v(&v₂))) Φ :=
  wpPre_fold_cmpXchg_suc (fun a => (twp_unfold a).2) heq hsafe

theorem twp_fork :
    ⊢ twp β d NSet.univ e (fun _ => iprop(True)) -∗ Φ hl_val(#()) -∗ twp β d E hl(fork(&e)) Φ :=
  wpPre_fold_fork (fun a => (twp_unfold a).2)

end twp

/-! ## Sequencing -/

section seq

variable {e₁ e₂ : Exp}

/-- Sequencing: `e₁` runs to a value, then the two pure steps of `e₁; e₂` lead to `e₂`, as
`gwp_seq` (`HeapLang/Reshape.lean`). -/
theorem twp_seq : twp β d E e₁ (fun _ => twp β d E e₂ Φ) ⊢ twp β d E hl(&e₁; &e₂) Φ := by
  haveI := ((Reshape.base (e := e₁)).item (.appR hl(λ _, &e₂))).context
  refine Entails.trans (twp_mono fun v => ?_) (twp_bind (fun x => ECtxItem.fill (.appR _) x))
  simp only [ECtxItem.fill]
  refine Entails.trans ?_ (wpPre_fold_pure_reshape (fun a => (twp_unfold a).2) trivial)
  refine Entails.trans ?_ (wpPre_fold_pure_reshape (fun a => (twp_unfold a).2) trivial)
  exact .rfl

end seq

end NoStepIndex

end
