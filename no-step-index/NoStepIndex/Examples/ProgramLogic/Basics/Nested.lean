module

public import NoStepIndex.ProgramLogic.Ranks.WeakestPre
public import NoStepIndex.Model.InvTower.Invariants
public import NoStepIndex.Examples.Model.Ranks.Naturals
public import NoStepIndex.Examples.Model.Ghost.BaseNames

/-! # A weakest precondition inside an invariant

Ranks on programs (`docs/two-foundations.md` §2), in the proof mode, generic over the language,
with the invariants of the tower for any world that has them and native labels, at any
interpretation that reads the native labels: a weakest precondition over the names below a lower
rank, stored in a one-shot invariant, is reused below a higher one. The invariants of the model
alone, nested and storing a masked update, are `Examples/Model/Inv/Tower.lean`.

The witness of a limit, the predicativity limit for programs: the rank found for a weakest
precondition over the names below `b` is at least `b`, so a weakest precondition over the names
below `b` cannot open an invariant that stores one (the last examples). -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Basics.Nested
open Iris Iris.BI Iris.ProofMode ORA
open Ghost.BaseNames (Tok tok tok_exclusive)

/-! ## A weakest precondition inside an invariant, generic over the language -/

section WeakestPre
open Iris.ProgramLogic
variable {B : Type} {GF : Type → Type}
  [∀ X, UCMRA (GF X)] {U : Type → Type} [InvIn GF U] [NativeLabel U] [UCMRA B]
  {D : (r : Nat) → LabelAt B GF U r → IProp Nat B GF} [Stratified D] [ReadsNative D]
variable {Expr State Obs Val : Type} [Language Expr State Obs Val]
  [ProgramG (IProp Nat B GF) State Val] [ProgramRank Nat B GF State Val Rank.zero]
  [Component (GenMap (Tok Unit)) B]

/-- The rank found for the body is `max 3 1`, that is `3`. -/
example (e : Expr) (Φ : Val → IProp Nat B GF) [∀ v, HasRank (Φ v) 1] (γ : GName) :
    HasRank (iprop(pwp (below 3) (dec D) ∅ ⊥ (below 3) e Φ ∨ tok γ ())) 3 := inferInstance

/-- A weakest precondition over the names below `3`, stored in a one-shot invariant guarded by
an exclusive token (`Ghost.BaseNames.tok`), is used over the names below `6`. -/
example (e : Expr) (Φ : Val → IProp Nat B GF) [∀ v, HasRank (Φ v) 1] (N : Name → Prop)
    (γ : GName) :
    invP N (iprop(pwp (below 3) (dec D) ∅ ⊥ (below 3) e Φ ∨ tok γ ())) ∗ tok γ () ⊢
      pwp (below 6) (dec D) ∅ ⊥ (below 6) e Φ := by
  iintro ⟨#Hinv, Htok⟩
  iapply fupd_gwp
  imod invP_acc (nspace_subset_below (by decide)) (nspace_subset_below (by decide))
    $$ Hinv with ⟨Hbody, Hclose⟩
  icases Hbody with (Hwp | Htok')
  · imod Hclose $$ [Htok]
    · iright
      iexact Htok
    imodintro
    iapply gwp_mask_mono (below_mono (by decide : (3 : Nat) ≤ 6))
    iapply gwp_mono_below (by decide : (3 : Nat) ≤ 6)
    iexact Hwp
  · iexfalso
    iapply tok_exclusive
    iframe Htok Htok'

/-! ### The predicativity limit -/

/-- The rank found for a weakest precondition over the names below `6` is `6`. -/
example (e : Expr) (Φ : Val → IProp Nat B GF) [∀ v, HasRank (Φ v) 1] :
    HasRank (pwp (below 6) (dec D) ∅ ⊥ (below 6) e Φ) (max 6 1) := inferInstance

/-- The limit: an invariant storing a weakest precondition over the names below `6` has its
names at rank `6`, so the accessor over the domain `below 6` does not apply to it. -/
example (N : Name → Prop) (hN : ∃ i, N i) :
    ¬NSet.Subset (nspace (max 6 1) N : NSet (IName Nat)) (below 6) :=
  nspace_not_subset_below hN (by decide)

/-- In general the rank found for a weakest precondition over the names below `b` is at least
`b` (`HasRank.pwp`), so the names of an invariant storing it are never below `b`. -/
example {I : Type} [Rank I] {b r : I} {N : Name → Prop} (hN : ∃ i, N i) :
    ¬NSet.Subset (nspace (max b r) N) (below b) :=
  nspace_not_subset_below hN Std.left_le_max

end WeakestPre

end Basics.Nested
end NoStepIndex

end
