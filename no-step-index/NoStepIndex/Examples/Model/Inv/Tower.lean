module

public import NoStepIndex.Model.InvTower.Invariants
public import NoStepIndex.Examples.Model.Ranks.Naturals
public import NoStepIndex.Examples.Model.Ranks.Omega
public import NoStepIndex.Examples.Model.Ghost.BaseNames

/-! # Invariants of the tower in the proof mode

The invariants of the tower (`Model/InvTower/`, `docs/two-foundations.md` §2) for any world that
has them and native labels (`[InvIn GF U] [NativeLabel U]`), at any interpretation that reads the
native labels (`[ReadsNative D]`), with no rank written: the ranks are found by instance search.
Nested invariants at `Nat` and across the limit rank `ω`, and a masked update stored in a one-shot
invariant over the names below a lower rank and run below a higher one (`fupd_below_mono`). -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Inv.Tower
open Iris Iris.BI Iris.ProofMode ORA
open Ghost.BaseNames (Tok tok tok_exclusive)

universe v

/-! ## Nested invariants at `I := Nat` -/

section Nat
variable {B : Type} {GF : Type → Type}
  [∀ X, UCMRA (GF X)] {U : Type → Type} [InvIn GF U] [NativeLabel U] [UCMRA B]
  {D : (r : Nat) → LabelAt B GF U r → IProp Nat B GF} [ReadsNative D]

/-- The rank found for the outer body `invP N P ∗ Q` is `Rank.succ 2`, that is `3`. -/
example (N : Name → Prop) (P Q : IProp Nat B GF) [HasRank P 2] [HasRank Q 3] :
    HasRank (iprop(invP N P ∗ Q)) 3 := inferInstance

/-- Nested invariants over the names below `5`. The two namespaces may overlap: the invariants
have different ranks (`2` and `3`), so their names are disjoint. -/
example (N N' : Name → Prop) (hN : PredInfinite N)
    (hN' : PredInfinite N') (P Q R : IProp Nat B GF) [HasRank P 2]
    [HasRank Q 3] :
    P ∗ Q ∗ (P -∗ P ∗ R) ⊢ fupd (below 5) (dec D) (below 5) (below 5) R := by
  iintro ⟨HP, HQ, Huse⟩
  imod invP_alloc hN (nspace_subset_below (by decide)) $$ HP with #Hi
  imod invP_alloc (P := iprop(invP N P ∗ Q)) hN' (nspace_subset_below (by decide))
    $$ [HQ] with #Ho
  · iframe Hi HQ
  imod invP_acc (nspace_subset_below (by decide)) (nspace_subset_below (by decide)) $$ Ho
    with ⟨⟨#Hi', HQ⟩, Hclose⟩
  imod invP_acc (nspace_subset_below (by decide))
    (nspace_subset_below_diff (by decide) (by decide)) $$ Hi' with ⟨HP, Hclose'⟩
  icases Huse $$ HP with ⟨HP, HR⟩
  imod Hclose' $$ HP
  imod Hclose $$ [HQ]
  · iframe Hi HQ
  imodintro
  iexact HR

/-- The bound variable of a binder may occur in the namespace of a handle: the rank found does
not depend on it. -/
example (P : IProp Nat B GF) [HasRank P 2] :
    HasRank (iprop(∀ i : Name, invP (· = i) P)) 3 := inferInstance

end Nat

/-! ## Nested invariants at `I := Ordinals.Ordinal.{0}`, with an inner body of rank `ω` -/

section Ordinal
open Ordinals Ordinals.Ordinal
variable {B : Type v} {GF : Type (max 1 v) → Type (max 1 v)}
  [∀ X, UCMRA (GF X)] {U : Type (max 1 v) → Type (max 1 v)} [InvIn GF U] [NativeLabel U]
  [UCMRA B] {D : (r : Ordinal.{0}) → LabelAt B GF U r → IProp Ordinal.{0} B GF}
  [ReadsNative D]

/-- The flag of rank `n`: the enabled token of the name `0` at rank `n`. The flags have finite,
unbounded ranks. -/
abbrev flag (n : Nat) : IProp Ordinal.{0} B GF :=
  ownIn (F := Over U RegF) (ofNat n) (Cells.single 0 Cell.en)

/-- The one manual instance: every flag fits at the limit rank `ω`
(`Ranks.Omega.hasRank_exists`). -/
scoped instance hasRank_exists_flag :
    HasRank (iprop(∃ n : Nat, flag n) : IProp Ordinal.{0} B GF) ω :=
  Ranks.Omega.hasRank_exists

/-- The inner handle has rank `Rank.succ ω`, the outer body `max (Rank.succ ω) 2`. -/
example (N : Name → Prop) (Q : IProp Ordinal.{0} B GF) [HasRank Q 2] :
    HasRank (iprop(invP N (iprop(∃ n : Nat, flag n) : IProp Ordinal.{0} B GF) ∗ Q))
      (max (Rank.succ ω) 2) :=
  inferInstance

/-- Nested invariants across a limit rank. The mask holds the names of rank in
`[ω, Rank.succ (Rank.succ ω))`, so the flags, of finite rank, are outside it. -/
example (N N' : Name → Prop) (hN : PredInfinite N)
    (hN' : PredInfinite N') (Q R : IProp Ordinal.{0} B GF) [HasRank Q 2] :
    (∃ n : Nat, flag n) ∗ Q ∗ ((∃ n : Nat, flag n) -∗ (∃ n : Nat, flag n) ∗ R) ⊢
      fupd (below (Rank.succ (Rank.succ ω))) (dec D)
        (NSet.diff (below (Rank.succ (Rank.succ ω))) (below ω))
        (NSet.diff (below (Rank.succ (Rank.succ ω))) (below ω)) R := by
  have hω : (ω : Ordinal.{0}) < Rank.succ (Rank.succ ω) :=
    Std.lt_trans (Rank.lt_succ ω) (Rank.lt_succ _)
  have hωt : (ω : Ordinal.{0}) ≤ max (Rank.succ ω) 2 :=
    Std.le_trans (Rank.le_succ ω) Std.left_le_max
  have ht : max (Rank.succ (ω : Ordinal.{0})) 2 < Rank.succ (Rank.succ ω) :=
    Std.lt_of_le_of_lt
      (Std.max_le_iff.2 ⟨Std.le_refl _, Std.le_of_lt (Ranks.Omega.ofNat_lt_succ_omega 2)⟩)
      (Rank.lt_succ _)
  have hne : (ω : Ordinal.{0}) ≠ max (Rank.succ ω) 2 :=
    Std.ne_of_lt (Std.lt_of_lt_of_le (Rank.lt_succ ω) Std.left_le_max)
  iintro ⟨HP, HQ, Huse⟩
  imod invP_alloc hN (nspace_subset_below hω) $$ HP with #Hi
  imod invP_alloc (P := iprop(invP N (iprop(∃ n : Nat, flag n)) ∗ Q)) hN'
    (nspace_subset_below ht) $$ [HQ] with #Ho
  · iframe Hi HQ
  imod invP_acc (nspace_subset_below ht) (nspace_subset_diff_below hωt ht) $$ Ho
    with ⟨⟨#Hi', HQ⟩, Hclose⟩
  imod invP_acc (nspace_subset_below hω) (NSet.subset_diff_of_disjoint
      (nspace_subset_diff_below (Std.le_refl _) hω) (nspace_disjoint_of_ne hne)) $$ Hi'
    with ⟨HP, Hclose'⟩
  icases Huse $$ HP with ⟨HP, HR⟩
  imod Hclose' $$ HP
  imod Hclose $$ [HQ]
  · iframe Hi HQ
  imodintro
  iexact HR

end Ordinal

/-! ## A masked update inside an invariant -/

section StoredUpdate
variable {B : Type} {GF : Type → Type}
  [∀ X, UCMRA (GF X)] {U : Type → Type} [InvIn GF U] [NativeLabel U] [UCMRA B]
  {D : (r : Nat) → LabelAt B GF U r → IProp Nat B GF} [Stratified D] [ReadsNative D]
  [Component (GenMap (Tok Unit)) B]

/-- The rank found for a masked update over the names below `3` is `3`, with a mask built by a
difference. -/
example (R : IProp Nat B GF) [HasRank R 1] (N : Name → Prop) :
    HasRank (fupd (below 3) (dec D) (below 3) (NSet.diff (below 3) (nspace 1 N)) R) 3 :=
  inferInstance

/-- A masked update over the names below `3`, stored in a one-shot invariant, is run over the
names below `6` with the mask `below 6`. -/
example (R : IProp Nat B GF) [HasRank R 1] (N : Name → Prop) (γ : GName) :
    invP N (iprop(fupd (below 3) (dec D) (below 3) (below 3) R ∨ tok γ ())) ∗ tok γ () ⊢
      fupd (below 6) (dec D) (below 6) (below 6) R := by
  iintro ⟨#Hinv, Htok⟩
  imod invP_acc (nspace_subset_below (by decide)) (nspace_subset_below (by decide))
    $$ Hinv with ⟨Hbody, Hclose⟩
  icases Hbody with (Hu | Htok')
  · imod Hclose $$ [Htok]
    · iright
      iexact Htok
    iapply fupd_mask_mono (below_mono (by decide : (3 : Nat) ≤ 6))
    iapply fupd_below_mono (by decide : (3 : Nat) ≤ 6)
    iexact Hu
  · iexfalso
    iapply tok_exclusive
    iframe Htok Htok'

end StoredUpdate

end Inv.Tower
end NoStepIndex

end
