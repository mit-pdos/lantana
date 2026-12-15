module

public import NoStepIndex.ProgramLogic.Ranks.WeakestPre

/-! # Nested invariants and a weakest precondition inside an invariant

Ranks on programs (`docs/two-foundations.md` §2), in the proof mode, with the invariants of the
tower for any world that has them and native labels (`[InvIn GF U] [NativeLabel U]`), at any
interpretation that reads the native labels (`[ReadsNative D]`). Nested invariants with no rank
written, at `Nat` and across the limit rank `ω`; a weakest precondition, and a masked update,
stored in a one-shot invariant over the names below a lower rank and reused below a higher one.

The witness of a limit, the predicativity boundary for programs: the rank found for a weakest
precondition over the names below `b` is at least `b`, so a weakest precondition over the names
below `b` cannot open an invariant that stores one (the last examples of the third section). -/

@[expose] public noncomputable section

noncomputable section

namespace NoStepIndex
namespace Basics.Nested
open Iris Iris.BI Iris.ProofMode ORA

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
example (N M : Name → Prop) (hN : NSet.Infinite N)
    (hM : NSet.Infinite M) (P Q R : IProp Nat B GF) [HasRank P 2]
    [HasRank Q 3] :
    P ∗ Q ∗ (P -∗ P ∗ R) ⊢ fupd (below 5) (dec D) (below 5) (below 5) R := by
  iintro ⟨HP, HQ, Huse⟩
  imod invP_alloc (D := D) hN (nspace_subset_below (by decide)) $$ HP with #Hi
  imod invP_alloc (D := D) (P := iprop(invP N P ∗ Q)) hM (nspace_subset_below (by decide))
    $$ [HQ] with #Ho
  · iframe Hi HQ
  imod invP_acc (D := D) (nspace_subset_below (by decide)) (nspace_subset_below (by decide)) $$ Ho
    with ⟨⟨#Hi', HQ⟩, Hclose⟩
  imod invP_acc (D := D) (nspace_subset_below (by decide))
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
  ownIn (F := Over U RegF) (ofNat n) (Slots.single 0 Cell.en)

/-- The one manual instance: every flag fits at the limit rank `ω`. -/
scoped instance hasRank_exists_flag :
    HasRank (iprop(∃ n : Nat, flag n) : IProp Ordinal.{0} B GF) ω :=
  ⟨Fits.exists fun n => HasRank.fits_of_le (Rank.succ_le_of_lt (ofNat_lt_omega n))⟩

/-- The inner handle has rank `Rank.succ ω`, the outer body `max (Rank.succ ω) 2`. -/
example (N : Name → Prop) (Q : IProp Ordinal.{0} B GF) [HasRank Q 2] :
    HasRank (iprop(invP N (iprop(∃ n : Nat, flag n) : IProp Ordinal.{0} B GF) ∗ Q))
      (max (Rank.succ ω) 2) :=
  inferInstance

private theorem two_lt_succ_omega : (2 : Ordinal.{0}) < Rank.succ ω :=
  Std.lt_trans (ofNat_lt_omega 2) (Rank.lt_succ ω)

/-- Nested invariants across a limit rank. The mask holds the names of rank in
`[ω, Rank.succ (Rank.succ ω))`, so the flags, of finite rank, are outside it. -/
example (N M : Name → Prop) (hN : NSet.Infinite N)
    (hM : NSet.Infinite M) (Q R : IProp Ordinal.{0} B GF) [HasRank Q 2] :
    (∃ n : Nat, flag n) ∗ Q ∗ ((∃ n : Nat, flag n) -∗ (∃ n : Nat, flag n) ∗ R) ⊢
      fupd (below (Rank.succ (Rank.succ ω))) (dec D)
        (NSet.diff (below (Rank.succ (Rank.succ ω))) (below ω))
        (NSet.diff (below (Rank.succ (Rank.succ ω))) (below ω)) R := by
  have hω : (ω : Ordinal.{0}) < Rank.succ (Rank.succ ω) :=
    Std.lt_trans (Rank.lt_succ ω) (Rank.lt_succ _)
  have hωt : (ω : Ordinal.{0}) ≤ max (Rank.succ ω) 2 :=
    Std.le_trans (Rank.le_succ ω) Std.left_le_max
  have ht : max (Rank.succ (ω : Ordinal.{0})) 2 < Rank.succ (Rank.succ ω) :=
    Std.lt_of_le_of_lt (Std.max_le_iff.2 ⟨Std.le_refl _, Std.le_of_lt two_lt_succ_omega⟩)
      (Rank.lt_succ _)
  have hne : (ω : Ordinal.{0}) ≠ max (Rank.succ ω) 2 :=
    Std.ne_of_lt (Std.lt_of_lt_of_le (Rank.lt_succ ω) Std.left_le_max)
  iintro ⟨HP, HQ, Huse⟩
  imod invP_alloc (D := D) hN (nspace_subset_below hω) $$ HP with #Hi
  imod invP_alloc (D := D) (P := iprop(invP N (iprop(∃ n : Nat, flag n)) ∗ Q)) hM
    (nspace_subset_below ht) $$ [HQ] with #Ho
  · iframe Hi HQ
  imod invP_acc (D := D) (nspace_subset_below ht) (nspace_subset_diff_below hωt ht) $$ Ho
    with ⟨⟨#Hi', HQ⟩, Hclose⟩
  imod invP_acc (D := D) (nspace_subset_below hω) (NSet.subset_diff_of_disjoint
      (nspace_subset_diff_below (Std.le_refl _) hω) (nspace_disjoint_of_ne hne)) $$ Hi'
    with ⟨HP, Hclose'⟩
  icases Huse $$ HP with ⟨HP, HR⟩
  imod Hclose' $$ HP
  imod Hclose $$ [HQ]
  · iframe Hi HQ
  imodintro
  iexact HR

end Ordinal

/-! ## A weakest precondition inside an invariant, generic over the language -/

section WeakestPre
open Iris.ProgramLogic
variable {B : Type} {GF : Type → Type}
  [∀ X, UCMRA (GF X)] {U : Type → Type} [InvIn GF U] [NativeLabel U] [UCMRA B]
  {D : (r : Nat) → LabelAt B GF U r → IProp Nat B GF} [Stratified D] [ReadsNative D]
variable {Expr State Obs Val : Type} [Language Expr State Obs Val]
  [ProgramG (IProp Nat B GF) State Val] [ProgramRank Nat B GF State Val Rank.zero]

/-- An exclusive token of the base algebra. -/
abbrev tok (t : B) : IProp Nat B GF := ownBase t

theorem tok_exclusive {t : B} (ht : ¬✓ (t • t)) : tok (GF := GF) t ∗ tok t ⊢ False :=
  ownOf_op.2.trans <| ownOf_valid.trans <| pure_elim' fun h => (ht h).elim

/-- The rank found for the body is `max 3 1`, that is `3`. -/
example (e : Expr) (Φ : Val → IProp Nat B GF) [∀ v, HasRank (Φ v) 1] (t : B) :
    HasRank (iprop(pwp (below 3) (dec D) ∅ ⊥ (below 3) e Φ ∨ tok t)) 3 := inferInstance

/-- A weakest precondition over the names below `3`, stored in a one-shot invariant guarded by
an exclusive token, is used over the names below `6`. -/
example (e : Expr) (Φ : Val → IProp Nat B GF) [∀ v, HasRank (Φ v) 1] (N : Name → Prop)
    (t : B) (ht : ¬✓ (t • t)) :
    invP N (iprop(pwp (below 3) (dec D) ∅ ⊥ (below 3) e Φ ∨ tok t)) ∗ tok t ⊢
      pwp (below 6) (dec D) ∅ ⊥ (below 6) e Φ := by
  iintro ⟨#Hinv, Htok⟩
  iapply fupd_gwp
  imod invP_acc (D := D) (nspace_subset_below (by decide)) (nspace_subset_below (by decide))
    $$ Hinv with ⟨Hbody, Hclose⟩
  icases Hbody with (Hwp | Htok')
  · imod Hclose $$ [Htok]
    · iright
      iexact Htok
    imodintro
    iapply gwp_mask_mono (below_mono (by decide : (3 : Nat) ≤ 6))
    iapply gwp_below_mono (by decide : (3 : Nat) ≤ 6)
    iexact Hwp
  · iexfalso
    iapply tok_exclusive ht
    iframe Htok Htok'

/-! ### The predicativity boundary -/

/-- The rank found for a weakest precondition over the names below `6` is `6`. -/
example (e : Expr) (Φ : Val → IProp Nat B GF) [∀ v, HasRank (Φ v) 1] :
    HasRank (pwp (below 6) (dec D) ∅ ⊥ (below 6) e Φ) (max 6 1) := inferInstance

/-- The boundary: an invariant storing a weakest precondition over the names below `6` has its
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

/-! ## A masked update inside an invariant -/

section StoredUpdate
variable {B : Type} {GF : Type → Type}
  [∀ X, UCMRA (GF X)] {U : Type → Type} [InvIn GF U] [NativeLabel U] [UCMRA B]
  {D : (r : Nat) → LabelAt B GF U r → IProp Nat B GF} [Stratified D] [ReadsNative D]

/-- The rank found for a masked update over the names below `3` is `3`, with a mask built by a
difference. -/
example (R : IProp Nat B GF) [HasRank R 1] (N : Name → Prop) :
    HasRank (fupd (below 3) (dec D) (below 3) (NSet.diff (below 3) (nspace 1 N)) R) 3 :=
  inferInstance

/-- A masked update over the names below `3`, stored in a one-shot invariant, is run over the
names below `6` with the mask `below 6`. -/
example (R : IProp Nat B GF) [HasRank R 1] (N : Name → Prop) (t : B) (ht : ¬✓ (t • t)) :
    invP N (iprop(fupd (below 3) (dec D) (below 3) (below 3) R ∨ tok t)) ∗ tok t ⊢
      fupd (below 6) (dec D) (below 6) (below 6) R := by
  iintro ⟨#Hinv, Htok⟩
  imod invP_acc (D := D) (nspace_subset_below (by decide)) (nspace_subset_below (by decide))
    $$ Hinv with ⟨Hbody, Hclose⟩
  icases Hbody with (Hu | Htok')
  · imod Hclose $$ [Htok]
    · iright
      iexact Htok
    iapply fupd_mask_mono (below_mono (by decide : (3 : Nat) ≤ 6))
    iapply fupd_below_mono (by decide : (3 : Nat) ≤ 6)
    iexact Hu
  · iexfalso
    iapply tok_exclusive ht
    iframe Htok Htok'

end StoredUpdate

end Basics.Nested
end NoStepIndex

end

end
