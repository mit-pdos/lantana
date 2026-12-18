module

public import NoStepIndex.Model.InvTower.Invariants
public import NoStepIndex.Examples.Model.Ranks.Naturals
public import NoStepIndex.Examples.Model.Ranks.Omega
public import NoStepIndex.Examples.Model.Ghost.BaseNames

/-! # Invariants of the tower in the proof mode

The invariants of the tower (`Model/InvTower/`, `docs/two-foundations.md` §2) for any world that
has them and native labels (`[InvIn GF U] [NativeLabel U]`), at any interpretation that reads the
native labels (`[ReadsNative D]`), with no rank written in a proof: the ranks of the bodies are
found by instance search, and so is `RankIn r β`, that the bound contains the rank of an
invariant. A statement under a variable bound `β` asks `RankIn r β` for the ranks it uses; under
the top, `⊤`, it asks nothing. Nested invariants at `Nat` under a variable bound and across the
limit rank `ω` under the top: a name guards its cell at every rank, so two invariants open at once
have disjoint namespaces, whatever their ranks. A masked update stored in a one-shot invariant is
stated under the bound `.rank 3`, and run under every bound that contains the rank `3` (`imod`
moves it there). -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Inv.Tower
open Iris Iris.BI Iris.ProofMode ORA Iris.Std.LawfulSet
open Ghost.BaseNames (Tok tok tok_exclusive)

universe v

/-! ## Nested invariants at `I := Nat` -/

section Nat
variable {B : Type} {GF : Type → Type}
  [∀ X, UCMRA (GF X)] {U : Type → Type} [InvIn GF U] [NativeLabel U] [UCMRA B]
  {D : (r : Nat) → LabelAt B GF U r → IProp Nat B GF} [ReadsNative D]

/-- The rank found for the outer body `invP N P ∗ Q` is `Rank.succ 2`, that is `3`. -/
example (N : NSet Name) (P Q : IProp Nat B GF) [HasRank P 2] [HasRank Q 3] :
    HasRank (iprop(invP N P ∗ Q)) 3 := inferInstance

/-- Nested invariants under every bound that contains their ranks `2` and `3`, from the full
mask. The namespaces are disjoint, though the ranks differ: a name guards its cell at every rank,
and the inner invariant is opened at the mask `NSet.univ \ N'` that the outer one leaves. -/
example {β : Bound Nat} [RankIn 2 β] [RankIn 3 β] (N N' : NSet Name)
    (hN : PredInfinite (· ∈ N)) (hN' : PredInfinite (· ∈ N')) (hNN' : N ## N')
    (P Q R : IProp Nat B GF) [HasRank P 2] [HasRank Q 3] :
    P ∗ Q ∗ (P -∗ P ∗ R) ⊢ fupd (below β) (dec D) NSet.univ NSet.univ R := by
  iintro ⟨HP, HQ, Huse⟩
  imod invP_alloc hN $$ HP with #Hi
  imod invP_alloc (P := iprop(invP N P ∗ Q)) hN' $$ [$Hi $HQ] with #Ho
  imod invP_acc (NSet.subset_univ N') $$ Ho with ⟨⟨#Hi', HQ⟩, Hclose⟩
  imod invP_acc (NSet.subset_diff_of_disjoint (NSet.subset_univ N) hNN') $$ Hi'
    with ⟨HP, Hclose'⟩
  icases Huse $$ HP with ⟨HP, HR⟩
  imod Hclose' $$ HP
  imod Hclose $$ [$Hi $HQ]
  imodintro
  iexact HR

/-- The bound variable of a binder may occur in the namespace of a handle: the rank found does
not depend on it. -/
example (P : IProp Nat B GF) [HasRank P 2] :
    HasRank (iprop(∀ i : Name, invP {i} P)) 3 := inferInstance

end Nat

/-! ## Nested invariants at `I := Ordinals.Ordinal.{0}`, with an inner body of rank `ω` -/

section Ordinal
open Ordinals Ordinals.Ordinal
variable {B : Type v} {GF : Type (max 1 v) → Type (max 1 v)}
  [∀ X, UCMRA (GF X)] {U : Type (max 1 v) → Type (max 1 v)} [InvIn GF U] [NativeLabel U]
  [UCMRA B] {D : (r : Ordinal.{0}) → LabelAt B GF U r → IProp Ordinal.{0} B GF}
  [ReadsNative D]

/-- The flag of rank `n`: the element `e (ofNat n)` of the ghost state at the rank `ofNat n`. The
flags have finite, unbounded ranks. -/
abbrev flag (e : (r : Ordinal.{0}) → GF (Carrier B GF r)) (n : Nat) : IProp Ordinal.{0} B GF :=
  Pred.ownM (World.point (ofNat n) (e (ofNat n)))

/-- The one manual instance: every flag fits at the limit rank `ω`
(`Ranks.Omega.hasRank_exists`). -/
scoped instance hasRank_exists_flag (e : (r : Ordinal.{0}) → GF (Carrier B GF r)) :
    HasRank (iprop(∃ n : Nat, flag e n) : IProp Ordinal.{0} B GF) ω :=
  Ranks.Omega.hasRank_exists

/-- The inner handle has rank `Rank.succ ω`, the outer body `max (Rank.succ ω) 2`. -/
example (e : (r : Ordinal.{0}) → GF (Carrier B GF r)) (N : NSet Name)
    (Q : IProp Ordinal.{0} B GF) [HasRank Q 2] :
    HasRank (iprop(invP N (iprop(∃ n : Nat, flag e n) : IProp Ordinal.{0} B GF) ∗ Q))
      (max (Rank.succ ω) 2) :=
  inferInstance

/-- Nested invariants across a limit rank, under the top: the bound contains every rank, so no
rank is written. The namespaces are disjoint. -/
example (e : (r : Ordinal.{0}) → GF (Carrier B GF r)) (N N' : NSet Name)
    (hN : PredInfinite (· ∈ N)) (hN' : PredInfinite (· ∈ N')) (hNN' : N ## N')
    (Q R : IProp Ordinal.{0} B GF) [HasRank Q 2] :
    (∃ n : Nat, flag e n) ∗ Q ∗ ((∃ n : Nat, flag e n) -∗ (∃ n : Nat, flag e n) ∗ R) ⊢
      fupd (below ⊤) (dec D) NSet.univ NSet.univ R := by
  iintro ⟨HP, HQ, Huse⟩
  imod invP_alloc hN $$ HP with #Hi
  imod invP_alloc (P := iprop(invP N (iprop(∃ n : Nat, flag e n)) ∗ Q)) hN' $$ [$Hi $HQ]
    with #Ho
  imod invP_acc (NSet.subset_univ N') $$ Ho with ⟨⟨#Hi', HQ⟩, Hclose⟩
  imod invP_acc (NSet.subset_diff_of_disjoint (NSet.subset_univ N) hNN') $$ Hi'
    with ⟨HP, Hclose'⟩
  icases Huse $$ HP with ⟨HP, HR⟩
  imod Hclose' $$ HP
  imod Hclose $$ [$Hi $HQ]
  imodintro
  iexact HR

end Ordinal

/-! ## A masked update inside an invariant -/

section StoredUpdate
variable {B : Type} {GF : Type → Type}
  [∀ X, UCMRA (GF X)] {U : Type → Type} [InvIn GF U] [NativeLabel U] [UCMRA B]
  {D : (r : Nat) → LabelAt B GF U r → IProp Nat B GF} [Stratified D] [ReadsNative D]
  [Component (GenMap (Tok Unit)) B]

/-- The rank found for a masked update under the bound `.rank 3` is `3`, at every pair of masks:
a mask is a set of names, with no rank. -/
example (R : IProp Nat B GF) [HasRank R 1] (E₁ E₂ : NSet Name) :
    HasRank (fupd (below (.rank 3)) (dec D) E₁ E₂ R) 3 :=
  inferInstance

/-- A masked update under the bound `.rank 3`, stored in a one-shot invariant, is run under every
bound that contains the rank `3`: `imod` moves it there (`elimModal_fupd_bound`). -/
example {β : Bound Nat} [RankIn 3 β] (R : IProp Nat B GF) [HasRank R 1] (N : NSet Name)
    (γ : GName) :
    invP N (iprop(fupd (below (.rank 3)) (dec D) NSet.univ NSet.univ R ∨ tok γ ())) ∗ tok γ () ⊢
      fupd (below β) (dec D) NSet.univ NSet.univ R := by
  iintro ⟨#Hinv, Htok⟩
  imod invP_acc (NSet.subset_univ N) $$ Hinv with ⟨Hbody, Hclose⟩
  icases Hbody with (Hu | Htok')
  · imod Hclose $$ [Htok]
    · iright
      iexact Htok
    imod Hu
    imodintro
    iexact Hu
  · iexfalso
    iapply tok_exclusive
    iframe Htok Htok'

end StoredUpdate

end Inv.Tower
end NoStepIndex

end
