module

public import NoStepIndex.Model.Inv.Invariants
public import NoStepIndex.Tests.Model.Ranks.Naturals
public import NoStepIndex.Tests.Model.Ranks.Omega
public import NoStepIndex.Tests.Model.Ghost.BaseNames

/-! # Invariants in the proof mode

Invariants in the proof mode: opening asks the namespace in the mask and the rank in the bound
(`RankIn r β`), found by instance search; invariants nested at `Nat` and across the limit `ω`; a
masked update stored in an invariant, run under a larger bound by `imod`. -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Tests.Model.Inv.Tower
open Iris Iris.BI Iris.ProofMode ORA Iris.Std.LawfulSet
open Ghost.BaseNames (Tok tok tok_exclusive)

universe u v

/-! ## Opening an invariant at a label -/

section Label
variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)] {U : Type (max u v) → Type (max u v)} [InvIn GF U]
  {D : (r : I) → LabelAt B GF U r → IProp I B GF} {β : Bound I} {E N : NSet Name} {r : I}
  {x : LabelAt B GF U r}

/-- Open an invariant, run a basic update on its body that also produces `Q`, close it. -/
example [RankIn r β] {Q : IProp I B GF} (hNE : N ⊆ E) :
    invAt N r x ∗ (D r x ==∗ D r x ∗ Q) ⊢ fupd β (dec D) E E Q := by
  iintro ⟨#Hinv, Hstep⟩
  imod invAt_acc x hNE $$ Hinv with ⟨Hd, Hclose⟩
  imod Hstep $$ Hd with ⟨Hd, HQ⟩
  imod Hclose $$ Hd
  imodintro
  iexact HQ

/-- Nested invariants: the inner handle in the outer body, opened at the mask `E \ N`. -/
example {N' : NSet Name} {r' : I} {x' : LabelAt B GF U r'} [RankIn r β] [RankIn r' β]
    {Q : IProp I B GF} (hNE : N ⊆ E) (hN'E : N' ⊆ E) (hNN' : N ## N')
    (hbody : D r x ⊢ invAt N' r' x' ∗ D r x) :
    invAt N r x ∗ (D r x ∗ D r' x' -∗ D r x ∗ D r' x' ∗ Q) ⊢ fupd β (dec D) E E Q := by
  have hN'E' : N' ⊆ E \ N := NSet.subset_diff_of_disjoint hN'E (disjoint_symm hNN')
  iintro ⟨#Hinv, Huse⟩
  imod invAt_acc x hNE $$ Hinv with ⟨Hd, Hclose⟩
  icases hbody $$ Hd with ⟨#Hinv', Hd⟩
  imod invAt_acc x' hN'E' $$ Hinv' with ⟨Hd', Hclose'⟩
  icases Huse $$ [$Hd $Hd'] with ⟨Hd, Hd', HQ⟩
  imod Hclose' $$ Hd'
  imod Hclose $$ Hd
  imodintro
  iexact HQ

end Label

/-! ## Nested invariants at `I := Nat` -/

section Nat
variable {B : Type} {GF : Type → Type}
  [∀ X, UCMRA (GF X)] {U : Type → Type} [InvIn GF U] [NativeLabel U] [UCMRA B]
  {D : (r : Nat) → LabelAt B GF U r → IProp Nat B GF} [ReadsNative D]

/-- The rank found for the outer body `invP N P ∗ Q` is `Rank.succ 2`, that is `3`. -/
example (N : NSet Name) (P Q : IProp Nat B GF) [HasRank P 2] [HasRank Q 3] :
    HasRank (iprop(invP N P ∗ Q)) 3 := inferInstance

/-- Nested invariants of ranks `2` and `3`: the namespaces are disjoint though the ranks differ,
since a name guards its invariants at every rank. -/
example {β : Bound Nat} [RankIn 2 β] [RankIn 3 β] (N N' : NSet Name) [InfiniteNames N]
    [InfiniteNames N'] (hNN' : N ## N')
    (P Q R : IProp Nat B GF) [HasRank P 2] [HasRank Q 3] :
    P ∗ Q ∗ (P -∗ P ∗ R) ⊢ fupd β (dec D) ⊤ ⊤ R := by
  iintro ⟨HP, HQ, Huse⟩
  imod invP_alloc N $$ HP with #Hi
  imod invP_alloc (P := iprop(invP N P ∗ Q)) N' $$ [$Hi $HQ] with #Ho
  imod invP_acc (NSet.subset_univ N') $$ Ho with ⟨⟨#Hi', HQ⟩, Hclose⟩
  imod invP_acc (NSet.subset_diff_of_disjoint (NSet.subset_univ N) hNN') $$ Hi'
    with ⟨HP, Hclose'⟩
  icases Huse $$ HP with ⟨HP, HR⟩
  imod Hclose' $$ HP
  imod Hclose $$ [$Hi $HQ]
  imodintro
  iexact HR

/-- A bound variable may occur in the namespace of a handle: the rank does not depend on it. -/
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

/-- The flag of rank `n`: the element `e (ofNat n)` of the ghost state at the rank `ofNat n`. -/
abbrev flag (e : (r : Ordinal.{0}) → GF (Carrier B GF r)) (n : Nat) : IProp Ordinal.{0} B GF :=
  Pred.ownM (World.point (ofNat n) (e (ofNat n)))

/-- The one manual instance: the flags have unbounded ranks, and their existential the rank `ω`. -/
scoped instance hasRank_exists_flag (e : (r : Ordinal.{0}) → GF (Carrier B GF r)) :
    HasRank (iprop(∃ n : Nat, flag e n) : IProp Ordinal.{0} B GF) ω :=
  Ranks.Omega.hasRank_exists

/-- The inner handle and the outer body have the rank `Rank.succ ω`. -/
example (e : (r : Ordinal.{0}) → GF (Carrier B GF r)) (N : NSet Name)
    (Q : IProp Ordinal.{0} B GF) [HasRank Q 2] :
    HasRank (iprop(invP N (iprop(∃ n : Nat, flag e n) : IProp Ordinal.{0} B GF) ∗ Q))
      (Rank.succ ω) :=
  inferInstance

/-- Nested invariants across a limit rank, under the top: no rank is written. -/
example (e : (r : Ordinal.{0}) → GF (Carrier B GF r)) (N N' : NSet Name) [InfiniteNames N]
    [InfiniteNames N'] (hNN' : N ## N')
    (Q R : IProp Ordinal.{0} B GF) [HasRank Q 2] :
    (∃ n : Nat, flag e n) ∗ Q ∗ ((∃ n : Nat, flag e n) -∗ (∃ n : Nat, flag e n) ∗ R) ⊢
      fupd ⊤ (dec D) ⊤ ⊤ R := by
  iintro ⟨HP, HQ, Huse⟩
  imod invP_alloc N $$ HP with #Hi
  imod invP_alloc (P := iprop(invP N (iprop(∃ n : Nat, flag e n)) ∗ Q)) N' $$ [$Hi $HQ]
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

/-- A masked update under the bound `.rank 3` has the rank `3`, at every pair of masks. -/
example (R : IProp Nat B GF) [HasRank R 1] (E₁ E₂ : NSet Name) :
    HasRank (fupd (.rank 3) (dec D) E₁ E₂ R) 3 :=
  inferInstance

/-- A masked update under `.rank 3`, stored in a one-shot invariant, runs under every bound that
contains `3`: `imod` moves it there (`elimModal_fupd_bound`). -/
example {β : Bound Nat} [RankIn 3 β] (R : IProp Nat B GF) [HasRank R 1] (N : NSet Name)
    (γ : GName) :
    invP N (iprop(fupd (.rank 3) (dec D) ⊤ ⊤ R ∨ tok γ ())) ∗ tok γ () ⊢
      fupd β (dec D) ⊤ ⊤ R := by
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

end Tests.Model.Inv.Tower
end NoStepIndex

end
