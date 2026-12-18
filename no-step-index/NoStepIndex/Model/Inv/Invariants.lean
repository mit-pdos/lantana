module

public import NoStepIndex.Model.Inv.Fits

/-! # Invariants without a later

`invAt N r x` is the invariant at a label `x` of rank `r` in the namespace `N`, a set of names:
some cell `(r, i)` with `i ∈ N` holds `x`, as Iris-Lean's `own_inv`. Its body is `D r x` for the
interpretation `D` of the world satisfaction it is opened against, at the decoder `dec D`. Its
handle has rank `Rank.succ r`, so it can be stored above `r` (`HasRank.invAt`). The rules are
stated under a bound `β`, with two side conditions: `N ⊆ E` on the mask, and `RankIn r β`, found
by instance search, that the bound contains the rank of the invariant; under the top it always
holds. Allocation is in a namespace `N` that the rule names, as in Iris, and that is infinite,
`InfiniteNames N`, which instance search also finds (`Model/Inv/Bound.lean`); it is from the body,
from a body that may use the handle, or open with the body given only at the closing; opening takes the enabled tokens of the namespace, so the mask after it
is `E \ N`, and yields the body itself, with no later (`docs/two-foundations.md` §2), at every
interpretation and every family of labels. `invP N P` is the invariant at the native label of `P`
(rank inferred), for a family with native labels, opened and allocated with `P` itself under an
interpretation that reads them. `Examples/Model/Inv/Tower.lean` shows the use in the proof mode.

## Main statements
`invAt_alloc`, `invAt_alloc_self`, `invAt_alloc_dep`, `invAt_alloc_open`,
`invAt_alloc_open_dep`, `invAt_acc`, `invP_alloc`, `invP_acc` -/

@[expose] public noncomputable section

namespace NoStepIndex
open Iris Iris.BI Iris.ProofMode Iris.Std.LawfulSet

universe u v

variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)] {U : Type (max u v) → Type (max u v)} [InvIn GF U]

/-! ## The invariant at a label -/

/-- The invariant at the label `x` of rank `r` in the namespace `N`: some cell of rank `r` whose
name is in `N` is registered with `x`. Its body is `D r x` for the interpretation `D` of the
world satisfaction it is opened against. -/
def invAt (N : NSet Name) (r : I) (x : LabelAt B GF U r) : IProp I B GF :=
  iprop(∃ i, ⌜i ∈ N⌝ ∗ tagAt r i x)

variable {D : (r : I) → LabelAt B GF U r → IProp I B GF} {β : Bound I} {E : NSet Name}
  {N : NSet Name} {r : I} {x : LabelAt B GF U r}

instance invAt_persistent : Persistent (invAt N r x) := by
  unfold invAt; infer_instance

/-- A handle fits above the rank of its label, whatever its namespace. -/
theorem fits_invAt {b : I} (h : r < b) : Fits b (invAt N r x) :=
  Fits.exists fun _ => fits_pure_sep fun _ => fits_tagAt h x

instance HasRank.invAt {t : I} [e : RankEq (Rank.succ r) t] :
    HasRank (NoStepIndex.invAt N r x) t :=
  ⟨e.eq ▸ fits_invAt (Rank.lt_succ r)⟩

theorem invAt_of_tagAt {i : Name} (hi : i ∈ N) : tagAt r i x ⊢ invAt N r x := by
  unfold invAt
  iintro #H
  iexists i
  iframe H
  ipureintro
  exact hi

/-- A handle names a cell of rank `r` whose name is in `N`. -/
theorem invAt_name : invAt N r x ⊢ ∃ k : IName I, ⌜k.1 = r ∧ k.2 ∈ N⌝ := by
  unfold invAt
  iintro ⟨%i, %hi, -⟩
  iexists (r, i)
  ipureintro
  exact ⟨rfl, hi⟩

/-! ## Opening one cell

Internal: `invAt_acc` is proved from it, as Iris-Lean's `own_inv_acc` from `ownI_open`. -/

/-- Opening the cell `(r, i)`, under a bound that contains `r`, takes the enabled token of its
name. -/
private theorem tagAt_acc [RankIn r β] {i : Name} (hiE : i ∈ E) :
    tagAt r i x ⊢
      fupd β (dec D) E (E \ {i}) iprop(D r x ∗ (D r x -∗ fupd β (dec D) (E \ {i}) E emp)) := by
  have hsplit : (ownE E : IProp I B GF) ⊣⊢ ownE (E \ {i}) ∗ ownE {i} :=
    ownE_diff_sep (NSet.singleton_subset hiE)
  have hopen : wsat (below β) (dec D) ∗ tagAt r i x ∗ ownE {i} ⊢
      wsat (below β) (dec D) ∗ D r x ∗ ownD (r, i) :=
    tagAt_open (RankIn.mem i)
  have hclose : wsat (below β) (dec D) ∗ tagAt r i x ∗ D r x ∗ ownD (r, i) ⊢
      wsat (below β) (dec D) ∗ ownE {i} :=
    tagAt_close (RankIn.mem i)
  unfold fupd
  iintro #Htag ⟨Hw, HE⟩
  icases hsplit.1 $$ HE with ⟨HE, Hk⟩
  icases hopen $$ [$Hw $Htag $Hk] with ⟨Hw, Hd, HD⟩
  imodintro
  iframe
  iintro Hd ⟨Hw, HE⟩
  icases hclose $$ [$Hw $Htag $Hd $HD] with ⟨Hw, Hk⟩
  ihave HE := hsplit.2 $$ [$HE $Hk]
  imodintro
  iframe

/-! ## The rules -/

/-- Allocation at a label `x i` that may mention the name `i` of the fresh cell: the body is
established after the cell and its tag are known, so it may store an update at the mask
`E \ {i}`, which opens every invariant whose name is not `i`. The tag gives the handle
(`invAt_of_tagAt`). -/
theorem invAt_alloc_dep (x : Name → LabelAt B GF U r) [RankIn r β] (N : NSet Name)
    [InfiniteNames N] :
    (∀ i, ⌜i ∈ N⌝ -∗ tagAt r i (x i) -∗ D r (x i)) ⊢
      fupd β (dec D) E E iprop(∃ i, ⌜i ∈ N⌝ ∗ tagAt r i (x i)) := by
  have halloc : wsat (below β) (dec D) ∗ (∀ i, ⌜i ∈ N⌝ -∗ tagAt r i (x i) -∗ D r (x i)) ⊢
      |==> ∃ i, ⌜i ∈ N⌝ ∗ wsat (below β) (dec D) ∗ tagAt r i (x i) :=
    tagAt_alloc_dep x (· ∈ N) RankIn.mem InfiniteNames.predInfinite
  unfold fupd
  iintro Hd ⟨Hw, HE⟩
  imod halloc $$ [$Hw $Hd] with ⟨%i, %hi, Hw, #Ht⟩
  imodintro
  iframe
  iexists i
  iframe %hi Ht

/-- Allocation from a body that may use the handle of the invariant itself. -/
theorem invAt_alloc_self (x : LabelAt B GF U r) [RankIn r β] (N : NSet Name) [InfiniteNames N] :
    (invAt N r x -∗ D r x) ⊢ fupd β (dec D) E E (invAt N r x) := by
  refine Entails.trans ?_ ((invAt_alloc_dep (fun _ => x) N).trans (fupd_mono ?_))
  · iintro Hd %i %hi #Ht
    iapply Hd
    iapply invAt_of_tagAt hi $$ Ht
  · iintro ⟨%i, %hi, #Ht⟩
    iapply invAt_of_tagAt hi $$ Ht

/-- Allocation from the body. -/
theorem invAt_alloc (x : LabelAt B GF U r) [RankIn r β] (N : NSet Name) [InfiniteNames N] :
    D r x ⊢ fupd β (dec D) E E (invAt N r x) :=
  (wand_intro sep_elim_left).trans (invAt_alloc_self x N)

/-- Opening yields the body itself, with no later, and a way to close it with the body. -/
theorem invAt_acc (x : LabelAt B GF U r) [RankIn r β] (hNE : N ⊆ E) :
    invAt N r x ⊢ fupd β (dec D) E (E \ N)
      iprop(D r x ∗ (D r x -∗ fupd β (dec D) (E \ N) E emp)) := by
  unfold invAt
  iintro ⟨%i, %hi, #Ht⟩
  imod tagAt_acc (D := D) (β := β) (hNE _ hi) $$ Ht with ⟨Hd, Hclose⟩
  imod fupd_mask_subset (β := β) (d := dec D) (E₁ := E \ {i})
    (diff_subset_diff_right (NSet.singleton_subset hi)) with Hrestore
  imodintro
  iframe Hd
  iintro Hd
  imod Hrestore
  iapply Hclose
  iexact Hd

/-- Allocation of an open invariant at a label `x i` that may mention the name `i` of the fresh
cell: the tag at once, at the mask `E \ N`, and the body only when it is closed. -/
theorem invAt_alloc_open_dep (x : Name → LabelAt B GF U r) [RankIn r β] (N : NSet Name)
    [InfiniteNames N] (hNE : N ⊆ E) :
    ⊢ fupd β (dec D) E (E \ N) iprop(∃ i, ⌜i ∈ N⌝ ∗ tagAt r i (x i) ∗
      (D r (x i) -∗ fupd β (dec D) (E \ N) E emp)) := by
  have hE : (ownE E : IProp I B GF) ⊣⊢ ownE (E \ N) ∗ ownE N := ownE_diff_sep hNE
  unfold fupd
  iintro ⟨Hw, HE⟩
  imod tagAt_alloc_open (d := dec D) x (· ∈ N) RankIn.mem InfiniteNames.predInfinite $$ Hw
    with ⟨%i, %hi, Hw, #Ht, HD⟩
  have hNi : (ownE N : IProp I B GF) ⊣⊢ ownE (N \ {i}) ∗ ownE {i} :=
    ownE_diff_sep (NSet.singleton_subset hi)
  icases hE.1 $$ HE with ⟨HE, HN⟩
  icases hNi.1 $$ HN with ⟨HN, Hk⟩
  ispecialize Hw $$ Hk
  imodintro
  iframe
  iexists i
  iframe %hi Ht
  iintro Hd ⟨Hw, HE⟩
  have hclose : wsat (below β) (dec D) ∗ tagAt r i (x i) ∗ D r (x i) ∗ ownD (r, i) ⊢
      wsat (below β) (dec D) ∗ ownE {i} :=
    tagAt_close (RankIn.mem i)
  icases hclose $$ [$Hw $Ht $Hd $HD] with ⟨Hw, Hk⟩
  ihave HN := hNi.2 $$ [$HN $Hk]
  ihave HE := hE.2 $$ [$HE $HN]
  imodintro
  iframe

/-- Allocation of an open invariant: the handle at once, the body only when it is closed. -/
theorem invAt_alloc_open (x : LabelAt B GF U r) [RankIn r β] (N : NSet Name) [InfiniteNames N]
    (hNE : N ⊆ E) :
    ⊢ fupd β (dec D) E (E \ N)
      iprop(invAt N r x ∗ (D r x -∗ fupd β (dec D) (E \ N) E emp)) := by
  refine (invAt_alloc_open_dep (fun _ => x) N hNE).trans (fupd_mono ?_)
  iintro ⟨%i, %hi, #Ht, Hclose⟩
  iframe Hclose
  iapply invAt_of_tagAt hi $$ Ht

/-! ## Invariants with a native body -/

section Native
variable [NativeLabel U]

/-- The invariant with body `P` in the namespace `N`: the invariant at the native label of the
representative of `P`, at the rank found for `P`. -/
abbrev invP (N : NSet Name) (P : IProp I B GF) {r : I} [HasRank P r] : IProp I B GF :=
  invAt N r (NativeLabel.native (repr r P))

variable {P : IProp I B GF} [ReadsNative D]

/-- Allocation of the invariant with body `P` from `P`. -/
theorem invP_alloc [HasRank P r] [RankIn r β] (N : NSet Name) [InfiniteNames N] :
    P ⊢ fupd β (dec D) E E (invP N P) := by
  have h := invAt_alloc (D := D) (β := β) (E := E) (NativeLabel.native (repr r P)) N
  rwa [ReadsNative.read_repr (D := D) HasRank.fits] at h

/-- Opening the invariant with body `P` yields `P` itself and a way to close it with `P`. -/
theorem invP_acc [HasRank P r] [RankIn r β] (hNE : N ⊆ E) :
    invP N P ⊢ fupd β (dec D) E (E \ N)
      iprop(P ∗ (P -∗ fupd β (dec D) (E \ N) E emp)) := by
  have h := invAt_acc (D := D) (β := β) (NativeLabel.native (repr r P)) hNE
  rwa [ReadsNative.read_repr (D := D) HasRank.fits] at h

end Native

end NoStepIndex

end
