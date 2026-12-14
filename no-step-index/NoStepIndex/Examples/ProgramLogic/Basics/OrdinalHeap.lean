import NoStepIndex.HeapLang.Adequacy
import NoStepIndex.HeapLang.HeapLang

/-! # A HeapLang program at ordinal ranks

The tower at the ranks `I := Ordinals.Ordinal.{0}` (in `Type 1`) over the HeapLang heap of
`Model/Heap/HeapTower.lean` (in `Type`): the ranks and the base live in different universes, and
the propositions `OProp GF` in `Type 1` (`docs/two-foundations.md` §2).

* **A family of unbounded finite ranks.** `mark M n` is the handle of an invariant of the finite
  rank `ofNat n` (with the body `emp`, ranked at `ofNat n` by hand), so it has the rank
  `Rank.succ (ofNat n)`, below `ω`.
* **A body of the limit rank `ω`.** The counter body `counterBody M l` is
  `∃ n : Nat, l ↦# n ∗ mark M n`: the cell `l` holds `n`, and an invariant of rank `n` has been
  allocated. Its ranks are unbounded, so instance search finds none; one manual instance ranks
  it at `ω` (`hasRank_counterBody`), as the flags of `Examples/ProgramLogic/Basics/Nested.lean`.
* **A judgment above `ω`.** `counterProg` allocates the cell, stores into it and loads it back.
  It is verified at the level `Rank.succ ω` (`counterProg_spec`, a `pwp` over the names below
  `Rank.succ ω`, at any decoder `dec D`): the invariant `invP N (counterBody M l)` of rank `ω` is
  allocated and opened around the atomic store and the atomic load, and the store allocates the
  invariant of rank `1` that the stored content asks for.
* **The closed world.** `counterProg_safe`: from the empty heap no thread is stuck, and the
  result is a natural number (`pwp_adequacy_heap`, `HeapLang/Adequacy.lean`, at the ranks
  `Ordinal.{0}` with no names: the decoder `dec noNamesDec`, the ghost state
  `Over NoNames RegF`). -/

noncomputable section

namespace NoStepIndex
namespace Basics.OrdinalHeap
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State BaseLit Binder)
open ToVal (ofVal)
open HeapLangNotation
open Ordinals Ordinals.Ordinal

/-- The base algebra: the heap of HeapLang, with no further first-order ghost state. It lives in
`Type`. -/
abbrev OBase : Type := HeapCam Loc (Option Val) × Unit

/-- The propositions of the heap model at the ordinal ranks, for ghost state `GF` on `Type 1`. -/
abbrev OProp (GF : Type 1 → Type 1)
    [∀ X, UCMRA (GF X)] : Type 1 := IProp Ordinal.{0} OBase GF

section Spec
variable {GF : Type 1 → Type 1}
  [∀ X, UCMRA (GF X)] {U : Type 1 → Type 1} [InvIn GF U]

/-- `emp` has every finite rank. -/
theorem hasRank_emp_ofNat (n : Nat) : HasRank (iprop(emp) : OProp GF) (ofNat n) :=
  HasRank.mono (P := iprop(emp)) (Rank.zero_le _)

/-- The mark of `n`: the handle of an invariant of the finite rank `ofNat n`, in the namespace
`M`. -/
def mark (M : Name → Prop) (n : Nat) : OProp GF :=
  haveI := hasRank_emp_ofNat (GF := GF) n
  invP M iprop(emp) (r := ofNat n)

/-- A mark is persistent. -/
instance mark_persistent (M : Name → Prop) (n : Nat) : Persistent (mark (GF := GF) M n) := by
  unfold mark; infer_instance

/-- The mark of `n` has the finite rank `Rank.succ (ofNat n)`. -/
instance hasRank_mark (M : Name → Prop) (n : Nat) :
    HasRank (mark (GF := GF) M n) (Rank.succ (ofNat n)) := by
  unfold mark; infer_instance

/-- The counter body: the cell `l` holds a natural number `n`, and an invariant of rank `n` has
been allocated. -/
abbrev counterBody (M : Name → Prop) (l : Loc) : OProp GF :=
  iprop(∃ n : Nat, l ↦# (n : Int) ∗ mark M n)

/-- The one manual instance: the counter body has the limit rank `ω`. -/
instance hasRank_counterBody (M : Name → Prop) (l : Loc) :
    HasRank (counterBody (GF := GF) M l) ω :=
  ⟨Fits.exists fun n => (fits_pointsTo ω l _).sep
    (HasRank.fits_of_le (Rank.succ_le_of_lt (ofNat_lt_omega n)))⟩

variable {D : (r : Ordinal.{0}) → U (Carrier OBase GF r) → OProp GF}

/-- Allocate a cell holding `0`, store `1` into it, load it back. -/
def counterProg : Exp := hl(let x := ref(#0); x ← #1; !x)

/-- `ω < Rank.succ ω`. -/
private theorem omega_lt_succ : (ω : Ordinal.{0}) < Rank.succ ω := Rank.lt_succ ω

/-- A finite rank is below `Rank.succ ω`. -/
private theorem ofNat_lt_succ_omega (n : Nat) : (ofNat n : Ordinal.{0}) < Rank.succ ω :=
  Rank.lt_trans (ofNat_lt_omega n) omega_lt_succ

/-- Allocation of the mark of `n` over the names below `Rank.succ ω`, at any mask. -/
theorem mark_alloc {M : Name → Prop} (hM : NSet.Infinite M) (n : Nat)
    {E : NSet (IName Ordinal.{0})} :
    ⊢ fupd (below (Rank.succ ω)) (dec D) E E (mark (GF := GF) M n) := by
  haveI := hasRank_emp_ofNat (GF := GF) n
  exact invP_alloc_level (P := iprop(emp)) (r := ofNat n) (ofNat_lt_succ_omega n) hM

/-- **The counter, at the level `Rank.succ ω`.** The invariant of the counter has rank `ω`; it is
opened around the atomic store and the atomic load, and the store allocates the mark of `1`, an
invariant of rank `1`. The result is a natural number. -/
theorem counterProg_spec {N M : Name → Prop} (hN : NSet.Infinite N)
    (hM : NSet.Infinite M) :
    ⊢ (pwp (below (Rank.succ ω)) (dec D) ∅ ⊥ (below (Rank.succ ω)) counterProg
        (fun v => iprop(⌜∃ n : Nat, v = hl_val(#(n : Int))⌝)) : OProp GF) := by
  have hNb : NSet.Subset (nspace ω N) (below (Rank.succ ω)) := nspace_subset_below omega_lt_succ
  unfold counterProg
  hl_bind
  iapply gwp_alloc
  iintro %l Hl
  hl_pures
  imod mark_alloc hM 0 with #Hm0
  imod invP_alloc_level (P := counterBody M l) omega_lt_succ hN $$ [Hl] with #Hinv
  · iexists 0
    isplitl [Hl]
    · iexact Hl
    · iexact Hm0
  hl_bind
  imod invP_acc_level omega_lt_succ hNb $$ Hinv with ⟨⟨%n, Hl, -⟩, Hclose⟩
  iapply gwp_store $$ Hl
  iintro Hl
  imod mark_alloc hM 1 with #Hm1
  imod Hclose $$ [Hl]
  · iexists 1
    isplitl [Hl]
    · iexact Hl
    · iexact Hm1
  imodintro
  hl_pures
  imod invP_acc_level omega_lt_succ hNb $$ Hinv with ⟨⟨%n, Hl, #Hm⟩, Hclose⟩
  iapply gwp_load $$ Hl
  iintro Hl
  imod Hclose $$ [Hl]
  · iexists n
    isplitl [Hl]
    · iexact Hl
    · iexact Hm
  imodintro
  ipureintro
  exact ⟨n, rfl⟩

end Spec

/-! ## The closed world -/

/-- **The closed-world statement**, at the ordinal ranks over the HeapLang heap: from the empty
heap, no thread of `counterProg` is ever stuck, and if the main thread returns, it returns a
natural number (`pwp_adequacy_heap` over the names below `Rank.succ ω`, at the decoder with no names
`dec noNamesDec`, with the namespaces of all the local names). -/
theorem counterProg_safe (es' : List Exp) (σ' : State)
    (hsteps : ([counterProg], (default : State)) -·->ₜₚ* (es', σ')) :
    (∀ e' ∈ es', NotStuck (e', σ')) ∧
      (∀ v, es'.head? = some (ofVal v) → ∃ n : Nat, v = hl_val(#(n : Int))) :=
  pwp_adequacy_heap (I := Ordinal.{0}) (G := Unit) (GF := Over NoNames RegF)
    (counterProg_spec (D := noNamesDec) NSet.infinite_univ NSet.infinite_univ) es' σ' hsteps

end Basics.OrdinalHeap
end NoStepIndex

end
