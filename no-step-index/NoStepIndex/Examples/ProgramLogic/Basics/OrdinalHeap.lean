module

public import NoStepIndex.HeapLang.Adequacy
public import NoStepIndex.HeapLang.HeapLang

/-! # A HeapLang program at ordinal ranks

The tower at the ranks `Ordinals.Ordinal.{0}` (in `Type 1`) over the HeapLang heap (in `Type`):
the ranks and the base live in different universes (`docs/two-foundations.md` §2). The cell `l`
holds `n` next to the handle of an invariant of the finite rank `n`; the ranks are unbounded, so
one manual instance ranks the body at `ω` (`hasRank_counterBody`). `counterProg` is verified at
the level `Rank.succ ω` (`counterProg_spec`) and closed from the empty heap
(`counterProg_safe`). -/

@[expose] public noncomputable section

noncomputable section

namespace NoStepIndex
namespace Basics.OrdinalHeap
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State BaseLit Binder)
open ToVal (ofVal)
open HeapLangNotation
open Ordinals Ordinals.Ordinal

/-- The propositions of the heap model at the ordinal ranks, for ghost state `GF` on `Type 1`. -/
abbrev OProp (GF : Type 1 → Type 1)
    [∀ X, UCMRA (GF X)] : Type 1 := IProp Ordinal.{0} (HeapBase Unit) GF

section Spec
variable {GF : Type 1 → Type 1}
  [∀ X, UCMRA (GF X)] {U : Type 1 → Type 1} [InvIn GF U] [NativeLabel U]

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

variable {D : (r : Ordinal.{0}) → LabelAt (HeapBase Unit) GF U r → OProp GF} [ReadsNative D]

/-- Allocate a cell holding `0`, store `1` into it, load it back. -/
def counterProg : Exp := hl(let x := ref(#0); x ← #1; !x)

private theorem omega_lt_succ : (ω : Ordinal.{0}) < Rank.succ ω := Rank.lt_succ ω

private theorem ofNat_lt_succ_omega (n : Nat) : (ofNat n : Ordinal.{0}) < Rank.succ ω :=
  Std.lt_trans (ofNat_lt_omega n) omega_lt_succ

theorem mark_alloc {M : Name → Prop} (hM : NSet.Infinite M) (n : Nat)
    {E : NSet (IName Ordinal.{0})} :
    ⊢ fupd (below (Rank.succ ω)) (dec D) E E (mark (GF := GF) M n) := by
  haveI := hasRank_emp_ofNat (GF := GF) n
  exact invP_alloc (P := iprop(emp)) (r := ofNat n) hM
    (nspace_subset_below (ofNat_lt_succ_omega n))

/-- The counter, at the level `Rank.succ ω`: the invariant of rank `ω` is opened around the
store and the load, and the store allocates an invariant of rank `1`. -/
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
  imod invP_alloc (P := counterBody M l) hN hNb $$ [Hl] with #Hinv
  · iexists 0
    isplitl [Hl]
    · iexact Hl
    · iexact Hm0
  hl_bind
  imod invP_acc hNb hNb $$ Hinv with ⟨⟨%n, Hl, -⟩, Hclose⟩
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
  imod invP_acc hNb hNb $$ Hinv with ⟨⟨%n, Hl, #Hm⟩, Hclose⟩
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

/-- From the empty heap no thread of `counterProg` is stuck, and if the main thread returns, it
returns a natural number (`pwp_adequacy_heap` over the names below `Rank.succ ω`). -/
theorem counterProg_safe (es' : List Exp) (σ' : State)
    (hsteps : ([counterProg], (default : State)) -·->ₜₚ* (es', σ')) :
    (∀ e' ∈ es', NotStuck (e', σ')) ∧
      (∀ v, es'.head? = some (ofVal v) → ∃ n : Nat, v = hl_val(#(n : Int))) :=
  pwp_adequacy_heap (I := Ordinal.{0}) (G := Unit) (GF := Over NativeOnly RegF)
    (counterProg_spec (D := nativeOnlyDec) NSet.infinite_univ NSet.infinite_univ) es' σ' hsteps

end Basics.OrdinalHeap
end NoStepIndex

end

end
