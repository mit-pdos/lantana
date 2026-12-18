module

public import NoStepIndex.HeapLang.Adequacy
public import NoStepIndex.HeapLang.HeapLang
public import NoStepIndex.Model.InvTower.Invariants
public import NoStepIndex.Examples.Model.Ranks.Omega

/-! # A HeapLang program at ordinal ranks

The tower at the ranks `Ordinals.Ordinal.{0}` (in `Type 1`) over the HeapLang heap (in `Type`):
the ranks and the base live in different universes (`docs/two-foundations.md` §2). The cell `l`
holds `n` next to the handle of an invariant of the finite rank `n`; the ranks are unbounded, so
one manual instance ranks the body at `ω` (`hasRank_counterBody`), and one says that a bound that
contains `ω` contains every finite rank (`rankIn_ofNat`). `counter` is verified under every bound
that contains the rank `ω` of its invariant, at the full mask (`counter_spec`), and closed from the
empty heap under the top (`counter_safe`). -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Basics.OrdinalHeap
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State BaseLit Binder)
open ToVal (ofVal)
open HeapLangNotation
open Ordinals Ordinals.Ordinal

/-- The propositions of the heap model at the ordinal ranks, for ghost state `GF` on `Type 1`. -/
abbrev WProp (GF : Type 1 → Type 1)
    [∀ X, UCMRA (GF X)] : Type 1 := IProp Ordinal.{0} (HeapBase Unit) GF

section Spec
variable {GF : Type 1 → Type 1}
  [∀ X, UCMRA (GF X)] {U : Type 1 → Type 1} [InvIn GF U] [NativeLabel U]

theorem hasRank_emp_ofNat (n : Nat) : HasRank (iprop(emp) : WProp GF) (ofNat n) :=
  HasRank.mono (Rank.zero_le _)

/-- The mark of `n`: the handle of an invariant of the finite rank `ofNat n`, in the namespace
`N`. -/
def mark (N : NSet Name) (n : Nat) : WProp GF :=
  haveI := hasRank_emp_ofNat (GF := GF) n
  invP N iprop(emp)

/-- A mark is persistent. -/
instance mark_persistent (N : NSet Name) (n : Nat) : Persistent (mark (GF := GF) N n) := by
  unfold mark; infer_instance

/-- The mark of `n` has the finite rank `Rank.succ (ofNat n)`. -/
instance hasRank_mark (N : NSet Name) (n : Nat) :
    HasRank (mark (GF := GF) N n) (Rank.succ (ofNat n)) := by
  unfold mark; infer_instance

/-- The counter body: the cell `l` holds a natural number `n`, and an invariant of rank `n` has
been allocated. -/
abbrev counterBody (N : NSet Name) (l : Loc) : WProp GF :=
  iprop(∃ n : Nat, l ↦# (n : Int) ∗ mark N n)

/-- The manual rank of the body: the counter body has the limit rank `ω`
(`Ranks.Omega.hasRank_exists`). -/
instance hasRank_counterBody (N : NSet Name) (l : Loc) :
    HasRank (counterBody (GF := GF) N l) ω :=
  Ranks.Omega.hasRank_exists

/-- A bound that contains the rank `ω` contains every finite rank. -/
instance rankIn_ofNat {β : Bound Ordinal.{0}} [RankIn ω β] (n : Nat) : RankIn (ofNat n) β :=
  RankIn.of_le (Std.le_of_lt (ofNat_lt_omega n))

variable {D : (r : Ordinal.{0}) → LabelAt (HeapBase Unit) GF U r → WProp GF} [ReadsNative D]
  {β : Bound Ordinal.{0}}

/-- Allocate a cell holding `0`, store `1` into it, load it back. -/
def counter : Exp := hl(let x := ref(#0); x ← #1; !x)

/-- The mark of `n` is allocated under every bound that contains its rank `n`. -/
theorem mark_alloc {N : NSet Name} (hN : PredInfinite (· ∈ N)) (n : Nat) [RankIn (ofNat n) β]
    {E : NSet Name} :
    ⊢ fupd (below β) (dec D) E E (mark N n) := by
  haveI := hasRank_emp_ofNat (GF := GF) n
  exact invP_alloc hN

/-- The counter, under every bound that contains `ω`: the invariant of rank `ω` is opened around
the store and the load, and the store allocates an invariant of rank `1`. -/
theorem counter_spec [RankIn ω β] {N N' : NSet Name} (hN : PredInfinite (· ∈ N))
    (hN' : PredInfinite (· ∈ N')) :
    ⊢ (pwp (below β) (dec D) ∅ ⊥ NSet.univ counter
        (fun v => iprop(⌜∃ n : Nat, v = hl_val(#(n : Int))⌝)) : WProp GF) := by
  unfold counter
  hl_bind
  iapply gwp_alloc
  iintro %l Hl
  hl_pures
  imod mark_alloc hN' 0 with #Hm0
  imod invP_alloc (P := counterBody N' l) hN $$ [Hl] with #Hinv
  · iexists 0
    iframe Hl Hm0
  hl_bind
  imod invP_acc (NSet.subset_univ N) $$ Hinv with ⟨⟨%n, Hl, -⟩, Hclose⟩
  iapply gwp_store $$ Hl
  iintro Hl
  imod mark_alloc hN' 1 with #Hm1
  imod Hclose $$ [Hl]
  · iexists 1
    iframe Hl Hm1
  imodintro
  hl_pures
  imod invP_acc (NSet.subset_univ N) $$ Hinv with ⟨⟨%n, Hl, #Hm⟩, Hclose⟩
  iapply gwp_load $$ Hl
  iintro Hl
  imod Hclose $$ [Hl]
  · iexists n
    iframe Hl Hm
  imodintro
  ipureintro
  exact ⟨n, rfl⟩

end Spec

/-! ## The closed world -/

/-- From the empty heap no thread of `counter` is stuck, and if the main thread returns, it
returns a natural number (`pwp_adequacy_heap` under the top). -/
theorem counter_safe : Adequate counter default (fun v => ∃ n : Nat, v = hl_val(#(n : Int))) :=
  pwp_adequacy_heap (GF := Over NativeOnly RegF)
    (counter_spec (β := ⊤) (D := nativeOnlyInterp) NSet.predInfinite_univ NSet.predInfinite_univ)

end Basics.OrdinalHeap
end NoStepIndex

end
