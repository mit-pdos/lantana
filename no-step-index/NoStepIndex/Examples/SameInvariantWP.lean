/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NoStepIndex.Program.HeapLang
public import NoStepIndex.Tower.Heap
public import NoStepIndex.Tower.Invariants
public import NoStepIndex.Tower.Adequacy
public import NoStepIndex.Fixpoint.Calculations

/-! # An exact same-invariant weakest precondition, on the real logic

The calculation of `docs/positive-recursion-and-wp-inside-invariants.md` ("note 2"), §2, with
the real total weakest precondition of HeapLang in the tower, where
`NoStepIndex/Fixpoint/Calculations.lean` has an abstract contract.

**Setting.** A shared cell `l` holding a natural number is protected by the invariant
`cellInv N r l = invU N r (.cell l)`: the application label `cell l` at a rank `r` (any rank:
ranks play no role here), named in a namespace `N` whose names of rank `r` lie in the domain
`S` (`hNS`) and which has infinitely many names (`hN`, for allocation). The base algebra is the
heap (`CellBase`). A *candidate* set `J : Nat → Prop` of admissible contents gives the candidate
decoder `cellDec J`, which reads the label `cell l` as `∃ x, l ↦# x ∗ ⌜J x⌝`.

**The contract** `Wspec S N r l J k` is the note's `W_I(k)` with `I := J`: the validity, in the
logic whose world satisfaction uses the candidate decoder itself, of
`cellInv N r l -∗ twp S (dec (cellDec J)) S (#l ← #k) (fun _ => True)`. It is a pure fact (a
closed-region calling convention: the handle is the premise, the mask is the whole domain).

| Note 2, §2 | Here |
|---|---|
| `W_I(k) ⟺ ∀ x ∈ I. k ∈ I` | `wspec_iff_imp` (and `wspec_iff_overwriteSpec`) |
| `W_I(k) ⟺ k ∈ I` for `0 ∈ I` | `wspec_iff` |
| `F(I) = {0} ∪ {k + 2 ∣ W_I(k)}` | `CellF`, that is `Calculations.CellBody` (`cellF_eq_cellBody`) |
| monotone on the sets containing `0` | `cellF_mono` (`not_monotone_cellF` on all sets) |
| its unique fixed point is the evens | `cellF_fixed_iff` |
| the spatial form of the body | `cellDec_even_unfold` |
| opening on `8` gives the write of `6` | `client_wp` |
| under `I = {0, 8}` the write of `6` fails | `not_wspec_zero_eight_six` |
| the read–modify–write counterexample | `vspec_iff`, `not_monotone_vspec`, `not_antitone_vspec` |

* `wspec_iff_imp`: `Wspec S N r l J k ↔ ((∃ x, J x) → J k)`. (⟸) `wspec_of_imp`: open the
  invariant around the atomic store, write, close with `k`. (⟹) adequacy, `cellInv_adequacy`:
  from a heap with the one cell `l` holding some `x ∈ J`, allocate the invariant, apply the
  contract, run the one store step (`erasedSteps_of_baseStep`), and at the final state reopen
  the invariant and compare its content with the heap authority (`wp_invariance`): `k ∈ J`.
* The decoder equation (`cellDec_even_unfold`): for `D := cellDec Even`,
  `D r (.cell l) ⊣⊢ ∃ x, l ↦# x ∗ ⌜x = 0 ∨ ∃ k, x = k + 2 ∧
    (⊢ cellInv N r l -∗ twp S (dec D) S (#l ← #k) (fun _ => True))⌝`:
  the body escrows, next to the cell, the contract of an operation that opens and restores this
  same invariant at this same decoder. As in the note, the decoder is the familiar "the cell is
  even", fixed first; the equation is a theorem, and it is what gives the self-relative
  specification its meaning.
* The client `if !#l = #8 then #l ← #6 else #()` (`client_wp`) is proved from that equation
  alone: it opens the invariant for the load, takes out the contract for `6` as a pure fact when
  it reads `8`, closes, and runs the retained contract for the store. The contract reopens the
  invariant itself, so it stays valid if other threads change the cell in between.
* Fetch-and-add (`Vspec`, `vspec_iff`): the contract of `faa(#l, #2)` holds iff `J` is closed
  under `+ 2`, for every `J` (for the empty one both sides hold). Along
  `Even ⊆ Even ∪ {1} ⊆ everything` it is true, false, true: neither monotone nor antitone.

The section `Labels` holds everything that depends on the kind of the label parameter `U` of
the tower, here the constant functor `CellU := fun _ => CellLabel` (the propositions `CProp`,
the decoder, the handle and its two laws).

## What was awkward

* *A decoder by pattern matching must be reducible.* With `def cellDec`, `icases` and `iexists`
  do not see the existential behind `cellDec J r (.cell l)` ("cannot turn … into an existential
  quantifier"); `abbrev` fixes it.
* *A contract stated as a validity* (`def Wspec … := ⊢ …`) needs `unfold Wspec` before `iintro`
  ("not an emp valid"); applying one is `h.trans …` or `iapply h`.
* *Adequacy statements do not infer the logic's parameters.* `wp_invariance` applied to
  `hinit.trans ?_` needs the domain, the decoder and the postcondition written out
  (`(S := S) (d := dec (cellDec J)) (Φ := Φ)`), and its premise must have no metavariables left
  ("istart does not support creating mvars").
* *Concrete executions* had to be built from the constructors of Iris-Lean's thread-pool
  semantics (`erasedSteps_of_baseStep`, added); the heap of the final state is read with
  `heapOf_initHeap_one_self` (added).
* *Initial resources for one cell* come out of `exists_heap_init` inside a big separating
  conjunction with an existential and an equation (`exists_heap_init_one`, added).
* *A comparison with a variable* stops `hl_pures` at `if #(decide (↑x = 8))`: a case split and
  `isimp only [show decide … = … from …]`, as in `countdown_twp`.
* *Elaboration order*: `(wspec_iff hN hNS rfl).2 rfl` times out in `isDefEq` (the candidate is
  not known when `rfl : ?J 0` is elaborated); `(J := Even)` fixes it.
* *Constant labels under the label functor.* With `U := fun _ => CellLabel`, a decoder typed
  `I → CellLabel → CProp I` is rejected by `Stratified`/`dec` (the higher-order pattern
  `?U (Carrier ?B ?U r) =?= CellLabel` is not solved): it is typed with the dependent form
  `(r : I) → CellU (Carrier CellBase CellU r) → CProp I`. `invU_alloc`/`invU_acc` need
  `(U := CellU) (D := cellDec J)` (without them, a timeout in `isDefEq`).

Opening, using and closing the invariant around an atomic step, retaining a pure contract out
of an invariant body, and running a stored weakest precondition needed nothing beyond what
`Examples/HeapLangBasic.lean` does. -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace SameInvariantWP
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation
open Iris.HeapLang (Loc Exp Val State BaseLit)
open ToVal (ofVal)
open HeapLangNotation
open Calculations (Even OverwriteSpec CellBody)
open Lattice (Monotone Antitone)

/-- The application labels: one per cell. -/
inductive CellLabel where
  /-- The invariant of the cell `l`. -/
  | cell (l : Loc)

/-! ## The setting: everything that depends on the kind of `U` -/

section Labels

/-- The base algebra: the heap, and no further ghost state. -/
abbrev CellBase : Type := HeapCam Loc (Option Val) × Unit

/-- The application labels of every rank: the cells, whatever the native carrier. -/
abbrev CellU : Type → Type := fun _ => CellLabel

/-- The propositions of the example: the tower at the rank type `I`, over the heap, with the
labels `CellLabel` at every rank. -/
abbrev CProp (I : Type) [Rank I] : Type := IProp I CellBase CellU

variable {I : Type} [Rank I]

/-- The candidate decoder of the candidate set `J`: the cell `l` holds a natural number of `J`.
It does not depend on the rank. (An `abbrev`, so that the proof mode sees the existential.) -/
abbrev cellDec (J : Nat → Prop) : (r : I) → CellU (Carrier CellBase CellU r) → CProp I
  | _, .cell l => iprop(∃ x : Nat, l ↦# x ∗ ⌜J x⌝)

/-- The invariant of the cell `l`: the label `cell l` at the rank `r`, in the namespace `N`. -/
abbrev cellInv (N : Name → Prop) (r : I) (l : Loc) : CProp I := invU N r (CellLabel.cell l)

/-- The candidate decoders are stratified: their bodies live in the base, at every rank. -/
instance cellDec_stratified (J : Nat → Prop) : Stratified (cellDec (I := I) J) where
  fits r u := by
    cases u with
    | cell l => exact Fits.exists fun x => (fits_pointsTo _ _ _).sep (fits_pure _ _)

variable {S E : NSet (IName I)} {N : Name → Prop} {r : I} {J : Nat → Prop} {l : Loc}

/-- Allocation of the invariant of the cell `l` from its body, at the candidate decoder. -/
theorem cellInv_alloc (hN : ∀ l : List Name, ∃ i, i ∉ l ∧ N i)
    (hNS : NSet.Subset (nspace r N) S) :
    cellDec J r (.cell l) ⊢ fupd S (dec (cellDec J)) E E (cellInv N r l) :=
  invU_alloc (U := CellU) (D := cellDec J) (CellLabel.cell l) hN hNS

/-- The accessor of the invariant of the cell `l`, at the candidate decoder. -/
theorem cellInv_acc (hS : NSet.Subset (nspace r N) S) (hE : NSet.Subset (nspace r N) E) :
    cellInv N r l ⊢ fupd S (dec (cellDec J)) E (NSet.diff E (nspace r N))
      iprop(cellDec J r (.cell l) ∗
        (cellDec J r (.cell l) -∗ fupd S (dec (cellDec J)) (NSet.diff E (nspace r N)) E emp)) :=
  invU_acc (U := CellU) (D := cellDec J) (CellLabel.cell l) hS hE

end Labels

variable {I : Type} [Rank I]

/-! ## The contract and its exact calculation -/

variable (S : NSet (IName I)) (N : Name → Prop) (r : I) in
/-- The contract `W_J(k)` of the overwrite of the cell `l` with `k`: from the invariant handle,
the total weakest precondition of `#l ← #k` over the domain `S`, at the full mask, in the logic
whose world satisfaction uses the candidate decoder `cellDec J`. -/
def Wspec (l : Loc) (J : Nat → Prop) (k : Nat) : Prop :=
  ⊢ cellInv N r l -∗ twp S (dec (cellDec J)) S hl(#l ← #k) (fun _ => iprop(True))

/-- The initial state of a run of adequacy: the one cell `l`, holding `x`. -/
def initState (l : Loc) (x : Nat) : State := cellState l hl_val(#x)

variable {S : NSet (IName I)} {N : Name → Prop} {r : I} {l : Loc} {J : Nat → Prop}

/-- Adequacy for the cell: if a program `e` has a weakest precondition from the invariant
handle, at the candidate decoder `cellDec J`, then in every state reached from the cell `l`
holding some `x ∈ J`, the cell holds a member of `J`. (Allocate the invariant from the initial
cell, run the program, reopen the invariant at the final state and compare its content with the
heap.) -/
theorem cellInv_adequacy {e : Exp} {Φ : Val → CProp I} {x y : Nat} {es' : List Exp}
    {σ' : State} (hN : ∀ l : List Name, ∃ i, i ∉ l ∧ N i) (hNS : NSet.Subset (nspace r N) S)
    (he : ⊢ cellInv N r l -∗ wp S (dec (cellDec J)) S e Φ) (hx : J x)
    (hsteps : ([e], initState l x) -·->ₜₚ* (es', σ'))
    (hy : heapOf σ' l = some (some hl_val(#y))) : J y := by
  have hσ : heapOf (initState l x) l = some (some hl_val(#x)) := heapOf_cellState_self _ _
  obtain ⟨b, hb, hinit⟩ := exists_heap_init_one (I := I) (G := Unit) (U := CellU) hσ
  refine wp_invariance (S := S) (d := dec (cellDec J)) (Φ := Φ) (E := NSet.diff S (nspace r N))
    hb (hinit.trans ?_) hsteps
  iintro ⟨HSI, Hl⟩
  imod cellInv_alloc (J := J) hN hNS $$ [Hl] with #Hinv
  · iexists x
    isplitl [Hl]
    · iexact Hl
    · ipureintro; exact hx
  imodintro
  isplitl [HSI]
  · iexact HSI
  isplitr
  · iapply he
    iexact Hinv
  iintro HSI
  imod cellInv_acc (J := J) hNS hNS $$ Hinv with ⟨⟨%z, Hl, %hz⟩, -⟩
  ihave %hlz := HeapG.pointsTo_lookup $$ [HSI Hl]
  · isplitl [HSI]
    · iexact HSI
    · iexact Hl
  imodintro
  ipureintro
  rw [hy] at hlz
  cases hlz
  exact hz

/-- (⟸) The contract holds when `k ∈ J` follows from the admissibility of some content: open the
invariant around the atomic store, write `k`, close it. -/
theorem wspec_of_imp (hNS : NSet.Subset (nspace r N) S) {k : Nat} (h : (∃ x, J x) → J k) :
    Wspec S N r l J k := by
  unfold Wspec
  iintro #Hinv
  imod cellInv_acc (J := J) hNS hNS $$ Hinv with ⟨⟨%x, Hl, %hx⟩, Hclose⟩
  iapply twp_store $$ Hl
  iintro Hl
  imod Hclose $$ [Hl]
  · iexists k
    isplitl [Hl]
    · iexact Hl
    · ipureintro; exact h ⟨x, hx⟩
  imodintro
  itrivial

/-- The exact calculation, in general: `W_J(k) ↔ ((∃ x, x ∈ J) → k ∈ J)`. (⟹) is adequacy from
the cell holding an admissible `x`, after the one step of the store. -/
theorem wspec_iff_imp (hN : ∀ l : List Name, ∃ i, i ∉ l ∧ N i)
    (hNS : NSet.Subset (nspace r N) S) {k : Nat} :
    Wspec S N r l J k ↔ ((∃ x, J x) → J k) :=
  ⟨fun h ⟨x, hx⟩ => cellInv_adequacy (x := x) hN hNS (h.trans (wand_mono_right twp_wp)) hx
    (erasedSteps_of_baseStep (.storeS _ _ _ _ (heapOf_initHeap_one_self _ _ _)))
    (heapOf_initHeap_one_self _ _ _),
   wspec_of_imp hNS⟩

/-- The note's calculation: with `0` admissible, `W_J(k) ↔ k ∈ J`. -/
theorem wspec_iff (hN : ∀ l : List Name, ∃ i, i ∉ l ∧ N i) (hNS : NSet.Subset (nspace r N) S)
    {k : Nat} (h0 : J 0) : Wspec S N r l J k ↔ J k :=
  (wspec_iff_imp hN hNS).trans ⟨fun h => h ⟨0, h0⟩, fun h _ => h⟩

/-- The real contract is the abstract one of `NoStepIndex/Fixpoint/Calculations.lean`. -/
theorem wspec_iff_overwriteSpec (hN : ∀ l : List Name, ∃ i, i ∉ l ∧ N i)
    (hNS : NSet.Subset (nspace r N) S) {k : Nat} :
    Wspec S N r l J k ↔ OverwriteSpec J k :=
  (wspec_iff_imp hN hNS).trans ⟨fun h x hx => h ⟨x, hx⟩, fun h ⟨x, hx⟩ => h x hx⟩

/-! ## The operator of the note -/

variable (S N r) in
/-- The operator of the note on candidate sets, `F(J) = {0} ∪ {k + 2 | W_J(k)}`, with the real
contract. -/
def CellF (l : Loc) (J : Nat → Prop) (x : Nat) : Prop :=
  x = 0 ∨ ∃ k, x = k + 2 ∧ Wspec S N r l J k

/-- The operator is the abstract `CellBody` of `NoStepIndex/Fixpoint/Calculations.lean`. -/
theorem cellF_eq_cellBody (hN : ∀ l : List Name, ∃ i, i ∉ l ∧ N i)
    (hNS : NSet.Subset (nspace r N) S) : CellF S N r l J = CellBody J :=
  funext fun _ => propext <| or_congr_right <| exists_congr fun _ =>
    and_congr_right fun _ => wspec_iff_overwriteSpec hN hNS

/-- The operator is monotone on the candidates containing `0`. -/
theorem cellF_mono (hN : ∀ l : List Name, ∃ i, i ∉ l ∧ N i)
    (hNS : NSet.Subset (nspace r N) S) {J' : Nat → Prop} (h0 : J 0) (h : J ≤ J') :
    CellF S N r l J ≤ CellF S N r l J' := by
  rw [cellF_eq_cellBody hN hNS, cellF_eq_cellBody hN hNS]
  exact Calculations.cellBody_mono h0 h

/-- The operator is not monotone on all candidates: the contract over the empty candidate is
vacuous (`3 ∈ F ∅`), and `3 ∉ F {0}`. -/
theorem not_monotone_cellF (hN : ∀ l : List Name, ∃ i, i ∉ l ∧ N i)
    (hNS : NSet.Subset (nspace r N) S) : ¬ Monotone (CellF S N r l) := by
  rw [show CellF S N r l = CellBody from funext fun _ => cellF_eq_cellBody hN hNS]
  exact Calculations.not_monotone_cellBody

/-- The only fixed point of the operator is the even numbers (among all candidates, so in
particular among those containing `0`). -/
theorem cellF_fixed_iff (hN : ∀ l : List Name, ∃ i, i ∉ l ∧ N i)
    (hNS : NSet.Subset (nspace r N) S) :
    (∀ x, CellF S N r l J x ↔ J x) ↔ (∀ x, J x ↔ x % 2 = 0) := by
  rw [cellF_eq_cellBody hN hNS]
  constructor
  · intro h x
    rw [Calculations.eq_even_of_cellBody_eq (funext fun x => propext (h x))]
    rfl
  · intro h x
    obtain rfl : J = Even := funext fun x => propext (h x)
    rw [Calculations.cellBody_even]

/-! ## The spatial form: a weakest precondition over the same decoder in the body -/

/-- The decoder equation: the body of the invariant of the cell `l` at the decoder
`D := cellDec Even` holds a value that is `0`, or `k + 2` together with the contract of the
overwrite with `k`, at the same decoder `D`, through the same invariant. -/
theorem cellDec_even_unfold (hN : ∀ l : List Name, ∃ i, i ∉ l ∧ N i)
    (hNS : NSet.Subset (nspace r N) S) :
    cellDec Even r (.cell l) ⊣⊢ (iprop(∃ x : Nat, l ↦# x ∗ ⌜x = 0 ∨ ∃ k, x = k + 2 ∧
      (⊢ cellInv N r l -∗ twp S (dec (cellDec Even)) S hl(#l ← #k) (fun _ => iprop(True)))⌝) :
        CProp I) := by
  have h : ∀ x, Even x ↔ CellF S N r l Even x := fun x => by
    rw [cellF_eq_cellBody hN hNS, Calculations.cellBody_even]
  exact ⟨exists_mono fun x => sep_mono_right (pure_mono (h x).1),
    exists_mono fun x => sep_mono_right (pure_mono (h x).2)⟩

/-! ## A client of the stored contract -/

/-- Read the cell; if it holds `8`, write `6`. -/
def client (l : Loc) : Exp := hl(if !#l = #8 then #l ← #6 else #())

/-- The client is safe, by the decoder equation alone: opening the invariant for the load on `8`
yields the contract of the write of `6`, a pure fact retained after closing; the store then runs
that contract, which reopens the invariant itself. -/
theorem client_wp (hN : ∀ l : List Name, ∃ i, i ∉ l ∧ N i) (hNS : NSet.Subset (nspace r N) S) :
    cellInv N r l ⊢ wp S (dec (cellDec Even)) S (client l) (fun _ => iprop(True)) := by
  have hD := cellDec_even_unfold (S := S) (N := N) (r := r) (l := l) hN hNS
  iintro #Hinv
  unfold client
  hl_bind
  -- open the invariant around the load, and unfold its body by the decoder equation
  imod cellInv_acc (J := Even) hNS hNS $$ Hinv with ⟨Hd, Hclose⟩
  icases hD.1 $$ Hd with ⟨%x, Hl, %hx⟩
  iapply wp_load $$ Hl
  iintro Hl
  -- close it with the same content; the pure fact `hx` stays with us
  imod Hclose $$ [Hl]
  · iapply hD.2
    iexists x
    isplitl [Hl]
    · iexact Hl
    · ipureintro; exact hx
  imodintro
  hl_pures
  by_cases h8 : x = 8
  · -- the value read is `8`: the body gave the contract of the write of `6`
    subst h8
    obtain ⟨k, hk, hW⟩ := hx.resolve_left (by omega)
    obtain rfl : k = 6 := by omega
    isimp only [show decide (((8 : Nat) : Int) = 8) = true from rfl]
    hl_pures
    iapply twp_wp
    iapply hW
    iexact Hinv
  · isimp only [show decide ((x : Int) = 8) = false from decide_eq_false (by omega)]
    hl_pures
    hl_value
    itrivial

/-! ## Genuine dependence on the containing invariant -/

/-- Under the evens, the write of `6` meets its contract. -/
theorem wspec_even_six (hN : ∀ l : List Name, ∃ i, i ∉ l ∧ N i)
    (hNS : NSet.Subset (nspace r N) S) : Wspec S N r l Even 6 :=
  (wspec_iff (J := Even) hN hNS rfl).2 rfl

/-- Under the candidate `{0, 8}`, the write of `6` fails its contract: the contract depends on
the containing invariant. -/
theorem not_wspec_zero_eight_six (hN : ∀ l : List Name, ∃ i, i ∉ l ∧ N i)
    (hNS : NSet.Subset (nspace r N) S) : ¬ Wspec S N r l (fun x => x = 0 ∨ x = 8) 6 := by
  rw [wspec_iff hN hNS (.inl rfl)]
  omega

/-! ## The read–modify–write counterexample, with fetch-and-add -/

variable (S N r) in
/-- The contract `V_J` of fetch-and-add of `2` on the cell `l`, at the candidate decoder. -/
def Vspec (l : Loc) (J : Nat → Prop) : Prop :=
  ⊢ cellInv N r l -∗ twp S (dec (cellDec J)) S hl(faa(#l, #2)) (fun _ => iprop(True))

/-- The contract of fetch-and-add of `2` holds iff the candidate is closed under `+ 2`. -/
theorem vspec_iff (hN : ∀ l : List Name, ∃ i, i ∉ l ∧ N i) (hNS : NSet.Subset (nspace r N) S) :
    Vspec S N r l J ↔ ∀ x, J x → J (x + 2) := by
  have hcast : ∀ x : Nat, ((x + 2 : Nat) : Int) = (x : Int) + 2 := fun x => by omega
  constructor
  · intro h x hx
    refine cellInv_adequacy (x := x) hN hNS (h.trans (wand_mono_right twp_wp)) hx
      (erasedSteps_of_baseStep (.faaS _ _ 2 _ (heapOf_initHeap_one_self _ _ _))) ?_
    rw [heapOf_initHeap_one_self, hcast]
  · intro h
    unfold Vspec
    iintro #Hinv
    imod cellInv_acc (J := J) hNS hNS $$ Hinv with ⟨⟨%x, Hl, %hx⟩, Hclose⟩
    iapply twp_faa $$ Hl
    iintro Hl
    imod Hclose $$ [Hl]
    · iexists x + 2
      rw [hcast]
      isplitl [Hl]
      · iexact Hl
      · ipureintro; exact h x hx
    imodintro
    itrivial

/-- Over the evens, fetch-and-add of `2` meets its contract. -/
theorem vspec_even (hN : ∀ l : List Name, ∃ i, i ∉ l ∧ N i) (hNS : NSet.Subset (nspace r N) S) :
    Vspec S N r l Even :=
  (vspec_iff hN hNS).2 fun x hx => by unfold Even at hx ⊢; omega

/-- Over the evens and `1`, it does not: `1` goes to `3`. -/
theorem not_vspec_even_or_one (hN : ∀ l : List Name, ∃ i, i ∉ l ∧ N i)
    (hNS : NSet.Subset (nspace r N) S) : ¬ Vspec S N r l (fun x => Even x ∨ x = 1) := by
  rw [vspec_iff hN hNS]
  intro h
  rcases h 1 (.inr rfl) with h3 | h3
  · unfold Even at h3; omega
  · omega

/-- Over all numbers, it does. -/
theorem vspec_true (hN : ∀ l : List Name, ∃ i, i ∉ l ∧ N i) (hNS : NSet.Subset (nspace r N) S) :
    Vspec S N r l (fun _ => True) :=
  (vspec_iff hN hNS).2 fun _ _ => trivial

/-- The contract of fetch-and-add is not monotone in the candidate: `Even ⊆ Even ∪ {1}`, true
then false. -/
theorem not_monotone_vspec (hN : ∀ l : List Name, ∃ i, i ∉ l ∧ N i)
    (hNS : NSet.Subset (nspace r N) S) : ¬ Monotone (Vspec S N r l) := fun h =>
  not_vspec_even_or_one hN hNS (h (fun _ => .inl) (vspec_even hN hNS))

/-- The contract of fetch-and-add is not antitone in the candidate: `Even ∪ {1} ⊆ everything`,
false then true. -/
theorem not_antitone_vspec (hN : ∀ l : List Name, ∃ i, i ∉ l ∧ N i)
    (hNS : NSet.Subset (nspace r N) S) : ¬ Antitone (Vspec S N r l) := fun h =>
  not_vspec_even_or_one hN hNS (h (fun _ _ => trivial) (vspec_true hN hNS))

end SameInvariantWP
end NoStepIndex
