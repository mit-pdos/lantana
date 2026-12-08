import NoStepIndex.Program.HeapLang
import NoStepIndex.Tower.Heap
import NoStepIndex.Tower.Invariants
import NoStepIndex.Tower.Adequacy
import NoStepIndex.Fixpoint.Calculations

/-! # Draft -/

noncomputable section

namespace NoStepIndex
namespace SameInvariantWP
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation
open Iris.HeapLang (Loc Exp Val State BaseLit)
open ToVal (ofVal)
open HeapLangNotation

/-- The application labels: one per cell. -/
inductive CellLabel where
  /-- The invariant of the cell `l`. -/
  | cell (l : Loc)

section Labels

variable {I : Type} [Rank I]

/-- The propositions of the example. -/
abbrev CProp (I : Type) [Rank I] : Type := IProp I (HeapCam Loc (Option Val) × Unit) CellLabel

/-- The candidate decoder. -/
abbrev cellDec (J : Nat → Prop) : I → CellLabel → CProp I
  | _, .cell l => iprop(∃ x : Nat, l ↦# x ∗ ⌜J x⌝)

/-- The invariant of the cell `l`. -/
abbrev cellInv (N : Name → Prop) (r : I) (l : Loc) : CProp I := invU N r (.cell l)

end Labels

variable {I : Type} [Rank I]

theorem cellDec_cell (J : Nat → Prop) (r : I) (l : Loc) :
    cellDec J r (.cell l) = iprop(∃ x : Nat, l ↦# x ∗ ⌜J x⌝) := rfl

instance (J : Nat → Prop) : Stratified (cellDec (I := I) J) where
  fits r u := by
    cases u with
    | cell l => exact Fits.exists fun x => (fits_pointsTo _ _ _).sep (fits_pure _ _)

variable (S : NSet (IName I)) (N : Name → Prop) (r : I) in
/-- The contract. -/
def Wspec (J : Nat → Prop) (l : Loc) (k : Nat) : Prop :=
  ⊢ cellInv N r l -∗ twp S (dec (cellDec J)) S hl(#l ← #k) (fun _ => iprop(True))

/-- The initial state. -/
def initState (l : Loc) (x : Nat) : State := (default : State).initHeap l 1 (some hl_val(#x))

theorem heapOf_initHeap_self (σ : State) (l : Loc) (o : Option Val) :
    heapOf (σ.initHeap l 1 o) l = some o := by
  rw [heapOf_initHeap_one, Heap.set_self]

theorem store_steps {σ : State} {l : Loc} {v w : Val} (h : heapOf σ l = some (some v)) :
    ([hl(#l ← v(&w))], σ) -·->ₜₚ* ([hl(#())], σ.initHeap l 1 (some w)) :=
  .tail .refl ⟨[], Step.atomic (t₁ := []) (t₂ := [])
    (EctxLanguage.primStep_of_baseStep (HeapLang.BaseStep.storeS l v w σ h))⟩

variable {S : NSet (IName I)} {N : Name → Prop} {r : I}

theorem cell_adequacy {J : Nat → Prop} {l : Loc} {e : Exp} {Φ : Val → CProp I} {x y : Nat}
    {es' : List Exp} {σ' : State}
    (hN : ∀ l : List Name, ∃ i, i ∉ l ∧ N i) (hNS : NSet.Subset (nspace r N) S)
    (he : ⊢ cellInv N r l -∗ wp S (dec (cellDec J)) S e Φ) (hx : J x)
    (hsteps : ([e], initState l x) -·->ₜₚ* (es', σ'))
    (hy : heapOf σ' l = some (some hl_val(#y))) : J y := by
  have hσ : heapOf (initState l x) l = some (some hl_val(#x)) := heapOf_initHeap_self _ _ _
  obtain ⟨b, hb, hinit⟩ := exists_heap_init (I := I) (U := CellLabel) (g := (unit : Unit))
    (heapOf (initState l x)) (ls := [l]) (List.nodup_cons.2 ⟨List.not_mem_nil, .nil⟩)
    (fun l' hl' => by rw [List.mem_singleton.1 hl', hσ]; exact Option.some_ne_none _) unit_valid
  refine wp_invariance (S := S) (d := dec (cellDec J)) (Φ := Φ) (E := NSet.diff S (nspace r N))
    hb (hinit.trans ?_) hsteps
  iintro ⟨HSI, Hls, -⟩
  icases BigSepL.bigSepL_singleton.1 $$ Hls with ⟨%v, %hv, Hl⟩
  rw [hσ] at hv
  cases hv
  imod invU_alloc (D := cellDec J) (CellLabel.cell l) hN hNS $$ [Hl] with #Hinv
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
  imod invU_acc (D := cellDec J) (CellLabel.cell l) hNS hNS $$ Hinv with ⟨Hd, -⟩
  icases Hd with ⟨%z, Hl, %hz⟩
  ihave %hlz := HeapG.pointsTo_lookup $$ [HSI Hl]
  · isplitl [HSI]
    · iexact HSI
    · iexact Hl
  imodintro
  ipureintro
  rw [hy] at hlz
  cases hlz
  exact hz

theorem wspec_of (hNS : NSet.Subset (nspace r N) S) {J : Nat → Prop} {l : Loc} {k : Nat}
    (h : (∃ x, J x) → J k) : Wspec S N r J l k := by
  unfold Wspec
  iintro #Hinv
  imod invU_acc (D := cellDec J) (CellLabel.cell l) hNS hNS $$ Hinv with ⟨Hd, Hclose⟩
  icases Hd with ⟨%x, Hl, %hx⟩
  iapply twp_store $$ Hl
  iintro Hl
  imod Hclose $$ [Hl]
  · iexists k
    isplitl [Hl]
    · iexact Hl
    · ipureintro; exact h ⟨x, hx⟩
  imodintro
  itrivial

theorem wspec_iff' (hN : ∀ l : List Name, ∃ i, i ∉ l ∧ N i) (hNS : NSet.Subset (nspace r N) S)
    {J : Nat → Prop} {l : Loc} {k : Nat} : Wspec S N r J l k ↔ ((∃ x, J x) → J k) := by
  refine ⟨fun h ⟨x, hx⟩ => ?_, wspec_of hNS⟩
  refine cell_adequacy (x := x) hN hNS (h.trans (wand_mono_right twp_wp)) hx
    (store_steps (heapOf_initHeap_self _ _ _)) (heapOf_initHeap_self _ _ _)

end SameInvariantWP
end NoStepIndex
