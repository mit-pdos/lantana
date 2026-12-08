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
open Calculations (Even OverwriteSpec CellBody)
open Lattice (Monotone Antitone)

/-- The application labels: one per cell. -/
inductive CellLabel where
  /-- The invariant of the cell `l`. -/
  | cell (l : Loc)

/-! ## The setting -/

section Labels

/-- The base algebra: the heap, and no further ghost state. -/
abbrev CellBase : Type := HeapCam Loc (Option Val) × Unit

/-- The propositions of the example. -/
abbrev CProp (I : Type) [Rank I] : Type := IProp I CellBase CellLabel

variable {I : Type} [Rank I]

/-- The candidate decoder. -/
abbrev cellDec (J : Nat → Prop) : I → CellLabel → CProp I
  | _, .cell l => iprop(∃ x : Nat, l ↦# x ∗ ⌜J x⌝)

/-- The invariant of the cell `l`. -/
abbrev cellInv (N : Name → Prop) (r : I) (l : Loc) : CProp I := invU N r (.cell l)

/-- The candidate decoders are stratified. -/
instance cellDec_stratified (J : Nat → Prop) : Stratified (cellDec (I := I) J) where
  fits r u := by
    cases u with
    | cell l => exact Fits.exists fun x => (fits_pointsTo _ _ _).sep (fits_pure _ _)

variable {S E : NSet (IName I)} {N : Name → Prop} {r : I} {J : Nat → Prop} {l : Loc}

/-- Allocation. -/
theorem cellInv_alloc (hN : ∀ l : List Name, ∃ i, i ∉ l ∧ N i)
    (hNS : NSet.Subset (nspace r N) S) :
    cellDec J r (.cell l) ⊢ fupd S (dec (cellDec J)) E E (cellInv N r l) :=
  invU_alloc (CellLabel.cell l) hN hNS

/-- The accessor. -/
theorem cellInv_acc (hS : NSet.Subset (nspace r N) S) (hE : NSet.Subset (nspace r N) E) :
    cellInv N r l ⊢ fupd S (dec (cellDec J)) E (NSet.diff E (nspace r N))
      iprop(cellDec J r (.cell l) ∗
        (cellDec J r (.cell l) -∗ fupd S (dec (cellDec J)) (NSet.diff E (nspace r N)) E emp)) :=
  invU_acc (CellLabel.cell l) hS hE

/-- Initial resources. -/
theorem exists_cell_init {σ : Heap Loc (Option Val)} {o : Option Val} (hσ : σ l = some o) :
    ∃ b : CellBase, ✓ b ∧
      (Pred.ownM (World.base b) ⊢ (iprop(HeapG.heapInterp σ ∗ HeapG.pointsTo l o) : CProp I)) := by
  obtain ⟨b, hb, hinit⟩ := exists_heap_init (I := I) (U := CellLabel) (g := (unit : Unit)) σ
    (ls := [l]) (List.nodup_cons.2 ⟨List.not_mem_nil, .nil⟩)
    (fun l' hl' => by rw [List.mem_singleton.1 hl', hσ]; exact Option.some_ne_none _) unit_valid
  refine ⟨b, hb, hinit.trans ?_⟩
  iintro ⟨HSI, Hls, -⟩
  icases BigSepL.bigSepL_singleton.1 $$ Hls with ⟨%o', %ho', Hl⟩
  rw [hσ] at ho'
  cases ho'
  isplitl [HSI]
  · iexact HSI
  · iexact Hl

end Labels

variable {I : Type} [Rank I]

/-! ## The contract -/

variable (S : NSet (IName I)) (N : Name → Prop) (r : I) in
/-- The contract. -/
def Wspec (l : Loc) (J : Nat → Prop) (k : Nat) : Prop :=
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

theorem faa_steps {σ : State} {l : Loc} {i₁ i₂ : Int}
    (h : heapOf σ l = some (some hl_val(#i₁))) :
    ([hl(faa(#l, #i₂))], σ) -·->ₜₚ* ([hl(#i₁)], σ.initHeap l 1 (some hl_val(#(i₁ + i₂)))) :=
  .tail .refl ⟨[], Step.atomic (t₁ := []) (t₂ := [])
    (EctxLanguage.primStep_of_baseStep (HeapLang.BaseStep.faaS l i₁ i₂ σ h))⟩

variable {S : NSet (IName I)} {N : Name → Prop} {r : I} {l : Loc} {J : Nat → Prop}

theorem cell_adequacy {e : Exp} {Φ : Val → CProp I} {x y : Nat} {es' : List Exp} {σ' : State}
    (hN : ∀ l : List Name, ∃ i, i ∉ l ∧ N i) (hNS : NSet.Subset (nspace r N) S)
    (he : ⊢ cellInv N r l -∗ wp S (dec (cellDec J)) S e Φ) (hx : J x)
    (hsteps : ([e], initState l x) -·->ₜₚ* (es', σ'))
    (hy : heapOf σ' l = some (some hl_val(#y))) : J y := by
  have hσ : heapOf (initState l x) l = some (some hl_val(#x)) := heapOf_initHeap_self _ _ _
  obtain ⟨b, hb, hinit⟩ := exists_cell_init (I := I) hσ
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

theorem wspec_iff_imp (hN : ∀ l : List Name, ∃ i, i ∉ l ∧ N i)
    (hNS : NSet.Subset (nspace r N) S) {k : Nat} :
    Wspec S N r l J k ↔ ((∃ x, J x) → J k) :=
  ⟨fun h ⟨x, hx⟩ => cell_adequacy (x := x) hN hNS (h.trans (wand_mono_right twp_wp)) hx
    (store_steps (heapOf_initHeap_self _ _ _)) (heapOf_initHeap_self _ _ _), wspec_of_imp hNS⟩

theorem wspec_iff (hN : ∀ l : List Name, ∃ i, i ∉ l ∧ N i) (hNS : NSet.Subset (nspace r N) S)
    {k : Nat} (h0 : J 0) : Wspec S N r l J k ↔ J k :=
  (wspec_iff_imp hN hNS).trans ⟨fun h => h ⟨0, h0⟩, fun h _ => h⟩

theorem wspec_iff_overwriteSpec (hN : ∀ l : List Name, ∃ i, i ∉ l ∧ N i)
    (hNS : NSet.Subset (nspace r N) S) {k : Nat} :
    Wspec S N r l J k ↔ OverwriteSpec J k :=
  (wspec_iff_imp hN hNS).trans ⟨fun h x hx => h ⟨x, hx⟩, fun h ⟨x, hx⟩ => h x hx⟩

/-! ## The operator -/

variable (S N r) in
/-- The operator. -/
def CellF (l : Loc) (J : Nat → Prop) (x : Nat) : Prop :=
  x = 0 ∨ ∃ k, x = k + 2 ∧ Wspec S N r l J k

theorem cellF_eq_cellBody (hN : ∀ l : List Name, ∃ i, i ∉ l ∧ N i)
    (hNS : NSet.Subset (nspace r N) S) : CellF S N r l J = CellBody J :=
  funext fun _ => propext <| or_congr_right <| exists_congr fun _ =>
    and_congr_right fun _ => wspec_iff_overwriteSpec hN hNS

theorem cellF_mono (hN : ∀ l : List Name, ∃ i, i ∉ l ∧ N i)
    (hNS : NSet.Subset (nspace r N) S) {J' : Nat → Prop} (h0 : J 0) (h : J ≤ J') :
    CellF S N r l J ≤ CellF S N r l J' := by
  rw [cellF_eq_cellBody hN hNS, cellF_eq_cellBody hN hNS]
  exact Calculations.cellBody_mono h0 h

theorem not_monotone_cellF (hN : ∀ l : List Name, ∃ i, i ∉ l ∧ N i)
    (hNS : NSet.Subset (nspace r N) S) : ¬ Monotone (CellF S N r l) := by
  have : CellF S N r l = CellBody := funext fun _ => cellF_eq_cellBody hN hNS
  rw [this]
  exact Calculations.not_monotone_cellBody

theorem cellF_fixed_iff (hN : ∀ l : List Name, ∃ i, i ∉ l ∧ N i)
    (hNS : NSet.Subset (nspace r N) S) :
    (∀ x, CellF S N r l J x ↔ J x) ↔ (∀ x, J x ↔ x % 2 = 0) := by
  rw [cellF_eq_cellBody hN hNS]
  constructor
  · intro h x
    rw [Calculations.eq_even_of_cellBody_eq (funext fun x => propext (h x))]
    rfl
  · intro h x
    have hJ : J = Even := funext fun x => propext (h x)
    subst hJ
    rw [Calculations.cellBody_even]

/-! ## The spatial form -/

theorem cellDec_even_equiv (hN : ∀ l : List Name, ∃ i, i ∉ l ∧ N i)
    (hNS : NSet.Subset (nspace r N) S) :
    cellDec Even r (.cell l) ⊣⊢ (iprop(∃ x : Nat, l ↦# x ∗ ⌜x = 0 ∨ ∃ k, x = k + 2 ∧
      (⊢ cellInv N r l -∗ twp S (dec (cellDec Even)) S hl(#l ← #k) (fun _ => iprop(True)))⌝) :
        CProp I) := by
  have h : ∀ x, Even x ↔ CellF S N r l Even x := fun x => by
    rw [cellF_eq_cellBody hN hNS, Calculations.cellBody_even]
  exact ⟨exists_mono fun x => sep_mono_right (pure_mono (h x).1),
    exists_mono fun x => sep_mono_right (pure_mono (h x).2)⟩

/-! ## A client -/

/-- The client. -/
def client (l : Loc) : Exp := hl(if !#l = #8 then #l ← #6 else #())

theorem client_wp (hN : ∀ l : List Name, ∃ i, i ∉ l ∧ N i) (hNS : NSet.Subset (nspace r N) S) :
    cellInv N r l ⊢ wp S (dec (cellDec Even)) S (client l) (fun _ => iprop(True)) := by
  have hD := cellDec_even_equiv (S := S) (N := N) (r := r) (l := l) hN hNS
  iintro #Hinv
  unfold client
  hl_bind
  imod cellInv_acc (J := Even) hNS hNS $$ Hinv with ⟨Hd, Hclose⟩
  icases hD.1 $$ Hd with ⟨%x, Hl, %hx⟩
  iapply wp_load $$ Hl
  iintro Hl
  imod Hclose $$ [Hl]
  · iapply hD.2
    iexists x
    isplitl [Hl]
    · iexact Hl
    · ipureintro; exact hx
  imodintro
  hl_pures
  by_cases h8 : x = 8
  · subst h8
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

/-! ## Genuine dependence -/

theorem wspec_even_six (hN : ∀ l : List Name, ∃ i, i ∉ l ∧ N i)
    (hNS : NSet.Subset (nspace r N) S) : Wspec S N r l Even 6 :=
  (wspec_iff (J := Even) hN hNS rfl).2 rfl

theorem not_wspec_zero_eight_six (hN : ∀ l : List Name, ∃ i, i ∉ l ∧ N i)
    (hNS : NSet.Subset (nspace r N) S) : ¬ Wspec S N r l (fun x => x = 0 ∨ x = 8) 6 := by
  rw [wspec_iff hN hNS (.inl rfl)]
  omega

/-! ## Read–modify–write -/

variable (S N r) in
/-- The contract of fetch-and-add. -/
def Vspec (l : Loc) (J : Nat → Prop) : Prop :=
  ⊢ cellInv N r l -∗ twp S (dec (cellDec J)) S hl(faa(#l, #2)) (fun _ => iprop(True))

theorem vspec_iff (hN : ∀ l : List Name, ∃ i, i ∉ l ∧ N i) (hNS : NSet.Subset (nspace r N) S) :
    Vspec S N r l J ↔ ∀ x, J x → J (x + 2) := by
  have hcast : ∀ x : Nat, ((x + 2 : Nat) : Int) = (x : Int) + 2 := fun x => by omega
  constructor
  · intro h x hx
    refine cell_adequacy (x := x) hN hNS (h.trans (wand_mono_right twp_wp)) hx
      (faa_steps (i₂ := 2) (heapOf_initHeap_self _ _ _)) ?_
    rw [heapOf_initHeap_self, hcast]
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

theorem vspec_even (hN : ∀ l : List Name, ∃ i, i ∉ l ∧ N i) (hNS : NSet.Subset (nspace r N) S) :
    Vspec S N r l Even :=
  (vspec_iff hN hNS).2 fun x hx => by unfold Even at hx ⊢; omega

theorem not_vspec_even_or_one (hN : ∀ l : List Name, ∃ i, i ∉ l ∧ N i)
    (hNS : NSet.Subset (nspace r N) S) : ¬ Vspec S N r l (fun x => Even x ∨ x = 1) := by
  rw [vspec_iff hN hNS]
  intro h
  rcases h 1 (.inr rfl) with h3 | h3
  · unfold Even at h3; omega
  · omega

theorem vspec_true (hN : ∀ l : List Name, ∃ i, i ∉ l ∧ N i) (hNS : NSet.Subset (nspace r N) S) :
    Vspec S N r l (fun _ => True) :=
  (vspec_iff hN hNS).2 fun _ _ => trivial

theorem not_monotone_vspec (hN : ∀ l : List Name, ∃ i, i ∉ l ∧ N i)
    (hNS : NSet.Subset (nspace r N) S) : ¬ Monotone (Vspec S N r l) := fun h =>
  not_vspec_even_or_one hN hNS (h (fun _ => .inl) (vspec_even hN hNS))

theorem not_antitone_vspec (hN : ∀ l : List Name, ∃ i, i ∉ l ∧ N i)
    (hNS : NSet.Subset (nspace r N) S) : ¬ Antitone (Vspec S N r l) := fun h =>
  not_vspec_even_or_one hN hNS (h (fun _ _ => trivial) (vspec_true hN hNS))

end SameInvariantWP
end NoStepIndex
