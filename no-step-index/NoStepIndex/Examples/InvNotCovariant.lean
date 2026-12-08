import NoStepIndex.Program.HeapLang
import NoStepIndex.Tower.Heap
import NoStepIndex.Tower.Invariants
import NoStepIndex.Tower.Adequacy

/-! # Invariants are not covariant in their body, on the real logic

TODO header -/

noncomputable section

namespace NoStepIndex
namespace InvNotCovariant
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation
open Iris.HeapLang (Loc Exp Val State BaseLit)
open ToVal (ofVal)
open HeapLangNotation

/-- The base algebra: the heap, and no further ghost state. -/
abbrev HeapBase : Type := HeapCam Loc (Option Val) × Unit

/-- The propositions of the example: the tower at the rank type `I`, over the heap, with any
application labels `U` (all invariants here are native). -/
abbrev HProp (I : Type) [Rank I] (U : Type → Type) : Type := IProp I HeapBase U

variable {I : Type} [Rank I] {U : Type → Type}

/-- The original body `P`: the cell `l` holds `0`. -/
abbrev holdsZero (l : Loc) : HProp I U := iprop(l ↦# (0 : Int))

/-- The weaker body `Q`: the cell `l` holds `0` or `1`. -/
abbrev holdsZeroOrOne (l : Loc) : HProp I U := iprop(l ↦# (0 : Int) ∨ l ↦# (1 : Int))

variable {l : Loc}

example : HasRank (holdsZero l : HProp I U) Rank.zero := inferInstance
example : HasRank (holdsZeroOrOne l : HProp I U) Rank.zero := inferInstance

/-! ## 1. The model: exact agreement distinguishes the two bodies -/

/-- `P ⊢ Q`. -/
theorem holdsZero_entails : holdsZero l ⊢ (holdsZeroOrOne l : HProp I U) := or_intro_l

/-- `Q ⊬ P`. -/
theorem not_holdsZeroOrOne_entails : ¬((holdsZeroOrOne l : HProp I U) ⊢ holdsZero l) :=
  fun h => not_pointsTo_entails (by decide) (or_intro_r.trans h)

/-- The two bodies are different propositions. -/
theorem holdsZero_ne : (holdsZero l : HProp I U) ≠ holdsZeroOrOne l := fun h =>
  not_holdsZeroOrOne_entails (I := I) (U := U) (l := l) (h ▸ .rfl)

/-- Two handles for the two bodies on one name are contradictory: their tags agree exactly
(`invP_agree_single`, from `tag_native_agree`), and the bodies differ. -/
theorem invP_single_false {i : Name} :
    invP (· = i) (holdsZero l) ∗ invP (· = i) (holdsZeroOrOne l) ⊢ (iprop(False) : HProp I U) :=
  invP_agree_single.trans (pure_mono holdsZero_ne)

/-- The handle of `P` does not entail the handle of `Q`, in any namespace: the world owning
exactly the tag of `P` at one name of `N` owns no tag of `Q` (`not_invP_entails`). -/
theorem not_invP_entails_invP {N N' : Name → Prop} (hN : ∃ i, N i) :
    ¬(invP N (holdsZero l) ⊢ (invP N' (holdsZeroOrOne l) : HProp I U)) :=
  not_invP_entails hN holdsZero_ne

/-! ## 2. The operational argument: read and restore -/

/-- The program: store `1` into the cell `l`, then load it. -/
def prog (l : Loc) : Exp := hl(#l ← #1; !#l)

variable {S E M : NSet (IName I)} {D : (r : I) → U (Carrier HeapBase U r) → HProp I U}
  {N N' : Name → Prop}

/-- Under an accessor that opens the handle of `P` as `Q` and closes it with `Q` (at the full
mask of the domain `S`, minus any names `M`), the program returns `0`: open it around the store,
write `1` and close with the right disjunct; then open the retained handle of `P` around the
load, which reads `0`. -/
theorem prog_wp (acc : invP N (holdsZero l) ⊢ fupd S (dec D) S (NSet.diff S M)
      iprop(holdsZeroOrOne l ∗ (holdsZeroOrOne l -∗ fupd S (dec D) (NSet.diff S M) S emp)))
    (hNS : NSet.Subset (nspace Rank.zero N) S) :
    invP N (holdsZero l) ⊢ wp S (dec D) S (prog l) (fun v => iprop(⌜v = hl_val(#0)⌝)) := by
  iintro #HP
  unfold prog
  hl_bind
  imod acc $$ HP with ⟨HQ, Hclose⟩
  icases HQ with (Hl | Hl) <;>
  · iapply wp_store $$ Hl
    iintro Hl
    imod Hclose $$ [Hl]
    · iright
      iexact Hl
    imodintro
    hl_pures
    imod invP_acc (D := D) hNS hNS $$ HP with ⟨Hl, Hclose⟩
    iapply wp_load $$ Hl
    iintro Hl
    imod Hclose $$ Hl
    imodintro
    ipureintro
    rfl

/-- The initial state: the one cell `l`, holding `0`. -/
abbrev initState (l : Loc) : State := cellState l hl_val(#0)

/-- The final state of the real execution: the cell `l` holds `1`. -/
abbrev finalState (l : Loc) : State := (initState l).initHeap l 1 (some hl_val(#1))

/-- The real execution: the program stores `1` and loads it back, returning `1`. Four steps:
the store (in the context of the sequence), the closure of the continuation, the β-step, the
load. -/
theorem prog_steps : ([prog l], initState l) -·->ₜₚ* ([ofVal hl_val(#1)], finalState l) := by
  have h₁ := erasedStep_of_baseStep_reshape (e := hl(#l ← #1; !#l))
    (.storeS _ _ _ _ (heapOf_cellState_self l hl_val(#0)))
  have h₂ := erasedStep_of_baseStep_reshape (e := hl((λ _, !#l) #())) (σ := finalState l)
    (.recS _ _ _ _)
  have h₃ := erasedStep_of_baseStep_reshape (e := hl(v(λ _, !#l) #())) (σ := finalState l)
    (.betaS _ _ _ _ _ _ rfl)
  have h₄ := erasedStep_of_baseStep_reshape (e := hl(!#l)) (σ := finalState l)
    (.loadS _ _ _ (heapOf_initHeap_one_self _ _ _))
  exact .head h₁ (.head h₂ (.head h₃ (.single h₄)))

/-- Adequacy: under the accessor of `prog_wp`, every execution of the program from the cell `l`
holding `0` that reaches a value returns `0`. (Allocate `invP N P` from the initial cell and run
`prog_wp`, by `wp_adequacy`.) -/
theorem prog_result (acc : invP N (holdsZero l) ⊢ fupd S (dec D) S (NSet.diff S M)
      iprop(holdsZeroOrOne l ∗ (holdsZeroOrOne l -∗ fupd S (dec D) (NSet.diff S M) S emp)))
    (hN : ∀ ls : List Name, ∃ i, i ∉ ls ∧ N i) (hNS : NSet.Subset (nspace Rank.zero N) S)
    {v : Val} {es' : List Exp} {σ' : State}
    (hsteps : ([prog l], initState l) -·->ₜₚ* (ofVal v :: es', σ')) : v = hl_val(#0) := by
  obtain ⟨b, hb, hinit⟩ := exists_heap_init_one (I := I) (G := Unit) (U := U)
    (heapOf_cellState_self l hl_val(#0))
  refine (wp_adequacy (S := S) (d := dec D) (φ := fun v => v = hl_val(#0)) hb (hinit.trans ?_)
    _ _ hsteps).2 v rfl
  iintro ⟨HSI, Hl⟩
  imod invP_alloc (D := D) hN hNS $$ Hl with #HP
  imodintro
  isplitl [HSI]
  · iexact HSI
  · iapply prog_wp acc hNS
    iexact HP

/-- No accessor opens the handle of `P = (l ↦ 0)` as `Q = (l ↦ 0 ∨ l ↦ 1)` and closes it with
`Q`: the body must be restored as it was. Otherwise the program `l ← 1; !l`, run from the heap
`{l ↦ 0}`, would return `0` (`prog_result`), but it returns `1` (`prog_steps`). -/
theorem not_invP_acc_weaker (hN : ∀ ls : List Name, ∃ i, i ∉ ls ∧ N i)
    (hNS : NSet.Subset (nspace Rank.zero N) S) :
    ¬(invP N (holdsZero l) ⊢ fupd S (dec D) S (NSet.diff S M)
      iprop(holdsZeroOrOne l ∗ (holdsZeroOrOne l -∗ fupd S (dec D) (NSet.diff S M) S emp))) :=
  fun acc => absurd (prog_result acc hN hNS prog_steps) (by decide)

/-- **Invariants are not covariant in their body.** No conversion of the handle of
`P = (l ↦ 0)` into a handle of `Q = (l ↦ 0 ∨ l ↦ 1)`, even under a masked update: it would give
the accessor refuted by `not_invP_acc_weaker` (open the new handle, `invP_acc`). The hypothesis
is as weak as stated: one domain `S`, one decoder `dec D`, one mask `E ⊆ S` (e.g. the empty
mask), one pair of namespaces `N`, `N'` (disjoint, overlapping or equal) whose names of rank zero
are in `S`, the namespace `N` infinite (for the allocation of `P`). -/
theorem not_inv_covariant (hN : ∀ ls : List Name, ∃ i, i ∉ ls ∧ N i) (hES : NSet.Subset E S)
    (hNS : NSet.Subset (nspace Rank.zero N) S) (hN'S : NSet.Subset (nspace Rank.zero N') S) :
    ¬(invP N (holdsZero l) ⊢ fupd S (dec D) E E (invP N' (holdsZeroOrOne l))) := fun conv =>
  not_invP_acc_weaker hN hNS
    ((conv.trans (fupd_mask_mono hES)).trans (fupd_elim (invP_acc hN'S hN'S)))

/-- The rule of the note, for all bodies: whenever `P ⊢ Q`, the handle of `P` (of any rank)
converts to a handle of `Q` (of any rank), at the domain `S`, the decoder `dec D` and the mask
`E`, from the namespace `N` to the namespace `N'`. -/
def InvCovariant (S E : NSet (IName I)) (D : (r : I) → U (Carrier HeapBase U r) → HProp I U)
    (N N' : Name → Prop) : Prop :=
  ∀ (P Q : HProp I U) (r s : I) [HasRank P r] [HasRank Q s], (P ⊢ Q) →
    invP N P ⊢ fupd S (dec D) E E (invP N' Q)

/-- The rule of the note fails (at any location: here `default`). -/
theorem not_invCovariant (hN : ∀ ls : List Name, ∃ i, i ∉ ls ∧ N i) (hES : NSet.Subset E S)
    (hNS : NSet.Subset (nspace Rank.zero N) S) (hN'S : NSet.Subset (nspace Rank.zero N') S) :
    ¬InvCovariant S E D N N' := fun h =>
  not_inv_covariant (l := default) hN hES hNS hN'S (h _ _ _ _ holdsZero_entails)

end InvNotCovariant
end NoStepIndex
