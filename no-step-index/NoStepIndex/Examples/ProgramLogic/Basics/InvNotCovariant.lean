module

public import NoStepIndex.HeapLang.HeapLang
public import NoStepIndex.Model.Heap.HeapTower
public import NoStepIndex.Model.InvTower.Invariants
public import NoStepIndex.ProgramLogic.Level.Adequacy

/-! # Invariants are not covariant in their body ("read and restore"), on the real logic

The first paragraph of §4 of `docs/positive-recursion-and-wp-inside-invariants.md` ("note 2"):
one cannot convert `Inv(P)` into `Inv(Q)` whenever `P ⊢ Q`. Here with native invariants
`invP N P` of the tower (`NoStepIndex/Model/InvTower/Invariants.lean`), HeapLang
(`HeapLang/HeapLang.lean`) and the heap model (`Model/Heap/HeapTower.lean`), for `P = (l ↦ 0)`
(`holdsZero l`) and `Q = (l ↦ 0 ∨ l ↦ 1)` (`holdsZeroOrOne l`). Both bodies have rank zero, found by
instance search; the domain `S`, the decoder `dec D` (any signature `U`, any interpretation `D`) and
the namespaces are parameters.

| Note 2, §4, "read and restore" | Here |
|---|---|
| `P ⊢ Q`, and `Q ⊬ P` | `holdsZero_entails`, `not_holdsZeroOrOne_entails` |
| exact raw agreement distinguishes unequal payloads | `holdsZero_ne`, `invP_single_false` |
| … even when one entails the other: no `Inv(P) ⊢ Inv(Q)` | `not_invP_entails_invP` |
| keep `P`, write `1` through `Q`, close with `Q`, load through `P` | `prog_pwp` |
| "the real load returns `1`" | `prog_steps` (the execution), `prog_result` (adequacy) |
| no conversion, even under an update | `not_inv_covariant`; for all bodies: `not_invCovariant` |
| a sound conversion must restore the original body | `not_invP_acc_weaker`, `invP_acc_weaken` |

1. *The model.* The two bodies are different propositions (`holdsZero_ne`): a valid world owns
   `l ↦ 1`, hence `Q`, and not `P` (`not_pointsTo_entails`, from the heap authority). As tags of
   one name agree exactly (`tag_native_agree`), two handles for them in a namespace of one name
   are contradictory (`invP_single_false`), and the world that owns exactly the tag of `P` at one
   name owns no handle of `Q` in any namespace (`not_invP_entails_invP`, from
   `not_invP_entails`).
2. *Read and restore.* The direct model fact does not exclude a conversion *under an update*,
   which may use world satisfaction. The operational argument does. Suppose
   `conv : invP N P ⊢ fupd S (dec D) E E (invP N' Q)` at one mask `E ⊆ S` (the empty mask is the
   weakest), with the names of rank zero of `N` and `N'` in `S` (any `N'`: disjoint from `N`,
   overlapping, equal). Opening the converted handle gives the accessor "open as `Q`, close with
   `Q`", which `prog_pwp` uses on the program `l ← 1; !l`: open `Q` around the store, write `1`,
   close with the right disjunct; open the retained `P` around the load, read `0`. Each invariant
   is opened around its own atomic step, so nothing is nested. By `pwp_adequacy` from the heap
   `{l ↦ 0}` (allocating `invP N P` from the cell), the program returns `0` (`prog_result`); its
   real execution returns `1` (`prog_steps`, four steps: the store, the closure of the
   continuation, the β-step, the load). Hence `not_invP_acc_weaker` (no such accessor) and
   `not_inv_covariant` (no such conversion), and the rule for all bodies `InvCovariant` fails.
3. *What remains.* Opening `invP N P` with `P ⊢ Q` yields `Q`, and closing asks for `P`
   (`invP_acc_weaken`); closing with `Q` needs the way back `Q ⊢ P` (`invP_acc_of_restore`), which
   here fails. In this model `P ⊢ Q` and `Q ⊢ P` make `P = Q` (entailment is inclusion of
   predicates), so the bi-entailment rule of Iris (`inv_iff`) is trivial.

## What was awkward

* *An expected type defeats `Reshape`.* `erasedStep_of_baseStep_reshape` (added) concludes
  `([e], σ) -·->ₜₚ (ctx r' :: efs, σ')` with `ctx` an output of instance search; written with the
  intended configuration as expected type, the unifier solves `?ctx ?r'` against it first (as
  `ctx := Exp.app (rec …)`, `r' := #()`) and instance search then fails. The steps are written
  with the source expression given (`(e := …)`) and no type, and chained by `.head`; the
  intermediate configurations (β-redexes of the contexts) are matched up to definitional
  equality.
* *A program given by a `def`* is opaque to `Reshape`: `unfold prog` in the weakest
  precondition, and the first step of the execution names the expression `hl(#l ← #1; !#l)`.
* *Model facts are not in the logic.* Refuting an entailment between handles needs a world that
  owns one tag and no other, so the model of the registry had to be read off:
  `Cell.eq_of_tag_inc_tag`, `Cell.not_tag_inc_unit`, `tagAt_holds_point`,
  `eq_of_tagAt_holds_point`, `invP_of_tagAt`, `invP_exists_tagAt`, `invP_holds_cell`,
  `eq_of_invP_holds_cell`, `not_invP_entails`, and for the heap `not_pointsTo_entails` (all
  added, in the library). Each is short once the inclusion order is turned into extension
  (`OrdInc.ord_inc`, `World.ord_iff`).
* *A rewrite of an equation of propositions into an entailment* (`h ▸ .rfl` for `Q ⊢ P` from
  `P = Q`) needs the implicit arguments of the target lemma (`(I := I) (GF := GF) (l := l)`).
* *Adequacy statements do not infer the logic's parameters* (as in
  `Examples/ProgramLogic/Labels/SameInvariantWP.lean`): `pwp_adequacy (S := S) (d := dec D) (φ := …)`.

Nothing else needed an annotation. The ranks of both bodies are `Rank.zero` by instance search
(the `RankEq` simplification of `Rank.max Rank.zero Rank.zero`), so the side conditions are
written with `nspace Rank.zero N`. The conversion at a mask `E ⊆ S` is lifted to the full mask by
`fupd_mask_mono` and composed with the accessor by `fupd_elim`; `imod` runs the accessor around
the atomic store inside the weakest precondition, the persistent handle of `P` survives it, and
the disjunction of `Q` is split by `icases … with (Hl | Hl) <;>` with one script for both cases
(the store law takes any old value). -/

@[expose] public noncomputable section

noncomputable section

namespace NoStepIndex
namespace InvNotCovariant
open Iris Iris.BI Iris.ProofMode
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation
open Iris.HeapLang (Loc Exp Val State)
open ToVal (ofVal)
open HeapLangNotation

/-- The base algebra: the heap, and no further first-order ghost state. -/
abbrev HeapBase : Type := HeapCam Loc (Option Val) × Unit

/-- The propositions of the example: the tower at the rank type `I`, over the heap, with any
ghost state `GF`, which has invariants over any signature `U` (all invariants here are
native). -/
abbrev HProp (I : Type) [Rank I] (GF : Type → Type)
    [∀ X, UCMRA (GF X)] : Type := IProp I HeapBase GF

variable {I : Type} [Rank I] {GF : Type → Type}
  [∀ X, UCMRA (GF X)] {U : Type → Type} [InvIn GF U]

/-- The original body `P`: the cell `l` holds `0`. -/
abbrev holdsZero (l : Loc) : HProp I GF := iprop(l ↦# (0 : Int))

/-- The weaker body `Q`: the cell `l` holds `0` or `1`. -/
abbrev holdsZeroOrOne (l : Loc) : HProp I GF := iprop(l ↦# (0 : Int) ∨ l ↦# (1 : Int))

variable {l : Loc}

/-- The rank of `P`, found by instance search: zero (a heap atom). -/
example : HasRank (holdsZero l : HProp I GF) Rank.zero := inferInstance

/-- The rank of `Q`, found by instance search: zero (`Rank.max Rank.zero Rank.zero`, simplified
by `RankEq`). -/
example : HasRank (holdsZeroOrOne l : HProp I GF) Rank.zero := inferInstance

/-! ## 1. The model: exact agreement distinguishes the two bodies -/

/-- `P ⊢ Q`. -/
theorem holdsZero_entails : holdsZero l ⊢ (holdsZeroOrOne l : HProp I GF) := or_intro_l

/-- `Q ⊬ P`. -/
theorem not_holdsZeroOrOne_entails : ¬((holdsZeroOrOne l : HProp I GF) ⊢ holdsZero l) :=
  fun h => not_pointsTo_entails (by decide) (or_intro_r.trans h)

/-- The two bodies are different propositions. -/
theorem holdsZero_ne : (holdsZero l : HProp I GF) ≠ holdsZeroOrOne l := fun h =>
  not_holdsZeroOrOne_entails (I := I) (GF := GF) (l := l) (h ▸ .rfl)

/-- Two handles for the two bodies on one name are contradictory: their tags agree exactly
(`invP_agree_single`, from `tag_native_agree`), and the bodies differ. -/
theorem invP_single_false {i : Name} :
    invP (· = i) (holdsZero l) ∗ invP (· = i) (holdsZeroOrOne l) ⊢ (iprop(False) : HProp I GF) :=
  invP_agree_single.trans (pure_mono holdsZero_ne)

/-- The handle of `P` does not entail the handle of `Q`, in any namespace: the world owning
exactly the tag of `P` at one name of `N` owns no tag of `Q` (`not_invP_entails`). -/
theorem not_invP_entails_invP {N N' : Name → Prop} (hN : ∃ i, N i) :
    ¬(invP N (holdsZero l) ⊢ (invP N' (holdsZeroOrOne l) : HProp I GF)) :=
  not_invP_entails hN holdsZero_ne

/-! ## 2. The operational argument: read and restore -/

/-- The program: store `1` into the cell `l`, then load it. -/
def prog (l : Loc) : Exp := hl(#l ← #1; !#l)

variable {S E M : NSet (IName I)} {D : (r : I) → U (Carrier HeapBase GF r) → HProp I GF}
  {N N' : Name → Prop}

/-- Under an accessor that opens the handle of `P` as `Q` and closes it with `Q` (at the full
mask of the domain `S`, minus any names `M`), the program returns `0`: open it around the store,
write `1` and close with the right disjunct; then open the retained handle of `P` around the
load, which reads `0`. -/
theorem prog_pwp (acc : invP N (holdsZero l) ⊢ fupd S (dec D) S (NSet.diff S M)
      iprop(holdsZeroOrOne l ∗ (holdsZeroOrOne l -∗ fupd S (dec D) (NSet.diff S M) S emp)))
    (hNS : NSet.Subset (nspace Rank.zero N) S) :
    invP N (holdsZero l) ⊢ pwp S (dec D) ∅ ⊥ S (prog l) (fun v => iprop(⌜v = hl_val(#0)⌝)) := by
  iintro #HP
  unfold prog
  hl_bind
  imod acc $$ HP with ⟨HQ, Hclose⟩
  icases HQ with (Hl | Hl) <;>
  · iapply gwp_store $$ Hl
    iintro Hl
    imod Hclose $$ [Hl]
    · iright
      iexact Hl
    imodintro
    hl_pures
    imod invP_acc (D := D) hNS hNS $$ HP with ⟨Hl, Hclose⟩
    iapply gwp_load $$ Hl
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

/-- Adequacy: under the accessor of `prog_pwp`, every execution of the program from the cell `l`
holding `0` that reaches a value returns `0`. (Allocate `invP N P` from the initial cell and run
`prog_pwp`, by `pwp_adequacy`.) -/
theorem prog_result (acc : invP N (holdsZero l) ⊢ fupd S (dec D) S (NSet.diff S M)
      iprop(holdsZeroOrOne l ∗ (holdsZeroOrOne l -∗ fupd S (dec D) (NSet.diff S M) S emp)))
    (hN : NSet.Infinite N) (hNS : NSet.Subset (nspace Rank.zero N) S)
    {v : Val} {es' : List Exp} {σ' : State}
    (hsteps : ([prog l], initState l) -·->ₜₚ* (ofVal v :: es', σ')) : v = hl_val(#0) := by
  obtain ⟨b, hb, hinit⟩ := exists_heap_init_one (I := I) (G := Unit) (GF := GF)
    (heapOf_cellState_self l hl_val(#0))
  refine (pwp_adequacy (S := S) (d := dec D) (φ := fun v => v = hl_val(#0)) hb (hinit.trans ?_)
    _ _ hsteps).2 v rfl
  iintro ⟨HSI, Hl⟩
  imod invP_alloc (D := D) hN hNS $$ Hl with #HP
  imodintro
  isplitl [HSI]
  · iexact HSI
  · iapply prog_pwp acc hNS
    iexact HP

/-- No accessor opens the handle of `P = (l ↦ 0)` as `Q = (l ↦ 0 ∨ l ↦ 1)` and closes it with
`Q`: the body must be restored as it was. Otherwise the program `l ← 1; !l`, run from the heap
`{l ↦ 0}`, would return `0` (`prog_result`), but it returns `1` (`prog_steps`). -/
theorem not_invP_acc_weaker (hN : NSet.Infinite N)
    (hNS : NSet.Subset (nspace Rank.zero N) S) :
    ¬(invP N (holdsZero l) ⊢ fupd S (dec D) S (NSet.diff S M)
      iprop(holdsZeroOrOne l ∗ (holdsZeroOrOne l -∗ fupd S (dec D) (NSet.diff S M) S emp))) :=
  fun acc => absurd (prog_result acc hN hNS prog_steps) (by decide)

/-- **Invariants are not covariant in their body.** No conversion of the handle of
`P = (l ↦ 0)` into a handle of `Q = (l ↦ 0 ∨ l ↦ 1)`, even under a masked update: it would give
the accessor refuted by `not_invP_acc_weaker` (open the new handle, `invP_acc`). The hypothesis
is as weak as stated: one domain `S`, one decoder `dec D`, one mask `E ⊆ S` (e.g. the empty
mask), one pair of namespaces `N`, `N'` (disjoint, overlapping or equal) whose names of rank zero
are in `S`, the namespace `N` infinite (for the allocation of `P`). A conversion to a handle in a
namespace of its own choice inside `S` is the case `N' := fun i => S (Rank.zero, i)` (by
`inv_mono`). -/
theorem not_inv_covariant (hN : NSet.Infinite N) (hES : NSet.Subset E S)
    (hNS : NSet.Subset (nspace Rank.zero N) S) (hN'S : NSet.Subset (nspace Rank.zero N') S) :
    ¬(invP N (holdsZero l) ⊢ fupd S (dec D) E E (invP N' (holdsZeroOrOne l))) := fun conv =>
  not_invP_acc_weaker hN hNS
    ((conv.trans (fupd_mask_mono hES)).trans (fupd_elim (invP_acc hN'S hN'S)))

/-- The rule of the note, for all bodies: whenever `P ⊢ Q`, the handle of `P` (of any rank)
converts to a handle of `Q` (of any rank), at the domain `S`, the decoder `dec D` and the mask
`E`, from the namespace `N` to the namespace `N'`. -/
def InvCovariant (S E : NSet (IName I)) (D : (r : I) → U (Carrier HeapBase GF r) → HProp I GF)
    (N N' : Name → Prop) : Prop :=
  ∀ (P Q : HProp I GF) (r s : I) [HasRank P r] [HasRank Q s], (P ⊢ Q) →
    invP N P ⊢ fupd S (dec D) E E (invP N' Q)

/-- The rule of the note fails (at any location: here `default`). -/
theorem not_invCovariant (hN : NSet.Infinite N) (hES : NSet.Subset E S)
    (hNS : NSet.Subset (nspace Rank.zero N) S) (hN'S : NSet.Subset (nspace Rank.zero N') S) :
    ¬InvCovariant S E D N N' := fun h =>
  not_inv_covariant (l := default) hN hES hNS hN'S (h _ _ _ _ holdsZero_entails)

/-! ## 3. What remains: weakening at the accessor -/

variable {P Q : HProp I GF} {r : I}

/-- The sound weakening: opening `invP N P` with `P ⊢ Q` yields `Q`; closing still asks for `P`,
the body as it was. -/
theorem invP_acc_weaken [HasRank P r] (hPQ : P ⊢ Q) (hS : NSet.Subset (nspace r N) S)
    (hE : NSet.Subset (nspace r N) E) :
    invP N P ⊢ fupd S (dec D) E (NSet.diff E (nspace r N))
      iprop(Q ∗ (P -∗ fupd S (dec D) (NSet.diff E (nspace r N)) E emp)) :=
  (invP_acc hS hE).trans (fupd_mono (sep_mono_left hPQ))

/-- Closing with the weaker body needs a way back, `Q ⊢ P`; with it the accessor of `invP N P` is
one for `Q`. (In this model the two entailments even make `P = Q`: entailment is inclusion of
predicates.) For the bodies of the example there is no way back (`not_holdsZeroOrOne_entails`),
and no such accessor (`not_invP_acc_weaker`). -/
theorem invP_acc_of_restore [HasRank P r] (hPQ : P ⊢ Q) (hQP : Q ⊢ P)
    (hS : NSet.Subset (nspace r N) S) (hE : NSet.Subset (nspace r N) E) :
    invP N P ⊢ fupd S (dec D) E (NSet.diff E (nspace r N))
      iprop(Q ∗ (Q -∗ fupd S (dec D) (NSet.diff E (nspace r N)) E emp)) :=
  (invP_acc hS hE).trans (fupd_mono (sep_mono hPQ (wand_mono hQP .rfl)))

/-- For the example: the handle of `l ↦ 0` opens as `l ↦ 0 ∨ l ↦ 1`, and closes with `l ↦ 0`. -/
example (hS : NSet.Subset (nspace Rank.zero N) S) (hE : NSet.Subset (nspace Rank.zero N) E) :
    invP N (holdsZero l) ⊢ fupd S (dec D) E (NSet.diff E (nspace Rank.zero N))
      iprop(holdsZeroOrOne l ∗
        (holdsZero l -∗ fupd S (dec D) (NSet.diff E (nspace Rank.zero N)) E emp)) :=
  invP_acc_weaken holdsZero_entails hS hE

end InvNotCovariant
end NoStepIndex

end
