import NoStepIndex.Examples.Claims.StoredTask

/-! # Two levels of claims: the stratified knowledge

Claims at two levels of the tower (`Claims`, `NoStepIndex/Tower/Claims.lean`), on HeapLang, over
the setting of `NoStepIndex/Examples/Claims/StoredTask.lean`, whose definitions and theorems are
reused unchanged.

**Setting.** A *low* cell `l₁` is protected by `cellInv N₁ r l₁`, an invariant of rank `r`; a
*high* cell `l₂` by `cellInv N₂ (Rank.succ r) l₂`, an invariant of rank `Rank.succ r`.

* Level 1 is `Rank.succ r`. Its knowledge is `StoredTask.isTask r`, what is known for the claims
  `StoredTask.tasks (Rank.succ r)` over the cut at `Rank.succ r`, closed in `StoredTask`.
* Level 2 is `Rank.succ (Rank.succ r)`. The decoder of level 2 (`cellDec2 r K₁ G₂`) reads the
  cells of the ranks up to `r` by a level-1 knowledge `K₁` and the cells of the ranks above `r` by
  a level-2 knowledge `G₂`; it is `StoredTask.cellDec` at the knowledge of the rank of the label,
  so it is stratified at every pair (`cellDec2_stratified`). The claims of level 2 over `K₁`
  (`tasksOver r K₁`) are values `t`, about the call `t #()` at the mask
  `cut (Rank.succ (Rank.succ r))`, with the postcondition `True`; they are at the level 2 for
  every `K₁` (`tasksOver_atLevel`). The development takes them over `isTask r` (`tasks2 r`), and
  `isTask2 r` is what is known for them over the cut at level 2, against the empty interface. It
  fits at level 2 (`fits_isTask2`): a task of level 2 is stored at the rank `Rank.succ r`.

**Why this is the stratified knowledge of the theory.** The validity of level 1 mentions no
level-2 knowledge. The validity of level 2 mentions the level-1 knowledge, in its decoder, as the
constant `isTask r`. So the validity of the pair is triangular (`docs/consistent-knowledge.md`,
§1.5), and `(isTask r, isTask2 r)` is its stratified knowledge (`Lattice.knownStrat` at two
ranks): level 1 is closed first, and level 2 is what is known for its validity at the closed
level 1 (`isTask_tri_consistent` is `Lattice.tri_consistent` for this pair). By Theorem 5 of the
note (`Lattice.tri_consistent`, `Lattice.known_tri_snd_le`) the stratified pair is consistent and
its second component contains that of the flat knowledge, which quantifies over both components
at once. A proof of a claim of level 2 is parametric in the level-2 knowledge `G₂` only
(`Claims.known_intro`); the level-1 knowledge is fixed in it. Robust within a level, exact across
levels:

* *Exact across levels.* At every `G₂`, with no hypothesis on it, the low cell holds a value and a
  task of level 1 (`cellDec2_isTask`), and a task of level 1 is a weakest precondition at the
  decoder of level 2, against every interface, at all hypotheses (`isTask_gwp2`:
  `StoredTask.isTask_pwp` moved to the larger cut, at a decoder that agrees below the smaller
  one, by `pwp_weaken_cut_dec`). A proof of level 2 runs the content of the low cell as a closed
  specification, with no licence (`gwp_run_low`), and stores tasks of level 1 into it with the
  theorems of level 1 as they are (`storeKnot_isTask2` uses `StoredTask.knot_isTask`). A task of
  level 1 is a task of level 2 (`isTask2_of_isTask`).
* *Robust within a level.* The content of the high cell is a claim of `G₂`, and all a proof of
  level 2 knows of it is that it can be run (`gwp_run_high`, by `Claims.gwp_run_post`). At the
  knowledge of the development the high cell holds a task of level 2 (`cellDec2_isTask2`), which
  is a closed weakest precondition (`isTask2_pwp`, `run_high_pwp`).

The task `runBothV l₁ l₂` runs the low cell, then the high cell (`runBoth_isTask2`). It uses both
levels: the low cell exactly, the high cell by the licence. Since the high cell may hold
`runBothV l₁ l₂` itself, it is a knot through the high cell that also runs the low cell. The
closed program `main2` allocates both cells and their invariants, stores the knot
`StoredTask.knotV l₁` into the low cell (a task of level 1 by `StoredTask.knot_isTask`, used as it
is) and `runBothV l₁ l₂` into the high cell, and runs the high cell; it is safe from the empty
heap (`main2_pwp`, `main2_safe`). (The run enters the low cell first, which loops through its own
store: Landin's knot at level 1, inside a knot at level 2.)

**The flat alternative.** One knowledge for both cells: `StoredTask.isTask (Rank.succ r)`, over
the decoder `StoredTask.cellDec`, at level 2. A proof of a claim is then parametric in a
knowledge `G` that reads both cells, and the low cell holds `□ floor (Rank.succ r) (G t)`: the
floor at `Rank.succ r` of a claim that fits at `Rank.succ (Rank.succ r)`. The theorems of level 1,
such as `StoredTask.knot_isTask` at the rank `r`, are about `StoredTask.isTask r`, not about that
knowledge; what such a proof reads from the low cell is a claim of `G`, run only by the licence
(`floor_elim`, then `Claims.gwp_run_post`); and storing into the low cell asks for the floor at
`Rank.succ r` of a claim of level 2. The stratified knowledge keeps the low cell at level 1.

| Statement | Here |
|---|---|
| the decoder of level 2, stratified at every pair | `cellDec2`, `cellDec2_stratified` |
| the claims of level 2 over a level-1 knowledge, at level 2 | `tasksOver`, `tasksOver_atLevel` |
| the pair is the stratified knowledge (Theorem 5) | `isTask_tri_consistent` |
| a task of level 2 fits at `Rank.succ (Rank.succ r)` | `fits_isTask2` |
| the low cell at every level-2 knowledge holds a task of level 1 | `cellDec2_isTask` |
| the high cell at the knowledge of the development holds a task of level 2 | `cellDec2_isTask2` |
| a task of level 1 is a closed specification at level 2, at every `G₂` | `isTask_gwp2` |
| a task of level 1 is a task of level 2 | `isTask2_of_isTask` |
| run the low cell at every level-2 knowledge, no licence | `gwp_run_low` |
| run the high cell, at a knowledge whose claims run | `gwp_run_high_of` |
| the same by the licence, at any knowledge | `gwp_run_high` |
| a task of level 2 is a closed weakest precondition | `isTask2_pwp`, `run_high_pwp` |
| store a task of level 1 into the low cell, at every level-2 knowledge | `gwp_store_low` |
| store a task of level 2 into the high cell | `gwp_store_high` |
| a task of level 2 that runs both cells | `runBoth_isTask2` |
| a task of level 2 that stores the knot of level 1 | `storeKnot_isTask2` |
| `skip` is a task of level 2, from level 1 | `skip_isTask2` |
| both knots; safe from the empty heap | `main2_pwp`, `main2_safe` |

## What was awkward

* *The comparison of ranks.* The decoder of level 2 is a `def` with a classical `if` on the rank
  of the label, and the proofs use only its two equations (`cellDec2_of_le`, `cellDec2_of_lt`),
  equalities of functions at a rank. The accessors of the two cells are stated with the bodies
  rewritten (`cellInv_acc_low`, `cellInv_acc_high`), so the proof mode never sees the `if`.
* *No general rule runs a known claim in a larger world.* `isTask_gwp2` chains
  `StoredTask.isTask_pwp`, `pwp_weaken_cut_dec` (which moves the guarded hypothesis) and
  `gwp_hyp_mono` (the hypothesis usable at once).
* *No general rule moves a known claim to another family of claims.* `isTask2_of_isTask` unfolds
  `Claims.valid`, absorbs the update into the step (`fupd_wpPre`), moves the step to the larger
  world (`wpPre_mono_world`), and closes the licence of level 1 after the step
  (`Claims.Consistent.pwp_close`). Written as one term, with the transport of the judgment in a
  `where` clause, it ran out of heartbeats at `whnf`; with the intermediate statements given as
  typed `have`s it elaborates at once.
* *Rank arithmetic.* `r < Rank.succ (Rank.succ r)` is not a lemma of `Rank` (`lt_level2`).
* *Running continues at `True`.* The run lemmas end at the postcondition of the claims;
  `runBoth_isTask2` continues after the first run by `gwp_seq` and `gwp_wand`.
* As in `StoredTask`: closure values are folded by `rw [← runBothV_def]` and
  `rw [← StoredTask.knotV_def]`, and `invU_acc`, `invU_alloc` need `(U := TU)` and `(D := …)`. -/

noncomputable section

namespace NoStepIndex
namespace TwoLevels
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State)
open ToVal (ofVal)
open HeapLangNotation
open StoredTask (CellLabel TBase TU TProp cellDec cellInv tasks isTask taskDec skipV knotV)

variable {I : Type} [Rank I]

/-! ## The decoder of level 2 -/

open Classical in
/-- The decoder of level 2, at the level-1 knowledge `K₁` and a level-2 knowledge `G₂`: the cells
of the ranks up to `r` are read by `K₁`, the cells of the ranks above `r` by `G₂`
(`StoredTask.cellDec` at the knowledge of the rank of the label). -/
def cellDec2 (r : I) (K₁ G₂ : Val → TProp I) (s : I) : TU (Carrier TBase TU s) → TProp I :=
  cellDec (if s ≤ r then K₁ else G₂) s

/-- The decoder of level 2 is stratified at every pair of knowledges: the floor fits. -/
instance cellDec2_stratified (r : I) (K₁ G₂ : Val → TProp I) :
    Stratified (cellDec2 r K₁ G₂) where
  fits s u := (StoredTask.cellDec_stratified _).fits s u

variable {r s : I} {K₁ G₂ : Val → TProp I}

/-- At the ranks up to `r`, the decoder of level 2 reads the cells by the level-1 knowledge. -/
theorem cellDec2_of_le (h : s ≤ r) : cellDec2 r K₁ G₂ s = cellDec K₁ s := by
  unfold cellDec2
  rw [ite_eq_left h]

/-- At the ranks above `r`, the decoder of level 2 reads the cells by the level-2 knowledge. -/
theorem cellDec2_of_lt (h : r < s) : cellDec2 r K₁ G₂ s = cellDec G₂ s := by
  unfold cellDec2
  rw [ite_eq_right (Rank.not_le_of_lt h)]

/-! ## Tasks of level 2: what is known at the level `Rank.succ (Rank.succ r)` -/

/-- The claims of level 2 over a level-1 knowledge `K₁`: a claim is a value `t`, about the call
`t #()` at the mask `cut (Rank.succ (Rank.succ r))`, with the postcondition `True`; the decoder at
a level-2 knowledge `G₂` is the decoder of level 2 with `K₁` as a constant. (An `abbrev`, so that
the proof mode sees the projections.) -/
abbrev tasksOver (r : I) (K₁ : Val → TProp I) :
    Claims (TProp I) (IName I) (Label I TBase TU) Exp Val Val where
  dec G₂ := dec (cellDec2 r K₁ G₂)
  mask _ := cut (Rank.succ (Rank.succ r))
  expr t := hl(v(&t) #())
  post _ _ _ := iprop(True)

/-- The claims of level 2 over every level-1 knowledge are at the level
`Rank.succ (Rank.succ r)`. -/
theorem tasksOver_atLevel (r : I) (K₁ : Val → TProp I) :
    (tasksOver r K₁).AtLevel (Rank.succ (Rank.succ r)) where
  wsat _ _ := fits_wsat
  mask _ := NSet.Subset.refl _
  post _ _ _ _ := fits_true _
  state σ := fits_heapInterp _ (heapOf σ)
  fork _ := fits_true _

/-- The claims of level 2 of the development: over the level-1 knowledge `isTask r`, closed
first. -/
abbrev tasks2 (r : I) : Claims (TProp I) (IName I) (Label I TBase TU) Exp Val Val :=
  tasksOver r (isTask r)

/-- `t` is a task of level 2 above the rank `r`: a claim that is known over the cut at
`Rank.succ (Rank.succ r)`, against the empty ambient interface. -/
def isTask2 (r : I) (t : Val) : TProp I :=
  (tasks2 r).known (cut (Rank.succ (Rank.succ r))) ∅ t

/-- **The pair is the stratified knowledge of the theory.** Take the triangular validity
(`Lattice.tri`) whose first component is the validity of level 1 and whose second is the validity
of level 2 over the first component. By definition `(isTask r, isTask2 r)` is the pair
`(known A₁ V₁, known A₂ (V₂ (known A₁ V₁)))` of `Lattice.tri_consistent` at the generated classes
(level 1 closed first, level 2 taken at it), and it is consistent. -/
theorem isTask_tri_consistent :
    Lattice.Consistent (Lattice.tri ((tasks (Rank.succ r)).valid (cut (Rank.succ r)) ∅)
      fun K₁ => (tasksOver r K₁).valid (cut (Rank.succ (Rank.succ r))) ∅)
      (isTask r, isTask2 r) :=
  Lattice.tri_consistent generated_known generated_known

/-- The decoder of the development at level 2: the low cells hold tasks of level 1, the high
cells tasks of level 2. -/
abbrev taskDec2 (r : I) : Label I TBase TU → TProp I := dec (cellDec2 r (isTask r) (isTask2 r))

variable {N N₁ N₂ : Name → Prop} {l l₁ l₂ : Loc} {t : Val}

/-- A task of level 2 fits at `Rank.succ (Rank.succ r)`: it is stored at the rank `Rank.succ r`. -/
theorem fits_isTask2 : Fits (Rank.succ (Rank.succ r)) (isTask2 r t) :=
  (tasksOver_atLevel r (isTask r)).fits_known t

/-- **The low cell, at every level-2 knowledge**: at the rank `r` the decoder of level 2 holds a
value and the persistent claim that it is a task of level 1, whatever `G₂` is. -/
theorem cellDec2_isTask :
    cellDec2 r (isTask r) G₂ r (.cell l) ⊣⊢ iprop(∃ t, l ↦ t ∗ □ isTask r t) := by
  rw [cellDec2_of_le Rank.le_rfl]
  exact StoredTask.cellDec_isTask

/-- The cell of rank `Rank.succ r`, read by the knowledge `isTask2 r`, holds a value and the
persistent claim that it is a task of level 2: the floor disappears. -/
theorem cellDec_isTask2 :
    cellDec (isTask2 r) (Rank.succ r) (.cell l) ⊣⊢ iprop(∃ t, l ↦ t ∗ □ isTask2 r t) := by
  show iprop(∃ t, l ↦ t ∗ □ floor (Rank.succ (Rank.succ r)) (isTask2 r t)) ⊣⊢ _
  simp only [floor_of_fits fits_isTask2]
  exact .rfl

/-- **The high cell**, at the level-2 knowledge `isTask2 r`: at the rank `Rank.succ r` the
decoder of level 2 holds a value and the persistent claim that it is a task of level 2. -/
theorem cellDec2_isTask2 :
    cellDec2 r (isTask r) (isTask2 r) (Rank.succ r) (.cell l) ⊣⊢
      iprop(∃ t, l ↦ t ∗ □ isTask2 r t) := by
  rw [cellDec2_of_lt (Rank.lt_succ r)]
  exact cellDec_isTask2

/-- Below the cut at `Rank.succ r`, the decoder of level 2 agrees with the decoder of level 1, at
every level-2 knowledge. -/
theorem cellDec2_agree (G₂ : Val → TProp I) :
    ∀ s, s < Rank.succ r → ∀ u, cellDec (isTask r) s u ⊣⊢ cellDec2 r (isTask r) G₂ s u :=
  fun _ hs _ => by rw [cellDec2_of_le (Rank.lt_succ_iff.mp hs)]; exact .rfl

/-- The world of level 2 at any level-2 knowledge extends the world of level 1: a larger cut, at a
decoder that agrees below the smaller one. -/
theorem subWorld_level2 (G₂ : Val → TProp I) :
    SubWorld (cut (Rank.succ r)) (taskDec r) (cut (Rank.succ (Rank.succ r)))
      (dec (cellDec2 r (isTask r) G₂)) :=
  subWorld_cut_dec (Rank.le_succ _) (cellDec2_agree G₂)

/-! ## Exact across levels -/

/-- **A task of level 1 is a closed specification for level 2.** At every level-2 knowledge
`G₂`, with no hypothesis on it, against every interface and at all hypotheses, a task of level 1
is a weakest precondition for its call over the cut at `Rank.succ (Rank.succ r)`, at the decoder
of level 2. No licence and no quantification over the level-1 knowledge: `StoredTask.isTask_pwp`
moved to the larger cut, at a decoder that agrees below the smaller one. -/
theorem isTask_gwp2 {J : Iface (TProp I) (IName I) Exp Val}
    {r' g' : NSet (IName I) × Exp × (Val → TProp I) → TProp I} :
    isTask r t ⊢ gwp (cut (Rank.succ (Rank.succ r))) (dec (cellDec2 r (isTask r) G₂)) J r' g'
      (cut (Rank.succ (Rank.succ r))) hl(v(&t) #()) (fun _ => iprop(True)) :=
  StoredTask.isTask_pwp.trans <|
    (pwp_weaken_cut_dec (X := g') (Rank.le_succ _) (cellDec2_agree G₂) (Iface.empty_le J)
      (cut_mono (Rank.le_succ _))).trans (gwp_hyp_mono (fun _ => false_elim) fun _ => .rfl)

/-- **A task of level 1 is a task of level 2**, by introduction at level 2 (`Claims.known_intro`).
At every level-2 knowledge `G₂`, the validity of level 1 at `isTask r` (`Claims.known_consistent`)
is moved to the validity of level 2 at `G₂`: its step to the larger world (`wpPre_mono_world`),
and the judgment after the step, whose licence of level 1 is closed first
(`Claims.Consistent.pwp_close`), to the larger cut against the interface of `G₂`. -/
theorem isTask2_of_isTask : isTask r t ⊢ isTask2 r t := by
  refine (tasks2 r).known_intro fun G₂ _ => ?_
  have hW : ∀ (e : Exp) (Φ : Val → TProp I),
      pwp (cut (Rank.succ r)) (taskDec r) ((tasks (Rank.succ r)).iface ∅ (isTask r)) ⊥
        (cut (Rank.succ r)) e Φ ⊢
      pwp (cut (Rank.succ (Rank.succ r))) (dec (cellDec2 r (isTask r) G₂))
        ((tasks2 r).iface ∅ G₂) ⊥ (cut (Rank.succ (Rank.succ r))) e Φ := fun e Φ =>
    (Claims.known_consistent (A := tasks (Rank.succ r))
      (S := cut (Rank.succ r)) (J := ∅)).pwp_close.trans <|
      pwp_weaken (subWorld_level2 G₂) (Iface.empty_le _) (cut_mono (Rank.le_succ _))
  have h₁ : isTask r t ⊢ (tasks (Rank.succ r)).valid (cut (Rank.succ r)) ∅ (isTask r) t :=
    Claims.known_consistent t
  refine h₁.trans ?_
  unfold Claims.valid
  refine fupd_wpPre.trans (Entails.trans ?_ fupd_intro)
  exact wpPre_mono_world (subWorld_level2 G₂).fupd_le (cut_mono (Rank.le_succ _)) hW hW

/-! ## Opening, running and storing the two cells at level 2 -/

/-- The rank of the low cell is below the level 2. -/
theorem lt_level2 (r : I) : r < Rank.succ (Rank.succ r) :=
  Rank.lt_trans (Rank.lt_succ r) (Rank.lt_succ _)

/-- The accessor of the low cell at the decoder of level 2, at every level-2 knowledge: its body
is a value and a task of level 1. -/
theorem cellInv_acc_low {S E : NSet (IName I)} (hS : NSet.Subset (nspace r N) S)
    (hE : NSet.Subset (nspace r N) E) :
    cellInv N r l ⊢ fupd S (dec (cellDec2 r (isTask r) G₂)) E (NSet.diff E (nspace r N))
      iprop((∃ t, l ↦ t ∗ □ isTask r t) ∗ ((∃ t, l ↦ t ∗ □ isTask r t) -∗
        fupd S (dec (cellDec2 r (isTask r) G₂)) (NSet.diff E (nspace r N)) E emp)) :=
  (invU_acc (U := TU) (D := cellDec2 r (isTask r) G₂) (CellLabel.cell l) hS hE).trans <|
    fupd_mono (sep_mono cellDec2_isTask.1 (wand_mono_left cellDec2_isTask.2))

/-- The accessor of the high cell at the decoder of level 2, at every level-2 knowledge `G₂`: its
body is a value and the floor of a claim of `G₂`. -/
theorem cellInv_acc_high {S E : NSet (IName I)} (hS : NSet.Subset (nspace (Rank.succ r) N) S)
    (hE : NSet.Subset (nspace (Rank.succ r) N) E) :
    cellInv N (Rank.succ r) l ⊢
      fupd S (dec (cellDec2 r K₁ G₂)) E (NSet.diff E (nspace (Rank.succ r) N))
        iprop(cellDec G₂ (Rank.succ r) (.cell l) ∗ (cellDec G₂ (Rank.succ r) (.cell l) -∗
          fupd S (dec (cellDec2 r K₁ G₂)) (NSet.diff E (nspace (Rank.succ r) N)) E emp)) := by
  have h := invU_acc (U := TU) (D := cellDec2 r K₁ G₂) (CellLabel.cell l) hS hE
  rwa [cellDec2_of_lt (Rank.lt_succ r)] at h

/-- **Running the content of the low cell in a level-2 proof**, at every level-2 knowledge,
against every interface, at all hypotheses: the content is a task of level 1, which is a closed
specification at level 2 (`isTask_gwp2`). No licence is used. -/
theorem gwp_run_low {J : Iface (TProp I) (IName I) Exp Val}
    {r' g' : NSet (IName I) × Exp × (Val → TProp I) → TProp I} :
    cellInv N r l ⊢ gwp (cut (Rank.succ (Rank.succ r))) (dec (cellDec2 r (isTask r) G₂)) J r' g'
      (cut (Rank.succ (Rank.succ r))) hl((!#l) #()) (fun _ => iprop(True)) := by
  iintro #Hinv
  hl_bind
  imod cellInv_acc_low (G₂ := G₂) (nspace_subset_cut (lt_level2 r))
    (nspace_subset_cut (lt_level2 r)) $$ Hinv with ⟨⟨%t, Hl, #Ht⟩, Hclose⟩
  iapply gwp_load $$ Hl
  iintro Hl
  imod Hclose $$ [Hl]
  · iexists t
    isplitl [Hl]
    · iexact Hl
    · iexact Ht
  imodintro
  iapply isTask_gwp2
  iexact Ht

/-- **Running the content of the high cell**, at the decoder of level 2 at a knowledge `G₂` whose
claims are run against `J` at the hypotheses `r'`, `g'`: load the value `t` under the invariant,
keep the persistent floor of `G₂ t`, close the invariant, and run the claim. -/
theorem gwp_run_high_of {J : Iface (TProp I) (IName I) Exp Val}
    {r' g' : NSet (IName I) × Exp × (Val → TProp I) → TProp I}
    (hrun : ∀ t, G₂ t ⊢ gwp (cut (Rank.succ (Rank.succ r))) (dec (cellDec2 r K₁ G₂)) J r' g'
      (cut (Rank.succ (Rank.succ r))) hl(v(&t) #()) (fun _ => iprop(True))) :
    cellInv N (Rank.succ r) l ⊢ gwp (cut (Rank.succ (Rank.succ r))) (dec (cellDec2 r K₁ G₂)) J
      r' g' (cut (Rank.succ (Rank.succ r))) hl((!#l) #()) (fun _ => iprop(True)) := by
  iintro #Hinv
  hl_bind
  imod cellInv_acc_high (K₁ := K₁) (G₂ := G₂) (nspace_subset_cut (Rank.lt_succ _))
    (nspace_subset_cut (Rank.lt_succ _)) $$ Hinv with ⟨⟨%t, Hl, #Ht⟩, Hclose⟩
  iapply gwp_load $$ Hl
  iintro Hl
  imod Hclose $$ [Hl]
  · iexists t
    isplitl [Hl]
    · iexact Hl
    · iexact Ht
  imodintro
  iapply hrun
  iapply floor_elim
  iexact Ht

/-- **Running the content of the high cell by the licence**, at the decoder of level 2 at any
level-2 knowledge `G₂`, against any interface that contains "run a claim" at `G₂`, at all
hypotheses (`Claims.gwp_run_post`). All that is known of the claim read from the cell is that it
can be run. -/
theorem gwp_run_high {J : Iface (TProp I) (IName I) Exp Val}
    (hJ : ((tasks2 r).runSpec G₂).iface ≤ J)
    {r' g' : NSet (IName I) × Exp × (Val → TProp I) → TProp I} :
    cellInv N (Rank.succ r) l ⊢ gwp (cut (Rank.succ (Rank.succ r)))
      (dec (cellDec2 r (isTask r) G₂)) J r' g' (cut (Rank.succ (Rank.succ r))) hl((!#l) #())
      (fun _ => iprop(True)) :=
  gwp_run_high_of fun _ => (tasks2 r).gwp_run_post hJ (NSet.Subset.refl _) rfl

/-- **Use.** A task of level 2 is a closed weakest precondition for its call, at the decoder of
the development, at the level `Rank.succ (Rank.succ r)`. -/
theorem isTask2_pwp :
    isTask2 r t ⊢ pwp (cut (Rank.succ (Rank.succ r))) (taskDec2 r) ∅ ⊥
      (cut (Rank.succ (Rank.succ r))) hl(v(&t) #()) (fun _ => iprop(True)) :=
  Claims.known_pwp

/-- Running the content of the high cell at the decoder of the development, against the empty
interface: the content is a task of level 2 (`isTask2_pwp`). -/
theorem run_high_pwp :
    cellInv N (Rank.succ r) l ⊢ pwp (cut (Rank.succ (Rank.succ r))) (taskDec2 r) ∅ ⊥
      (cut (Rank.succ (Rank.succ r))) hl((!#l) #()) (fun _ => iprop(True)) :=
  gwp_run_high_of fun _ => isTask2_pwp

/-- **Storing a task of level 1 into the low cell** in a level-2 proof, at every level-2
knowledge, at all hypotheses. -/
theorem gwp_store_low {w : Val} {J : Iface (TProp I) (IName I) Exp Val}
    {r' g' : NSet (IName I) × Exp × (Val → TProp I) → TProp I} {Φ : Val → TProp I} :
    ⊢ cellInv N r l -∗ □ isTask r w -∗ Φ hl_val(#()) -∗
      gwp (cut (Rank.succ (Rank.succ r))) (dec (cellDec2 r (isTask r) G₂)) J r' g'
        (cut (Rank.succ (Rank.succ r))) hl(#l ← v(&w)) Φ := by
  iintro #Hinv #Hw HΦ
  imod cellInv_acc_low (G₂ := G₂) (nspace_subset_cut (lt_level2 r))
    (nspace_subset_cut (lt_level2 r)) $$ Hinv with ⟨⟨%t, Hl, -⟩, Hclose⟩
  iapply gwp_store $$ Hl
  iintro Hl
  imod Hclose $$ [Hl]
  · iexists w
    isplitl [Hl]
    · iexact Hl
    · iexact Hw
  imodintro
  iexact HΦ

/-- **Storing a task of level 2 into the high cell**, at the decoder of the development, at all
hypotheses. -/
theorem gwp_store_high {w : Val} {J : Iface (TProp I) (IName I) Exp Val}
    {r' g' : NSet (IName I) × Exp × (Val → TProp I) → TProp I} {Φ : Val → TProp I} :
    ⊢ cellInv N (Rank.succ r) l -∗ □ isTask2 r w -∗ Φ hl_val(#()) -∗
      gwp (cut (Rank.succ (Rank.succ r))) (taskDec2 r) J r' g' (cut (Rank.succ (Rank.succ r)))
        hl(#l ← v(&w)) Φ := by
  iintro #Hinv #Hw HΦ
  imod cellInv_acc_high (K₁ := isTask r) (G₂ := isTask2 r) (nspace_subset_cut (Rank.lt_succ _))
    (nspace_subset_cut (Rank.lt_succ _)) $$ Hinv with ⟨⟨%t, Hl, -⟩, Hclose⟩
  iapply gwp_store $$ Hl
  iintro Hl
  imod Hclose $$ [Hl]
  · iapply cellDec_isTask2.2
    iexists w
    isplitl [Hl]
    · iexact Hl
    · iexact Hw
  imodintro
  iexact HΦ

/-- Allocation of the invariant of the low cell holding a task of level 1, at the decoder of
level 2 at every level-2 knowledge. -/
theorem cellInv_alloc_low {w : Val} {E : NSet (IName I)} (hN : NSet.Infinite N) :
    iprop(l ↦ w ∗ □ isTask r w) ⊢
      fupd (cut (Rank.succ (Rank.succ r))) (dec (cellDec2 r (isTask r) G₂)) E E (cellInv N r l) :=
  (exists_intro (Ψ := fun t => iprop(l ↦ t ∗ □ isTask r t)) w).trans <|
    cellDec2_isTask.2.trans <| invU_alloc (U := TU) (D := cellDec2 r (isTask r) G₂)
      (CellLabel.cell l) hN (nspace_subset_cut (lt_level2 r))

/-- Allocation of the invariant of the high cell holding a task of level 2, at the decoder of the
development. -/
theorem cellInv_alloc_high {w : Val} {E : NSet (IName I)} (hN : NSet.Infinite N) :
    iprop(l ↦ w ∗ □ isTask2 r w) ⊢
      fupd (cut (Rank.succ (Rank.succ r))) (taskDec2 r) E E (cellInv N (Rank.succ r) l) :=
  (exists_intro (Ψ := fun t => iprop(l ↦ t ∗ □ isTask2 r t)) w).trans <|
    cellDec2_isTask2.2.trans <| invU_alloc (U := TU) (D := cellDec2 r (isTask r) (isTask2 r))
      (CellLabel.cell l) hN (nspace_subset_cut (Rank.lt_succ _))

/-! ## Three tasks of level 2 -/

/-- The task of level 2 that runs the content of the low cell `l₁`, then that of the high cell
`l₂`. -/
def runBothV (l₁ l₂ : Loc) : Val := hl_val(λ _, (!#l₁) #(); (!#l₂) #())

/-- The task that runs both cells, unfolded: the closure value a program builds for it. -/
theorem runBothV_def : runBothV l₁ l₂ = hl_val(λ _, (!#l₁) #(); (!#l₂) #()) := rfl

/-- **A task of level 2 that uses both levels**, from the handles of the two cells: after the
β-step it runs the content of the low cell, a task of level 1 used as a closed specification
(`gwp_run_low`), then the content of the high cell by the licence of the level-2 knowledge it is
proved against (`gwp_run_high`). The high cell may hold this task itself: a knot through the high
cell that also runs the low cell. -/
theorem runBoth_isTask2 :
    cellInv N₁ r l₁ ∗ cellInv N₂ (Rank.succ r) l₂ ⊢ isTask2 r (runBothV l₁ l₂) :=
  (tasks2 r).known_intro_pure_step (e' := hl((!#l₁) #(); (!#l₂) #()))
    (PureExec.one_step (hp := HeapLang.instPureExecBeta) trivial) fun G₂ _ => by
      iintro ⟨#H₁, #H₂⟩
      iapply gwp_seq
      iapply gwp_wand
      isplitl []
      · iapply gwp_run_low (G₂ := G₂)
        iexact H₁
      · iintro %_ -
        iapply gwp_run_high Iface.le_union_left
        iexact H₂

/-- `skip` is a task of level 2: a task of level 1 (`StoredTask.skip_isTask`), moved up by
`isTask2_of_isTask`. -/
theorem skip_isTask2 : ⊢ isTask2 r skipV :=
  StoredTask.skip_isTask.trans isTask2_of_isTask

/-- The task of level 2 that stores the knot of the low cell `l` into it. -/
def storeKnotV (l : Loc) : Val := hl_val(λ _, #l ← v(&(knotV l)))

/-- **A theorem of level 1 reused at level 2.** The task that stores the knot into the low cell is
a task of level 2, from the handle of the low cell: after the β-step it stores into the low cell
(`gwp_store_low`, at the level-2 knowledge it is proved against), and the claim that closes the
invariant is `StoredTask.knot_isTask`, used as it is, not proved again. -/
theorem storeKnot_isTask2 : cellInv N r l ⊢ isTask2 r (storeKnotV l) :=
  (tasks2 r).known_intro_pure_step (e' := hl(#l ← v(&(knotV l))))
    (PureExec.one_step (hp := HeapLang.instPureExecBeta) trivial) fun G₂ _ => by
      iintro #Hinv
      iapply gwp_store_low (G₂ := G₂) $$ Hinv
      · imodintro
        iapply StoredTask.knot_isTask
        iexact Hinv
      · itrivial

/-! ## A closed program: a knot through the high cell that runs the low one -/

/-- Allocate the low cell and the high cell, both holding `skip`; store the knot of the low cell
into the low cell and the task that runs both cells into the high cell; run the high cell. -/
def main2 : Exp :=
  hl(let l₁ := ref(v(&skipV)); let l₂ := ref(v(&skipV));
    l₁ ← (λ _, (!l₁) #()); l₂ ← (λ _, (!l₁) #(); (!l₂) #()); (!l₂) #())

/-- The program is safe, at the decoder of the development at level 2, at the level
`Rank.succ (Rank.succ r)`: allocate the low cell and its invariant at the rank `r` (from
`□ isTask r skipV`), the high cell and its invariant at the rank `Rank.succ r` (from
`□ isTask2 r skipV`); store the knot into the low cell (a task of level 1,
`StoredTask.knot_isTask`) and the task that runs both cells into the high cell
(`runBoth_isTask2`); run the high cell. -/
theorem main2_pwp (hN : NSet.Infinite N) :
    ⊢ pwp (cut (Rank.succ (Rank.succ r))) (taskDec2 r) ∅ ⊥ (cut (Rank.succ (Rank.succ r))) main2
      (fun _ => iprop(True)) := by
  unfold main2
  hl_bind
  iapply gwp_alloc
  iintro %l₁ Hl₁
  hl_pures
  imod cellInv_alloc_low (N := N) (r := r) (G₂ := isTask2 r) hN $$ [Hl₁] with #H₁
  · isplitl [Hl₁]
    · iexact Hl₁
    · imodintro
      iapply StoredTask.skip_isTask
  hl_bind
  iapply gwp_alloc
  iintro %l₂ Hl₂
  hl_pures
  imod cellInv_alloc_high (N := N) (r := r) hN $$ [Hl₂] with #H₂
  · isplitl [Hl₂]
    · iexact Hl₂
    · imodintro
      iapply skip_isTask2
  hl_bind
  rw [← StoredTask.knotV_def]
  iapply gwp_store_low $$ H₁
  · imodintro
    iapply StoredTask.knot_isTask
    iexact H₁
  hl_pures
  hl_bind
  rw [← runBothV_def]
  iapply gwp_store_high $$ H₂
  · imodintro
    iapply runBoth_isTask2
    isplitl []
    · iexact H₁
    · iexact H₂
  hl_pures
  iapply run_high_pwp
  iexact H₂

/-- The closed-world statement: from the empty heap, no thread of the program ever gets stuck
(`pwp_adequacy_heap` over the cut at `2`, with the low cell at the rank `0` and the high cell at
the rank `1`). -/
theorem main2_safe (es' : List Exp) (σ' : State)
    (hsteps : ([main2], (default : State)) -·->ₜₚ* (es', σ')) :
    ∀ e' ∈ es', NotStuck (e', σ') :=
  (pwp_adequacy_heap (S := cut (Rank.succ (Rank.succ (0 : Nat)))) (d := taskDec2 (I := Nat) 0)
    (φ := fun _ => True) (main2_pwp (N := fun _ => True) NSet.infinite_univ) es' σ' hsteps).1

end TwoLevels
end NoStepIndex

end
