import NoStepIndex.Program.WeakestPre
import NoStepIndex.Program.Heap
import Iris.HeapLang.Instances

/-! # HeapLang in the later-free program logic

The weakest preconditions of `Program/WeakestPre.lean` instantiated at Iris-Lean's HeapLang
(`Iris.HeapLang`: its syntax and notation `hl(...)`, its semantics, its evaluation contexts and
its `PureExec`/`Atomic` instances are reused as they are). The logic is generic: any `PROP` with
a registry (`Inv/Registry.lean`) and the heap interface `HeapG PROP Loc (Option Val)`
(`Program/Heap.lean`). HeapLang's heap is a finite map from locations to `Option Val` (`none`
for a freed cell); `heapOf` reads it as a function.

* `heapLangProgramG`: the state interpretation is `heapInterp (heapOf σ)`, the postcondition of
  forked threads is `True`. For adequacy, `cellState l v` is the state of one cell, and
  `erasedSteps_of_baseStep` turns a base step into an execution of the thread pool
  (`erasedStep_of_baseStep_reshape`: a base step of the first redex, in its evaluation context,
  is one step of the thread pool).
* Primitive laws, proved once for any pre-fixed point of the step functional (`wpPre_fp_*`) and
  stated for `gwp` (at any interface and all hypotheses, which they keep; a `pwp` goal unifies
  with them) and `twp`, in the form `⊢ P -∗ (Q -∗ Φ r) -∗ gwp S d J r g E e Φ` (precondition,
  continuation): `gwp_alloc`, `gwp_load`, `gwp_store`, `gwp_free`, `gwp_xchg`, `gwp_faa`,
  `gwp_cmpXchg_fail`, `gwp_cmpXchg_suc`, `gwp_fork`, and the `twp_*` counterparts. No law has a
  later: the points-to assertion is used as it is. The laws that only read the cell (`gwp_load`,
  `gwp_cmpXchg_fail` and their `twp_*` counterparts) take any fraction of it
  (`HeapG.pointsToFrac l q`); the others take the whole points-to assertion.
* A fork in an evaluation context after which the guarded hypothesis is usable at once
  (`gwp_fork_ctx`): the forked thread's configuration may be in the hypothesis instead of a
  weakest precondition. An implementation that forks client code (a thread it was handed) puts
  the thread into the linked family (`linked_intro`) this way; `gwp_fork` alone would need the
  thread as a weakest precondition with the linked family as its hypothesis. For `pwp`, with the
  context found by instance search: `pwp_fork_hyp_reshape`.
* Evaluation contexts by instance search: `Reshape e ctx r` splits `e` as `ctx r`, where `r` is
  the first subexpression to be evaluated that is not a value (HeapLang evaluates right to
  left). With it, `pwp_bind_reshape` focuses on `r` (the focused weakest precondition is at the
  empty hypothesis), `pwp_pure_reshape` takes a pure step of `r` given by a `PureExec` instance,
  inside the context (`gwp_pure_reshape`: after it the guarded hypothesis of `gwp` is usable at
  once), and `pwp_rec_reshape` β-reduces a call of
  a function given by name (a definition unfolding to a `rec` value); the same for `twp`. At any
  hypotheses, `gwp_bind_reshape` focuses on `r` with the hypotheses kept (bind is a closure of
  the judgment), and `gwp_rec_reshape` β-reduces, after which the guarded hypothesis is usable at
  once: so a recursive call under an evaluation context is closed by the coinduction hypothesis
  (`StoredCodeFloor.sumTo_spec`).
  `pureExec_binop` is a `PureExec` instance for binary operations whose result is computed
  (HeapLang's own has the result only as an output and is not found by instance search).
* For coinduction and induction (`pwp_coind_bot`, `twp_ind`): `wpPre_pure_step` (a pure step in
  the step functional) and `wpPre_pure_step_elim` (its converse), `wpPre_pure_reshape`.
* For parameterized coinduction (`pwp_pcoind`): `pwp_pure_step_coind`, `pwp_rec_reshape_coind`
  and `pwp_pure_reshape_coind`, which reach the coinduction hypothesis after the β-step of a
  recursive call or after any one-step pure step.
* `gwp_seq`, `pwp_seq` (and `twp_seq`): sequencing `e₁; e₂`, by binding the whole first
  expression (the sequence is a call of a closure, and `hl_bind` would focus inside `e₁`), at the
  hypotheses of the goal or with the first expression at `⊥`.
* Tactics (proof mode, for `pwp`, `gwp` and `twp` goals alike): `hl_pure` takes the next pure
  step and normalises the expression (substitution, arithmetic) with `hl_norm` (lemmas in
  `HeapLangSimp`); `hl_pures` repeats it; `hl_rec` β-reduces a call of a named function;
  `hl_bind` focuses on the next redex (the innermost one); `hl_value` finishes at a value. A `pwp`
  goal stays one (its redex focused at the empty hypothesis); a `gwp` goal keeps its hypotheses
  through `hl_bind`, and after a step its guarded hypothesis is usable at once. `hl_rec_release`
  is `hl_rec` after which the guarded hypothesis is usable at once (`gwp_rec_reshape`), also from
  a `pwp` goal. Each fails cleanly when it does not apply (`hl_strict`). `hl_pures_to_closure`
  is `hl_pures` that stops before a closure expression that is not applied at once
  (`hl_closure_guard`), where a table of closures registers the closure.

How to step through a program: `hl_pures` until the next redex is not pure (`hl_rec` first at a
call of a named function); then `hl_bind`, and apply the law of the redex
(`iapply gwp_load $$ Hl`, …), introducing what its continuation gives; at an atomic redex,
invariants are opened with `imod inv_acc …` before the law and closed in its continuation
(`Inv/Invariants.lean`); at a value, `hl_value`. Notation: `l ↦ v` for
`HeapG.pointsTo l (some v)`, `l ↦{q} v` for `HeapG.pointsToFrac l q (some v)` and `l ↦# n` for
`HeapG.pointsTo l (some (Val.lit n))`, scoped in `NoStepIndex.HeapLangNotation`. -/

namespace NoStepIndex
open Iris BI Iris.ProofMode Registry
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State ECtxItem BinOp UnOp BaseLit Binder)
open Iris.ProgramLogic.EctxLanguage (baseStep_of_primStep_of_baseStep_reducible
  primStep_reducible_of_baseStep_reducible)
open ToVal (ofVal)

/-! ## The state interpretation -/

/-- The heap of a HeapLang state, as a function from locations to optional contents. -/
def heapOf (σ : State) : Heap Loc (Option Val) := fun l => σ.get? l

/-- Writing one cell is `Heap.set`. -/
theorem heapOf_initHeap_one (σ : State) (l : Loc) (o : Option Val) :
    heapOf (σ.initHeap l 1 o) = (heapOf σ).set l (some o) := by
  funext l'
  rw [HeapLang.State.initHeap_singleton]
  simp only [heapOf, HeapLang.State.get?, Heap.set]
  rw [Std.LawfulPartialMap.get?_insert]
  by_cases h : l' = l
  · subst h; simp
  · simp [h, Ne.symm h]

/-- After writing one cell, the cell holds what was written. -/
theorem heapOf_initHeap_one_self (σ : State) (l : Loc) (o : Option Val) :
    heapOf (σ.initHeap l 1 o) l = some o := by
  rw [heapOf_initHeap_one, Heap.set_self]

/-- The state whose heap has the one cell `l`, holding `v` (the initial state of a run). -/
def cellState (l : Loc) (v : Val) : State := (default : State).initHeap l 1 (some v)

/-- The cell of `cellState l v` holds `v`. -/
theorem heapOf_cellState_self (l : Loc) (v : Val) : heapOf (cellState l v) l = some (some v) :=
  heapOf_initHeap_one_self _ _ _

/-- A base step of a thread alone is an execution of its thread pool: the thread takes the step
and the forked threads join the pool. (For a concrete execution to feed to adequacy.) -/
theorem erasedSteps_of_baseStep {e e' : Exp} {σ σ' : State} {obs : List HeapLang.Observation}
    {efs : List Exp} (h : HeapLang.BaseStep e σ obs e' σ' efs) :
    ([e], σ) -·->ₜₚ* (e' :: efs, σ') :=
  .tail .refl ⟨obs, Step.atomic (t₁ := []) (t₂ := []) (EctxLanguage.primStep_of_baseStep h)⟩

/-- An application of a literal to a value is stuck: it is not a value, and it takes no step (its
subexpressions are values, and the only base step of an application of values is the β-step of
a function). (For the end of a concrete execution fed to adequacy.) -/
theorem not_notStuck_app_lit {l : BaseLit} {v : Val} {σ : State} :
    ¬NotStuck (hl(v(#l) v(&v)), σ) := by
  rintro (h | ⟨obs, e', σ', efs, hstep⟩)
  · exact absurd h (by simp [ToVal.toVal])
  · have hsub : EctxLanguage.SubredexesAreValues hl(v(#l) v(&v)) :=
      EctxItemLanguage.subredexes_are_values fun Ki e' heq => by
        cases Ki <;> cases heq <;> rfl
    cases EctxLanguage.baseStep_of_primStep hstep hsub

section programG

variable {PROP : Type _} [BI PROP] [BIUpdate PROP] [HeapG PROP Loc (Option Val)]

/-- HeapLang's program interface: the state interpretation is the heap interpretation of the
heap, and forked threads have the postcondition `True`. -/
instance heapLangProgramG : ProgramG PROP State Val where
  stateInterp σ := HeapG.heapInterp (heapOf σ)
  forkPost _ := iprop(True)

/-- The state interpretation, unfolded. -/
theorem stateInterp_eq (σ : State) :
    stateInterp (PROP := PROP) σ = HeapG.heapInterp (heapOf σ) := rfl

end programG

/-! ### Points-to notation, scoped in `NoStepIndex.HeapLangNotation` -/

namespace HeapLangNotation

/-- `l ↦ v`: the cell `l` holds the value `v`. -/
scoped notation:50 l:50 " ↦ " v:50 => HeapG.pointsTo l (some v)
/-- `l ↦{q} v`: the fraction `q` of the cell `l`, which holds the value `v`. -/
scoped notation:50 l:50 " ↦{" q "} " v:50 => HeapG.pointsToFrac l q (some v)
/-- `l ↦# n`: the cell `l` holds the literal `n` (an integer, a boolean, a location, …). -/
scoped notation:50 l:50 " ↦# " n:50 => HeapG.pointsTo l (some (HeapLang.Val.lit n))

end HeapLangNotation

variable {PROP : Type _} [BI PROP] [BIAffine PROP] [BIUpdate PROP] {Nm K : Type _}
  [Registry PROP Nm K] [HeapG PROP Loc (Option Val)]
variable {S : NSet Nm} {d : K → PROP} {J : Iface PROP Nm Exp Val} {E : NSet Nm}
  {Φ : Val → PROP}

/-! ## Primitive laws for any pre-fixed point of the step functional -/

section fixedPoint

variable {W : NSet Nm × Exp × (Val → PROP) → PROP} (hW : ∀ a, wpPre S d W a ⊢ W a)
include hW

/-- Lifting an atomic step given as a HeapLang base step, for any fixed point of the step
functional: the masks are unchanged and the reduct must be a value. -/
theorem wpPre_fp_lift_atomic_base_step {e : Exp} (h : toVal e = none) :
    (∀ σ, stateInterp σ -∗ fupd S d E E iprop(⌜ProgramLogic.BaseStep.Reducible (e, σ)⌝ ∗
      ∀ obs e₂ σ₂ efs, ⌜HeapLang.BaseStep e σ obs e₂ σ₂ efs⌝ -∗
        fupd S d E E iprop(stateInterp σ₂ ∗ (∃ v, ⌜toVal e₂ = some v⌝ ∗ Φ v) ∗
          [∗list] ef ∈ efs, W (S, ef, forkPost)))) ⊢ W (E, e, Φ) := by
  iintro H
  iapply wpPre_fp_lift_atomic_step hW h
  iintro %σ HSI
  imod H $$ HSI with ⟨%hred, H⟩
  imodintro
  isplitr
  · ipureintro; exact primStep_reducible_of_baseStep_reducible hred
  iintro %obs %e₂ %σ₂ %efs %hstep
  iapply H
  ipureintro
  exact baseStep_of_primStep_of_baseStep_reducible hred hstep

/-- Load, for any fixed point, from any fraction of the cell. -/
theorem wpPre_fp_load {l : Loc} {q : Qp} {v : Val} :
    ⊢ HeapG.pointsToFrac l q (some v) -∗ (HeapG.pointsToFrac l q (some v) -∗ Φ v) -∗
      W (E, hl(!#l), Φ) := by
  iintro Hl HΦ
  iapply wpPre_fp_lift_atomic_base_step hW rfl
  iintro %σ HSI
  ihave %hl := HeapG.pointsToFrac_lookup $$ [HSI Hl]
  · isplitl [HSI]
    · iexact HSI
    · iexact Hl
  imodintro
  isplitr
  · ipureintro; exact ⟨[], _, _, _, HeapLang.BaseStep.loadS l v σ hl⟩
  iintro %obs %e₂ %σ₂ %efs %hstep
  cases hstep with
  | loadS _ v' _ hv' =>
  obtain rfl : v = v' := by
    simp only [heapOf] at hl
    simp_all [Option.pure_def, Option.bind_eq_bind]
  imodintro
  isplitl [HSI]
  · iexact HSI
  isplitl [Hl HΦ]
  · iexists v
    isplitr
    · ipureintro; rfl
    · iapply HΦ
      iexact Hl
  · iempintro

/-- Store, for any fixed point. -/
theorem wpPre_fp_store {l : Loc} {v w : Val} :
    ⊢ HeapG.pointsTo l (some v) -∗ (HeapG.pointsTo l (some w) -∗ Φ hl_val(#())) -∗
      W (E, hl(#l ← v(&w)), Φ) := by
  iintro Hl HΦ
  iapply wpPre_fp_lift_atomic_base_step hW rfl
  iintro %σ HSI
  ihave %hl := HeapG.pointsTo_lookup $$ [HSI Hl]
  · isplitl [HSI]
    · iexact HSI
    · iexact Hl
  imodintro
  isplitr
  · ipureintro; exact ⟨[], _, _, _, HeapLang.BaseStep.storeS l v w σ hl⟩
  iintro %obs %e₂ %σ₂ %efs %hstep
  cases hstep with
  | storeS _ _ _ _ _ =>
  imod HeapG.heap_update (some w) $$ [HSI Hl] with ⟨HSI, Hl⟩
  · isplitl [HSI]
    · iexact HSI
    · iexact Hl
  imodintro
  isplitl [HSI]
  · rw [stateInterp_eq, heapOf_initHeap_one]
    iexact HSI
  isplitl [Hl HΦ]
  · iexists _
    isplitr
    · ipureintro; rfl
    · iapply HΦ
      iexact Hl
  · iempintro

/-- Allocation of one cell (`ref v`, that is `allocN 1 v`), for any fixed point. -/
theorem wpPre_fp_alloc {v : Val} :
    ⊢ (∀ l : Loc, HeapG.pointsTo l (some v) -∗ Φ hl_val(#l)) -∗ W (E, hl(ref(v(&v))), Φ) := by
  iintro HΦ
  iapply wpPre_fp_lift_atomic_base_step hW rfl
  iintro %σ HSI
  imodintro
  isplitr
  · ipureintro; exact ⟨[], _, _, _, HeapLang.alloc_fresh v 1 σ (by decide)⟩
  iintro %obs %e₂ %σ₂ %efs %hstep
  cases hstep with
  | allocNS _ _ _ l _ hfree =>
  have hl : heapOf σ l = none := by
    simpa [heapOf] using hfree 0 (Int.le_refl 0) Int.zero_lt_one
  imod HeapG.heap_alloc (some v) hl $$ HSI with ⟨HSI, Hl⟩
  imodintro
  isplitl [HSI]
  · rw [stateInterp_eq, heapOf_initHeap_one]
    iexact HSI
  isplitl [Hl HΦ]
  · iexists _
    isplitr
    · ipureintro; rfl
    · iapply HΦ
      iexact Hl
  · iempintro

/-- Fork, for any fixed point: the forked thread runs at the mask `S`, with the
postcondition `True` (`forkPost`). -/
theorem wpPre_fp_fork {e : Exp} :
    ⊢ W (S, e, fun _ => iprop(True)) -∗ Φ hl_val(#()) -∗ W (E, hl(fork(&e)), Φ) := by
  iintro He HΦ
  iapply wpPre_fp_lift_atomic_base_step hW rfl
  iintro %σ HSI
  imodintro
  isplitr
  · ipureintro; exact ⟨[], _, _, _, HeapLang.BaseStep.forkS e σ⟩
  iintro %obs %e₂ %σ₂ %efs %hstep
  cases hstep with
  | forkS _ _ =>
  imodintro
  isplitl [HSI]
  · iexact HSI
  isplitl [HΦ]
  · iexists _
    isplitr
    · ipureintro; rfl
    · iexact HΦ
  · iapply BigSepL.bigSepL_singleton.2
    iexact He

/-- Free, for any fixed point: the cell stays allocated, holding `none`. -/
theorem wpPre_fp_free {l : Loc} {v : Val} :
    ⊢ HeapG.pointsTo l (some v) -∗ (HeapG.pointsTo l none -∗ Φ hl_val(#())) -∗
      W (E, hl(free(#l)), Φ) := by
  iintro Hl HΦ
  iapply wpPre_fp_lift_atomic_base_step hW rfl
  iintro %σ HSI
  ihave %hl := HeapG.pointsTo_lookup $$ [HSI Hl]
  · isplitl [HSI]
    · iexact HSI
    · iexact Hl
  imodintro
  isplitr
  · ipureintro; exact ⟨[], _, _, _, HeapLang.BaseStep.freeS l v σ hl⟩
  iintro %obs %e₂ %σ₂ %efs %hstep
  cases hstep with
  | freeS _ _ _ _ =>
  imod HeapG.heap_update none $$ [HSI Hl] with ⟨HSI, Hl⟩
  · isplitl [HSI]
    · iexact HSI
    · iexact Hl
  imodintro
  isplitl [HSI]
  · rw [stateInterp_eq, heapOf_initHeap_one]
    iexact HSI
  isplitl [Hl HΦ]
  · iexists _
    isplitr
    · ipureintro; rfl
    · iapply HΦ
      iexact Hl
  · iempintro

/-- Exchange, for any fixed point. -/
theorem wpPre_fp_xchg {l : Loc} {v w : Val} :
    ⊢ HeapG.pointsTo l (some v) -∗ (HeapG.pointsTo l (some w) -∗ Φ v) -∗
      W (E, hl(xchg(#l, v(&w))), Φ) := by
  iintro Hl HΦ
  iapply wpPre_fp_lift_atomic_base_step hW rfl
  iintro %σ HSI
  ihave %hl := HeapG.pointsTo_lookup $$ [HSI Hl]
  · isplitl [HSI]
    · iexact HSI
    · iexact Hl
  imodintro
  isplitr
  · ipureintro; exact ⟨[], _, _, _, HeapLang.BaseStep.xchgS l v w σ hl⟩
  iintro %obs %e₂ %σ₂ %efs %hstep
  cases hstep with
  | xchgS _ v' _ _ hv' =>
  obtain rfl : v = v' := by
    simp only [heapOf] at hl
    simp_all [Option.pure_def, Option.bind_eq_bind]
  imod HeapG.heap_update (some w) $$ [HSI Hl] with ⟨HSI, Hl⟩
  · isplitl [HSI]
    · iexact HSI
    · iexact Hl
  imodintro
  isplitl [HSI]
  · rw [stateInterp_eq, heapOf_initHeap_one]
    iexact HSI
  isplitl [Hl HΦ]
  · iexists _
    isplitr
    · ipureintro; rfl
    · iapply HΦ
      iexact Hl
  · iempintro

/-- Fetch-and-add, for any fixed point. -/
theorem wpPre_fp_faa {l : Loc} {i₁ i₂ : Int} :
    ⊢ HeapG.pointsTo l (some hl_val(#i₁)) -∗
      (HeapG.pointsTo l (some hl_val(#(i₁ + i₂))) -∗ Φ hl_val(#i₁)) -∗
      W (E, hl(faa(#l, #i₂)), Φ) := by
  iintro Hl HΦ
  iapply wpPre_fp_lift_atomic_base_step hW rfl
  iintro %σ HSI
  ihave %hl := HeapG.pointsTo_lookup $$ [HSI Hl]
  · isplitl [HSI]
    · iexact HSI
    · iexact Hl
  imodintro
  isplitr
  · ipureintro; exact ⟨[], _, _, _, HeapLang.BaseStep.faaS l i₁ i₂ σ hl⟩
  iintro %obs %e₂ %σ₂ %efs %hstep
  cases hstep with
  | faaS _ i₁' _ _ hi =>
  obtain rfl : i₁ = i₁' := by
    simp only [heapOf] at hl
    simp_all
  imod HeapG.heap_update (some hl_val(#(i₁ + i₂))) $$ [HSI Hl] with ⟨HSI, Hl⟩
  · isplitl [HSI]
    · iexact HSI
    · iexact Hl
  imodintro
  isplitl [HSI]
  · rw [stateInterp_eq, heapOf_initHeap_one]
    iexact HSI
  isplitl [Hl HΦ]
  · iexists _
    isplitr
    · ipureintro; rfl
    · iapply HΦ
      iexact Hl
  · iempintro

/-- A failing compare-exchange, for any fixed point, from any fraction of the cell (it only reads
it). -/
theorem wpPre_fp_cmpXchg_fail {l : Loc} {q : Qp} {v v₁ v₂ : Val} (hne : v ≠ v₁)
    (hsafe : v.compareSafe v₁) :
    ⊢ HeapG.pointsToFrac l q (some v) -∗
      (HeapG.pointsToFrac l q (some v) -∗ Φ hl_val((&v, #false))) -∗
      W (E, hl(cmpXchg(#l, v(&v₁), v(&v₂))), Φ) := by
  iintro Hl HΦ
  iapply wpPre_fp_lift_atomic_base_step hW rfl
  iintro %σ HSI
  ihave %hl := HeapG.pointsToFrac_lookup $$ [HSI Hl]
  · isplitl [HSI]
    · iexact HSI
    · iexact Hl
  imodintro
  isplitr
  · ipureintro
    exact ⟨[], _, _, _, HeapLang.BaseStep.cmpXchgS l v₁ v₂ v σ false hl hsafe (by simp [hne])⟩
  iintro %obs %e₂ %σ₂ %efs %hstep
  cases hstep with
  | cmpXchgS _ _ _ v' _ b hv' _ hb =>
  obtain rfl : v = v' := by
    simp only [heapOf] at hl
    simp_all [Option.pure_def, Option.bind_eq_bind]
  obtain rfl : b = false := by simpa [hne] using hb.symm
  imodintro
  isplitl [HSI]
  · simp only [Bool.false_eq_true, ↓reduceIte]
    iexact HSI
  isplitl [Hl HΦ]
  · iexists _
    isplitr
    · ipureintro; rfl
    · iapply HΦ
      iexact Hl
  · iempintro

/-- A succeeding compare-exchange, for any fixed point. -/
theorem wpPre_fp_cmpXchg_suc {l : Loc} {v v₁ v₂ : Val} (heq : v = v₁)
    (hsafe : v.compareSafe v₁) :
    ⊢ HeapG.pointsTo l (some v) -∗ (HeapG.pointsTo l (some v₂) -∗ Φ hl_val((&v, #true))) -∗
      W (E, hl(cmpXchg(#l, v(&v₁), v(&v₂))), Φ) := by
  iintro Hl HΦ
  iapply wpPre_fp_lift_atomic_base_step hW rfl
  iintro %σ HSI
  ihave %hl := HeapG.pointsTo_lookup $$ [HSI Hl]
  · isplitl [HSI]
    · iexact HSI
    · iexact Hl
  imodintro
  isplitr
  · ipureintro
    exact ⟨[], _, _, _, HeapLang.BaseStep.cmpXchgS l v₁ v₂ v σ true hl hsafe (by simp [heq])⟩
  iintro %obs %e₂ %σ₂ %efs %hstep
  cases hstep with
  | cmpXchgS _ _ _ v' _ b hv' _ hb =>
  obtain rfl : v = v' := by
    simp only [heapOf] at hl
    simp_all [Option.pure_def, Option.bind_eq_bind]
  obtain rfl : b = true := by simpa [heq] using hb.symm
  imod HeapG.heap_update (some v₂) $$ [HSI Hl] with ⟨HSI, Hl⟩
  · isplitl [HSI]
    · iexact HSI
    · iexact Hl
  imodintro
  isplitl [HSI]
  · simp only [↓reduceIte]
    rw [stateInterp_eq, heapOf_initHeap_one]
    iexact HSI
  isplitl [Hl HΦ]
  · iexists _
    isplitr
    · ipureintro; rfl
    · iapply HΦ
      iexact Hl
  · iempintro

end fixedPoint


/-! ## Primitive laws for `gwp`, at all hypotheses

Each law is the law of a pre-fixed point (`wpPre_fp_*`) at `gwp S d J r g` (`wpPre_gwp_fold`), so
it holds at any interface and at all hypotheses `r` and `g`, which it keeps; a `pwp` goal
(`r = ⊥`) unifies with it. -/

section gwpLaws

variable {r g X : NSet Nm × Exp × (Val → PROP) → PROP} {l : Loc} {v w v₁ v₂ : Val} {e : Exp}

/-- Allocation of one cell. -/
theorem gwp_alloc :
    ⊢ (∀ l : Loc, HeapG.pointsTo l (some v) -∗ Φ hl_val(#l)) -∗
      gwp S d J r g E hl(ref(v(&v))) Φ :=
  wpPre_fp_alloc (W := fun a => gwp S d J r g a.1 a.2.1 a.2.2) wpPre_gwp_fold

/-- Load, from any fraction of the cell. -/
theorem gwp_load {q : Qp} :
    ⊢ HeapG.pointsToFrac l q (some v) -∗ (HeapG.pointsToFrac l q (some v) -∗ Φ v) -∗
      gwp S d J r g E hl(!#l) Φ :=
  wpPre_fp_load (W := fun a => gwp S d J r g a.1 a.2.1 a.2.2) wpPre_gwp_fold

/-- Store. -/
theorem gwp_store :
    ⊢ HeapG.pointsTo l (some v) -∗ (HeapG.pointsTo l (some w) -∗ Φ hl_val(#())) -∗
      gwp S d J r g E hl(#l ← v(&w)) Φ :=
  wpPre_fp_store (W := fun a => gwp S d J r g a.1 a.2.1 a.2.2) wpPre_gwp_fold

/-- Free: the cell then holds `none`. -/
theorem gwp_free :
    ⊢ HeapG.pointsTo l (some v) -∗ (HeapG.pointsTo l none -∗ Φ hl_val(#())) -∗
      gwp S d J r g E hl(free(#l)) Φ :=
  wpPre_fp_free (W := fun a => gwp S d J r g a.1 a.2.1 a.2.2) wpPre_gwp_fold

/-- Exchange. -/
theorem gwp_xchg :
    ⊢ HeapG.pointsTo l (some v) -∗ (HeapG.pointsTo l (some w) -∗ Φ v) -∗
      gwp S d J r g E hl(xchg(#l, v(&w))) Φ :=
  wpPre_fp_xchg (W := fun a => gwp S d J r g a.1 a.2.1 a.2.2) wpPre_gwp_fold

/-- Fetch-and-add. -/
theorem gwp_faa {i₁ i₂ : Int} :
    ⊢ HeapG.pointsTo l (some hl_val(#i₁)) -∗
      (HeapG.pointsTo l (some hl_val(#(i₁ + i₂))) -∗ Φ hl_val(#i₁)) -∗
      gwp S d J r g E hl(faa(#l, #i₂)) Φ :=
  wpPre_fp_faa (W := fun a => gwp S d J r g a.1 a.2.1 a.2.2) wpPre_gwp_fold

/-- A failing compare-exchange, from any fraction of the cell (it only reads it). -/
theorem gwp_cmpXchg_fail {q : Qp} (hne : v ≠ v₁) (hsafe : v.compareSafe v₁) :
    ⊢ HeapG.pointsToFrac l q (some v) -∗
      (HeapG.pointsToFrac l q (some v) -∗ Φ hl_val((&v, #false))) -∗
      gwp S d J r g E hl(cmpXchg(#l, v(&v₁), v(&v₂))) Φ :=
  wpPre_fp_cmpXchg_fail (W := fun a => gwp S d J r g a.1 a.2.1 a.2.2) wpPre_gwp_fold hne hsafe

/-- A succeeding compare-exchange. -/
theorem gwp_cmpXchg_suc (heq : v = v₁) (hsafe : v.compareSafe v₁) :
    ⊢ HeapG.pointsTo l (some v) -∗ (HeapG.pointsTo l (some v₂) -∗ Φ hl_val((&v, #true))) -∗
      gwp S d J r g E hl(cmpXchg(#l, v(&v₁), v(&v₂))) Φ :=
  wpPre_fp_cmpXchg_suc (W := fun a => gwp S d J r g a.1 a.2.1 a.2.2) wpPre_gwp_fold heq hsafe

/-- Fork: the forked thread's weakest precondition is at the mask `S`, the whole domain, at the
hypotheses of the forking thread. -/
theorem gwp_fork :
    ⊢ gwp S d J r g S e (fun _ => iprop(True)) -∗ Φ hl_val(#()) -∗
      gwp S d J r g E hl(fork(&e)) Φ :=
  wpPre_fp_fork (W := fun a => gwp S d J r g a.1 a.2.1 a.2.2) wpPre_gwp_fold

/-- `gwp_alloc` at the hypothesis `⊥` usable at once, under its former name: kept for
`Examples/TaskQueueLock.lean`, to be removed when it uses `gwp_alloc`. -/
theorem pwp_alloc :
    ⊢ (∀ l : Loc, HeapG.pointsTo l (some v) -∗ Φ hl_val(#l)) -∗
      pwp S d J X E hl(ref(v(&v))) Φ := gwp_alloc

/-- `gwp_load` at the hypothesis `⊥` usable at once, under its former name: kept for
`Examples/TaskQueueLock.lean`, to be removed when it uses `gwp_load`. -/
theorem pwp_load {q : Qp} :
    ⊢ HeapG.pointsToFrac l q (some v) -∗ (HeapG.pointsToFrac l q (some v) -∗ Φ v) -∗
      pwp S d J X E hl(!#l) Φ := gwp_load

/-- `gwp_xchg` at the hypothesis `⊥` usable at once, under its former name: kept for
`Examples/ContinuationInvariant.lean`, to be removed when it uses `gwp_xchg`. -/
theorem pwp_xchg :
    ⊢ HeapG.pointsTo l (some v) -∗ (HeapG.pointsTo l (some w) -∗ Φ v) -∗
      pwp S d J X E hl(xchg(#l, v(&w))) Φ := gwp_xchg

/-- `gwp_fork` at the hypothesis `⊥` usable at once, under its former name: kept for
`Examples/ContinuationInvariant.lean`, to be removed when it uses `gwp_fork`. -/
theorem pwp_fork :
    ⊢ pwp S d J X S e (fun _ => iprop(True)) -∗ Φ hl_val(#()) -∗
      pwp S d J X E hl(fork(&e)) Φ := gwp_fork

/-- Fork in an evaluation context `ctx`, after which the guarded hypothesis `g` is usable at once:
the forked thread's weakest precondition is at the mask `S` and at the hypothesis `g` usable at
once, and so is the context's, continuing with `#()`. An implementation that forks client code (a
thread it was handed) puts the thread into the linked family (`linked_intro`) this way: the
forked thread's configuration in `g` is in `gwp S d J g g` (`gwp_base`). Under a context, `gwp_bind`
keeps the hypotheses of the fork (`pwp_bind` would put it at `⊥`); this rule takes the fork in
place, so that the context too continues with `g` usable at once. -/
theorem gwp_fork_ctx (ctx : Exp → Exp) [hctx : Context ctx] :
    ⊢ gwp S d J g g S e (fun _ => iprop(True)) -∗ gwp S d J g g E (ctx hl_val(#())) Φ -∗
      gwp S d J r g E (ctx hl(fork(&e))) Φ := by
  have hf : toVal hl(fork(&e)) = none := rfl
  iintro He Hk
  iapply wpPre_gwp
  rw [wpPre_of_toVal_none (hctx.toVal_eq_none_fill hf)]
  iintro %σ HSI
  imod fupd_mask_subseteq (S := S) (d := d) (NSet.empty_subset E) with Hclose
  imodintro
  isplitr
  · ipureintro
    exact Context.reducible_fill ctx
      (primStep_reducible_of_baseStep_reducible ⟨[], _, _, _, HeapLang.BaseStep.forkS e σ⟩)
  iintro %obs %e₂ %σ₂ %efs %hstep
  obtain ⟨e₂', rfl, hstep'⟩ := Context.primStep_fill_inv hf hstep
  cases baseStep_of_primStep_of_baseStep_reducible
    ⟨[], _, _, _, HeapLang.BaseStep.forkS e σ⟩ hstep' with
  | forkS _ _ =>
  imod Hclose
  imodintro
  isplitl [HSI]
  · iexact HSI
  isplitl [Hk]
  · iexact Hk
  · iapply BigSepL.bigSepL_singleton.2
    iexact He

end gwpLaws

/-! ## Primitive laws for `twp` -/

section twp

variable {l : Loc} {v w v₁ v₂ : Val} {e : Exp}

/-- Allocation of one cell, for `twp`. -/
theorem twp_alloc :
    ⊢ (∀ l : Loc, HeapG.pointsTo l (some v) -∗ Φ hl_val(#l)) -∗
      twp S d E hl(ref(v(&v))) Φ :=
  wpPre_fp_alloc (fun _ => (lfp_unfold wpPre_mono _).2)

/-- Load, for `twp`, from any fraction of the cell. -/
theorem twp_load {q : Qp} :
    ⊢ HeapG.pointsToFrac l q (some v) -∗ (HeapG.pointsToFrac l q (some v) -∗ Φ v) -∗
      twp S d E hl(!#l) Φ :=
  wpPre_fp_load (fun _ => (lfp_unfold wpPre_mono _).2)

/-- Store, for `twp`. -/
theorem twp_store :
    ⊢ HeapG.pointsTo l (some v) -∗ (HeapG.pointsTo l (some w) -∗ Φ hl_val(#())) -∗
      twp S d E hl(#l ← v(&w)) Φ :=
  wpPre_fp_store (fun _ => (lfp_unfold wpPre_mono _).2)

/-- Free, for `twp`. -/
theorem twp_free :
    ⊢ HeapG.pointsTo l (some v) -∗ (HeapG.pointsTo l none -∗ Φ hl_val(#())) -∗
      twp S d E hl(free(#l)) Φ :=
  wpPre_fp_free (fun _ => (lfp_unfold wpPre_mono _).2)

/-- Exchange, for `twp`. -/
theorem twp_xchg :
    ⊢ HeapG.pointsTo l (some v) -∗ (HeapG.pointsTo l (some w) -∗ Φ v) -∗
      twp S d E hl(xchg(#l, v(&w))) Φ :=
  wpPre_fp_xchg (fun _ => (lfp_unfold wpPre_mono _).2)

/-- Fetch-and-add, for `twp`. -/
theorem twp_faa {i₁ i₂ : Int} :
    ⊢ HeapG.pointsTo l (some hl_val(#i₁)) -∗
      (HeapG.pointsTo l (some hl_val(#(i₁ + i₂))) -∗ Φ hl_val(#i₁)) -∗
      twp S d E hl(faa(#l, #i₂)) Φ :=
  wpPre_fp_faa (fun _ => (lfp_unfold wpPre_mono _).2)

/-- A failing compare-exchange, for `twp`, from any fraction of the cell (it only reads it). -/
theorem twp_cmpXchg_fail {q : Qp} (hne : v ≠ v₁) (hsafe : v.compareSafe v₁) :
    ⊢ HeapG.pointsToFrac l q (some v) -∗
      (HeapG.pointsToFrac l q (some v) -∗ Φ hl_val((&v, #false))) -∗
      twp S d E hl(cmpXchg(#l, v(&v₁), v(&v₂))) Φ :=
  wpPre_fp_cmpXchg_fail (fun _ => (lfp_unfold wpPre_mono _).2) hne hsafe

/-- A succeeding compare-exchange, for `twp`. -/
theorem twp_cmpXchg_suc (heq : v = v₁) (hsafe : v.compareSafe v₁) :
    ⊢ HeapG.pointsTo l (some v) -∗ (HeapG.pointsTo l (some v₂) -∗ Φ hl_val((&v, #true))) -∗
      twp S d E hl(cmpXchg(#l, v(&v₁), v(&v₂))) Φ :=
  wpPre_fp_cmpXchg_suc (fun _ => (lfp_unfold wpPre_mono _).2) heq hsafe

/-- Fork, for `twp`: the forked thread's total weakest precondition is at the mask `S`. -/
theorem twp_fork :
    ⊢ twp S d S e (fun _ => iprop(True)) -∗ Φ hl_val(#()) -∗ twp S d E hl(fork(&e)) Φ :=
  wpPre_fp_fork (fun _ => (lfp_unfold wpPre_mono _).2)

end twp

/-! ## Evaluation contexts by instance search -/

/-- `e` is `ctx r` for an evaluation context `ctx`, where `r` is the first subexpression of `e`
to be evaluated that is not a value (the whole of `e` if every subexpression in evaluation
position is a value). Found by instance search, following HeapLang's evaluation contexts
(right to left); the contexts of `resolve`'s first argument are not followed. -/
class Reshape (e : Exp) (ctx : outParam (Exp → Exp)) (r : outParam Exp) : Prop where
  context : Context ctx
  fill_eq : ctx r = e

/-- Extend a decomposition by one evaluation-context item. -/
theorem Reshape.item {Ki : ECtxItem} {e r : Exp} {ctx : Exp → Exp} (h : Reshape e ctx r) :
    Reshape (ECtxItem.fill Ki e) (fun x => ECtxItem.fill Ki (ctx x)) r :=
  ⟨context_comp (EctxLanguage.instContextFill [Ki]) h.context, by rw [h.fill_eq]⟩

/-- The trivial decomposition: the empty context. -/
theorem Reshape.base {e : Exp} : Reshape e (fun x => x) e := ⟨instContext_id, rfl⟩

namespace Reshape

variable {e r e₀ e₁ e₂ : Exp} {ctx : Exp → Exp} {v v₁ : Val} {op : BinOp} {uop : UnOp}

/-! The congruences, one per evaluation-context item: the recursive search fails exactly at a
value, so the first argument in evaluation order that is not a value is entered. -/

instance appR [h : Reshape e ctx r] :
    Reshape (Exp.app e₁ e) (fun x => Exp.app e₁ (ctx x)) r := h.item (Ki := .appR e₁)
instance appL [h : Reshape e ctx r] :
    Reshape (Exp.app e (ofVal v)) (fun x => Exp.app (ctx x) (ofVal v)) r :=
  h.item (Ki := .appL v)
instance unOp [h : Reshape e ctx r] :
    Reshape (Exp.unop uop e) (fun x => Exp.unop uop (ctx x)) r := h.item (Ki := .unOp uop)
instance binOpR [h : Reshape e ctx r] :
    Reshape (Exp.binop op e₁ e) (fun x => Exp.binop op e₁ (ctx x)) r :=
  h.item (Ki := .binOpR op e₁)
instance binOpL [h : Reshape e ctx r] :
    Reshape (Exp.binop op e (ofVal v)) (fun x => Exp.binop op (ctx x) (ofVal v)) r :=
  h.item (Ki := .binOpL op v)
instance if_ [h : Reshape e ctx r] :
    Reshape (Exp.if e e₁ e₂) (fun x => Exp.if (ctx x) e₁ e₂) r := h.item (Ki := .if e₁ e₂)
instance pairR [h : Reshape e ctx r] :
    Reshape (Exp.pair e₁ e) (fun x => Exp.pair e₁ (ctx x)) r := h.item (Ki := .pairR e₁)
instance pairL [h : Reshape e ctx r] :
    Reshape (Exp.pair e (ofVal v)) (fun x => Exp.pair (ctx x) (ofVal v)) r :=
  h.item (Ki := .pairL v)
instance fst [h : Reshape e ctx r] : Reshape (Exp.fst e) (fun x => Exp.fst (ctx x)) r :=
  h.item (Ki := .fst)
instance snd [h : Reshape e ctx r] : Reshape (Exp.snd e) (fun x => Exp.snd (ctx x)) r :=
  h.item (Ki := .snd)
instance injL [h : Reshape e ctx r] : Reshape (Exp.injL e) (fun x => Exp.injL (ctx x)) r :=
  h.item (Ki := .injL)
instance injR [h : Reshape e ctx r] : Reshape (Exp.injR e) (fun x => Exp.injR (ctx x)) r :=
  h.item (Ki := .injR)
instance case [h : Reshape e ctx r] :
    Reshape (Exp.case e e₁ e₂) (fun x => Exp.case (ctx x) e₁ e₂) r := h.item (Ki := .case e₁ e₂)
instance allocNR [h : Reshape e ctx r] :
    Reshape (Exp.allocN e₁ e) (fun x => Exp.allocN e₁ (ctx x)) r := h.item (Ki := .allocNR e₁)
instance allocNL [h : Reshape e ctx r] :
    Reshape (Exp.allocN e (ofVal v)) (fun x => Exp.allocN (ctx x) (ofVal v)) r :=
  h.item (Ki := .allocNL v)
instance free [h : Reshape e ctx r] : Reshape (Exp.free e) (fun x => Exp.free (ctx x)) r :=
  h.item (Ki := .free)
instance load [h : Reshape e ctx r] : Reshape (Exp.load e) (fun x => Exp.load (ctx x)) r :=
  h.item (Ki := .load)
instance storeR [h : Reshape e ctx r] :
    Reshape (Exp.store e₁ e) (fun x => Exp.store e₁ (ctx x)) r := h.item (Ki := .storeR e₁)
instance storeL [h : Reshape e ctx r] :
    Reshape (Exp.store e (ofVal v)) (fun x => Exp.store (ctx x) (ofVal v)) r :=
  h.item (Ki := .storeL v)
instance xchgR [h : Reshape e ctx r] :
    Reshape (Exp.xchg e₁ e) (fun x => Exp.xchg e₁ (ctx x)) r := h.item (Ki := .xchgR e₁)
instance xchgL [h : Reshape e ctx r] :
    Reshape (Exp.xchg e (ofVal v)) (fun x => Exp.xchg (ctx x) (ofVal v)) r :=
  h.item (Ki := .xchgL v)
instance cmpXchgR [h : Reshape e ctx r] :
    Reshape (Exp.cmpXchg e₀ e₁ e) (fun x => Exp.cmpXchg e₀ e₁ (ctx x)) r :=
  h.item (Ki := .cmpXchgR e₀ e₁)
instance cmpXchgM [h : Reshape e ctx r] :
    Reshape (Exp.cmpXchg e₀ e (ofVal v)) (fun x => Exp.cmpXchg e₀ (ctx x) (ofVal v)) r :=
  h.item (Ki := .cmpXchgM e₀ v)
instance cmpXchgL [h : Reshape e ctx r] :
    Reshape (Exp.cmpXchg e (ofVal v₁) (ofVal v))
      (fun x => Exp.cmpXchg (ctx x) (ofVal v₁) (ofVal v)) r :=
  h.item (Ki := .cmpXchgL v₁ v)
instance faaR [h : Reshape e ctx r] :
    Reshape (Exp.faa e₁ e) (fun x => Exp.faa e₁ (ctx x)) r := h.item (Ki := .faaR e₁)
instance faaL [h : Reshape e ctx r] :
    Reshape (Exp.faa e (ofVal v)) (fun x => Exp.faa (ctx x) (ofVal v)) r :=
  h.item (Ki := .faaL v)
instance resolveR [h : Reshape e ctx r] :
    Reshape (Exp.resolve e₀ e₁ e) (fun x => Exp.resolve e₀ e₁ (ctx x)) r :=
  h.item (Ki := .resolveR e₀ e₁)
instance resolveM [h : Reshape e ctx r] :
    Reshape (Exp.resolve e₀ e (ofVal v)) (fun x => Exp.resolve e₀ (ctx x) (ofVal v)) r :=
  h.item (Ki := .resolveM e₀ v)

/-! The base cases, at low priority: every expression that is not a value is its own redex
when no congruence applies. There is none for values, which stops the congruences. -/

instance (priority := low) baseVar {x : String} : Reshape (Exp.var x) (fun x => x) (Exp.var x) :=
  base
instance (priority := low) baseRec {f x : Binder} :
    Reshape (Exp.rec_ f x e) (fun x => x) (Exp.rec_ f x e) := base
instance (priority := low) baseApp : Reshape (Exp.app e₁ e₂) (fun x => x) (Exp.app e₁ e₂) := base
instance (priority := low) baseUnop : Reshape (Exp.unop uop e) (fun x => x) (Exp.unop uop e) :=
  base
instance (priority := low) baseBinop :
    Reshape (Exp.binop op e₁ e₂) (fun x => x) (Exp.binop op e₁ e₂) := base
instance (priority := low) baseIf : Reshape (Exp.if e₀ e₁ e₂) (fun x => x) (Exp.if e₀ e₁ e₂) :=
  base
instance (priority := low) basePair : Reshape (Exp.pair e₁ e₂) (fun x => x) (Exp.pair e₁ e₂) :=
  base
instance (priority := low) baseFst : Reshape (Exp.fst e) (fun x => x) (Exp.fst e) := base
instance (priority := low) baseSnd : Reshape (Exp.snd e) (fun x => x) (Exp.snd e) := base
instance (priority := low) baseInjL : Reshape (Exp.injL e) (fun x => x) (Exp.injL e) := base
instance (priority := low) baseInjR : Reshape (Exp.injR e) (fun x => x) (Exp.injR e) := base
instance (priority := low) baseCase :
    Reshape (Exp.case e₀ e₁ e₂) (fun x => x) (Exp.case e₀ e₁ e₂) := base
instance (priority := low) baseAllocN :
    Reshape (Exp.allocN e₁ e₂) (fun x => x) (Exp.allocN e₁ e₂) := base
instance (priority := low) baseFree : Reshape (Exp.free e) (fun x => x) (Exp.free e) := base
instance (priority := low) baseLoad : Reshape (Exp.load e) (fun x => x) (Exp.load e) := base
instance (priority := low) baseStore :
    Reshape (Exp.store e₁ e₂) (fun x => x) (Exp.store e₁ e₂) := base
instance (priority := low) baseCmpXchg :
    Reshape (Exp.cmpXchg e₀ e₁ e₂) (fun x => x) (Exp.cmpXchg e₀ e₁ e₂) := base
instance (priority := low) baseXchg : Reshape (Exp.xchg e₁ e₂) (fun x => x) (Exp.xchg e₁ e₂) :=
  base
instance (priority := low) baseFaa : Reshape (Exp.faa e₁ e₂) (fun x => x) (Exp.faa e₁ e₂) :=
  base
instance (priority := low) baseFork : Reshape (Exp.fork e) (fun x => x) (Exp.fork e) := base
instance (priority := low) baseNewProph : Reshape Exp.newProph (fun x => x) Exp.newProph := base
instance (priority := low) baseResolve :
    Reshape (Exp.resolve e₀ e₁ e₂) (fun x => x) (Exp.resolve e₀ e₁ e₂) := base

end Reshape

/-- A base step of the first redex `r` of `e` (found by `Reshape`, as for `hl_bind`), inside its
evaluation context, is a step of the thread pool `[e]`, which the forked threads join. (For a
concrete execution to feed to adequacy, one step at a time.) -/
theorem erasedStep_of_baseStep_reshape {e r r' : Exp} {ctx : Exp → Exp} [h : Reshape e ctx r]
    {σ σ' : State} {obs : List HeapLang.Observation} {efs : List Exp}
    (hs : HeapLang.BaseStep r σ obs r' σ' efs) : ([e], σ) -·->ₜₚ (ctx r' :: efs, σ') := by
  have := h.context
  rw [← h.fill_eq]
  exact ⟨obs, Step.atomic (t₁ := []) (t₂ := [])
    (Context.primStep_fill (EctxLanguage.primStep_of_baseStep hs))⟩

/-- An execution of one thread extended by a base step of the first redex of its last
expression, in its evaluation context, that forks no thread. (For a concrete execution of several
steps: start from `.refl` and add one step at a time.) -/
theorem erasedSteps_tail_baseStep_reshape {e₀ e r r' : Exp} {ctx : Exp → Exp} [Reshape e ctx r]
    {σ₀ σ σ' : State} {obs : List HeapLang.Observation} (h : ([e₀], σ₀) -·->ₜₚ* ([e], σ))
    (hs : HeapLang.BaseStep r σ obs r' σ' []) : ([e₀], σ₀) -·->ₜₚ* ([ctx r'], σ') :=
  .tail h (erasedStep_of_baseStep_reshape hs)

set_option synthInstance.checkSynthOrder false in
/-- A binary operation as a pure step whose result is computed (HeapLang's own instance leaves
the result as an unconstrained output, which instance search cannot return). -/
instance (priority := high) pureExec_binop {op : BinOp} {v₁ v₂ : Val} :
    PureExec ((BinOp.eval op v₁ v₂).isSome) 1 (Exp.binop op (ofVal v₁) (ofVal v₂))
      (ofVal ((BinOp.eval op v₁ v₂).getD v₁)) where
  pureExec h := by
    obtain ⟨v', hv'⟩ := Option.isSome_iff_exists.1 h
    have := (HeapLang.instPureExecBinOp (op := op) (v1 := v₁) (v2 := v₂) (v' := v')).pureExec hv'
    simpa [hv'] using this

section reshape

variable {e r r' : Exp} {ctx : Exp → Exp} {φ : Prop} {n : Nat}

/-- A pure step of the first redex of `e`, given by a `PureExec` instance, in its context, for any
pre-fixed point of the step functional (`wpPre_fp_pure_steps`): for `twp` (`twp_pure_reshape`),
and for `gwp S d J r g` at the same hypotheses (`gwp_seq`). -/
theorem wpPre_fp_pure_reshape {W : NSet Nm × Exp × (Val → PROP) → PROP}
    (hW : ∀ a, wpPre S d W a ⊢ W a) [h : Reshape e ctx r] [hp : PureExec φ n r r'] (hφ : φ) :
    W (E, ctx r', Φ) ⊢ W (E, e, Φ) := by
  have := h.context
  rw [← h.fill_eq]
  exact wpPre_fp_pure_steps hW ((Language.pureExec_fill ctx hp).pureExec hφ)

/-- Bind at the first redex of `e`, for `twp`. -/
theorem twp_bind_reshape [h : Reshape e ctx r] :
    twp S d E r (fun v => twp S d E (ctx (ofVal v)) Φ) ⊢ twp S d E e Φ := by
  have := h.context
  rw [← h.fill_eq]
  exact twp_bind ctx

/-- A pure step of the first redex of `e`, in its context, for `twp`. -/
theorem twp_pure_reshape [h : Reshape e ctx r] [hp : PureExec φ n r r'] (hφ : φ) :
    twp S d E (ctx r') Φ ⊢ twp S d E e Φ :=
  wpPre_fp_pure_reshape (fun _ => (lfp_unfold wpPre_mono _).2) hφ

/-- β-reduction of a named function at the first redex of `e`, for `twp`. -/
theorem twp_rec_reshape {fv v : Val} {f x : Binder} {body : Exp}
    [h : Reshape e ctx (Exp.app (ofVal fv) (ofVal v))] (hf : fv = .rec_ f x body) :
    twp S d E (ctx ((body.subst f fv).subst x v)) Φ ⊢ twp S d E e Φ := by
  subst hf
  exact twp_pure_reshape (hp := HeapLang.instPureExecBeta) trivial

end reshape

/-! ## One pure step of the step functional, for coinduction and induction

In a proof by coinduction (`pwp_coind_bot`) the candidate `X` must be shown to be a post-fixed
point: `X a ⊢ wpStep S d J X a`, and a step of the program is one (`wpPre_wpStep`). The step
functional takes exactly one step; `wpPre_pure_step` takes it when it is pure. Dually, in a
proof by induction (`twp_ind`), `wpPre_pure_step_elim` runs one pure step of the step
functional. -/

section stepFunctional

variable {X : NSet Nm × Exp × (Val → PROP) → PROP} {e e₁ e₂ r r' : Exp} {ctx : Exp → Exp}
  {φ : Prop}

/-- A pure step into the family `X` is in the step functional applied to `X`. -/
theorem wpPre_pure_step (hpure : e₁ -ᵖ-> e₂) : X (E, e₂, Φ) ⊢ wpPre S d X (E, e₁, Φ) := by
  rw [wpPre_of_toVal_none
    (toVal_none_of_reducible (reducible_of_reducibleNoObs (hpure.safe default)))]
  iintro H %σ HSI
  imod fupd_mask_subseteq (S := S) (d := d) (NSet.empty_subset E) with Hclose
  imodintro
  isplitr
  · ipureintro; exact reducible_of_reducibleNoObs (hpure.safe σ)
  iintro %obs %e₂' %σ₂ %efs %hstep
  obtain ⟨-, rfl, rfl, rfl⟩ := hpure.deterministic hstep
  imod Hclose
  imodintro
  isplitl [HSI]
  · iexact HSI
  isplitl [H]
  · iexact H
  · iempintro

/-- One pure step of the step functional: from any state, it gives the family `X` at the
reduct. -/
theorem wpPre_pure_step_elim (hpure : e₁ -ᵖ-> e₂) :
    wpPre S d X (E, e₁, Φ) ⊢
      ∀ σ, stateInterp σ -∗ fupd S d E E iprop(stateInterp σ ∗ X (E, e₂, Φ)) := by
  rw [wpPre_of_toVal_none
    (toVal_none_of_reducible (reducible_of_reducibleNoObs (hpure.safe default)))]
  iintro H %σ HSI
  obtain ⟨e₂', σ₂, efs, hstep⟩ := hpure.safe σ
  obtain ⟨-, rfl, rfl, rfl⟩ := hpure.deterministic hstep
  imod H $$ HSI with ⟨-, H⟩
  imod H $$ %(([] : List HeapLang.Observation)) %e₂ %σ %(([] : List Exp)) %hstep
    with ⟨HSI, HX, -⟩
  imodintro
  isplitl [HSI]
  · iexact HSI
  · iexact HX

/-- The single step of a one-step `PureExec` instance. -/
theorem PureExec.one_step [hp : PureExec φ 1 e₁ e₂] (hφ : φ) : e₁ -ᵖ-> e₂ := by
  have h := hp.pureExec hφ
  cases h with
  | tail _ h₁ h₂ => cases h₁; exact h₂

/-- `wpPre_pure_step` at the first redex of `e`, for a one-step `PureExec` instance. -/
theorem wpPre_pure_reshape [h : Reshape e ctx r] [hp : PureExec φ 1 r r'] (hφ : φ) :
    X (E, ctx r', Φ) ⊢ wpPre S d X (E, e, Φ) := by
  have := h.context
  rw [← h.fill_eq]
  exact wpPre_pure_step (purePrimStep_fill ctx (PureExec.one_step hφ))

end stepFunctional

/-! ## Evaluation contexts and pure steps of `gwp` and `pwp`

At the first redex, at any hypotheses: `gwp_bind_reshape` focuses on it with the hypotheses kept
(`gwp_bind`), so a recursive call under an evaluation context is closed by the coinduction
hypothesis (`gwp_base`); `gwp_pure_reshape` takes a pure step and `gwp_rec_reshape` β-reduces a
call of a named function, after which the guarded hypothesis is usable at once. The forms for
`pwp` are these at `r = ⊥`: a pure step continues in `pwp` (`pwp_pure_reshape`,
`pwp_rec_reshape`: from the reduct in `pwp`, by `gwp_of_pwp`) or ends in the coinduction
hypothesis `X` (`pwp_pure_reshape_coind`, `pwp_rec_reshape_coind`: from `X`, by `gwp_base`), as
Löb's hypothesis closes a recursive call in Iris; `pwp_bind_reshape` focuses on the first redex
with a weakest precondition at the empty hypothesis inside, for a redex proved by a specification
at `⊥`. A fork at the first redex with the forked thread in `X`: `pwp_fork_hyp_reshape`. -/

section reshapeGwp

variable {X Y : NSet Nm × Exp × (Val → PROP) → PROP} {e r r' : Exp} {ctx : Exp → Exp}
  {φ : Prop} {n : Nat}

/-- Bind at the first redex of `e`, found by instance search, at any hypotheses: the redex at the
same hypotheses, with the weakest precondition of its context as postcondition (`gwp_bind`). So
a coinduction hypothesis usable at once stays usable inside an evaluation context (a recursive
call under a context, after the β-step of the call being proved). -/
theorem gwp_bind_reshape [h : Reshape e ctx r] :
    gwp S d J X Y E r (fun v => gwp S d J X Y E (ctx (ofVal v)) Φ) ⊢ gwp S d J X Y E e Φ := by
  have := h.context
  rw [← h.fill_eq]
  exact gwp_bind ctx

/-- A nonempty sequence of pure steps of the first redex of `e`, given by a `PureExec` instance,
in its context; after it the guarded hypothesis `Y` of `gwp` is usable at once (e.g. to return
to the linked family by `linked_intro_ctx`). -/
theorem gwp_pure_reshape [h : Reshape e ctx r] [hp : PureExec φ (n + 1) r r'] (hφ : φ) :
    gwp S d J Y Y E (ctx r') Φ ⊢ gwp S d J X Y E e Φ := by
  have := h.context
  rw [← h.fill_eq]
  exact gwp_pure_steps ((Language.pureExec_fill ctx hp).pureExec hφ)

/-- β-reduction of a named function `fv` (a definition that unfolds to `rec f x := body`, given
by `hf`, typically `by rfl`) at the first redex of `e`, at any hypotheses; the recursive
occurrences stay folded as `fv`, and after it the guarded hypothesis `Y` is usable at once
(`gwp_pure_reshape`). This is the first step of the proof of a recursive function by
coinduction: after it, a recursive call is closed by the hypothesis (`gwp_base`) also under an
evaluation context (`gwp_bind_reshape`). -/
theorem gwp_rec_reshape {fv v : Val} {f x : Binder} {body : Exp}
    [h : Reshape e ctx (Exp.app (ofVal fv) (ofVal v))] (hf : fv = .rec_ f x body) :
    gwp S d J Y Y E (ctx ((body.subst f fv).subst x v)) Φ ⊢ gwp S d J X Y E e Φ := by
  subst hf
  exact gwp_pure_reshape (hp := HeapLang.instPureExecBeta) trivial

end reshapeGwp

section reshapePwp

variable {X : NSet Nm × Exp × (Val → PROP) → PROP} {e r r' : Exp} {ctx : Exp → Exp}
  {φ : Prop} {n : Nat}

/-- Bind at the first redex of `e`, found by instance search, with the redex at the empty
hypothesis and the weakest precondition of its context as postcondition (`gwp_bind_reshape`
after `pwp_of_bot`): for a redex proved by a specification at `⊥`. To keep the hypotheses at the
redex, `gwp_bind_reshape`. -/
theorem pwp_bind_reshape [h : Reshape e ctx r] :
    pwp S d J ⊥ E r (fun v => pwp S d J X E (ctx (ofVal v)) Φ) ⊢ pwp S d J X E e Φ :=
  pwp_of_bot.trans gwp_bind_reshape

/-- A nonempty sequence of pure steps of the first redex of `e`, given by a `PureExec` instance,
in its context, into `pwp` at the same hypothesis (`gwp_pure_reshape` from `gwp_of_pwp`). -/
theorem pwp_pure_reshape [h : Reshape e ctx r] [hp : PureExec φ (n + 1) r r'] (hφ : φ) :
    pwp S d J X E (ctx r') Φ ⊢ pwp S d J X E e Φ :=
  gwp_of_pwp.trans (gwp_pure_reshape hφ)

/-- A nonempty sequence of pure steps of the first redex of `e`, in its context, into the
coinduction hypothesis (`gwp_pure_reshape` from `gwp_base`; e.g. the step of an `if` back to the
call of a loop). -/
theorem pwp_pure_reshape_coind [h : Reshape e ctx r] [hp : PureExec φ (n + 1) r r'] (hφ : φ) :
    X (E, ctx r', Φ) ⊢ pwp S d J X E e Φ :=
  gwp_base.trans (gwp_pure_reshape hφ)

/-- β-reduction of a named function `fv` at the first redex of `e`, into `pwp` at the same
hypothesis (`gwp_rec_reshape` from `gwp_of_pwp`); the recursive occurrences stay folded as
`fv`. -/
theorem pwp_rec_reshape {fv v : Val} {f x : Binder} {body : Exp}
    [h : Reshape e ctx (Exp.app (ofVal fv) (ofVal v))] (hf : fv = .rec_ f x body) :
    pwp S d J X E (ctx ((body.subst f fv).subst x v)) Φ ⊢ pwp S d J X E e Φ :=
  gwp_of_pwp.trans (gwp_rec_reshape hf)

/-- β-reduction of a named function at the first redex of `e`, into the coinduction hypothesis
(`gwp_rec_reshape` from `gwp_base`): a recursive call is closed by `X` at the body of the
function. -/
theorem pwp_rec_reshape_coind {fv v : Val} {f x : Binder} {body : Exp}
    [h : Reshape e ctx (Exp.app (ofVal fv) (ofVal v))] (hf : fv = .rec_ f x body) :
    X (E, ctx ((body.subst f fv).subst x v), Φ) ⊢ pwp S d J X E e Φ :=
  gwp_base.trans (gwp_rec_reshape hf)

/-- A fork at the first redex of `e`, in its context, with the forked thread `ef` in the
coinduction hypothesis `X` or in `pwp` (`gwp_fork_ctx`, into which `X ∨ pwp X` enters by
`gwp_base` and `gwp_of_pwp`): the context continues with `#()`. -/
theorem pwp_fork_hyp_reshape {ef : Exp} [h : Reshape e ctx hl(fork(&ef))] :
    ⊢ (X (S, ef, fun _ => iprop(True)) ∨ pwp S d J X S ef (fun _ => iprop(True))) -∗
      pwp S d J X E (ctx hl_val(#())) Φ -∗ pwp S d J X E e Φ := by
  have := h.context
  rw [← h.fill_eq]
  exact (gwp_fork_ctx ctx).trans
    (wand_mono (or_elim gwp_base gwp_of_pwp) (wand_mono_left gwp_of_pwp))

end reshapePwp

/-! ## Normalising expressions

After a β-step the expression contains substitutions, and after a binary operation an
evaluation; `hl_norm` computes them with the rewriting rules below (they are stated with
`ofVal`, the form the notation `hl(...)` produces). -/

namespace HeapLangSimp
open HeapLang (Exp)

variable {x : String} {v w : Val} {e e₀ e₁ e₂ : Exp}

/-- Substituting for the anonymous binder does nothing. -/
theorem subst_anon : Exp.subst .anon v e = e := rfl
/-- A value is closed. -/
theorem subst_ofVal : Exp.subst (.named x) v (ofVal w) = ofVal w := rfl
/-- The substituted variable. -/
theorem subst_var_eq : Exp.subst (.named x) v (.var x) = ofVal v := by
  simp [Exp.subst, Exp.substStr]
/-- Another variable. -/
theorem subst_var_ne {y : String} (h : x ≠ y) : Exp.subst (.named x) v (.var y) = .var y := by
  simp [Exp.subst, Exp.substStr, h]
/-- A function binding the variable shadows it. -/
theorem subst_rec_eq {f y : Binder} (h : Binder.named x = f ∨ Binder.named x = y) :
    Exp.subst (.named x) v (.rec_ f y e) = .rec_ f y e := by
  simp only [Exp.subst, Exp.substStr]; split <;> grind
/-- A function not binding the variable. -/
theorem subst_rec_ne {f y : Binder} (h₁ : Binder.named x ≠ f) (h₂ : Binder.named x ≠ y) :
    Exp.subst (.named x) v (.rec_ f y e) = .rec_ f y (e.subst (.named x) v) := by
  simp [Exp.subst, Exp.substStr, h₁, h₂]
/-! The other constructors: substitution goes into the subexpressions. -/

theorem subst_app : Exp.subst (.named x) v (.app e₁ e₂) =
    .app (e₁.subst (.named x) v) (e₂.subst (.named x) v) := rfl
theorem subst_unop {op : UnOp} : Exp.subst (.named x) v (.unop op e) =
    .unop op (e.subst (.named x) v) := rfl
theorem subst_binop {op : BinOp} : Exp.subst (.named x) v (.binop op e₁ e₂) =
    .binop op (e₁.subst (.named x) v) (e₂.subst (.named x) v) := rfl
theorem subst_if : Exp.subst (.named x) v (.if e₀ e₁ e₂) =
    .if (e₀.subst (.named x) v) (e₁.subst (.named x) v) (e₂.subst (.named x) v) := rfl
theorem subst_pair : Exp.subst (.named x) v (.pair e₁ e₂) =
    .pair (e₁.subst (.named x) v) (e₂.subst (.named x) v) := rfl
theorem subst_fst : Exp.subst (.named x) v (.fst e) = .fst (e.subst (.named x) v) := rfl
theorem subst_snd : Exp.subst (.named x) v (.snd e) = .snd (e.subst (.named x) v) := rfl
theorem subst_injL : Exp.subst (.named x) v (.injL e) = .injL (e.subst (.named x) v) := rfl
theorem subst_injR : Exp.subst (.named x) v (.injR e) = .injR (e.subst (.named x) v) := rfl
theorem subst_case : Exp.subst (.named x) v (.case e₀ e₁ e₂) =
    .case (e₀.subst (.named x) v) (e₁.subst (.named x) v) (e₂.subst (.named x) v) := rfl
theorem subst_allocN : Exp.subst (.named x) v (.allocN e₁ e₂) =
    .allocN (e₁.subst (.named x) v) (e₂.subst (.named x) v) := rfl
theorem subst_free : Exp.subst (.named x) v (.free e) = .free (e.subst (.named x) v) := rfl
theorem subst_load : Exp.subst (.named x) v (.load e) = .load (e.subst (.named x) v) := rfl
theorem subst_store : Exp.subst (.named x) v (.store e₁ e₂) =
    .store (e₁.subst (.named x) v) (e₂.subst (.named x) v) := rfl
theorem subst_cmpXchg : Exp.subst (.named x) v (.cmpXchg e₀ e₁ e₂) =
    .cmpXchg (e₀.subst (.named x) v) (e₁.subst (.named x) v) (e₂.subst (.named x) v) := rfl
theorem subst_xchg : Exp.subst (.named x) v (.xchg e₁ e₂) =
    .xchg (e₁.subst (.named x) v) (e₂.subst (.named x) v) := rfl
theorem subst_faa : Exp.subst (.named x) v (.faa e₁ e₂) =
    .faa (e₁.subst (.named x) v) (e₂.subst (.named x) v) := rfl
theorem subst_fork : Exp.subst (.named x) v (.fork e) = .fork (e.subst (.named x) v) := rfl

/-- The result of `pureExec_binop` on two integers. -/
theorem getD_eval_int {op : BinOp} {n₁ n₂ : Int} {w : Val} :
    (BinOp.eval op (.lit (.int n₁)) (.lit (.int n₂))).getD w =
      ((Val.lit <$> op.evalInt n₁ n₂).getD w) := by
  rw [HeapLang.BinOp.eval_lit_int]

end HeapLangSimp

/-! ## Tactics -/

/-- Normalise the expression of the goal: substitutions, binary operations on integer
literals, and the side conditions they produce. -/
macro "hl_norm" : tactic => `(tactic| isimp only [HeapLangSimp.subst_anon,
  HeapLangSimp.subst_ofVal, HeapLangSimp.subst_var_eq, HeapLangSimp.subst_var_ne,
  HeapLangSimp.subst_rec_eq, HeapLangSimp.subst_rec_ne, HeapLangSimp.subst_app,
  HeapLangSimp.subst_unop, HeapLangSimp.subst_binop, HeapLangSimp.subst_if,
  HeapLangSimp.subst_pair, HeapLangSimp.subst_fst, HeapLangSimp.subst_snd,
  HeapLangSimp.subst_injL, HeapLangSimp.subst_injR, HeapLangSimp.subst_case,
  HeapLangSimp.subst_allocN, HeapLangSimp.subst_free, HeapLangSimp.subst_load,
  HeapLangSimp.subst_store, HeapLangSimp.subst_cmpXchg, HeapLangSimp.subst_xchg,
  HeapLangSimp.subst_faa, HeapLangSimp.subst_fork, HeapLangSimp.getD_eval_int,
  HeapLang.BinOp.evalInt, Option.map_some, Option.getD_some, Option.map_eq_map, Int.reduceAdd,
  Int.reduceSub, Int.reduceMul, Int.reduceLE, Int.reduceLT, _root_.decide_true,
  _root_.decide_false, _root_.ne_eq, _root_.not_false_eq_true, _root_.not_true_eq_false,
  String.reduceEq, reduceCtorEq, HeapLang.Binder.named.injEq, _root_.or_true, _root_.true_or,
  _root_.or_false, _root_.false_or, Int.natCast_zero, Int.reduceEq, Int.reduceNe,
  _root_.eq_self_iff_true])

open Lean Elab Tactic in
/-- Run a tactic and fail if it reported an error. (`iapply` reports a failed instance search as
an error and keeps the instance as a goal, so `first` would not try the next alternative.) -/
elab "hl_strict " t:tactic : tactic => do
  let count : TacticM Nat := do
    return (← getThe Core.State).messages.toList.countP (·.severity == .error)
  let n ← count
  evalTactic t
  if (← count) > n then throwError "hl_strict: the tactic reported an error"

/-- Take the next pure step of the expression of a `pwp`, `gwp` or `twp` goal, inside its
evaluation context, without normalising. A `pwp` goal stays one; a `gwp` goal with the guarded
hypothesis `Y` becomes one at `Y` usable at once (`gwp_pure_reshape`). -/
macro "hl_pure_step" : tactic => `(tactic| first
  | hl_strict iapply pwp_pure_reshape trivial
  | hl_strict iapply pwp_pure_reshape rfl
  | hl_strict iapply gwp_pure_reshape trivial
  | hl_strict iapply gwp_pure_reshape rfl
  | hl_strict iapply twp_pure_reshape trivial
  | hl_strict iapply twp_pure_reshape rfl)

/-- β-reduce a call of a named function (a definition unfolding to a `rec` value) at the first
redex of a `pwp`, `gwp` or `twp` goal, keeping the recursive occurrences folded, and normalise.
The pure tactics do not unfold definitions, so `hl_pures` stops at such a call. A `pwp` goal stays
one (`hl_rec_release` makes its hypothesis usable at once instead). -/
macro "hl_rec" : tactic => `(tactic| ((first
  | hl_strict iapply pwp_rec_reshape (by rfl)
  | hl_strict iapply gwp_rec_reshape (by rfl)
  | hl_strict iapply twp_rec_reshape (by rfl)); try hl_norm))

/-- `hl_rec` on a `pwp` or `gwp` goal, after which the guarded hypothesis is usable at once
(`gwp_rec_reshape`): the first step of the proof of a recursive function by coinduction, after
which a recursive call is closed by the hypothesis (`gwp_base`), also under an evaluation context
(`hl_bind`, which keeps the hypotheses of a `gwp` goal). -/
macro "hl_rec_release" : tactic =>
  `(tactic| ((hl_strict iapply gwp_rec_reshape (by rfl)); try hl_norm))

/-- Take the next pure step of the expression of a `pwp` or `twp` goal, inside its evaluation
context, and normalise the result. -/
macro "hl_pure" : tactic => `(tactic| (hl_pure_step; try hl_norm))

/-- Take pure steps as long as possible. -/
macro "hl_pures" : tactic => `(tactic| repeat hl_pure)

open Lean Meta Elab Tactic in
/-- Fail when the first redex of the expression of a `pwp`, `gwp` or `twp` goal (`Reshape`) is a
closure expression `rec f x := e` that is not applied at once, that is, not the function of an
application (the `λ` of a `let` or of a sequence is applied at once). Such a closure expression
is where a table of closures registers the closure (`Closures.pwp_fn_create`): its pure step
makes the closure value with no registration. Succeeds, doing nothing, on any other goal. -/
elab "hl_closure_guard" : tactic => withMainContext do
  let some Q := (← instantiateMVars (← getMainTarget)).consumeMData.getAppArgs.back? | return
  let exp := mkConst ``Iris.HeapLang.Exp
  let some e ← Q.getAppArgs.findM? fun a =>
    return (← whnfR (← inferType a)).isConstOf ``Iris.HeapLang.Exp | return
  let ctx ← mkFreshExprMVar (← mkArrow exp exp)
  let r ← mkFreshExprMVar exp
  let some _ ← synthInstance? (mkApp3 (mkConst ``NoStepIndex.Reshape) e ctx r) | return
  unless (← instantiateMVars r).isAppOf ``Iris.HeapLang.Exp.rec_ do return
  let applied ← lambdaTelescope (← instantiateMVars ctx) fun xs b => do
    return ((← Core.betaReduce b).find? fun t =>
      t.isAppOfArity ``Iris.HeapLang.Exp.app 2 && t.appFn!.appArg! == xs[0]!).isSome
  unless applied do
    throwError "hl_closure_guard: the first redex is a closure expression that is not applied"

/-- `hl_pures`, stopping before a closure expression that is not applied at once
(`hl_closure_guard`): the steps up to a creation of a closure, which a pure step would pass
without registering it. -/
macro "hl_pures_to_closure" : tactic => `(tactic| repeat (hl_closure_guard; hl_pure))

/-- Focus a `pwp`, `gwp` or `twp` goal on the first redex of its expression. For a `pwp` goal the
redex is at the empty hypothesis (`pwp_bind_reshape`); for a `gwp` goal it keeps the hypotheses
(`gwp_bind_reshape`). -/
macro "hl_bind" : tactic => `(tactic| first
  | hl_strict iapply pwp_bind_reshape
  | hl_strict iapply gwp_bind_reshape
  | hl_strict iapply twp_bind_reshape)

/-- Finish a `pwp`, `gwp` or `twp` goal at a value: prove the postcondition. -/
macro "hl_value" : tactic => `(tactic| first
  | hl_strict iapply gwp_value
  | hl_strict iapply gwp_value
  | hl_strict iapply twp_value)

/-! ## Sequencing

`hl_bind` focuses on the innermost redex, so it cannot focus on a call `f v w` of a function of
two arguments (its first redex is the partial application `f v`) to use the call's
specification. Sequencing `e₁; e₂` focuses on all of `e₁`. -/

section seq

variable {e₁ e₂ : Exp}

/-- Sequencing at all hypotheses: `e₁; e₂` runs `e₁` to a value, which is dropped, then `e₂`,
both at the hypotheses of the goal (`gwp_bind`, then the two pure steps of the sequence at the
same hypotheses, `wpPre_fp_pure_reshape`). For a `gwp` goal, or for a first expression that uses
the coinduction hypothesis; for a first expression proved by a specification at `⊥`, `pwp_seq`. -/
theorem gwp_seq {r g : NSet Nm × Exp × (Val → PROP) → PROP} :
    gwp S d J r g E e₁ (fun _ => gwp S d J r g E e₂ Φ) ⊢ gwp S d J r g E hl(&e₁; &e₂) Φ := by
  haveI := ((Reshape.base (e := e₁)).item (Ki := .appR hl(λ _, &e₂))).context
  refine Entails.trans (gwp_mono fun v => ?_) (gwp_bind (fun x => ECtxItem.fill (.appR _) x))
  simp only [ECtxItem.fill]
  refine Entails.trans ?_
    (wpPre_fp_pure_reshape (W := fun a => gwp S d J r g a.1 a.2.1 a.2.2) wpPre_gwp_fold trivial)
  refine Entails.trans ?_
    (wpPre_fp_pure_reshape (W := fun a => gwp S d J r g a.1 a.2.1 a.2.2) wpPre_gwp_fold trivial)
  exact .rfl

/-- Sequencing with the first expression at the empty hypothesis (`gwp_seq` after `pwp_of_bot`):
for a first expression proved by a specification at `⊥` (a plain specification, such as that of
a call), the common case in a `pwp` goal. To keep the hypotheses in the first expression,
`gwp_seq`. -/
theorem pwp_seq {X : NSet Nm × Exp × (Val → PROP) → PROP} :
    pwp S d J ⊥ E e₁ (fun _ => pwp S d J X E e₂ Φ) ⊢ pwp S d J X E hl(&e₁; &e₂) Φ :=
  pwp_of_bot.trans gwp_seq

/-- Sequencing, for `twp`. -/
theorem twp_seq : twp S d E e₁ (fun _ => twp S d E e₂ Φ) ⊢ twp S d E hl(&e₁; &e₂) Φ := by
  haveI := ((Reshape.base (e := e₁)).item (Ki := .appR hl(λ _, &e₂))).context
  refine Entails.trans (twp_mono fun v => ?_) (twp_bind (fun x => ECtxItem.fill (.appR _) x))
  iintro H
  simp only [ECtxItem.fill]
  hl_pures
  iexact H

end seq

end NoStepIndex
