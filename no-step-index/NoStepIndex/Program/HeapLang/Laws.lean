import NoStepIndex.Program.HeapLang.Basic
import NoStepIndex.Program.Judgment

/-! # HeapLang: the primitive laws

The laws of the heap and of fork, proved once for any pre-fixed point of the step functional
(`wpPre_fp_*`, from `wpPre_fp_lift_atomic_base_step`: a step given as a HeapLang base step) and
stated for `gwp`, at any interface and at all hypotheses, which they keep (a `pwp` goal unifies
with them), in the form `⊢ P -∗ (Q -∗ Φ r) -∗ gwp S d J r g E e Φ` (precondition,
continuation): `gwp_alloc`, `gwp_load`, `gwp_store`, `gwp_free`, `gwp_xchg`, `gwp_faa`,
`gwp_cmpXchg_fail`, `gwp_cmpXchg_suc`, `gwp_fork`. The same laws for `twp` are in
`Program/Total/HeapLang.lean`. No law has a later: the points-to assertion is used as it is. The
laws that only read the cell (`gwp_load`, `gwp_cmpXchg_fail`) take any fraction of it
(`HeapG.pointsToFrac l q`); the others take the whole points-to assertion.

A fork in an evaluation context, after which the guarded hypothesis is usable at once
(`gwp_fork_ctx`): the forked thread's configuration may be in the hypothesis instead of a
weakest precondition. An implementation that forks client code (a thread it was handed) puts the
thread into the linked family (`linked_intro`) this way; `gwp_fork` alone would need the thread
as a weakest precondition with the linked family as its hypothesis.

`pwp_alloc`, `pwp_load`, `pwp_xchg` and `pwp_fork` are former names of laws, kept for the files
that still use them. -/

namespace NoStepIndex
open Iris BI Iris.ProofMode Registry
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State ECtxItem BinOp UnOp BaseLit Binder)
open Iris.ProgramLogic.EctxLanguage (baseStep_of_primStep_of_baseStep_reducible
  primStep_reducible_of_baseStep_reducible)
open ToVal (ofVal)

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

end NoStepIndex
