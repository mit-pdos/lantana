module

public import NoStepIndex.HeapLang.Basic
public import NoStepIndex.ProgramLogic.WeakestPre.WeakestPre

/-! # HeapLang: the primitive laws

The laws of the heap and of fork, proved once for any pre-fixed point of the step functional
(`wpPre_fold_*`) and stated for `gwp` at any call specification and at all hypotheses, which they
keep, in the form `⊢ P -∗ (Q -∗ Φ v) -∗ gwp S d J r g E e Φ`. No law has a later. The laws that
only read the cell take any fraction of it; the others take the whole points-to assertion. The same
laws for `twp` are in `HeapLang/Total.lean`. -/

@[expose] public section

namespace NoStepIndex
open Iris BI Iris.ProofMode Registry
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State ECtxItem BinOp UnOp Binder)
open Iris.ProgramLogic.EctxLanguage (baseStep_of_primStep_of_baseStep_reducible
  primStep_reducible_of_baseStep_reducible)
open ToVal (ofVal)

variable {PROP : Type _} [BI PROP] [BIAffine PROP] [BIUpdate PROP] {Nm K : Type _}
  [Registry PROP Nm K] [HeapG PROP Loc (Option Val)]
variable {S : NSet Nm} {d : K → PROP} {J : CallSpec PROP Nm Exp Val} {E : NSet Nm}
  {Φ : Val → PROP}

/-! ## Primitive laws for any pre-fixed point of the step functional -/

/-- The postcondition of an atomic step to a value that forks no thread. -/
private theorem post_value {W : NSet Nm × Exp × (Val → PROP) → PROP} {e : Exp} {v : Val}
    (h : toVal e = some v) :
    Φ v ⊢ (∃ v', ⌜toVal e = some v'⌝ ∗ Φ v') ∗
      [∗list] ef ∈ ([] : List Exp), W (S, ef, forkPost) := by
  iintro HΦ
  isplitl
  · iexists v
    isplitr
    · ipureintro; exact h
    · iexact HΦ
  · iempintro

section preFixedPoint

variable {W : NSet Nm × Exp × (Val → PROP) → PROP} (hW : ∀ a, wpPre S d W a ⊢ W a)
include hW

theorem wpPre_fold_lift_atomic_base_step {e : Exp} (h : toVal e = none) :
    (∀ σ, stateInterp σ -∗ fupd S d E E iprop(⌜ProgramLogic.BaseStep.Reducible (e, σ)⌝ ∗
      ∀ obs e₂ σ₂ efs, ⌜HeapLang.BaseStep e σ obs e₂ σ₂ efs⌝ -∗
        fupd S d E E iprop(stateInterp σ₂ ∗ (∃ v, ⌜toVal e₂ = some v⌝ ∗ Φ v) ∗
          [∗list] ef ∈ efs, W (S, ef, forkPost)))) ⊢ W (E, e, Φ) := by
  iintro H
  iapply wpPre_fold_lift_atomic_step hW h
  iintro %σ HSI
  imod H $$ HSI with ⟨%hred, H⟩
  imodintro
  isplitr
  · ipureintro; exact primStep_reducible_of_baseStep_reducible hred
  iintro %obs %e₂ %σ₂ %efs %hstep
  iapply H
  ipureintro
  exact baseStep_of_primStep_of_baseStep_reducible hred hstep

theorem wpPre_fold_load {l : Loc} {q : Qp} {v : Val} :
    ⊢ HeapG.pointsToFrac l q (some v) -∗ (HeapG.pointsToFrac l q (some v) -∗ Φ v) -∗
      W (E, hl(!#l), Φ) := by
  iintro Hl HΦ
  iapply wpPre_fold_lift_atomic_base_step hW rfl
  iintro %σ HSI
  ihave %hl := HeapG.pointsToFrac_lookup $$ [$HSI $Hl]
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
  iapply post_value rfl
  iapply HΦ $$ Hl

theorem wpPre_fold_store {l : Loc} {v v' : Val} :
    ⊢ HeapG.pointsTo l (some v) -∗ (HeapG.pointsTo l (some v') -∗ Φ hl_val(#())) -∗
      W (E, hl(#l ← v(&v')), Φ) := by
  iintro Hl HΦ
  iapply wpPre_fold_lift_atomic_base_step hW rfl
  iintro %σ HSI
  ihave %hl := HeapG.pointsTo_lookup $$ [$HSI $Hl]
  imodintro
  isplitr
  · ipureintro; exact ⟨[], _, _, _, HeapLang.BaseStep.storeS l v v' σ hl⟩
  iintro %obs %e₂ %σ₂ %efs %hstep
  cases hstep with
  | storeS _ _ _ _ _ =>
  imod HeapG.heap_update (some v') $$ [$HSI $Hl] with ⟨HSI, Hl⟩
  imodintro
  isplitl [HSI]
  · rw [stateInterp_eq, heapOf_initHeap_one]
    iexact HSI
  iapply post_value rfl
  iapply HΦ $$ Hl

theorem wpPre_fold_alloc {v : Val} :
    ⊢ (∀ l : Loc, HeapG.pointsTo l (some v) -∗ Φ hl_val(#l)) -∗ W (E, hl(ref(v(&v))), Φ) := by
  iintro HΦ
  iapply wpPre_fold_lift_atomic_base_step hW rfl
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
  iapply post_value rfl
  iapply HΦ $$ Hl

theorem wpPre_fold_fork {e : Exp} :
    ⊢ W (S, e, fun _ => iprop(True)) -∗ Φ hl_val(#()) -∗ W (E, hl(fork(&e)), Φ) := by
  iintro He HΦ
  iapply wpPre_fold_lift_atomic_base_step hW rfl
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

theorem wpPre_fold_free {l : Loc} {v : Val} :
    ⊢ HeapG.pointsTo l (some v) -∗ (HeapG.pointsTo l none -∗ Φ hl_val(#())) -∗
      W (E, hl(free(#l)), Φ) := by
  iintro Hl HΦ
  iapply wpPre_fold_lift_atomic_base_step hW rfl
  iintro %σ HSI
  ihave %hl := HeapG.pointsTo_lookup $$ [$HSI $Hl]
  imodintro
  isplitr
  · ipureintro; exact ⟨[], _, _, _, HeapLang.BaseStep.freeS l v σ hl⟩
  iintro %obs %e₂ %σ₂ %efs %hstep
  cases hstep with
  | freeS _ _ _ _ =>
  imod HeapG.heap_update none $$ [$HSI $Hl] with ⟨HSI, Hl⟩
  imodintro
  isplitl [HSI]
  · rw [stateInterp_eq, heapOf_initHeap_one]
    iexact HSI
  iapply post_value rfl
  iapply HΦ $$ Hl

theorem wpPre_fold_xchg {l : Loc} {v v' : Val} :
    ⊢ HeapG.pointsTo l (some v) -∗ (HeapG.pointsTo l (some v') -∗ Φ v) -∗
      W (E, hl(xchg(#l, v(&v'))), Φ) := by
  iintro Hl HΦ
  iapply wpPre_fold_lift_atomic_base_step hW rfl
  iintro %σ HSI
  ihave %hl := HeapG.pointsTo_lookup $$ [$HSI $Hl]
  imodintro
  isplitr
  · ipureintro; exact ⟨[], _, _, _, HeapLang.BaseStep.xchgS l v v' σ hl⟩
  iintro %obs %e₂ %σ₂ %efs %hstep
  cases hstep with
  | xchgS _ v₀ _ _ hv₀ =>
  obtain rfl : v = v₀ := by
    simp only [heapOf] at hl
    simp_all [Option.pure_def, Option.bind_eq_bind]
  imod HeapG.heap_update (some v') $$ [$HSI $Hl] with ⟨HSI, Hl⟩
  imodintro
  isplitl [HSI]
  · rw [stateInterp_eq, heapOf_initHeap_one]
    iexact HSI
  iapply post_value rfl
  iapply HΦ $$ Hl

theorem wpPre_fold_faa {l : Loc} {i₁ i₂ : Int} :
    ⊢ HeapG.pointsTo l (some hl_val(#i₁)) -∗
      (HeapG.pointsTo l (some hl_val(#(i₁ + i₂))) -∗ Φ hl_val(#i₁)) -∗
      W (E, hl(faa(#l, #i₂)), Φ) := by
  iintro Hl HΦ
  iapply wpPre_fold_lift_atomic_base_step hW rfl
  iintro %σ HSI
  ihave %hl := HeapG.pointsTo_lookup $$ [$HSI $Hl]
  imodintro
  isplitr
  · ipureintro; exact ⟨[], _, _, _, HeapLang.BaseStep.faaS l i₁ i₂ σ hl⟩
  iintro %obs %e₂ %σ₂ %efs %hstep
  cases hstep with
  | faaS _ i₁' _ _ hi =>
  obtain rfl : i₁ = i₁' := by
    simp only [heapOf] at hl
    simp_all
  imod HeapG.heap_update (some hl_val(#(i₁ + i₂))) $$ [$HSI $Hl] with ⟨HSI, Hl⟩
  imodintro
  isplitl [HSI]
  · rw [stateInterp_eq, heapOf_initHeap_one]
    iexact HSI
  iapply post_value rfl
  iapply HΦ $$ Hl

theorem wpPre_fold_cmpXchg_fail {l : Loc} {q : Qp} {v v₁ v₂ : Val} (hne : v ≠ v₁)
    (hsafe : v.compareSafe v₁) :
    ⊢ HeapG.pointsToFrac l q (some v) -∗
      (HeapG.pointsToFrac l q (some v) -∗ Φ hl_val((&v, #false))) -∗
      W (E, hl(cmpXchg(#l, v(&v₁), v(&v₂))), Φ) := by
  iintro Hl HΦ
  iapply wpPre_fold_lift_atomic_base_step hW rfl
  iintro %σ HSI
  ihave %hl := HeapG.pointsToFrac_lookup $$ [$HSI $Hl]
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
  iapply post_value rfl
  iapply HΦ $$ Hl

theorem wpPre_fold_cmpXchg_suc {l : Loc} {v v₁ v₂ : Val} (heq : v = v₁)
    (hsafe : v.compareSafe v₁) :
    ⊢ HeapG.pointsTo l (some v) -∗ (HeapG.pointsTo l (some v₂) -∗ Φ hl_val((&v, #true))) -∗
      W (E, hl(cmpXchg(#l, v(&v₁), v(&v₂))), Φ) := by
  iintro Hl HΦ
  iapply wpPre_fold_lift_atomic_base_step hW rfl
  iintro %σ HSI
  ihave %hl := HeapG.pointsTo_lookup $$ [$HSI $Hl]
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
  imod HeapG.heap_update (some v₂) $$ [$HSI $Hl] with ⟨HSI, Hl⟩
  imodintro
  isplitl [HSI]
  · simp only [↓reduceIte]
    rw [stateInterp_eq, heapOf_initHeap_one]
    iexact HSI
  iapply post_value rfl
  iapply HΦ $$ Hl

end preFixedPoint

/-! ## Primitive laws for `gwp`, at all hypotheses

Each law is the law of a pre-fixed point at `gwp S d J r g` (`wpPre_gwp_fold`); a `pwp` goal
(`r = ⊥`) unifies with it. -/

section gwpLaws

variable {r g : NSet Nm × Exp × (Val → PROP) → PROP} {l : Loc} {v v' v₁ v₂ : Val} {e : Exp}

theorem gwp_alloc :
    ⊢ (∀ l : Loc, HeapG.pointsTo l (some v) -∗ Φ hl_val(#l)) -∗
      gwp S d J r g E hl(ref(v(&v))) Φ :=
  wpPre_fold_alloc (W := fun a => gwp S d J r g a.1 a.2.1 a.2.2) wpPre_gwp_fold

theorem gwp_load {q : Qp} :
    ⊢ HeapG.pointsToFrac l q (some v) -∗ (HeapG.pointsToFrac l q (some v) -∗ Φ v) -∗
      gwp S d J r g E hl(!#l) Φ :=
  wpPre_fold_load (W := fun a => gwp S d J r g a.1 a.2.1 a.2.2) wpPre_gwp_fold

theorem gwp_store :
    ⊢ HeapG.pointsTo l (some v) -∗ (HeapG.pointsTo l (some v') -∗ Φ hl_val(#())) -∗
      gwp S d J r g E hl(#l ← v(&v')) Φ :=
  wpPre_fold_store (W := fun a => gwp S d J r g a.1 a.2.1 a.2.2) wpPre_gwp_fold

theorem gwp_free :
    ⊢ HeapG.pointsTo l (some v) -∗ (HeapG.pointsTo l none -∗ Φ hl_val(#())) -∗
      gwp S d J r g E hl(free(#l)) Φ :=
  wpPre_fold_free (W := fun a => gwp S d J r g a.1 a.2.1 a.2.2) wpPre_gwp_fold

theorem gwp_xchg :
    ⊢ HeapG.pointsTo l (some v) -∗ (HeapG.pointsTo l (some v') -∗ Φ v) -∗
      gwp S d J r g E hl(xchg(#l, v(&v'))) Φ :=
  wpPre_fold_xchg (W := fun a => gwp S d J r g a.1 a.2.1 a.2.2) wpPre_gwp_fold

theorem gwp_faa {i₁ i₂ : Int} :
    ⊢ HeapG.pointsTo l (some hl_val(#i₁)) -∗
      (HeapG.pointsTo l (some hl_val(#(i₁ + i₂))) -∗ Φ hl_val(#i₁)) -∗
      gwp S d J r g E hl(faa(#l, #i₂)) Φ :=
  wpPre_fold_faa (W := fun a => gwp S d J r g a.1 a.2.1 a.2.2) wpPre_gwp_fold

theorem gwp_cmpXchg_fail {q : Qp} (hne : v ≠ v₁) (hsafe : v.compareSafe v₁) :
    ⊢ HeapG.pointsToFrac l q (some v) -∗
      (HeapG.pointsToFrac l q (some v) -∗ Φ hl_val((&v, #false))) -∗
      gwp S d J r g E hl(cmpXchg(#l, v(&v₁), v(&v₂))) Φ :=
  wpPre_fold_cmpXchg_fail (W := fun a => gwp S d J r g a.1 a.2.1 a.2.2) wpPre_gwp_fold hne hsafe

theorem gwp_cmpXchg_suc (heq : v = v₁) (hsafe : v.compareSafe v₁) :
    ⊢ HeapG.pointsTo l (some v) -∗ (HeapG.pointsTo l (some v₂) -∗ Φ hl_val((&v, #true))) -∗
      gwp S d J r g E hl(cmpXchg(#l, v(&v₁), v(&v₂))) Φ :=
  wpPre_fold_cmpXchg_suc (W := fun a => gwp S d J r g a.1 a.2.1 a.2.2) wpPre_gwp_fold heq hsafe

theorem gwp_fork :
    ⊢ gwp S d J r g S e (fun _ => iprop(True)) -∗ Φ hl_val(#()) -∗
      gwp S d J r g E hl(fork(&e)) Φ :=
  wpPre_fold_fork (W := fun a => gwp S d J r g a.1 a.2.1 a.2.2) wpPre_gwp_fold

/-- Fork in an evaluation context, after which the guarded hypothesis is usable at once, in the
forked thread and in the context: with `gwp_fork` the thread is at the hypotheses of the forking
thread, where the guarded hypothesis is not usable yet. -/
theorem gwp_fork_ctx (ctx : Exp → Exp) [hctx : Context ctx] :
    ⊢ gwp S d J g g S e (fun _ => iprop(True)) -∗ gwp S d J g g E (ctx hl_val(#())) Φ -∗
      gwp S d J r g E (ctx hl(fork(&e))) Φ := by
  have hf : toVal hl(fork(&e)) = none := rfl
  iintro He Hk
  iapply wpPre_gwp
  rw [wpPre_of_toVal_none (hctx.toVal_eq_none_fill hf)]
  iintro %σ HSI
  imod fupd_mask_subset (S := S) (d := d) (NSet.empty_subset E) with Hclose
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

end
