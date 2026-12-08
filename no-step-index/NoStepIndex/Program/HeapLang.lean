import NoStepIndex.Program.WeakestPre
import NoStepIndex.Program.Heap
import Iris.HeapLang.Instances

/-! # HeapLang -/

namespace NoStepIndex
open Iris BI Iris.ProofMode Registry
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State ECtxItem BinOp UnOp BaseLit Binder)
open Iris.ProgramLogic.EctxLanguage (baseStep_of_primStep_of_baseStep_reducible
  primStep_reducible_of_baseStep_reducible)
open ToVal (ofVal)

/-- The heap of a HeapLang state, as a function. -/
def heapOf (σ : State) : Heap Loc (Option Val) := fun l => σ.get? l

theorem heapOf_initHeap_one (σ : State) (l : Loc) (o : Option Val) :
    heapOf (σ.initHeap l 1 o) = (heapOf σ).set l (some o) := by
  funext l'
  rw [HeapLang.State.initHeap_singleton]
  simp only [heapOf, HeapLang.State.get?, Heap.set]
  rw [Std.LawfulPartialMap.get?_insert]
  by_cases h : l' = l
  · subst h; simp
  · simp [h, Ne.symm h]

variable {PROP : Type _} [BI PROP] [BIAffine PROP] [BIUpdate PROP] {Nm K : Type _}
  [Registry PROP Nm K] [HeapG PROP Loc (Option Val)]

instance heapLangProgramG : ProgramG PROP State Val where
  stateInterp σ := HeapG.heapInterp (heapOf σ)
  forkPost _ := iprop(True)

theorem stateInterp_eq (σ : State) :
    stateInterp (PROP := PROP) σ = HeapG.heapInterp (heapOf σ) := rfl

variable {S : NSet Nm} {d : K → PROP} {E : NSet Nm} {Φ : Val → PROP}

example (l : Loc) (w : Val) : hl(#l ← v(&w)) = Exp.store (ofVal (.lit (.loc l))) (ofVal w) := rfl
example (v : Val) : hl(ref(v(&v))) = Exp.allocN (ofVal (.lit (.int 1))) (ofVal v) := rfl
example : hl_val(#()) = Val.lit .unit := rfl

section fixedPoint

variable {W : NSet Nm × Exp × (Val → PROP) → PROP} (hW : ∀ a, W a ⊣⊢ wpPre S d W a)
include hW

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

theorem wpPre_fp_load {l : Loc} {v : Val} :
    ⊢ HeapG.pointsTo l (some v) -∗ (HeapG.pointsTo l (some v) -∗ Φ v) -∗
      W (E, hl(!#l), Φ) := by
  iintro Hl HΦ
  iapply wpPre_fp_lift_atomic_base_step hW rfl
  iintro %σ HSI
  ihave %hl := HeapG.pointsTo_lookup $$ [HSI Hl]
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

theorem wpPre_fp_cmpXchg_fail {l : Loc} {v v₁ v₂ : Val} (hne : v ≠ v₁)
    (hsafe : v.compareSafe v₁) :
    ⊢ HeapG.pointsTo l (some v) -∗ (HeapG.pointsTo l (some v) -∗ Φ hl_val((&v, #false))) -∗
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

end NoStepIndex
