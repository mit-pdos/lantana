module

public import NoStepIndex.HeapLang.Basic
public import NoStepIndex.ProgramLogic.WeakestPre.WeakestPre

/-! # HeapLang: the primitive laws

The laws of the heap and of fork, at the tower's logic with the heap interface
`HeapG (IProp I B GF) Loc (Option Val)`, proved once for any pre-fixed point of the step functional
(`wpPre_fold_*`) and stated for `gwp` under every bound `β` at every decoder `d`, at any call
specification and at all hypotheses, which they keep, in the form
`⊢ P -∗ (Q -∗ Φ v) -∗ gwp β d J r g E e Φ`. No law has a later. The laws that only read the
location take any fraction of it; the others take the whole points-to assertion. A forked thread
runs at the full mask `NSet.univ`. The same laws for `twp` are in `HeapLang/Total.lean`. -/

@[expose] public section

namespace NoStepIndex
open Iris BI Iris.ProofMode Iris.Std.LawfulSet
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State ECtxItem BinOp UnOp Binder)
open Iris.ProgramLogic.EctxLanguage (baseStep_of_primStep_of_baseStep_reducible
  primStep_reducible_of_baseStep_reducible)
open ToVal (ofVal)
open scoped HeapLangNotation

universe u v

variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)] {U : Type (max u v) → Type (max u v)} [InvIn GF U]
  [HeapG (IProp I B GF) Loc (Option Val)]
variable {β : Bound I} {d : Label I B GF U → IProp I B GF} {J : CallSpec (IProp I B GF) Exp Val}
  {E : NSet Name} {Φ : Val → IProp I B GF}

/-! ## Primitive laws for any pre-fixed point of the step functional -/

/-- The postcondition of an atomic step to a value that forks no thread. -/
private theorem post_value {W : Conf (IProp I B GF) Exp Val → IProp I B GF} {e : Exp} {v : Val}
    (h : toVal e = some v) :
    Φ v ⊢ (∃ v', ⌜toVal e = some v'⌝ ∗ Φ v') ∗
      [∗list] ef ∈ ([] : List Exp), W (NSet.univ, ef, forkPost) := by
  iintro HΦ
  isplitl
  · iexists v
    iframe %h HΦ
  · iempintro

section preFixedPoint

variable {W : Conf (IProp I B GF) Exp Val → IProp I B GF} (hW : ∀ a, wpPre β d W a ⊢ W a)
include hW

theorem wpPre_fold_lift_atomic_base_step {e : Exp} (h : toVal e = none) :
    (∀ σ, stateInterp σ -∗ fupd β d E E iprop(⌜ProgramLogic.BaseStep.Reducible (e, σ)⌝ ∗
      ∀ obs e₂ σ₂ efs, ⌜HeapLang.BaseStep e σ obs e₂ σ₂ efs⌝ -∗
        fupd β d E E iprop(stateInterp σ₂ ∗ (∃ v, ⌜toVal e₂ = some v⌝ ∗ Φ v) ∗
          [∗list] ef ∈ efs, W (NSet.univ, ef, forkPost)))) ⊢ W (E, e, Φ) := by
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
    ⊢ l ↦{q} v -∗ (l ↦{q} v -∗ Φ v) -∗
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
  iframe HSI
  iapply post_value rfl
  iapply HΦ $$ Hl

theorem wpPre_fold_store {l : Loc} {v v' : Val} :
    ⊢ l ↦ v -∗ (l ↦ v' -∗ Φ hl_val(#())) -∗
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
  rw [stateInterp_eq, heapOf_initHeap_one]
  iframe HSI
  iapply post_value rfl
  iapply HΦ $$ Hl

theorem wpPre_fold_alloc {v : Val} :
    ⊢ (∀ l : Loc, l ↦ v -∗ Φ hl_val(#l)) -∗ W (E, hl(ref(v(&v))), Φ) := by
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
  rw [stateInterp_eq, heapOf_initHeap_one]
  iframe HSI
  iapply post_value rfl
  iapply HΦ $$ Hl

theorem wpPre_fold_fork {e : Exp} :
    ⊢ W (NSet.univ, e, fun _ => iprop(True)) -∗ Φ hl_val(#()) -∗ W (E, hl(fork(&e)), Φ) := by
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
  iframe HSI
  isplitl [HΦ]
  · iexists _
    iframe HΦ
    ipureintro; rfl
  · iapply BigSepL.bigSepL_singleton.2
    iexact He

theorem wpPre_fold_free {l : Loc} {v : Val} :
    ⊢ l ↦ v -∗ (HeapG.pointsTo l none -∗ Φ hl_val(#())) -∗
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
  rw [stateInterp_eq, heapOf_initHeap_one]
  iframe HSI
  iapply post_value rfl
  iapply HΦ $$ Hl

theorem wpPre_fold_xchg {l : Loc} {v v' : Val} :
    ⊢ l ↦ v -∗ (l ↦ v' -∗ Φ v) -∗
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
  rw [stateInterp_eq, heapOf_initHeap_one]
  iframe HSI
  iapply post_value rfl
  iapply HΦ $$ Hl

theorem wpPre_fold_faa {l : Loc} {i₁ i₂ : Int} :
    ⊢ l ↦ hl_val(#i₁) -∗ (l ↦ hl_val(#(i₁ + i₂)) -∗ Φ hl_val(#i₁)) -∗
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
  rw [stateInterp_eq, heapOf_initHeap_one]
  iframe HSI
  iapply post_value rfl
  iapply HΦ $$ Hl

theorem wpPre_fold_cmpXchg_fail {l : Loc} {q : Qp} {v v₁ v₂ : Val} (hne : v ≠ v₁)
    (hsafe : v.compareSafe v₁) :
    ⊢ l ↦{q} v -∗ (l ↦{q} v -∗ Φ hl_val((&v, #false))) -∗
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
  simp only [Bool.false_eq_true, ↓reduceIte]
  iframe HSI
  iapply post_value rfl
  iapply HΦ $$ Hl

theorem wpPre_fold_cmpXchg_suc {l : Loc} {v v₁ v₂ : Val} (heq : v = v₁)
    (hsafe : v.compareSafe v₁) :
    ⊢ l ↦ v -∗ (l ↦ v₂ -∗ Φ hl_val((&v, #true))) -∗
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
  simp only [↓reduceIte]
  rw [stateInterp_eq, heapOf_initHeap_one]
  iframe HSI
  iapply post_value rfl
  iapply HΦ $$ Hl

end preFixedPoint

/-! ## Primitive laws for `gwp`, at all hypotheses

Each law is the law of a pre-fixed point at `gwp β d J r g` (`wpPre_gwp_fold`); a `pwp` goal
(`r = ⊥`) unifies with it. -/

section gwpLaws

variable {r g : Conf (IProp I B GF) Exp Val → IProp I B GF} {l : Loc} {v v' v₁ v₂ : Val} {e : Exp}

theorem gwp_alloc :
    ⊢ (∀ l : Loc, l ↦ v -∗ Φ hl_val(#l)) -∗
      gwp β d J r g E hl(ref(v(&v))) Φ :=
  wpPre_fold_alloc (W := gwpConf β d J r g) wpPre_gwp_fold

theorem gwp_load {q : Qp} :
    ⊢ l ↦{q} v -∗ (l ↦{q} v -∗ Φ v) -∗
      gwp β d J r g E hl(!#l) Φ :=
  wpPre_fold_load (W := gwpConf β d J r g) wpPre_gwp_fold

theorem gwp_store :
    ⊢ l ↦ v -∗ (l ↦ v' -∗ Φ hl_val(#())) -∗
      gwp β d J r g E hl(#l ← v(&v')) Φ :=
  wpPre_fold_store (W := gwpConf β d J r g) wpPre_gwp_fold

theorem gwp_free :
    ⊢ l ↦ v -∗ (HeapG.pointsTo l none -∗ Φ hl_val(#())) -∗
      gwp β d J r g E hl(free(#l)) Φ :=
  wpPre_fold_free (W := gwpConf β d J r g) wpPre_gwp_fold

theorem gwp_xchg :
    ⊢ l ↦ v -∗ (l ↦ v' -∗ Φ v) -∗
      gwp β d J r g E hl(xchg(#l, v(&v'))) Φ :=
  wpPre_fold_xchg (W := gwpConf β d J r g) wpPre_gwp_fold

theorem gwp_faa {i₁ i₂ : Int} :
    ⊢ l ↦ hl_val(#i₁) -∗ (l ↦ hl_val(#(i₁ + i₂)) -∗ Φ hl_val(#i₁)) -∗
      gwp β d J r g E hl(faa(#l, #i₂)) Φ :=
  wpPre_fold_faa (W := gwpConf β d J r g) wpPre_gwp_fold

theorem gwp_cmpXchg_fail {q : Qp} (hne : v ≠ v₁) (hsafe : v.compareSafe v₁) :
    ⊢ l ↦{q} v -∗ (l ↦{q} v -∗ Φ hl_val((&v, #false))) -∗
      gwp β d J r g E hl(cmpXchg(#l, v(&v₁), v(&v₂))) Φ :=
  wpPre_fold_cmpXchg_fail (W := gwpConf β d J r g) wpPre_gwp_fold hne hsafe

theorem gwp_cmpXchg_suc (heq : v = v₁) (hsafe : v.compareSafe v₁) :
    ⊢ l ↦ v -∗ (l ↦ v₂ -∗ Φ hl_val((&v, #true))) -∗
      gwp β d J r g E hl(cmpXchg(#l, v(&v₁), v(&v₂))) Φ :=
  wpPre_fold_cmpXchg_suc (W := gwpConf β d J r g) wpPre_gwp_fold heq hsafe

theorem gwp_fork :
    ⊢ gwp β d J r g NSet.univ e (fun _ => iprop(True)) -∗ Φ hl_val(#()) -∗
      gwp β d J r g E hl(fork(&e)) Φ :=
  wpPre_fold_fork (W := gwpConf β d J r g) wpPre_gwp_fold

/-- Fork in an evaluation context, after which the guarded hypothesis is usable at once, in the
forked thread, at the full mask, and in the context: with `gwp_fork` the thread is at the
hypotheses of the forking thread, where the guarded hypothesis is not usable yet. -/
theorem gwp_fork_ctx (ctx : Exp → Exp) [hctx : Context ctx] :
    ⊢ gwp β d J g g NSet.univ e (fun _ => iprop(True)) -∗ gwp β d J g g E (ctx hl_val(#())) Φ -∗
      gwp β d J r g E (ctx hl(fork(&e))) Φ := by
  have hf : toVal hl(fork(&e)) = none := rfl
  iintro He Hk
  iapply wpPre_gwp
  rw [wpPre_of_toVal_none (hctx.toVal_eq_none_fill hf)]
  iintro %σ HSI
  imod fupd_mask_subset (β := β) (d := d) empty_subset with Hclose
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
  iframe HSI Hk
  iapply BigSepL.bigSepL_singleton.2
  iexact He

end gwpLaws

end NoStepIndex

end
