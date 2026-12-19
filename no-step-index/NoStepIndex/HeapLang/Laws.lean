module

public import NoStepIndex.HeapLang.Array
public import NoStepIndex.ProgramLogic.WeakestPre.WeakestPre

/-! # HeapLang: the primitive laws

The laws of the heap and of fork, at `iProp B GF` over a base that has HeapLang's heap
(`HeapLangIn B`), proved once for any pre-fixed point of the step functional
(`wpPre_fold_*`) and stated for `gwp` under every bound `β` at every decoder `d`, at any call
specification and at all hypotheses, which they keep, in the form
`⊢ P -∗ (Q -∗ Φ v) -∗ gwp β d J r g E e Φ`. No law has a later. The laws that only read the
location take any fraction `dq` of it, the discarded one `l ↦□ v` included; the others take the
whole points-to assertion `l ↦ v`. A forked thread
runs at the full mask `NSet.univ`. The same laws for `twp` are in `HeapLang/Total.lean`.

The laws at an array (`HeapLang/Array.lean`), Iris-Lean's (`Iris/HeapLang/DerivedLaws.lean`), are
in a section of their own: the allocation of `n` locations, which gives the array of `n` copies of
the value (`gwp_allocN`), and the loads and stores at an offset of an array (`gwp_load_offset`,
`gwp_store_offset`, …), each the law of the location of its element; a law at a `Vector`
(`…_vec`) is the law at its list. -/

@[expose] public section

namespace NoStepIndex
open Iris BI Iris.Std.LawfulSet
open Iris.ProgramLogic Iris.ProgramLogic.Language
open Iris.HeapLang (Loc Exp Val)
open Iris.ProgramLogic.EctxLanguage (baseStep_of_primStep_of_baseStep_reducible
  primStep_reducible_of_baseStep_reducible)
open scoped HeapLangNotation
open Ordinals (Ordinal)

variable {B : Type} [UCMRA B] {GF : Type 1 → Type 1} [∀ X, UCMRA (GF X)]
  {U : Type 1 → Type 1} [InvIn GF U] [HeapLangIn B]
variable {β : Bound Ordinal.{0}} {d : Label Ordinal.{0} B GF U → iProp B GF}
  {J : CallSpec B GF Exp Val} {E : NSet Name} {Φ : Val → iProp B GF}

/-! ## Primitive laws for any pre-fixed point of the step functional -/

/-- The postcondition of an atomic step to a value that forks no thread. -/
private theorem post_value {W : Conf B GF Exp Val → iProp B GF} {e : Exp} {v : Val}
    (h : toVal e = some v) :
    Φ v ⊢ (∃ v', ⌜toVal e = some v'⌝ ∗ Φ v') ∗
      [∗list] ef ∈ ([] : List Exp), W (NSet.univ, ef, forkPost) := by
  iintro HΦ
  isplitl
  · iexists v
    iframe %h HΦ
  · iempintro

section preFixedPoint

variable {W : Conf B GF Exp Val → iProp B GF} (hW : ∀ a, wpPre β d W a ⊢ W a)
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

theorem wpPre_fold_load {l : Loc} {dq : DFrac} {v : Val} :
    ⊢ l ↦{dq} v -∗ (l ↦{dq} v -∗ Φ v) -∗
      W (E, hl(!#l), Φ) := by
  iintro Hl HΦ
  iapply wpPre_fold_lift_atomic_base_step hW rfl
  iintro %σ HSI
  ihave %hl := pointsTo_lookup $$ [$HSI $Hl]
  imodintro
  isplitr
  · ipureintro; exact ⟨[], _, _, _, HeapLang.BaseStep.loadS l v σ hl⟩
  iintro %obs %e₂ %σ₂ %efs %hstep
  cases hstep with
  | loadS _ v' _ hv' =>
  obtain rfl : v = v' := by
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
  ihave %hl := pointsTo_lookup $$ [$HSI $Hl]
  imodintro
  isplitr
  · ipureintro; exact ⟨[], _, _, _, HeapLang.BaseStep.storeS l v v' σ hl⟩
  iintro %obs %e₂ %σ₂ %efs %hstep
  cases hstep with
  | storeS _ _ _ _ _ =>
  imod heap_update (some v') $$ [$HSI $Hl] with ⟨HSI, Hl⟩
  imodintro
  rw [stateInterp_eq, HeapLang.State.initHeap_singleton]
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
  have hl : σ.get? l = none := by
    simpa using hfree 0 (Int.le_refl 0) Int.zero_lt_one
  imod heap_alloc (some v) hl $$ HSI with ⟨HSI, Hl⟩
  imodintro
  rw [stateInterp_eq, HeapLang.State.initHeap_singleton]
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
    ⊢ l ↦ v -∗ (pointsTo l (DFrac.own 1) none -∗ Φ hl_val(#())) -∗
      W (E, hl(free(#l)), Φ) := by
  iintro Hl HΦ
  iapply wpPre_fold_lift_atomic_base_step hW rfl
  iintro %σ HSI
  ihave %hl := pointsTo_lookup $$ [$HSI $Hl]
  imodintro
  isplitr
  · ipureintro; exact ⟨[], _, _, _, HeapLang.BaseStep.freeS l v σ hl⟩
  iintro %obs %e₂ %σ₂ %efs %hstep
  cases hstep with
  | freeS _ _ _ _ =>
  imod heap_update none $$ [$HSI $Hl] with ⟨HSI, Hl⟩
  imodintro
  rw [stateInterp_eq, HeapLang.State.initHeap_singleton]
  iframe HSI
  iapply post_value rfl
  iapply HΦ $$ Hl

theorem wpPre_fold_xchg {l : Loc} {v v' : Val} :
    ⊢ l ↦ v -∗ (l ↦ v' -∗ Φ v) -∗
      W (E, hl(xchg(#l, v(&v'))), Φ) := by
  iintro Hl HΦ
  iapply wpPre_fold_lift_atomic_base_step hW rfl
  iintro %σ HSI
  ihave %hl := pointsTo_lookup $$ [$HSI $Hl]
  imodintro
  isplitr
  · ipureintro; exact ⟨[], _, _, _, HeapLang.BaseStep.xchgS l v v' σ hl⟩
  iintro %obs %e₂ %σ₂ %efs %hstep
  cases hstep with
  | xchgS _ v₀ _ _ hv₀ =>
  obtain rfl : v = v₀ := by
    simp_all [Option.pure_def, Option.bind_eq_bind]
  imod heap_update (some v') $$ [$HSI $Hl] with ⟨HSI, Hl⟩
  imodintro
  rw [stateInterp_eq, HeapLang.State.initHeap_singleton]
  iframe HSI
  iapply post_value rfl
  iapply HΦ $$ Hl

theorem wpPre_fold_faa {l : Loc} {i₁ i₂ : Int} :
    ⊢ l ↦ hl_val(#i₁) -∗ (l ↦ hl_val(#(i₁ + i₂)) -∗ Φ hl_val(#i₁)) -∗
      W (E, hl(faa(#l, #i₂)), Φ) := by
  iintro Hl HΦ
  iapply wpPre_fold_lift_atomic_base_step hW rfl
  iintro %σ HSI
  ihave %hl := pointsTo_lookup $$ [$HSI $Hl]
  imodintro
  isplitr
  · ipureintro; exact ⟨[], _, _, _, HeapLang.BaseStep.faaS l i₁ i₂ σ hl⟩
  iintro %obs %e₂ %σ₂ %efs %hstep
  cases hstep with
  | faaS _ i₁' _ _ hi =>
  obtain rfl : i₁ = i₁' := by
    simp_all
  imod heap_update (some hl_val(#(i₁ + i₂))) $$ [$HSI $Hl] with ⟨HSI, Hl⟩
  imodintro
  rw [stateInterp_eq, HeapLang.State.initHeap_singleton]
  iframe HSI
  iapply post_value rfl
  iapply HΦ $$ Hl

theorem wpPre_fold_cmpXchg_fail {l : Loc} {dq : DFrac} {v v₁ v₂ : Val} (hne : v ≠ v₁)
    (hsafe : v.compareSafe v₁) :
    ⊢ l ↦{dq} v -∗ (l ↦{dq} v -∗ Φ hl_val((&v, #false))) -∗
      W (E, hl(cmpXchg(#l, v(&v₁), v(&v₂))), Φ) := by
  iintro Hl HΦ
  iapply wpPre_fold_lift_atomic_base_step hW rfl
  iintro %σ HSI
  ihave %hl := pointsTo_lookup $$ [$HSI $Hl]
  imodintro
  isplitr
  · ipureintro
    exact ⟨[], _, _, _, HeapLang.BaseStep.cmpXchgS l v₁ v₂ v σ false hl hsafe (by simp [hne])⟩
  iintro %obs %e₂ %σ₂ %efs %hstep
  cases hstep with
  | cmpXchgS _ _ _ v' _ b hv' _ hb =>
  obtain rfl : v = v' := by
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
  ihave %hl := pointsTo_lookup $$ [$HSI $Hl]
  imodintro
  isplitr
  · ipureintro
    exact ⟨[], _, _, _, HeapLang.BaseStep.cmpXchgS l v₁ v₂ v σ true hl hsafe (by simp [heq])⟩
  iintro %obs %e₂ %σ₂ %efs %hstep
  cases hstep with
  | cmpXchgS _ _ _ v' _ b hv' _ hb =>
  obtain rfl : v = v' := by
    simp_all [Option.pure_def, Option.bind_eq_bind]
  obtain rfl : b = true := by simpa [heq] using hb.symm
  imod heap_update (some v₂) $$ [$HSI $Hl] with ⟨HSI, Hl⟩
  imodintro
  simp only [↓reduceIte]
  rw [stateInterp_eq, HeapLang.State.initHeap_singleton]
  iframe HSI
  iapply post_value rfl
  iapply HΦ $$ Hl

end preFixedPoint

/-! ## Primitive laws for `gwp`, at all hypotheses

Each law is the law of a pre-fixed point at `gwp β d J r g` (`wpPre_gwp_fold`); a `pwp` goal
(`r = ⊥`) unifies with it. -/

section gwpLaws

variable {r g : Conf B GF Exp Val → iProp B GF} {l : Loc} {v v' v₁ v₂ : Val} {e : Exp}

theorem gwp_alloc :
    ⊢ (∀ l : Loc, l ↦ v -∗ Φ hl_val(#l)) -∗
      gwp β d J r g E hl(ref(v(&v))) Φ :=
  wpPre_fold_alloc (W := gwpConf β d J r g) wpPre_gwp_fold

theorem gwp_load {dq : DFrac} :
    ⊢ l ↦{dq} v -∗ (l ↦{dq} v -∗ Φ v) -∗
      gwp β d J r g E hl(!#l) Φ :=
  wpPre_fold_load (W := gwpConf β d J r g) wpPre_gwp_fold

theorem gwp_store :
    ⊢ l ↦ v -∗ (l ↦ v' -∗ Φ hl_val(#())) -∗
      gwp β d J r g E hl(#l ← v(&v')) Φ :=
  wpPre_fold_store (W := gwpConf β d J r g) wpPre_gwp_fold

theorem gwp_free :
    ⊢ l ↦ v -∗ (pointsTo l (DFrac.own 1) none -∗ Φ hl_val(#())) -∗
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

theorem gwp_cmpXchg_fail {dq : DFrac} (hne : v ≠ v₁) (hsafe : v.compareSafe v₁) :
    ⊢ l ↦{dq} v -∗ (l ↦{dq} v -∗ Φ hl_val((&v, #false))) -∗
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

/-! ## Arrays: the allocation of `n` locations, the loads and stores at an offset

The allocation of `n` locations adds `n` consecutive fresh cells to the heap (`heap_alloc_big`),
whose points-to assertions are the array of `n` copies of the value (Iris-Lean's `wp_allocN`). A
load or store at the offset `off` of an array `vs` takes the element `off` out of it
(`update_array_read`, `update_array`), applies the law of its location, and gives the array back,
with the element written by a store (Iris-Lean's `wp_load_offset`, …). Each law is proved once for
any pre-fixed point of the step functional, then stated for `gwp`. -/

section array

variable {l : Loc} {dq : DFrac} {vs : List Val} {v v' v₁ v₂ : Val} {off : Nat} {n : Int}

section preFixedPoint

variable {W : Conf B GF Exp Val → iProp B GF} (hW : ∀ a, wpPre β d W a ⊢ W a)
include hW

theorem wpPre_fold_allocN (hn : 0 < n) :
    ⊢ (∀ l : Loc, l ↦∗ List.replicate n.toNat v -∗ Φ hl_val(#l)) -∗
      W (E, hl(allocn(#n, v(&v))), Φ) := by
  iintro HΦ
  iapply wpPre_fold_lift_atomic_base_step hW rfl
  iintro %σ HSI
  imodintro
  isplitr
  · ipureintro; exact ⟨[], _, _, _, HeapLang.alloc_fresh v n σ hn⟩
  iintro %obs %e₂ %σ₂ %efs %hstep
  cases hstep with
  | allocNS _ _ _ l _ hfree =>
  imod heap_alloc_big _ σ.heap (HeapLang.allocCells_disjoint hfree) $$ HSI with ⟨HSI, Hl⟩
  imodintro
  rw [stateInterp_eq, Std.LawfulPartialMap.equiv_iff_eq.mp HeapLang.initHeap_heap_eq]
  iframe HSI
  iapply post_value rfl
  iapply HΦ
  iapply pointsTo_seq_array
  iapply allocCells_toSeq_pointsTo $$ Hl

theorem wpPre_fold_load_offset (h : vs[off]? = some v) :
    ⊢ l ↦∗{dq} vs -∗ (l ↦∗{dq} vs -∗ Φ v) -∗ W (E, hl(!#(l + off)), Φ) := by
  iintro Hl HΦ
  icases update_array_read h $$ Hl with ⟨Hpt, Hclose⟩
  iapply wpPre_fold_load hW $$ Hpt
  iintro Hpt
  iapply HΦ
  iapply Hclose $$ Hpt

theorem wpPre_fold_store_offset (h : vs[off]? = some v) :
    ⊢ l ↦∗ vs -∗ (l ↦∗ vs.set off v' -∗ Φ hl_val(#())) -∗
      W (E, hl(#(l + off) ← v(&v')), Φ) := by
  iintro Hl HΦ
  icases update_array h $$ Hl with ⟨Hpt, Hclose⟩
  iapply wpPre_fold_store hW $$ Hpt
  iintro Hpt
  iapply HΦ
  iapply Hclose $$ %v' Hpt

theorem wpPre_fold_xchg_offset (h : vs[off]? = some v) :
    ⊢ l ↦∗ vs -∗ (l ↦∗ vs.set off v' -∗ Φ v) -∗ W (E, hl(xchg(#(l + off), v(&v'))), Φ) := by
  iintro Hl HΦ
  icases update_array h $$ Hl with ⟨Hpt, Hclose⟩
  iapply wpPre_fold_xchg hW $$ Hpt
  iintro Hpt
  iapply HΦ
  iapply Hclose $$ %v' Hpt

theorem wpPre_fold_faa_offset {i₁ i₂ : Int} (h : vs[off]? = some hl_val(#i₁)) :
    ⊢ l ↦∗ vs -∗ (l ↦∗ vs.set off hl_val(#(i₁ + i₂)) -∗ Φ hl_val(#i₁)) -∗
      W (E, hl(faa(#(l + off), #i₂)), Φ) := by
  iintro Hl HΦ
  icases update_array h $$ Hl with ⟨Hpt, Hclose⟩
  iapply wpPre_fold_faa hW $$ Hpt
  iintro Hpt
  iapply HΦ
  iapply Hclose $$ %hl_val(#(i₁ + i₂)) Hpt

theorem wpPre_fold_cmpXchg_fail_offset (h : vs[off]? = some v) (hne : v ≠ v₁)
    (hsafe : v.compareSafe v₁) :
    ⊢ l ↦∗{dq} vs -∗ (l ↦∗{dq} vs -∗ Φ hl_val((&v, #false))) -∗
      W (E, hl(cmpXchg(#(l + off), v(&v₁), v(&v₂))), Φ) := by
  iintro Hl HΦ
  icases update_array_read h $$ Hl with ⟨Hpt, Hclose⟩
  iapply wpPre_fold_cmpXchg_fail hW hne hsafe $$ Hpt
  iintro Hpt
  iapply HΦ
  iapply Hclose $$ Hpt

theorem wpPre_fold_cmpXchg_suc_offset (h : vs[off]? = some v) (heq : v = v₁)
    (hsafe : v.compareSafe v₁) :
    ⊢ l ↦∗ vs -∗ (l ↦∗ vs.set off v₂ -∗ Φ hl_val((&v, #true))) -∗
      W (E, hl(cmpXchg(#(l + off), v(&v₁), v(&v₂))), Φ) := by
  iintro Hl HΦ
  icases update_array h $$ Hl with ⟨Hpt, Hclose⟩
  iapply wpPre_fold_cmpXchg_suc hW heq hsafe $$ Hpt
  iintro Hpt
  iapply HΦ
  iapply Hclose $$ %v₂ Hpt

end preFixedPoint

section gwpLaws

variable {r g : Conf B GF Exp Val → iProp B GF}

/-- The allocation of `n` locations holding `v`, for `n` positive, gives the array of `n` copies of
`v` (Iris-Lean's `wp_allocN`). -/
theorem gwp_allocN (hn : 0 < n) :
    ⊢ (∀ l : Loc, l ↦∗ List.replicate n.toNat v -∗ Φ hl_val(#l)) -∗
      gwp β d J r g E hl(allocn(#n, v(&v))) Φ :=
  wpPre_fold_allocN (W := gwpConf β d J r g) wpPre_gwp_fold hn

/-- The load at the offset `off` of an array, at any fraction (Iris-Lean's `wp_load_offset`). -/
theorem gwp_load_offset (h : vs[off]? = some v) :
    ⊢ l ↦∗{dq} vs -∗ (l ↦∗{dq} vs -∗ Φ v) -∗ gwp β d J r g E hl(!#(l + off)) Φ :=
  wpPre_fold_load_offset (W := gwpConf β d J r g) wpPre_gwp_fold h

/-- The store at the offset `off` of an array (Iris-Lean's `wp_store_offset`). -/
theorem gwp_store_offset (h : vs[off]? = some v) :
    ⊢ l ↦∗ vs -∗ (l ↦∗ vs.set off v' -∗ Φ hl_val(#())) -∗
      gwp β d J r g E hl(#(l + off) ← v(&v')) Φ :=
  wpPre_fold_store_offset (W := gwpConf β d J r g) wpPre_gwp_fold h

/-- The exchange at the offset `off` of an array (Iris-Lean's `wp_xchg_offset`). -/
theorem gwp_xchg_offset (h : vs[off]? = some v) :
    ⊢ l ↦∗ vs -∗ (l ↦∗ vs.set off v' -∗ Φ v) -∗ gwp β d J r g E hl(xchg(#(l + off), v(&v'))) Φ :=
  wpPre_fold_xchg_offset (W := gwpConf β d J r g) wpPre_gwp_fold h

/-- The fetch and add at the offset `off` of an array (Iris-Lean's `wp_faa_offset`). -/
theorem gwp_faa_offset {i₁ i₂ : Int} (h : vs[off]? = some hl_val(#i₁)) :
    ⊢ l ↦∗ vs -∗ (l ↦∗ vs.set off hl_val(#(i₁ + i₂)) -∗ Φ hl_val(#i₁)) -∗
      gwp β d J r g E hl(faa(#(l + off), #i₂)) Φ :=
  wpPre_fold_faa_offset (W := gwpConf β d J r g) wpPre_gwp_fold h

/-- The failing compare and exchange at the offset `off` of an array, at any fraction (Iris-Lean's
`wp_cmpXchg_fail_offset`). -/
theorem gwp_cmpXchg_fail_offset (h : vs[off]? = some v) (hne : v ≠ v₁)
    (hsafe : v.compareSafe v₁) :
    ⊢ l ↦∗{dq} vs -∗ (l ↦∗{dq} vs -∗ Φ hl_val((&v, #false))) -∗
      gwp β d J r g E hl(cmpXchg(#(l + off), v(&v₁), v(&v₂))) Φ :=
  wpPre_fold_cmpXchg_fail_offset (W := gwpConf β d J r g) wpPre_gwp_fold h hne hsafe

/-- The successful compare and exchange at the offset `off` of an array (Iris-Lean's
`wp_cmpXchg_true_offset`). -/
theorem gwp_cmpXchg_suc_offset (h : vs[off]? = some v) (heq : v = v₁)
    (hsafe : v.compareSafe v₁) :
    ⊢ l ↦∗ vs -∗ (l ↦∗ vs.set off v₂ -∗ Φ hl_val((&v, #true))) -∗
      gwp β d J r g E hl(cmpXchg(#(l + off), v(&v₁), v(&v₂))) Φ :=
  wpPre_fold_cmpXchg_suc_offset (W := gwpConf β d J r g) wpPre_gwp_fold h heq hsafe

/-! The laws at a vector `ws : Vector Val sz` and an index `off : Fin sz`, which are those at the
list of the vector (Iris-Lean's `…_vec`). -/

variable {sz : Nat} {ws : Vector Val sz} {off : Fin sz}

/-- `gwp_allocN` at the list of a vector (Iris-Lean's `wp_allocN_vec`). -/
theorem gwp_allocN_vec (hn : 0 < n) :
    ⊢ (∀ l : Loc, l ↦∗ (Vector.replicate n.toNat v).toList -∗ Φ hl_val(#l)) -∗
      gwp β d J r g E hl(allocn(#n, v(&v))) Φ :=
  Vector.toList_replicate ▸ gwp_allocN hn

/-- `gwp_load_offset` at a vector and an index (Iris-Lean's `wp_load_offset_vec`). -/
theorem gwp_load_offset_vec :
    ⊢ l ↦∗{dq} ws.toList -∗ (l ↦∗{dq} ws.toList -∗ Φ ws[off]) -∗
      gwp β d J r g E hl(!#(l + off.val)) Φ :=
  gwp_load_offset (by simp)

/-- `gwp_store_offset` at a vector and an index (Iris-Lean's `wp_store_offset_vec`). -/
theorem gwp_store_offset_vec :
    ⊢ l ↦∗ ws.toList -∗ (l ↦∗ (ws.set off v').toList -∗ Φ hl_val(#())) -∗
      gwp β d J r g E hl(#(l + off.val) ← v(&v')) Φ := by
  rw [Vector.toList_set]
  exact gwp_store_offset (v := ws[off]) (by simp)

/-- `gwp_xchg_offset` at a vector and an index (Iris-Lean's `wp_xchg_offset_vec`). -/
theorem gwp_xchg_offset_vec :
    ⊢ l ↦∗ ws.toList -∗ (l ↦∗ (ws.set off v').toList -∗ Φ ws[off]) -∗
      gwp β d J r g E hl(xchg(#(l + off.val), v(&v'))) Φ := by
  rw [Vector.toList_set]
  exact gwp_xchg_offset (by simp)

/-- `gwp_faa_offset` at a vector and an index (Iris-Lean's `wp_faa_offset_vec`). -/
theorem gwp_faa_offset_vec {i₁ i₂ : Int} (h : ws[off] = hl_val(#i₁)) :
    ⊢ l ↦∗ ws.toList -∗ (l ↦∗ (ws.set off hl_val(#(i₁ + i₂))).toList -∗ Φ hl_val(#i₁)) -∗
      gwp β d J r g E hl(faa(#(l + off.val), #i₂)) Φ := by
  rw [Vector.toList_set]
  exact gwp_faa_offset (by simpa using h)

/-- `gwp_cmpXchg_fail_offset` at a vector and an index (Iris-Lean's
`wp_cmpXchg_fail_offset_vec`). -/
theorem gwp_cmpXchg_fail_offset_vec (hne : ws[off] ≠ v₁) (hsafe : ws[off].compareSafe v₁) :
    ⊢ l ↦∗{dq} ws.toList -∗ (l ↦∗{dq} ws.toList -∗ Φ hl_val((&ws[off], #false))) -∗
      gwp β d J r g E hl(cmpXchg(#(l + off.val), v(&v₁), v(&v₂))) Φ :=
  gwp_cmpXchg_fail_offset (by simp) hne hsafe

/-- `gwp_cmpXchg_suc_offset` at a vector and an index (Iris-Lean's
`wp_cmpXchg_true_offset_vec`). -/
theorem gwp_cmpXchg_suc_offset_vec (heq : ws[off] = v₁) (hsafe : ws[off].compareSafe v₁) :
    ⊢ l ↦∗ ws.toList -∗ (l ↦∗ (ws.set off v₂).toList -∗ Φ hl_val((&ws[off], #true))) -∗
      gwp β d J r g E hl(cmpXchg(#(l + off.val), v(&v₁), v(&v₂))) Φ := by
  rw [Vector.toList_set]
  exact gwp_cmpXchg_suc_offset (by simp) heq hsafe

end gwpLaws

end array

end NoStepIndex

end
