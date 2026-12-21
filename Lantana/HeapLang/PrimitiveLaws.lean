/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Fairness
public import Lantana.HeapLang.State
public import Lantana.ProgramLogic.WeakestPre.EctxLifting

/-! # HeapLang: the primitive laws

The primitive laws of HeapLang for `glwp`, at every bound, decoder, call specification and
hypotheses. A step of thread `i` reads its redex through the token `threadExpr i C e` and writes
the result back; it takes the thread's bill `D` with one unit of fuel for each of its
obligations and the witnesses `R` (`stepPre i D R`), and gives back the bill and the witnesses'
credits (`stepPost i D R`). A pure step updates the token with the pool
(`threadExpr_pureExecSI`), so the pure-step rules of the judgment apply to HeapLang at the token
(`glwp_pure_step`). An atomic step is a law `P -∗ (Q -∗ Φ w) -∗ glwp … e Φ`, its precondition
`P` the token, the bill and the resources of the step, its postcondition `Q` the token at the
value `w`, the bill back and the resources after: the step of the heap from its effect on the
heap (`HeapStep`, `glwp_heap_step`), fork (`glwp_fork`, whose forked thread runs at the guarded
hypotheses), `chooseNat` under the declared fair choices (`glwp_chooseNat*`, which also move
the counts of the choices) and the heap laws, after the package's `HeapLang/Laws.lean`.
See `docs/program-logic.md`, §4.

## Main statements
`threadExpr_pureExecSI`, `glwp_pure_step`, `HeapStep`, `glwp_heap_step_of_ungranted`,
`glwp_heap_step`, `glwp_fork`, `glwp_chooseNat_counts`, `glwp_chooseNat`, `glwp_chooseNat_fair`,
`glwp_chooseNat_count`, `glwp_alloc`, `glwp_free`, `glwp_load`, `glwp_store`, `glwp_xchg`,
`glwp_cmpXchg_fail`, `glwp_cmpXchg_suc`, `glwp_faa` -/

@[expose] public section

namespace Lantana.HeapLang

open Iris Iris.BI Iris.ProofMode NoStepIndex Lantana.Model
open Iris.ProgramLogic
open Iris.ProgramLogic.Language (PureExec)
open Lantana.Fairness.FairnessAssumption (CounterMove)
open Lantana.HeapLangNotation
open Ordinals (Ordinal)

variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)] [HeapLangIn B]
  [ThreadMapIn B] [TraceIn Exp State Empty B]

/-! ## The token along a pure step -/

/-- A pure step of thread `i` updates its token and its expression in the pool together. -/
instance threadExpr_pureExecSI (C : List ECtxItem) (i : ThreadId) :
    PureExecSI (fun i e => (threadExpr i C e : iProp B GF)) i where
  pureExecSI {K e₁ e₂ σ es es' tp} _ hi hstep := by
    rw [stateInterp_eq, stateInterp_eq]
    iintro ⟨Hf, Hh, Ha⟩
    ihave %hC := threadExpr_ctx tp i C K e₁ hi hstep $$ [Ha Hf]
    · iframe
    subst hC
    imod threadMapAuth_update tp i C e₁ e₂ $$ [Ha Hf] with ⟨Ha, Hf⟩
    · iframe
    imodintro
    iframe

/-! ## Pure steps -/

variable {U : Type 3 → Type 3} [InvIn GF U] {Idx : Type} [ModelIn Idx B] [FairChoices Idx]
variable {β : Bound Ordinal.{2}} {d : Label Ordinal.{2} B GF U → iProp B GF}
  {J : LCallSpec B GF Exp Val} {r g : LConf B GF Exp Val → iProp B GF} {i : ThreadId}
  {E : NSet Name} {C : List ECtxItem} {D R : OblIds} {Φ : Val → iProp B GF}

/-- `n > 0` pure steps of thread `i` at its token, paid with `n` units of fuel of its bill `D`:
the witnesses `R` get their credits, and the reduct continues at the guarded hypotheses. -/
theorem glwp_pure_step (n : Nat) (hn : 0 < n) {φ : Prop} {e₁ e₂ : Exp} [PureExec φ n e₁ e₂]
    (hφ : φ) :
    threadExpr i C e₁ ∗ thCarriers i D ∗ Obl.fuels D (n : Measure) ∗ Wit.layers R ∗
      (threadExpr i C e₂ -∗ thCarriers i D -∗ Wit.creds R -∗
        mupd β d E E (glwp β d J g g i E e₂ Φ))
      ⊢ glwp β d J r g i E e₁ Φ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  iintro ⟨HT, HD, HF, HR, H⟩
  iapply Lantana.glwp_pure_step_simple (ς := fun i e => threadExpr i C e) (m + 1) hn D R hφ
    (fun _ _ _ => keepsCrashed i _) (fun _ _ h => neverGranted_of_purePrimStep h)
  iframe HT HD HF HR
  iintro HT HD HW
  iapply H $$ HT HD [HW]
  iapply Wit.creds_of_nat
  iexact HW

/-! ## A step of the heap -/

/-- The effect on the heap of a step of the redex `e₁` from the resources `P`: from every heap
`e₁` is reducible, and each of its steps forks no thread and ends in a value `v`, with `Ψ v`. -/
def HeapStep (e₁ : Exp) (P : iProp B GF) (Ψ : Val → iProp B GF) : Prop :=
  ∀ σ₁ : State, heapInterp (H := HeapF) σ₁.heap ∗ P ⊢ ⌜BaseStep.Reducible (e₁, σ₁)⌝ ∗
    ∀ e₂ σ₂ efs, ⌜BaseStep e₁ σ₁ e₂ σ₂ efs⌝ ==∗
      ⌜efs = []⌝ ∗ ∃ v : Val, ⌜e₂ = Exp.ofVal v⌝ ∗ heapInterp (H := HeapF) σ₂.heap ∗ Ψ v

/-- A step of the redex `e₁` that forks no thread, ends in a value and, by thread `i`, grants
nothing, given its effect `hstep` on the heap and the resources `P`. -/
theorem glwp_heap_step_of_ungranted {e₁ : Exp} (he : toVal e₁ = none)
    (hng : ∀ (K : List ECtxItem) (tp : ThreadPool Exp) (σ₁ : State) (e₂ : Exp) (σ₂ : State)
      (efs : List Exp), tp[i]? = some (fill K e₁) → BaseStep e₁ σ₁ e₂ σ₂ efs →
      Fairness.Assumptions.Ungranted (Idx := Idx) (tp, σ₁) (tp.set i (fill K e₂) ++ efs, σ₂))
    (P : iProp B GF) (Ψ : Val → iProp B GF) (Φ : Val → iProp B GF)
    (hstep : HeapStep e₁ P Ψ) :
    threadExpr i C e₁ ∗ stepPre i D R ∗ P ∗
      (∀ v, threadExpr i C (Exp.ofVal v) ∗ stepPost i D R ∗ Ψ v -∗ Φ v)
      ⊢ glwp β d J r g i E e₁ Φ := by
  iintro ⟨HT, ⟨HD, HF, HR⟩, HP, HΦ⟩
  iapply glwp_lift_atomic_base_step_no_fork (E₂ := E) he (keepsCrashed i e₁)
  iintro %K %σ₁ %es %tp %hi Hσ
  rw [stateInterp_eq]
  icases Hσ with ⟨Hh, Ha⟩
  icases hstep σ₁ $$ [Hh HP] with ⟨%hred, Hstep⟩
  · iframe
  have ⟨_, _, _, _, hb⟩ := hred
  ihave %hC := threadExpr_ctx tp i C K e₁ hi (EctxLanguage.primStep_of_baseStep hb) $$ [Ha HT]
  · iframe
  subst hC
  imodintro
  isplitr
  · ipureintro
    exact hred
  iexists D
  iframe HD HF
  iexists R
  iframe HR
  iintro %es' %e₂ %σ₂ %efs %hs
  imod Hstep $$ %e₂ %σ₂ %efs %hs with ⟨%hefs, %v, %hv, Hh, HΨ⟩
  imod threadMapAuth_update tp i C e₁ e₂ $$ [Ha HT] with ⟨Ha, HT⟩
  · iframe
  imodintro
  isplitr
  · ipureintro
    exact hng _ tp σ₁ e₂ σ₂ efs hi hs
  iintro HD HW
  imodintro
  isplitr
  · ipureintro
    exact hefs
  isplitl [Hh Ha]
  · rw [stateInterp_eq]
    iframe
  subst hv
  iexists v
  isplitr
  · ipureintro
    rfl
  iapply mupd_intro
  iapply HΦ
  simp only [stepPost]
  iframe

/-- A step of the redex `e₁`, not `chooseNat`, that forks no thread and ends in a value, given its
effect `hstep` on the heap and the resources `P`. -/
theorem glwp_heap_step {e₁ : Exp} (he : toVal e₁ = none) (hne : e₁ ≠ .chooseNat)
    (P : iProp B GF) (Ψ : Val → iProp B GF) (Φ : Val → iProp B GF) (hstep : HeapStep e₁ P Ψ) :
    threadExpr i C e₁ ∗ stepPre i D R ∗ P ∗
      (∀ v, threadExpr i C (Exp.ofVal v) ∗ stepPost i D R ∗ Ψ v -∗ Φ v)
      ⊢ glwp β d J r g i E e₁ Φ :=
  glwp_heap_step_of_ungranted he (fun _ _ _ _ _ _ hi hb => move_ne_reset_of_baseStep hb hne hi)
    P Ψ Φ hstep

/-! ## Fork -/

/-- Fork: the children `K ⊆ D` move to the new thread `j` with one unit of fuel each and become
its children and its bill, with `P`; the parent keeps `D \ K` as its children and its bill. The
forked thread runs at the guarded hypotheses. -/
theorem glwp_fork (K : OblIds) (P : iProp B GF) (e : Exp) (hK : K ⊆ D) :
    ⊢ (∀ j : ThreadId, threadExpr j [] e ∗ thActive j ∗ thKids j K ∗ thCarriers j K ∗ P -∗
        glwp β d J g g j ⊤ e (lwp.liftTerm j fun _ _ => iprop(True))) -∗
      threadExpr i C hl(fork(&e)) ∗ stepPre i D R ∗ thKids i D ∗ Obl.fuels K 1 ∗ P -∗
      (threadExpr i C hl(#()) ∗ stepPost i (D \ K) R ∗ thKids i (D \ K) -∗ Φ hl_val(#())) -∗
      glwp β d J r g i E hl(fork(&e)) Φ := by
  iintro Hfork ⟨HT, ⟨HD, HF, HR⟩, HK, HFK, HP⟩ HΦ
  iapply glwp_lift_atomic_base_step (E₂ := E) rfl (keepsCrashed i _)
  iintro %K' %σ₁ %es %tp %hi Hσ
  rw [stateInterp_eq]
  icases Hσ with ⟨Hh, Ha⟩
  ihave %hC := threadExpr_ctx tp i C K' (.fork e) hi
    (EctxLanguage.primStep_of_baseStep (obs := []) (.forkS e σ₁)) $$ [Ha HT]
  · iframe
  subst hC
  imodintro
  isplitr
  · ipureintro
    exact ⟨[], _, _, _, .forkS e σ₁⟩
  iexists D
  iframe HD HF
  iexists R
  iframe HR
  iintro %es' %e₂ %σ₂ %efs %hs
  cases hs
  imod threadMapAuth_update tp i C (.fork e) hl(#()) $$ [Ha HT] with ⟨Ha, HT⟩
  · iframe
  imod threadMapAuth_fork _ e $$ Ha with ⟨Ha, Hj⟩
  imodintro
  isplitr
  · ipureintro
    exact move_ne_reset_of_baseStep (.forkS e σ₁) nofun hi
  iintro HD HW Hforks
  imodintro
  isplitl [Hh Ha]
  · rw [stateInterp_eq]
    iframe
  simp only [List.length_set, List.length_singleton, List.range_one]
  icases BigSepL.bigSepL_singleton.mp $$ Hforks with ⟨Haj, Hkj, Hbj⟩
  imod Obl.move_thread_set E (.thread i) tp.length D ∅ ∅ K hK $$ HK Hkj Hbj HFK
    with ⟨-, HK, Hkj, Hbj⟩
  imod Th.carriers_resync E i D (D \ K) $$ HD HK with ⟨HD, HK⟩
  imodintro
  isplitl [HT HD HW HK HΦ]
  · iexists Val.lit .unit
    isplitr
    · ipureintro
      rfl
    iapply HΦ
    simp only [stepPost]
    iframe
  iapply BigSepL.bigSepL_singleton.mpr
  iapply Hfork $$ %tp.length
  iframe Hj Haj HP
  isplitl [Hkj]
  · iapply Par.kids_congr _ $$ Hkj
    intro k
    simp
  · iapply Th.carriers_congr _ $$ Hbj
    intro k
    simp

/-! ## `chooseNat` -/

/-- `chooseNat` by a thread with any number of fair choices, with their counts `c` and fairness
witnesses `Rf`: the result `n` moves the counts by `mv`. -/
theorem glwp_chooseNat_counts (c : FunMap Idx Nat) (Rf : FairWitIds)
    (hc : ∀ f, (FairChoices.choice f).thread = i → (c f).isSome) :
    ⊢ threadExpr i C hl(chooseNat()) ∗ stepPre i D R ∗ Fair.counts c ∗ Fair.witnesses Rf -∗
      (∀ n : Nat, threadExpr i C hl(#(n : Int)) ∗ stepPost i D R ∗
          (∃ mv : Idx → CounterMove, ⌜FairChoices.MovesAt i n mv⌝ ∗
            Fair.counts (fun f => (c f).map (· + (mv f).grants)) ∗ Fair.outcomes mv Rf) -∗
        Φ hl_val(#(n : Int))) -∗
      glwp β d J r g i E hl(chooseNat()) Φ := by
  iintro ⟨HT, ⟨HD, HF, HR⟩, Hc, HRf⟩ HΦ
  iapply glwp_lift_step_nodes_si rfl
  iintro %K %σ₁ %es %tp %_ %hi Hσ
  rw [stateInterp_eq]
  icases Hσ with ⟨Hh, Ha⟩
  have hred : BaseStep.Reducible (Exp.chooseNat, σ₁) := ⟨[], _, _, _, .chooseNatS 0 σ₁⟩
  ihave %hC := threadExpr_ctx tp i C K _ hi
    (EctxLanguage.primStep_of_baseStep (obs := []) (.chooseNatS 0 σ₁)) $$ [Ha HT]
  · iframe
  subst hC
  iapply fupd_mask_intro Iris.Std.LawfulSet.empty_subset
  iintro Hclose
  isplitr
  · ipureintro
    exact EctxLanguage.primStep_reducible_of_baseStep_reducible hred
  iexists D, D
  iframe HD
  isplitl [HF]
  · ileft
    iframe HF
    ipureintro
    rfl
  iexists R, Rf, c
  iframe HR Hc HRf
  iintro %es' %e₂ %σ₂ %efs %hs
  have hs := EctxLanguage.baseStep_of_primStep_of_baseStep_reducible hred hs
  cases hs
  next n =>
  have hM := FairChoices.movesAt_move (Idx := Idx) (σ₁ := σ₁) (σ₂ := σ₁) n hi
  rw [List.append_nil]
  imod threadMapAuth_update tp i C .chooseNat hl(#(n : Int)) $$ [Ha HT] with ⟨Ha, HT⟩
  · iframe
  imodintro
  isplitr
  · ipureintro
    exact hM.grantsOnly.mono hc
  isplitl [Hh Ha]
  · rw [stateInterp_eq]
    iframe
  iintro HD HW Hc HRf -
  iapply mupd_intro
  iapply Th.nodes_unchanged _ (Cfg.crashed_eq_of_never not_crashed _ _)
  imod Hclose
  imodintro
  iapply mupd_intro
  isplitl
  · iapply glwp_value
    iapply HΦ $$ %n
    simp only [stepPost]
    iframe
    ipureintro
    exact hM
  · iempintro

/-- `chooseNat` by a thread with no fair choice. -/
theorem glwp_chooseNat (hi : ∀ f : Idx, (FairChoices.choice f).thread ≠ i) :
    ⊢ threadExpr i C hl(chooseNat()) ∗ stepPre i D R -∗
      (∀ n : Nat, threadExpr i C hl(#(n : Int)) ∗ stepPost i D R -∗ Φ hl_val(#(n : Int))) -∗
      glwp β d J r g i E hl(chooseNat()) Φ := by
  iintro ⟨HT, Hpre⟩ HΦ
  iapply glwp_chooseNat_counts (fun _ => none) ∅ (fun f h => absurd h (hi f)) $$ [HT Hpre]
  · iframe
    isplitl []
    · iapply Fair.counts_none
    · iapply Fair.witnesses_empty
  iintro %n ⟨HT, Hpost, -⟩
  iapply HΦ $$ %n
  iframe

/-- `chooseNat` by the thread of the fair choice `f`, its only one, with the count `e` of `f` and
a witness `k` of `f` allocated at that count. -/
theorem glwp_chooseNat_fair {f : Idx} {e : Nat} {k : FairWitId}
    (hi : (FairChoices.choice f).thread = i)
    (hf : ∀ f', (FairChoices.choice f').thread = i → f' = f) :
    ⊢ threadExpr i C hl(chooseNat()) ∗ stepPre i D R ∗ Fair.count f e ∗ Fair.wit k f e -∗
      (∀ n : Nat, threadExpr i C hl(#(n : Int)) ∗ stepPost i D R ∗
          (⌜(FairChoices.choice f).granted n⌝ ∗ Fair.count f (e + 1) ∨
            ⌜¬ (FairChoices.choice f).granted n⌝ ∗ Fair.count f e ∗ Fair.cred k 1) -∗
        Φ hl_val(#(n : Int))) -∗
      glwp β d J r g i E hl(chooseNat()) Φ := by
  classical
  iintro ⟨HT, Hpre, Hc, #Hw⟩ HΦ
  ihave Hc := (Fair.counts_singleton (B := B) (GF := GF) f e).2 $$ Hc
  iapply glwp_chooseNat_counts (Iris.Std.insert ∅ f e) {k}
    (fun g hg => by simp [hf g hg, FunMap.insert_apply]) $$ [HT Hpre Hc]
  · iframe
    iapply Fair.witnesses_singleton $$ Hw
  iintro %n ⟨HT, Hpost, %mv, %hmv, Hc, HO⟩
  icases (Fair.counts_singleton_grants (B := B) (GF := GF) mv f e).1 $$ Hc with Hc
  icases Fair.outcomes_singleton mv k f e $$ Hw HO with HO
  iapply HΦ $$ %n
  iframe HT Hpost
  by_cases hg : (FairChoices.choice f).granted n
  · rw [((hmv f).1 hi).1 hg, CounterMove.grants_reset]
    ileft
    iframe Hc
    ipureintro
    exact hg
  · rw [((hmv f).1 hi).2 hg, CounterMove.grants_drop, Nat.add_zero]
    iright
    icases Fair.count_outcome_drop f e k $$ [$Hc $HO] with ⟨Hc, Hcr⟩
    iframe Hc Hcr
    ipureintro
    exact hg

/-- `chooseNat` by the thread of the fair choice `f`, its only one, with the count `e` of `f`. -/
theorem glwp_chooseNat_count {f : Idx} {e : Nat} (hi : (FairChoices.choice f).thread = i)
    (hf : ∀ f', (FairChoices.choice f').thread = i → f' = f) :
    ⊢ threadExpr i C hl(chooseNat()) ∗ stepPre i D R ∗ Fair.count f e -∗
      (∀ n : Nat, threadExpr i C hl(#(n : Int)) ∗ stepPost i D R ∗
          (⌜(FairChoices.choice f).granted n⌝ ∗ Fair.count f (e + 1) ∨
            ⌜¬ (FairChoices.choice f).granted n⌝ ∗ Fair.count f e) -∗
        Φ hl_val(#(n : Int))) -∗
      glwp β d J r g i E hl(chooseNat()) Φ := by
  iintro ⟨HT, Hpre, Hc⟩ HΦ
  imod Fair.wit_alloc_of_count E f e $$ Hc with ⟨%k, Hc, #Hw⟩
  iapply glwp_chooseNat_fair (k := k) hi hf $$ [HT Hpre Hc]
  · iframe HT Hpre Hc Hw
  iintro %n ⟨HT, Hpost, Hn⟩
  iapply HΦ $$ %n
  iframe HT Hpost
  icases Hn with (H | ⟨Hg, Hc, -⟩)
  · ileft
    iexact H
  · iright
    iframe Hg Hc

/-! ## The heap

A law that only reads its location takes any fraction of it, `l ↦□ v` included. -/

/-- Allocation of one cell holding `v`. -/
theorem glwp_alloc (v : Val) :
    ⊢ threadExpr i C hl(ref(v(&v))) ∗ stepPre i D R -∗
      (∀ l : Loc, threadExpr i C hl(#l) ∗ stepPost i D R ∗ l ↦ v -∗ Φ hl_val(#l)) -∗
      glwp β d J r g i E hl(ref(v(&v))) Φ := by
  iintro ⟨HT, Hpre⟩ HΦ
  iapply glwp_heap_step rfl (by nofun) iprop(emp)
    (fun w => iprop(∃ l : Loc, ⌜w = hl_val(#l)⌝ ∗ l ↦ v))
  · intro σ₁
    iintro ⟨Hh, -⟩
    isplitr
    · ipureintro
      exact ⟨[], _, _, _, alloc_fresh v 1 σ₁ (by omega)⟩
    iintro %e₂ %σ₂ %efs %hs
    cases hs
    next l _ hfresh =>
    have hl : σ₁.get? l = none := by
      have := hfresh 0 (by omega) (by omega)
      rwa [loc_add_zero] at this
    imod heap_alloc (some v) hl $$ Hh with ⟨Hh, Hl⟩
    imodintro
    isplitr
    · ipureintro; trivial
    iexists hl_val(#l)
    isplitr
    · ipureintro; trivial
    rw [State.initHeap_singleton]
    iframe Hh
    iexists l
    isplitr
    · ipureintro; trivial
    iframe Hl
  iframe HT Hpre
  isplitr
  · iempintro
  iintro %w ⟨HT, Hpost, %l, %hw, Hl⟩
  subst hw
  iapply HΦ $$ %l
  iframe

/-- Freeing a cell: its points-to holds `none` after. -/
theorem glwp_free (l : Loc) (v : Val) :
    ⊢ threadExpr i C hl(free(#l)) ∗ stepPre i D R ∗ l ↦ v -∗
      (threadExpr i C hl(#()) ∗ stepPost i D R ∗ pointsTo l (DFrac.own 1) none -∗
        Φ hl_val(#())) -∗
      glwp β d J r g i E hl(free(#l)) Φ := by
  iintro ⟨HT, Hpre, Hl⟩ HΦ
  iapply glwp_heap_step rfl (by nofun) iprop(l ↦ v)
    (fun w => iprop(⌜w = hl_val(#())⌝ ∗ pointsTo l (DFrac.own 1) none))
  · intro σ₁
    iintro ⟨Hh, Hl⟩
    ihave %hl := pointsTo_lookup $$ [$Hh $Hl]
    isplitr
    · ipureintro
      exact ⟨[], _, _, _, .freeS l v σ₁ hl⟩
    iintro %e₂ %σ₂ %efs %hs
    cases hs
    imod heap_update none $$ [$Hh $Hl] with ⟨Hh, Hl⟩
    imodintro
    isplitr
    · ipureintro; trivial
    iexists hl_val(#())
    isplitr
    · ipureintro; trivial
    rw [State.initHeap_singleton]
    iframe Hh
    isplitr
    · ipureintro; trivial
    iexact Hl
  iframe HT Hpre Hl
  iintro %w ⟨HT, Hpost, %hw, Hl⟩
  subst hw
  iapply HΦ
  iframe

/-- Load at any fraction of the location. -/
theorem glwp_load (l : Loc) (dq : DFrac) (v : Val) :
    ⊢ threadExpr i C hl(!#l) ∗ stepPre i D R ∗ l ↦{dq} v -∗
      (threadExpr i C (Exp.ofVal v) ∗ stepPost i D R ∗ l ↦{dq} v -∗ Φ v) -∗
      glwp β d J r g i E hl(!#l) Φ := by
  iintro ⟨HT, Hpre, Hl⟩ HΦ
  iapply glwp_heap_step rfl (by nofun) iprop(l ↦{dq} v) (fun w => iprop(⌜w = v⌝ ∗ l ↦{dq} v))
  · intro σ₁
    iintro ⟨Hh, Hl⟩
    ihave %hl := pointsTo_lookup $$ [$Hh $Hl]
    isplitr
    · ipureintro
      exact ⟨[], _, _, _, .loadS l v σ₁ hl⟩
    iintro %e₂ %σ₂ %efs %hs
    cases hs
    next v' hget =>
    obtain rfl : v' = v := by rw [State.get?, hl] at hget; simpa using hget.symm
    imodintro
    isplitr
    · ipureintro; trivial
    iexists v'
    isplitr
    · ipureintro; trivial
    iframe Hh
    isplitr
    · ipureintro; trivial
    iexact Hl
  iframe HT Hpre Hl
  iintro %w ⟨HT, Hpost, %hw, Hl⟩
  subst hw
  iapply HΦ
  iframe

/-- Store of `v` into the whole location, which held `v'`. -/
theorem glwp_store (l : Loc) (v' v : Val) :
    ⊢ threadExpr i C hl(#l ← v(&v)) ∗ stepPre i D R ∗ l ↦ v' -∗
      (threadExpr i C hl(#()) ∗ stepPost i D R ∗ l ↦ v -∗ Φ hl_val(#())) -∗
      glwp β d J r g i E hl(#l ← v(&v)) Φ := by
  iintro ⟨HT, Hpre, Hl⟩ HΦ
  iapply glwp_heap_step rfl (by nofun) iprop(l ↦ v')
    (fun w => iprop(⌜w = hl_val(#())⌝ ∗ l ↦ v))
  · intro σ₁
    iintro ⟨Hh, Hl⟩
    ihave %hl := pointsTo_lookup $$ [$Hh $Hl]
    isplitr
    · ipureintro
      exact ⟨[], _, _, _, .storeS l v' v σ₁ hl⟩
    iintro %e₂ %σ₂ %efs %hs
    cases hs
    imod heap_update (some v) $$ [$Hh $Hl] with ⟨Hh, Hl⟩
    imodintro
    isplitr
    · ipureintro; trivial
    iexists hl_val(#())
    isplitr
    · ipureintro; trivial
    rw [State.initHeap_singleton]
    iframe Hh
    isplitr
    · ipureintro; trivial
    iexact Hl
  iframe HT Hpre Hl
  iintro %w ⟨HT, Hpost, %hw, Hl⟩
  subst hw
  iapply HΦ
  iframe

/-- Exchange: `v` goes into the whole location, which held `v'`, and `v'` is returned. -/
theorem glwp_xchg (l : Loc) (v' v : Val) :
    ⊢ threadExpr i C hl(xchg(#l, v(&v))) ∗ stepPre i D R ∗ l ↦ v' -∗
      (threadExpr i C (Exp.ofVal v') ∗ stepPost i D R ∗ l ↦ v -∗ Φ v') -∗
      glwp β d J r g i E hl(xchg(#l, v(&v))) Φ := by
  iintro ⟨HT, Hpre, Hl⟩ HΦ
  iapply glwp_heap_step rfl (by nofun) iprop(l ↦ v') (fun w => iprop(⌜w = v'⌝ ∗ l ↦ v))
  · intro σ₁
    iintro ⟨Hh, Hl⟩
    ihave %hl := pointsTo_lookup $$ [$Hh $Hl]
    isplitr
    · ipureintro
      exact ⟨[], _, _, _, .xchgS l v' v σ₁ hl⟩
    iintro %e₂ %σ₂ %efs %hs
    cases hs
    next v'' hget =>
    obtain rfl : v'' = v' := by rw [State.get?, hl] at hget; simpa using hget.symm
    imod heap_update (some v) $$ [$Hh $Hl] with ⟨Hh, Hl⟩
    imodintro
    isplitr
    · ipureintro; trivial
    iexists v''
    isplitr
    · ipureintro; trivial
    rw [State.initHeap_singleton]
    iframe Hh
    isplitr
    · ipureintro; trivial
    iexact Hl
  iframe HT Hpre Hl
  iintro %w ⟨HT, Hpost, %hw, Hl⟩
  subst hw
  iapply HΦ
  iframe

/-- A compare-and-exchange that fails, at any fraction of the location: it held `v' ≠ v₁`. -/
theorem glwp_cmpXchg_fail (l : Loc) (dq : DFrac) (v' v₁ v₂ : Val) (hne : v' ≠ v₁)
    (hsafe : Val.compareSafe v' v₁) :
    ⊢ threadExpr i C hl(cmpXchg(#l, v(&v₁), v(&v₂))) ∗ stepPre i D R ∗ l ↦{dq} v' -∗
      (threadExpr i C hl(v((&v', #false))) ∗ stepPost i D R ∗ l ↦{dq} v' -∗
        Φ hl_val((&v', #false))) -∗
      glwp β d J r g i E hl(cmpXchg(#l, v(&v₁), v(&v₂))) Φ := by
  iintro ⟨HT, Hpre, Hl⟩ HΦ
  iapply glwp_heap_step rfl (by nofun) iprop(l ↦{dq} v')
    (fun w => iprop(⌜w = hl_val((&v', #false))⌝ ∗ l ↦{dq} v'))
  · intro σ₁
    iintro ⟨Hh, Hl⟩
    ihave %hl := pointsTo_lookup $$ [$Hh $Hl]
    isplitr
    · ipureintro
      exact ⟨[], _, _, _, .cmpXchgS l v₁ v₂ v' σ₁ false hl hsafe (by simp [hne])⟩
    iintro %e₂ %σ₂ %efs %hs
    cases hs
    next vl b _ _ hget =>
    obtain rfl : vl = v' := by rw [State.get?, hl] at hget; simpa using hget.symm
    obtain rfl : b = false := by simp_all
    simp only [Bool.false_eq_true, ↓reduceIte]
    imodintro
    isplitr
    · ipureintro; trivial
    iexists hl_val((&vl, #false))
    isplitr
    · ipureintro; trivial
    iframe Hh
    isplitr
    · ipureintro; trivial
    iexact Hl
  iframe HT Hpre Hl
  iintro %w ⟨HT, Hpost, %hw, Hl⟩
  subst hw
  iapply HΦ
  iframe

/-- A compare-and-exchange that succeeds: the whole location held `v' = v₁`, and holds `v₂`
after. -/
theorem glwp_cmpXchg_suc (l : Loc) (v' v₁ v₂ : Val) (heq : v' = v₁)
    (hsafe : Val.compareSafe v' v₁) :
    ⊢ threadExpr i C hl(cmpXchg(#l, v(&v₁), v(&v₂))) ∗ stepPre i D R ∗ l ↦ v' -∗
      (threadExpr i C hl(v((&v', #true))) ∗ stepPost i D R ∗ l ↦ v₂ -∗
        Φ hl_val((&v', #true))) -∗
      glwp β d J r g i E hl(cmpXchg(#l, v(&v₁), v(&v₂))) Φ := by
  iintro ⟨HT, Hpre, Hl⟩ HΦ
  iapply glwp_heap_step rfl (by nofun) iprop(l ↦ v')
    (fun w => iprop(⌜w = hl_val((&v', #true))⌝ ∗ l ↦ v₂))
  · intro σ₁
    iintro ⟨Hh, Hl⟩
    ihave %hl := pointsTo_lookup $$ [$Hh $Hl]
    isplitr
    · ipureintro
      exact ⟨[], _, _, _, .cmpXchgS l v₁ v₂ v' σ₁ true hl hsafe (by simp [heq])⟩
    iintro %e₂ %σ₂ %efs %hs
    cases hs
    next vl b _ _ hget =>
    obtain rfl : vl = v' := by rw [State.get?, hl] at hget; simpa using hget.symm
    obtain rfl : b = true := by simp_all
    rw [State.initHeap_singleton]
    simp only [↓reduceIte]
    imod heap_update (some v₂) $$ [$Hh $Hl] with ⟨Hh, Hl⟩
    imodintro
    isplitr
    · ipureintro; trivial
    iexists hl_val((&vl, #true))
    isplitr
    · ipureintro; trivial
    iframe Hh
    isplitr
    · ipureintro; trivial
    iexact Hl
  iframe HT Hpre Hl
  iintro %w ⟨HT, Hpost, %hw, Hl⟩
  subst hw
  iapply HΦ
  iframe

/-- Fetch-and-add on the whole location, which held the integer `n₁`. -/
theorem glwp_faa (l : Loc) (n₁ n₂ : Int) :
    ⊢ threadExpr i C hl(faa(#l, #n₂)) ∗ stepPre i D R ∗ l ↦ hl_val(#n₁) -∗
      (threadExpr i C hl(#n₁) ∗ stepPost i D R ∗ l ↦ hl_val(#(n₁ + n₂)) -∗ Φ hl_val(#n₁)) -∗
      glwp β d J r g i E hl(faa(#l, #n₂)) Φ := by
  iintro ⟨HT, Hpre, Hl⟩ HΦ
  iapply glwp_heap_step rfl (by nofun) iprop(l ↦ hl_val(#n₁))
    (fun w => iprop(⌜w = hl_val(#n₁)⌝ ∗ l ↦ hl_val(#(n₁ + n₂))))
  · intro σ₁
    iintro ⟨Hh, Hl⟩
    ihave %hl := pointsTo_lookup $$ [$Hh $Hl]
    isplitr
    · ipureintro
      exact ⟨[], _, _, _, .faaS l n₁ n₂ σ₁ hl⟩
    iintro %e₂ %σ₂ %efs %hs
    cases hs
    next i₁ hget =>
    obtain rfl : i₁ = n₁ := by rw [State.get?, hl] at hget; simpa using hget.symm
    imod heap_update (some hl_val(#(i₁ + n₂))) $$ [$Hh $Hl] with ⟨Hh, Hl⟩
    imodintro
    isplitr
    · ipureintro; trivial
    iexists hl_val(#i₁)
    isplitr
    · ipureintro; trivial
    rw [State.initHeap_singleton]
    iframe Hh
    isplitr
    · ipureintro; trivial
    iexact Hl
  iframe HT Hpre Hl
  iintro %w ⟨HT, Hpost, %hw, Hl⟩
  subst hw
  iapply HΦ
  iframe

end Lantana.HeapLang

end
