/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.BaseLogic.Ghost.GenHeap
public import Lantana.BaseLogic.Ghost.GhostMap
public import Lantana.HeapLang.Fairness
public import Lantana.ProgramLogic.EctxLifting

/-! # The program logic of HeapLang: ghost state, assertions, primitive laws

The ghost state of HeapLang (the temporal layer, the heap and the map of the threads'
expressions), the token `threadExpr i C e` of a thread's expression, the state interpretation,
and the primitive laws of `lWP[J]⟨r, g⟩`. A step takes the thread's bill with one unit of fuel
for each of its obligations, and gives the bill back (`stepPre`, `stepPost`); a `chooseNat` also
takes the counts of the fair choices that the program declares.
See `docs/program-logic.md`, §4.
-/

@[expose] public noncomputable section

namespace Lantana.HeapLang

open Iris Iris.BI Iris.ProofMode Lantana Iris.ProgramLogic NoStepIndex
open Iris.ProgramLogic.PrimStep (primStep)

/-! ## Ghost state -/

/-- The heap-specific ghost state: the heap and the thread-expression map. -/
class HeapStateGS_gen (G : GSig) where
  [genHeap : genHeapGS_gen Loc (Option Val) G HeapF]
  [threadMap : GhostMapG_gen G ThreadId Exp ThreadMap]
  /-- The ghost name of the thread-expression map. -/
  threadMapName : GName

attribute [reducible, instance] HeapStateGS_gen.genHeap HeapStateGS_gen.threadMap

/-- The ghost state of HeapLang: the temporal layer and the heap state. -/
class HeapGS_gen (Lv : outParam (Type _)) (G : GSig)
    extends toTemporalGS : TemporalGS_gen Exp State Empty Lv G, toHeapStateGS : HeapStateGS_gen G

/-- The thread pool as a finite map from thread ids: thread `j` is the `j`-th expression. -/
def ThreadPool.toMap (tp : ThreadPool Exp) : ThreadMap Exp :=
  Iris.Std.FiniteMap.map_seq 0 tp

namespace ThreadPool

theorem get?_toMap (tp : ThreadPool Exp) (j : ThreadId) :
    Iris.Std.get? (toMap tp) j = tp[j]? := by
  rw [toMap, Iris.Std.LawfulFiniteMap.get?_map_seq]
  simp

theorem toMap_ext {m : ThreadMap Exp} {tp : ThreadPool Exp}
    (h : ∀ j, Iris.Std.get? m j = tp[j]?) : m = toMap tp :=
  Iris.Std.LawfulPartialMap.equiv_iff_eq.mp fun j => by rw [h, get?_toMap]

theorem toMap_set {tp : ThreadPool Exp} {j : ThreadId} (hj : j < tp.length) (e : Exp) :
    toMap (tp.set j e) = Iris.Std.insert (toMap tp) j e := by
  refine (toMap_ext fun k => ?_).symm
  rw [Iris.Std.LawfulPartialMap.get?_insert, get?_toMap, List.getElem?_set]
  by_cases hk : j = k
  · subst hk; simp [hj]
  · simp [hk]

theorem toMap_append_singleton (tp : ThreadPool Exp) (e : Exp) :
    toMap (tp ++ [e]) = Iris.Std.insert (toMap tp) tp.length e := by
  refine (toMap_ext fun k => ?_).symm
  rw [Iris.Std.LawfulPartialMap.get?_insert, get?_toMap]
  rcases Nat.lt_trichotomy k tp.length with hk | rfl | hk
  · rw [ite_eq_right (show tp.length ≠ k by omega), List.getElem?_append_left hk]
  · simp
  · rw [ite_eq_right (show tp.length ≠ k by omega), List.getElem?_eq_none (by omega),
      List.getElem?_eq_none (by simp; omega)]

theorem get?_toMap_length (tp : ThreadPool Exp) :
    Iris.Std.get? (toMap tp) tp.length = none := by
  simp [get?_toMap]

end ThreadPool

section StateInterp
variable {PROP : Type _} {GS : GSig} [GhostG PROP GS] [HeapStateGS_gen GS]

/-- Exact ownership of thread `i`'s expression: `e` in the context `C`. -/
def threadExpr (i : ThreadId) (C : List ECtxItem) (e : Exp) : PROP :=
  HeapStateGS_gen.threadMapName (G := GS) ↪◯MAP[i]{DFrac.own 1} fill C e

/-- Thread `i` has exited with the value `v`. -/
scoped notation:20 "exits " v:max " @ " i:max => threadExpr i [] (Exp.val v)

/-- The authoritative thread-expression map of the pool `tp`. -/
abbrev threadMapAuth (tp : ThreadPool Exp) : PROP :=
  HeapStateGS_gen.threadMapName (G := GS) ↪●MAP{DFrac.own 1} ThreadPool.toMap tp

/-- The state interpretation: the heap and the thread-expression map hold the state and the
pool. -/
def stateInterp (σ : State) (tp : ThreadPool Exp) : PROP :=
  iprop(genHeapInterp σ.heap ∗ threadMapAuth tp)

theorem threadExpr_fill (i : ThreadId) (C D : List ECtxItem) (e : Exp) :
    threadExpr (PROP := PROP) i C (fill D e) ⊣⊢ threadExpr i (D ++ C) e := by
  unfold threadExpr
  rw [EctxItemLanguage.fill_append]
  exact .rfl

theorem threadMapAuth_lookup (tp : ThreadPool Exp) (i : ThreadId) (C : List ECtxItem)
    (e : Exp) :
    threadMapAuth (PROP := PROP) tp ∗ threadExpr i C e ⊢ ⌜tp[i]? = some (fill C e)⌝ := by
  unfold threadExpr
  iintro ⟨Ha, Hf⟩
  ihave %h := ghost_map_lookup $$ Ha Hf
  ipureintro
  rwa [ThreadPool.get?_toMap] at h

theorem ctx_eq_of_primStep {tp : ThreadPool Exp} {i : ThreadId} {C K : List ECtxItem} {e : Exp}
    {σ : State} {es : List Empty} {e' : Exp} {σ' : State} {efs : List Exp}
    (hs : primStep (e, σ) es (e', σ', efs))
    (hC : tp[i]? = some (fill C e)) (hK : tp[i]? = some (fill K e)) : C = K :=
  EctxItemLanguage.fill_ctx_step_inj hs (Option.some.inj (hC.symm.trans hK))

theorem threadExpr_ctx (tp : ThreadPool Exp) (i : ThreadId) (C K : List ECtxItem) (e : Exp)
    {σ : State} {es : List Empty} {e' : Exp} {σ' : State} {efs : List Exp}
    (hK : tp[i]? = some (fill K e)) (hs : primStep (e, σ) es (e', σ', efs)) :
    threadMapAuth (PROP := PROP) tp ∗ threadExpr i C e ⊢ ⌜C = K⌝ := by
  iintro H
  ihave %hC := threadMapAuth_lookup tp i C e $$ H
  ipureintro
  exact ctx_eq_of_primStep hs hC hK

theorem threadMapAuth_update (tp : ThreadPool Exp) (i : ThreadId) (C : List ECtxItem)
    (e e' : Exp) :
    threadMapAuth (PROP := PROP) tp ∗ threadExpr i C e ⊢
      |==> (threadMapAuth (tp.set i (fill C e')) ∗ threadExpr i C e') := by
  iintro ⟨Ha, Hf⟩
  ihave %h : ⌜tp[i]? = some (fill C e)⌝ $$ [Ha Hf]
  · iapply threadMapAuth_lookup
    iframe
  unfold threadExpr
  imod ghost_map_update (fill C e') $$ Ha Hf with ⟨Ha, Hf⟩
  imodintro
  iframe Hf
  simp only [threadMapAuth, ThreadPool.toMap_set (List.getElem?_eq_some_iff.mp h).1]
  iexact Ha

theorem threadMapAuth_fork (tp : ThreadPool Exp) (e : Exp) :
    threadMapAuth (PROP := PROP) tp ⊢
      |==> (threadMapAuth (tp ++ [e]) ∗ threadExpr tp.length [] e) := by
  iintro Ha
  unfold threadExpr
  imod ghost_map_insert tp.length e (ThreadPool.get?_toMap_length tp) $$ Ha with ⟨Ha, Hf⟩
  imodintro
  simp only [threadMapAuth, ThreadPool.toMap_append_singleton, EctxItemLanguage.fill_nil]
  iframe

theorem threadExpr_read (σ : State) (tp : ThreadPool Exp) (i : ThreadId) (C : List ECtxItem)
    (e : Exp) :
    stateInterp (PROP := PROP) σ tp ⊢ threadExpr i C e -∗ ⌜tp[i]? = some (fill C e)⌝ := by
  unfold stateInterp
  iintro ⟨-, Ha⟩ Hf
  iapply threadMapAuth_lookup
  iframe

theorem pointsTo_stateInterp (σ : State) (tp : ThreadPool Exp) (l : Loc) (dq : DFrac) (v : Val) :
    stateInterp (PROP := PROP) σ tp ∗ l ↦{dq} some v ⊢ ⌜PointsToSat l dq v σ tp⌝ := by
  unfold stateInterp genHeapInterp pointsTo
  iintro ⟨⟨⟨%m, -, Hh, -⟩, -⟩, Hl⟩
  ihave %h := ghost_map_lookup $$ Hh Hl
  ipureintro
  exact h

/-- A points-to is two halves. -/
theorem pointsTo_halves (l : Loc) (v : Option Val) :
    l ↦ v ⊣⊢@{PROP} l ↦{.own (1 : Qp).half} v ∗ l ↦{.own (1 : Qp).half} v := by
  have h := (inferInstance : Fractional fun q => (l ↦{.own q} v : PROP)).fractional
    (1 : Qp).half (1 : Qp).half
  rw [Qp.half_add_half] at h
  exact h

/-- A points-to is a quarter and three quarters. -/
theorem pointsTo_quarters (l : Loc) (v : Option Val) :
    l ↦ v ⊣⊢@{PROP} l ↦{.own Qp.quarter} v ∗ l ↦{.own Qp.threeQuarters} v := by
  have h := (inferInstance : Fractional fun q => (l ↦{.own q} v : PROP)).fractional
    Qp.quarter Qp.threeQuarters
  rw [Qp.quarter_add_threeQuarters] at h
  exact h

theorem threadExpr_stateInterp (σ : State) (tp : ThreadPool Exp) (i : ThreadId)
    (C : List ECtxItem) (e : Exp) :
    stateInterp (PROP := PROP) σ tp ∗ threadExpr i C e ⊢ ⌜ThreadExprSat i C e σ tp⌝ := by
  iintro ⟨Hσ, Hf⟩
  ihave %h := threadExpr_read σ tp i C e $$ Hσ Hf
  ipureintro
  exact threadExprSat_iff.mpr h

theorem genHeapInterp_lookup (σ : State) (l : Loc) (dq : DFrac) (v : Option Val) :
    (genHeapInterp σ.heap : PROP) ∗ l ↦{dq} v ⊢ ⌜σ.get? l = some v⌝ := by
  unfold genHeapInterp pointsTo
  iintro ⟨⟨%m, -, Hh, -⟩, Hl⟩
  iapply ghost_map_lookup $$ Hh Hl

end StateInterp

/-- The state interpretation class of HeapLang: it ignores the events, of which there are
none. -/
instance instStateInterp {PROP : Type _} {GS : GSig} [GhostG PROP GS] [HeapStateGS_gen GS] :
    StateInterp_gen Exp State Empty PROP :=
  ⟨fun σ _ tp => stateInterp σ tp⟩

/-- HeapLang's instance of the program logic: forked threads have the postcondition `True`. -/
instance instLantanaGS {Lv : Type _} {PROP : Type _} {GS : GSig} [GhostG PROP GS]
    [HeapGS_gen Lv GS] : LantanaGS_gen Exp State Empty Val Lv PROP where
  toTemporalGS := inferInstance
  toStateInterp := instStateInterp
  forkPost _ _ := iprop(True)

section Unfold
variable {PROP : Type _} {GS : GSig} [GhostG PROP GS] [HeapStateGS_gen GS]

theorem stateInterp_unfold (σ : State) (es : List Empty) (tp : ThreadPool Exp) :
    StateInterp_gen.stateInterp (Expr := Exp) (PROP := PROP) σ es tp ⊣⊢
      genHeapInterp σ.heap ∗ threadMapAuth tp :=
  .rfl

end Unfold

/-- A pure step of thread `i` updates its token and the pool together. -/
instance threadExpr_pureExecSI {Lv : Type _} {PROP : Type _} {GS : GSig} {Nm K : Type _}
    [LogicG PROP GS Nm K] [HeapGS_gen Lv GS] (C : List ECtxItem) (i : ThreadId) :
    PureExecSI (PROP := PROP) (fun i e => threadExpr i C e) i where
  pureExecSI {K e₁ e₂ σ es es' tp} _ hi hstep := by
    iintro ⟨Hf, Hσ⟩
    icases (stateInterp_unfold σ es tp).mp $$ Hσ with ⟨Hh, Ha⟩
    ihave %hC := threadExpr_ctx tp i C K e₁ hi hstep $$ [Ha Hf]
    · iframe
    subst hC
    imod threadMapAuth_update tp i C e₁ e₂ $$ [Ha Hf] with ⟨Ha, Hf⟩
    · iframe
    imodintro
    iframe Hf
    iapply (stateInterp_unfold σ _ _).mpr
    iframe

theorem keepsCrashed (i : ThreadId) (e : Exp) : KeepsCrashed i e :=
  KeepsCrashed.of_never not_crashed i e

theorem staysCrashed (i : ThreadId) (ρ₁ ρ₂ : Cfg Exp State) : Cfg.StaysCrashed i ρ₁ ρ₂ :=
  Cfg.staysCrashed_of_never not_crashed i ρ₁ ρ₂

/-! ## The primitive laws -/

section Laws

open Ordinals Ordinal
open Lantana.Fairness.FairnessAssumption (CounterMove)

variable {Lv : Type _} {PROP : Type _} {GS : GSig} {Nm K : Type _} [LogicG PROP GS Nm K]
  {Idx : Type} [DecGS PROP K] [ModelGS_gen Idx GS] [HeapGS_gen Lv GS]
  [TemporalInterp_gen Exp State Empty PROP] [FairChoices Idx]
variable {s : Stuckness} {i : ThreadId} {E : CoPset} {C : List ECtxItem} {G R : OblIds}
  {J : lwp.CallSpec_gen Exp Val PROP} {r g : lwp.Hyp_gen Exp Val PROP}

/-- What a step takes: the bill of the thread with one unit of fuel for each of its obligations,
and witnesses. -/
abbrev stepPre (i : ThreadId) (G R : OblIds) : PROP :=
  iprop(thCarriers i G ∗ Obl.fuels G 1 ∗ Wit.layers R)

/-- What a step gives back: the bill, the witnesses' credits. -/
abbrev stepPost (i : ThreadId) (G R : OblIds) : PROP :=
  iprop(thCarriers i G ∗ Wit.creds R)

/-- The effect on the heap of a step of the redex `e₁` from the resources `H`: from every heap
`e₁` is reducible, and each of its steps forks no thread and ends in a value `v`, with `Ψ v`. -/
def HeapStep (e₁ : Exp) (H : PROP) (Ψ : Val → PROP) : Prop :=
  ∀ σ₁ : State, genHeapInterp σ₁.heap ∗ H ⊢ ⌜BaseStep.Reducible (e₁, σ₁)⌝ ∗
    ∀ e₂ σ₂ efs, ⌜BaseStep e₁ σ₁ e₂ σ₂ efs⌝ ==∗
      ⌜efs = []⌝ ∗ ∃ v : Val, ⌜e₂ = Exp.val v⌝ ∗ genHeapInterp σ₂.heap ∗ Ψ v

/-- A step of the redex `e₁` that forks no thread, ends in a value and, by thread `i`, grants
nothing, given its effect `hstep` on the heap and the resources `H`. -/
theorem lwp_heap_step_of_ungranted {e₁ : Exp} (he : toVal e₁ = none)
    (hng : ∀ (K : List ECtxItem) (tp : ThreadPool Exp) (σ₁ : State) (e₂ : Exp) (σ₂ : State)
      (efs : List Exp), tp[i]? = some (fill K e₁) → BaseStep e₁ σ₁ e₂ σ₂ efs →
      Fairness.Assumptions.Ungranted (Idx := Idx) (tp, σ₁) (tp.set i (fill K e₂) ++ efs, σ₂))
    (H : PROP) (Ψ : Val → PROP) (Φ : Val → PROP)
    (hstep : HeapStep e₁ H Ψ) :
    threadExpr i C e₁ ∗ stepPre i G R ∗ H ∗
      (∀ v, threadExpr i C (.val v) ∗ stepPost i G R ∗ Ψ v -∗ Φ v)
      ⊢ lWP[J]⟨r, g⟩ e₁ @ s; i; E {{ Φ }} := by
  iintro ⟨HT, ⟨HG, HF, HR⟩, HH, HΦ⟩
  iapply lwp_lift_atomic_base_step_no_fork he (keepsCrashed i e₁)
  iintro %K %σ₁ %es %tp %hi Hσ
  icases (stateInterp_unfold σ₁ es tp).mp $$ Hσ with ⟨Hh, Ha⟩
  icases hstep σ₁ $$ [Hh HH] with ⟨%hred, Hstep⟩
  · iframe
  have ⟨_, _, _, _, hb⟩ := hred
  ihave %hC := threadExpr_ctx tp i C K e₁ hi (EctxLanguage.primStep_of_baseStep hb) $$ [Ha HT]
  · iframe
  subst hC
  imodintro
  isplitr
  · ipureintro
    exact hred
  iexists G
  iframe HG HF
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
  iintro HG HW
  imodintro
  isplitr
  · ipureintro
    exact hefs
  isplitl [Hh Ha]
  · iapply (stateInterp_unfold σ₂ _ _).mpr
    iframe
  subst hv
  iexists v
  isplitr
  · ipureintro
    rfl
  iapply mupd_intro
  iapply HΦ
  isplitl [HT]
  · iexact HT
  isplitl [HG HW]
  · isplitl [HG]
    · iexact HG
    · iexact HW
  · iexact HΨ

/-- A step of the redex `e₁`, not `chooseNat`, that forks no thread and ends in a value, given its
effect `hstep` on the heap and the resources `H`. -/
theorem lwp_heap_step {e₁ : Exp} (he : toVal e₁ = none) (hne : e₁ ≠ .chooseNat) (H : PROP)
    (Ψ : Val → PROP) (Φ : Val → PROP)
    (hstep : HeapStep e₁ H Ψ) :
    threadExpr i C e₁ ∗ stepPre i G R ∗ H ∗
      (∀ v, threadExpr i C (.val v) ∗ stepPost i G R ∗ Ψ v -∗ Φ v)
      ⊢ lWP[J]⟨r, g⟩ e₁ @ s; i; E {{ Φ }} :=
  lwp_heap_step_of_ungranted he (fun _ _ _ _ _ _ hi hb => move_ne_reset_of_baseStep hb hne hi)
    H Ψ Φ hstep

theorem lwp_pure_step (n : Nat) (e₁ e₂ : Exp) (φ : Prop) (Φ : Val → PROP)
    [Language.PureExec φ n e₁ e₂] (hφ : φ) (hn : 0 < n) :
    threadExpr i C e₁ ∗ thCarriers i G ∗ Obl.fuels G n ∗ Wit.layers R ∗
      (threadExpr i C e₂ -∗ thCarriers i G -∗ Wit.creds R -∗
        |={E}=>m lWP[J]⟨g, g⟩ e₂ @ s; i; E {{ Φ }})
      ⊢ lWP[J]⟨r, g⟩ e₁ @ s; i; E {{ Φ }} := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  iintro ⟨HT, HG, HF, HR, H⟩
  iapply Lantana.lwp_pure_step_simple (ς := fun i e => threadExpr i C e) (m + 1) hn G R hφ
    (fun _ _ _ => keepsCrashed i _) (fun _ _ h => neverGranted_of_purePrimStep h)
  iframe HT HG HF HR
  iintro HT HG HW
  iapply H $$ HT HG [HW]
  iapply Wit.creds_of_nat
  iexact HW

/-- Fork: the children `K ⊆ G` move to the new thread with one unit of fuel each and become its
children and its bill; the parent keeps `G \ K` as its children and its bill. -/
theorem lwp_fork (K : OblIds) (P : PROP) (e : Exp) (hK : K ⊆ G) :
    (∀ j : ThreadId,
        l⟦J⟧⟨g, g⟩{{{ threadExpr j [] e ∗ thActive j ∗ thKids j K ∗ thCarriers j K ∗ P }}}
          e @ s; j; ⊤
        l{{{ v, RET v; lwp.liftTerm j (fun _ _ => iprop(True)) v }}})
      ⊢@{PROP} l⟦J⟧⟨r, g⟩{{{ threadExpr i C (.fork e) ∗ stepPre i G R ∗ thKids i G ∗
            Obl.fuels K 1 ∗ P }}}
          (Exp.fork e) @ s; i; E
        l{{{ RET Val.lit .unit; threadExpr i C (.val (.lit .unit)) ∗ stepPost i (G \ K) R ∗
          thKids i (G \ K) }}} := by
  iintro #Hfork !> %Φ ⟨HT, ⟨HB, HF, HR⟩, HG, HK, HP⟩ HΦ
  iapply lwp_lift_atomic_base_step rfl (keepsCrashed i _)
  iintro %K' %σ₁ %es %tp %hi Hσ
  icases (stateInterp_unfold σ₁ es tp).mp $$ Hσ with ⟨Hh, Ha⟩
  ihave %hC := threadExpr_ctx tp i C K' (.fork e) hi
    (EctxLanguage.primStep_of_baseStep (obs := []) (.forkS e σ₁)) $$ [Ha HT]
  · iframe
  subst hC
  imodintro
  isplitr
  · ipureintro
    exact ⟨[], _, _, _, .forkS e σ₁⟩
  iexists G
  iframe HB HF
  iexists R
  iframe HR
  iintro %es' %e₂ %σ₂ %efs %hs
  cases hs
  imod threadMapAuth_update tp i C (.fork e) (.val (.lit .unit)) $$ [Ha HT] with ⟨Ha, HT⟩
  · iframe
  imod threadMapAuth_fork _ e $$ Ha with ⟨Ha, Hj⟩
  imodintro
  isplitr
  · ipureintro
    exact move_ne_reset_of_baseStep (.forkS e σ₁) nofun hi
  iintro HB HW Hforks
  imodintro
  isplitl [Hh Ha]
  · iapply (stateInterp_unfold σ₁ _ _).mpr
    iframe
  simp only [List.length_set, List.length_singleton, List.range_one]
  icases BigSepL.bigSepL_singleton.mp $$ Hforks with ⟨Haj, Hkj, Hbj⟩
  imod Obl.move_thread_set E (.thread i) tp.length G ∅ ∅ K hK $$ HG Hkj Hbj HK
    with ⟨-, HG, Hkj, Hbj⟩
  imod Th.carriers_resync E i G (G \ K) $$ HB HG with ⟨HB, HG⟩
  imodintro
  isplitl [HT HB HW HG HΦ]
  · iexists .lit .unit
    isplitr
    · ipureintro
      rfl
    iapply HΦ
    simp only [stepPost]
    iframe
  iapply BigSepL.bigSepL_singleton.mpr
  iapply Hfork $$ %tp.length %_ [Hj Haj Hkj Hbj HP]
  · iframe Hj Haj HP
    isplitl [Hkj]
    · iapply Par.kids_congr _ $$ Hkj
      intro k
      simp
    · iapply Th.carriers_congr _ $$ Hbj
      intro k
      simp
  · iintro %v Hv
    iexact Hv

/-- `chooseNat` by a thread with any number of fair choices, with their counts `c` and fairness
witnesses. -/
theorem lwp_chooseNat_counts (c : FunMap Idx Nat) (Rf : FairWitIds)
    (hc : ∀ f, (FairChoices.choice f).thread = i → (c f).isSome) :
    ⊢@{PROP} l⟦J⟧⟨r, g⟩{{{ threadExpr i C .chooseNat ∗ stepPre i G R ∗ Fair.counts c ∗
          Fair.witnesses Rf }}}
        Exp.chooseNat @ s; i; E
      l{{{ (n : Nat), RET Val.lit (.int n); threadExpr i C (.val (.lit (.int n))) ∗
        stepPost i G R ∗ ∃ mv : Idx → CounterMove, ⌜FairChoices.MovesAt i n mv⌝ ∗
          Fair.counts (fun f => (c f).map (· + (mv f).grants)) ∗ Fair.outcomes mv Rf }}} := by
  iintro !> %Φ ⟨HT, ⟨HG, HF, HR⟩, Hc, HRf⟩ HΦ
  iapply lwp_lift_step_nodes_si rfl
  iintro %K %σ₁ %es %tp %_ %hi Hσ
  icases (stateInterp_unfold σ₁ es tp).mp $$ Hσ with ⟨Hh, Ha⟩
  have hred : BaseStep.Reducible (Exp.chooseNat, σ₁) := ⟨[], _, _, _, .chooseNatS 0 σ₁⟩
  ihave %hC := threadExpr_ctx tp i C K _ hi
    (EctxLanguage.primStep_of_baseStep (obs := []) (.chooseNatS 0 σ₁)) $$ [Ha HT]
  · iframe
  subst hC
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  isplitr
  · ipureintro
    cases s
    · exact EctxLanguage.primStep_reducible_of_baseStep_reducible hred
    · trivial
  iexists G, G
  iframe HG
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
  imod threadMapAuth_update tp i C .chooseNat (.val (.lit (.int n))) $$ [Ha HT] with ⟨Ha, HT⟩
  · iframe
  imodintro
  isplitr
  · ipureintro
    exact hM.grantsOnly.mono hc
  isplitl [Hh Ha]
  · iapply (stateInterp_unfold σ₁ _ _).mpr
    iframe
  iintro HG HW Hc HRf -
  iapply mupd_intro
  iapply Th.nodes_unchanged _ (Cfg.crashed_eq_of_never not_crashed _ _)
  imod Hclose
  imodintro
  iapply mupd_intro
  isplitl
  · iapply lwp_value'
    iapply HΦ $$ %n
    simp only [stepPost]
    iframe
    ipureintro
    exact hM
  · iempintro

/-- `chooseNat` by a thread with no fair choice. -/
theorem lwp_chooseNat (hi : ∀ f : Idx, (FairChoices.choice f).thread ≠ i) :
    ⊢@{PROP} l⟦J⟧⟨r, g⟩{{{ threadExpr i C .chooseNat ∗ stepPre i G R }}}
        Exp.chooseNat @ s; i; E
      l{{{ (n : Nat), RET Val.lit (.int n); threadExpr i C (.val (.lit (.int n))) ∗
        stepPost i G R }}} := by
  iintro !> %Φ ⟨HT, Hpre⟩ HΦ
  imod Fair.counts_none (PROP := PROP) (Idx := Idx) with Hc
  iapply lwp_chooseNat_counts (fun _ => none) ∅ (fun f h => absurd h (hi f))
    $$ [HT Hpre Hc]
  · iframe
    iapply Fair.witnesses_empty
  iintro %n ⟨HT, Hpost, -⟩
  iapply HΦ $$ %n
  iframe

/-- `chooseNat` by the thread of the fair choice `f`, its only one, with the count of `f` and a
witness of `f` allocated at that count. -/
theorem lwp_chooseNat_fair {f : Idx} {e : Nat} {k : FairWitId}
    (hi : (FairChoices.choice f).thread = i)
    (hf : ∀ g, (FairChoices.choice g).thread = i → g = f) :
    ⊢@{PROP} l⟦J⟧⟨r, g⟩{{{ threadExpr i C .chooseNat ∗ stepPre i G R ∗ Fair.count f e ∗
          Fair.wit k f e }}}
        Exp.chooseNat @ s; i; E
      l{{{ (n : Nat), RET Val.lit (.int n); threadExpr i C (.val (.lit (.int n))) ∗
        stepPost i G R ∗
        (⌜(FairChoices.choice f).granted n⌝ ∗ Fair.count f (e + 1) ∨
         ⌜¬ (FairChoices.choice f).granted n⌝ ∗ Fair.count f e ∗ Fair.cred k 1) }}} := by
  classical
  iintro !> %Φ ⟨HT, Hpre, Hc, #Hw⟩ HΦ
  ihave Hc := (Fair.counts_singleton (PROP := PROP) f e).2 $$ Hc
  iapply lwp_chooseNat_counts (Iris.Std.insert ∅ f e) {k}
    (fun g hg => by simp [hf g hg, FunMap.insert_apply]) $$ [HT Hpre Hc]
  · iframe
    iapply Fair.witnesses_singleton $$ Hw
  iintro %n ⟨HT, Hpost, %mv, %hmv, Hc, HO⟩
  icases (Fair.counts_singleton_grants (PROP := PROP) mv f e).1 $$ Hc with Hc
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

/-- `chooseNat` by the thread of the fair choice `f`, its only one, with the count of `f`. -/
theorem lwp_chooseNat_count {f : Idx} {e : Nat} (hi : (FairChoices.choice f).thread = i)
    (hf : ∀ g, (FairChoices.choice g).thread = i → g = f) :
    ⊢@{PROP} l⟦J⟧⟨r, g⟩{{{ threadExpr i C .chooseNat ∗ stepPre i G R ∗ Fair.count f e }}}
        Exp.chooseNat @ s; i; E
      l{{{ (n : Nat), RET Val.lit (.int n); threadExpr i C (.val (.lit (.int n))) ∗
        stepPost i G R ∗
        (⌜(FairChoices.choice f).granted n⌝ ∗ Fair.count f (e + 1) ∨
         ⌜¬ (FairChoices.choice f).granted n⌝ ∗ Fair.count f e) }}} := by
  iintro !> %Φ ⟨HT, Hpre, Hc⟩ HΦ
  imod Fair.wit_alloc_of_count E f e $$ Hc with ⟨%k, Hc, #Hw⟩
  iapply lwp_chooseNat_fair (k := k) hi hf $$ [HT Hpre Hc]
  · iframe HT Hpre Hc Hw
  iintro %n ⟨HT, Hpost, Hn⟩
  iapply HΦ $$ %n
  iframe HT Hpost
  icases Hn with (H | ⟨Hg, Hc, -⟩)
  · ileft
    iexact H
  · iright
    iframe Hg Hc

theorem lwp_alloc (v : Val) :
    ⊢@{PROP} l⟦J⟧⟨r, g⟩{{{ threadExpr i C (.allocN (.val (.lit (.int 1))) (.val v)) ∗
          stepPre i G R }}}
        (Exp.allocN (.val (.lit (.int 1))) (.val v)) @ s; i; E
      l{{{ (l : Loc), RET Val.lit (.loc l); threadExpr i C (.val (.lit (.loc l))) ∗
        stepPost i G R ∗ l ↦ some v ∗ metaToken l ⊤ }}} := by
  iintro !> %Φ ⟨HT, Hpre⟩ HΦ
  iapply lwp_heap_step rfl (by nofun) iprop(emp)
    (fun w => iprop(∃ l : Loc, ⌜w = .lit (.loc l)⌝ ∗ l ↦ some v ∗ metaToken l ⊤))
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
      rwa [Loc.add_zero] at this
    imod genHeap_alloc (v := some v) hl $$ Hh with ⟨Hh, Hl, Hm⟩
    imodintro
    isplitr
    · ipureintro; trivial
    iexists .lit (.loc l)
    isplitr
    · ipureintro; trivial
    rw [State.initHeap_singleton]
    iframe Hh
    iexists l
    isplitr
    · ipureintro; trivial
    iframe Hl Hm
  iframe HT Hpre
  isplitr
  · iempintro
  iintro %w ⟨HT, Hpost, %l, %hw, Hl⟩
  subst hw
  iapply HΦ $$ %l
  iframe

theorem lwp_free (l : Loc) (v : Val) :
    ⊢@{PROP} l⟦J⟧⟨r, g⟩{{{ threadExpr i C (.free (.val (.lit (.loc l)))) ∗ stepPre i G R ∗
          l ↦ some v }}}
        (Exp.free (.val (.lit (.loc l)))) @ s; i; E
      l{{{ RET Val.lit .unit; threadExpr i C (.val (.lit .unit)) ∗ stepPost i G R ∗
        l ↦ (none : Option Val) }}} := by
  iintro !> %Φ ⟨HT, Hpre, Hl⟩ HΦ
  iapply lwp_heap_step rfl (by nofun) iprop(l ↦ some v)
    (fun w => iprop(⌜w = .lit .unit⌝ ∗ l ↦ (none : Option Val)))
  · intro σ₁
    iintro ⟨Hh, Hl⟩
    ihave %hl : ⌜σ₁.get? l = some (some v)⌝ $$ [Hh Hl]
    · iapply genHeapInterp_lookup
      iframe
    isplitr
    · ipureintro
      exact ⟨[], _, _, _, .freeS l v σ₁ hl⟩
    iintro %e₂ %σ₂ %efs %hs
    cases hs
    imod genHeap_update (v₂ := none) $$ [$Hh $Hl] with ⟨Hh, Hl⟩
    imodintro
    isplitr
    · ipureintro; trivial
    iexists .lit .unit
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

theorem lwp_load (l : Loc) (dq : DFrac) (v : Val) :
    ⊢@{PROP} l⟦J⟧⟨r, g⟩{{{ threadExpr i C (.load (.val (.lit (.loc l)))) ∗ stepPre i G R ∗
          l ↦{dq} some v }}}
        (Exp.load (.val (.lit (.loc l)))) @ s; i; E
      l{{{ RET v; threadExpr i C (.val v) ∗ stepPost i G R ∗ l ↦{dq} some v }}} := by
  iintro !> %Φ ⟨HT, Hpre, Hl⟩ HΦ
  iapply lwp_heap_step rfl (by nofun) iprop(l ↦{dq} some v)
    (fun w => iprop(⌜w = v⌝ ∗ l ↦{dq} some v))
  · intro σ₁
    iintro ⟨Hh, Hl⟩
    ihave %hl : ⌜σ₁.get? l = some (some v)⌝ $$ [Hh Hl]
    · iapply genHeapInterp_lookup
      iframe
    isplitr
    · ipureintro
      exact ⟨[], _, _, _, .loadS l v σ₁ hl⟩
    iintro %e₂ %σ₂ %efs %hs
    cases hs
    next v' hget =>
    obtain rfl : v' = v := by rw [hl] at hget; simpa using hget.symm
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

theorem lwp_store (l : Loc) (v' v : Val) :
    ⊢@{PROP} l⟦J⟧⟨r, g⟩{{{ threadExpr i C (.store (.val (.lit (.loc l))) (.val v)) ∗
          stepPre i G R ∗ l ↦ some v' }}}
        (Exp.store (.val (.lit (.loc l))) (.val v)) @ s; i; E
      l{{{ RET Val.lit .unit; threadExpr i C (.val (.lit .unit)) ∗ stepPost i G R ∗
        l ↦ some v }}} := by
  iintro !> %Φ ⟨HT, Hpre, Hl⟩ HΦ
  iapply lwp_heap_step rfl (by nofun) iprop(l ↦ some v')
    (fun w => iprop(⌜w = .lit .unit⌝ ∗ l ↦ some v))
  · intro σ₁
    iintro ⟨Hh, Hl⟩
    ihave %hl : ⌜σ₁.get? l = some (some v')⌝ $$ [Hh Hl]
    · iapply genHeapInterp_lookup
      iframe
    isplitr
    · ipureintro
      exact ⟨[], _, _, _, .storeS l v' v σ₁ hl⟩
    iintro %e₂ %σ₂ %efs %hs
    cases hs
    imod genHeap_update (v₂ := some v) $$ [$Hh $Hl] with ⟨Hh, Hl⟩
    imodintro
    isplitr
    · ipureintro; trivial
    iexists .lit .unit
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

theorem lwp_xchg (l : Loc) (v' v : Val) :
    ⊢@{PROP} l⟦J⟧⟨r, g⟩{{{ threadExpr i C (.xchg (.val (.lit (.loc l))) (.val v)) ∗
          stepPre i G R ∗ l ↦ some v' }}}
        (Exp.xchg (.val (.lit (.loc l))) (.val v)) @ s; i; E
      l{{{ RET v'; threadExpr i C (.val v') ∗ stepPost i G R ∗ l ↦ some v }}} := by
  iintro !> %Φ ⟨HT, Hpre, Hl⟩ HΦ
  iapply lwp_heap_step rfl (by nofun) iprop(l ↦ some v')
    (fun w => iprop(⌜w = v'⌝ ∗ l ↦ some v))
  · intro σ₁
    iintro ⟨Hh, Hl⟩
    ihave %hl : ⌜σ₁.get? l = some (some v')⌝ $$ [Hh Hl]
    · iapply genHeapInterp_lookup
      iframe
    isplitr
    · ipureintro
      exact ⟨[], _, _, _, .xchgS l v' v σ₁ hl⟩
    iintro %e₂ %σ₂ %efs %hs
    cases hs
    next v'' hget =>
    obtain rfl : v'' = v' := by rw [hl] at hget; simpa using hget.symm
    imod genHeap_update (v₂ := some v) $$ [$Hh $Hl] with ⟨Hh, Hl⟩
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

theorem lwp_cmpXchg_fail (l : Loc) (dq : DFrac) (v' v₁ v₂ : Val) (hne : v' ≠ v₁)
    (hsafe : Val.compareSafe v' v₁) :
    ⊢@{PROP} l⟦J⟧⟨r, g⟩{{{ threadExpr i C (.cmpXchg (.val (.lit (.loc l))) (.val v₁) (.val v₂)) ∗
          stepPre i G R ∗ l ↦{dq} some v' }}}
        (Exp.cmpXchg (.val (.lit (.loc l))) (.val v₁) (.val v₂)) @ s; i; E
      l{{{ RET Val.pair v' (.lit (.bool false));
        threadExpr i C (.val (.pair v' (.lit (.bool false)))) ∗ stepPost i G R ∗
        l ↦{dq} some v' }}} := by
  iintro !> %Φ ⟨HT, Hpre, Hl⟩ HΦ
  iapply lwp_heap_step rfl (by nofun) iprop(l ↦{dq} some v')
    (fun w => iprop(⌜w = Val.pair v' (.lit (.bool false))⌝ ∗ l ↦{dq} some v'))
  · intro σ₁
    iintro ⟨Hh, Hl⟩
    ihave %hl : ⌜σ₁.get? l = some (some v')⌝ $$ [Hh Hl]
    · iapply genHeapInterp_lookup
      iframe
    isplitr
    · ipureintro
      exact ⟨[], _, _, _, .cmpXchgS l v₁ v₂ v' σ₁ false hl hsafe (by simp [hne])⟩
    iintro %e₂ %σ₂ %efs %hs
    cases hs
    next vl b _ _ hget =>
    obtain rfl : vl = v' := by rw [hl] at hget; simpa using hget.symm
    obtain rfl : b = false := by simp_all
    simp only [Bool.false_eq_true, ↓reduceIte]
    imodintro
    isplitr
    · ipureintro; trivial
    iexists .pair vl (.lit (.bool false))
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

theorem lwp_cmpXchg_suc (l : Loc) (v' v₁ v₂ : Val) (heq : v' = v₁)
    (hsafe : Val.compareSafe v' v₁) :
    ⊢@{PROP} l⟦J⟧⟨r, g⟩{{{ threadExpr i C (.cmpXchg (.val (.lit (.loc l))) (.val v₁) (.val v₂)) ∗
          stepPre i G R ∗ l ↦ some v' }}}
        (Exp.cmpXchg (.val (.lit (.loc l))) (.val v₁) (.val v₂)) @ s; i; E
      l{{{ RET Val.pair v' (.lit (.bool true));
        threadExpr i C (.val (.pair v' (.lit (.bool true)))) ∗ stepPost i G R ∗
        l ↦ some v₂ }}} := by
  iintro !> %Φ ⟨HT, Hpre, Hl⟩ HΦ
  iapply lwp_heap_step rfl (by nofun) iprop(l ↦ some v')
    (fun w => iprop(⌜w = Val.pair v' (.lit (.bool true))⌝ ∗ l ↦ some v₂))
  · intro σ₁
    iintro ⟨Hh, Hl⟩
    ihave %hl : ⌜σ₁.get? l = some (some v')⌝ $$ [Hh Hl]
    · iapply genHeapInterp_lookup
      iframe
    isplitr
    · ipureintro
      exact ⟨[], _, _, _, .cmpXchgS l v₁ v₂ v' σ₁ true hl hsafe (by simp [heq])⟩
    iintro %e₂ %σ₂ %efs %hs
    cases hs
    next vl b _ _ hget =>
    obtain rfl : vl = v' := by rw [hl] at hget; simpa using hget.symm
    obtain rfl : b = true := by simp_all
    rw [State.initHeap_singleton]
    simp only [↓reduceIte]
    imod genHeap_update (v₂ := some v₂) $$ [$Hh $Hl] with ⟨Hh, Hl⟩
    imodintro
    isplitr
    · ipureintro; trivial
    iexists .pair vl (.lit (.bool true))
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

theorem lwp_faa (l : Loc) (n₁ n₂ : Int) :
    ⊢@{PROP} l⟦J⟧⟨r, g⟩{{{ threadExpr i C (.faa (.val (.lit (.loc l))) (.val (.lit (.int n₂)))) ∗
          stepPre i G R ∗ l ↦ some (Val.lit (.int n₁)) }}}
        (Exp.faa (.val (.lit (.loc l))) (.val (.lit (.int n₂)))) @ s; i; E
      l{{{ RET Val.lit (.int n₁); threadExpr i C (.val (.lit (.int n₁))) ∗
        stepPost i G R ∗ l ↦ some (Val.lit (.int (n₁ + n₂))) }}} := by
  iintro !> %Φ ⟨HT, Hpre, Hl⟩ HΦ
  iapply lwp_heap_step rfl (by nofun) iprop(l ↦ some (Val.lit (.int n₁)))
    (fun w => iprop(⌜w = .lit (.int n₁)⌝ ∗ l ↦ some (Val.lit (.int (n₁ + n₂)))))
  · intro σ₁
    iintro ⟨Hh, Hl⟩
    ihave %hl : ⌜σ₁.get? l = some (some (.lit (.int n₁)))⌝ $$ [Hh Hl]
    · iapply genHeapInterp_lookup
      iframe
    isplitr
    · ipureintro
      exact ⟨[], _, _, _, .faaS l n₁ n₂ σ₁ hl⟩
    iintro %e₂ %σ₂ %efs %hs
    cases hs
    next i₁ hget =>
    obtain rfl : i₁ = n₁ := by rw [hl] at hget; simpa using hget.symm
    imod genHeap_update (v₂ := some (Val.lit (.int (i₁ + n₂)))) $$ [$Hh $Hl] with ⟨Hh, Hl⟩
    imodintro
    isplitr
    · ipureintro; trivial
    iexists .lit (.int i₁)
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

end Laws

end Lantana.HeapLang
