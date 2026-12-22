/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Sig.Adequacy
public import Lantana.HeapLang.Sig.Printing
public import Lantana.HeapLang.Sig.Standard
public import Lantana.HeapLang.TemporalLaws

/-! # A move below an obligation of the same layer is unsound

The interface's move (`Obl.move`) needs the new parent's witness layer strictly below the layer
of the fuel paid (`Par.below`). With a non-strict move (`OblMoveNonstrict`), each pass of
`rec loop _ := loop ()` creates an obligation at layer `0`, moves the thread's previous
obligation below it and pays its step with it (`loop_spec`). The main thread then commits to
`True` until `False` on an obligation that it never discharges, and adequacy gives "eventually
`False`" (`unsound`); the run of the loop is a fair behavior, so the rule is absurd (`absurd`).
The rule is a hypothesis of the theorems, a proposition at a signature, never an axiom.

## Main statements
`OblMoveNonstrict`, `loop_spec`, `unsound`, `absurd` -/

@[expose] public noncomputable section

namespace LantanaTest.Limits.NonstrictMove
open Iris Iris.BI Iris.ProofMode NoStepIndex NoStepIndex.Formula
open Lantana Lantana.Model Lantana.HeapLang Lantana.HeapLangNotation
open Iris.ProgramLogic (EctxLanguage)
open Iris.ProgramLogic.PrimStep (primStep)
open Ordinals (Ordinal)
open scoped Lantana.Sig Lantana.TrProp Lantana.Measure

/-! ## The assumed rule -/

/-- The non-strict move at the signature `S`: at every knowledge and mask, a child `k` of `p₁`
moves below the obligation `q`, with one unit of its fuel at the layer `ℓ`, when a witness layer
`ℓq` of `q` is at most (not strictly below) `ℓ`. -/
def OblMoveNonstrict (S : Sig) : Prop :=
  ∀ (G : S.Know) (E : NSet Name) (p₁ : Parent) (q : OblId) (K₁ K₂ : OblIds) (k : OblId)
    (ℓ ℓq : Layer), k ∈ K₁ → ℓq ≤ ℓ →
    Wit.layer q ℓq ⊢ Par.kids p₁ K₁ -∗ oblKids q K₂ -∗ Obl.fuel k ℓ 1 -∗
      |={E}=>m[G] ⌜k ∉ K₂⌝ ∗ Par.kids p₁ (K₁.erase k) ∗ oblKids q (K₂.insert k)

/-! ## The program -/

/-- `rec loop _ := loop ()`. -/
def loop : Val := hl_val(rec loop _ := loop #())

/-! ## The loop runs forever on one unit of fuel -/

section Spec
variable {S : Sig}

/-- With the non-strict move, the loop never returns, from one unit of fuel of the one obligation
`r` of the thread: each pass makes a fresh obligation at layer `0`, moves `r` below it with that
unit, and pays its step with the fresh one, which takes the place of `r`. -/
theorem loop_spec (hmove : OblMoveNonstrict S) (i : ThreadId) (r : OblId) :
    l{{ thKids i {r} ∗ thCarriers i {r} ∗ Obl.fuel r 0 1 }}
      hl(v(&loop) #()) @ i
    l{{ (v : Val), RET v; False }} := by
  lwp_start
  iintro ⟨HK, HD, Hr⟩ HΦ
  lwp_cofix as IH generalizing %r
  imod Obl.new ⊤ (.thread i) {r} {r} 0 (1 + 1) $$ [] HK HD with
    ⟨%r', %hr', HK, HD, Kr', -, Fr', #Wr'⟩
  · iapply Par.le_thread
  imod hmove G ⊤ (.thread i) r' (({r} : OblIds).insert r') ∅ r 0 0 (by simp)
    (Ordinal.le_refl _) $$ Wr' HK Kr' Hr with ⟨-, HK, -⟩
  imod Th.carriers_resync ⊤ i _ _ $$ HD HK with ⟨HD, HK⟩
  have hr : ∀ z, z ∈ (({r} : OblIds).insert r').erase r ↔ z ∈ ({r'} : OblIds) := by
    intro z
    simp at hr' ⊢
    grind
  ihave HD := Th.carriers_congr hr $$ HD
  ihave HK := Par.kids_congr hr $$ HK
  icases (Obl.fuel_add r' 0 1 1).1 $$ Fr' with ⟨HF, Fr'⟩
  ihave HF := Obl.fuels_singleton r' 0 1 $$ HF
  unfold loop
  lwp_pure
  iapply IH $$ %r' HT HK HD Fr' HΦ

end Spec

/-! ## Adequacy: "eventually `False`" -/

/-- The initial pool: the loop, thread `0`. -/
abbrev tp0 : ThreadPool Exp := [hl(v(&loop) #())]

/-- The initial state: the empty heap. -/
abbrev σ0 : State := ⟨∅⟩

/-- The namespace of the commitment. -/
abbrev nonstrictN : Namespace := nroot.@"nonstrict"

/-- What the commitment guarantees (inferred): `True` until `False`. -/
def gMain : TrProp (EventCfg Exp State Empty) :=
  (⌜True⌝ₜ Uₜ ⌜False⌝ₜ) ∧ₜ ⌜True⌝ₜ

/-- `True` until `False` never holds. -/
theorem gMain_false : gMain ⊆ ⌜False⌝ₜ :=
  fun _ ⟨⟨_, _, h, _⟩, _⟩ => h

section Premise
variable {S : Sig}

/-- The commitment of thread `0` to `True` until `False`, and its obligation with one unit of
fuel. -/
def mainRes : S.iProp :=
  iprop(∃ x : OblId, untilI 0 nonstrictN x 1 True False ∗
    (thKids 0 {x} ∗ thCarriers 0 {x} ∗ Obl.fuel x 0 1))

/-- Checked at the level above the until's. -/
theorem guar_mainRes : ⊢ mainRes (S := S) ⊨ₜ[1] gMain := by
  unfold mainRes gMain
  exact IntoGuarAt.into_guar

/-- The premise of thread `0` with the non-strict move: the commitment to `True` until `False` is
allocated on an obligation of the thread with one unit of fuel, it guarantees `False`, and from it
the thread runs the loop. -/
theorem main_pre (hmove : OblMoveNonstrict S) :
    threadExpr 0 [] hl(v(&loop) #()) ⊢ thActive 0 -∗ thKids 0 ∅ -∗ thCarriers 0 ∅ -∗
      Fair.counts (fun _ : S.Idx => some 0) -∗ S.heapPointsTo σ0 -∗
      |={⊤}=>m ∃ (s : Ordinal.{0}) (P : S.iProp), (P ⊨ₜ[s] ⌜False⌝ₜ) ∗ P ∗
        (P -∗ |={⊤}=>m LWP hl(v(&loop) #()) @ 0 {{ lwp.liftTerm 0 fun _ _ => iprop(True) }}) := by
  iintro HT - HK HD - -
  imod Level.untilI_alloc (E := ⊤) (.thread 0) ∅ ∅ 0 1 $$ [] HK HD with
    ⟨%x, -, HK, HD, -, Fx, -, Ax⟩
  · iapply Par.le_thread
  imod Ax $$ %⊤ %0 %nonstrictN %code(True) %code(False) [] with Ux
  · ipureintro
    trivial
  imodintro
  iexists 1, mainRes
  isplitr
  · iapply (guar_mainRes (S := S)).trans (guarAt_weaken gMain_false)
  unfold mainRes
  isplitl [Ux HK HD Fx]
  · iexists x
    iframe Ux HK HD Fx
  iintro ⟨%x, -, HK, HD, Fx⟩
  imodintro
  iapply loop_spec hmove 0 x [] $$ [$HT $HK $HD $Fx]
  iintro %v ⟨-, Hf⟩
  iexfalso
  iexact Hf

end Premise

/-- With the non-strict move at `heapSig`, the loop is verified with a commitment that is never
kept: in every fair behavior from the initial configuration, eventually `False`. -/
theorem unsound (hmove : OblMoveNonstrict heapSig) (τ : Trace (EventCfg Exp State Empty))
    (hbeh : isBehavior τ) (hfair : fairScheduling τ) (hpos : τ.pos = 0)
    (hinit : (τ.seq 0).cfg = (tp0, σ0)) : False :=
  Sig.plwp_adequacy_temporal_main (S := heapSig) (main_pre hmove)
    ⟨hbeh, hfair, Fairness.Assumptions.hold_empty _, hpos, hinit⟩

/-! ## The run of the loop -/

/-- The β-step of the loop: `loop ()` steps to itself. -/
theorem loop_primStep (σ : State) :
    primStep ((hl(v(&loop) #()) : Exp), σ) [] (hl(v(&loop) #()), σ, []) :=
  EctxLanguage.primStep_of_baseStep (.betaS _ _ _ _ _ σ rfl)

/-- The run of the loop: thread `0` steps from `loop ()` to `loop ()` forever, with no events. -/
def loopRun : Trace (EventCfg Exp State Empty) := ⟨0, fun _ => ((tp0, σ0), [])⟩

/-- The run of the loop stays in the initial configuration. -/
example (m : Nat) : loopRun.seq m = ((tp0, σ0), []) := rfl

/-- At every position thread `0` takes the β-step. -/
theorem loopRun_traceStep (m : Nat) :
    TraceStep 0 (loopRun.seq m).cfg [] (loopRun.seq (m + 1)).cfg := by
  left
  have h := ThreadStep.step (i := 0) (tp := tp0) (σ := σ0) rfl (loop_primStep σ0)
  simp only [List.set_cons_zero, List.append_nil] at h
  exact h

/-- The run of the loop is a behavior. -/
theorem loopRun_isBehavior : isBehavior loopRun :=
  isBehavior_iff.mpr fun m _ => ⟨0, loopRun_traceStep m⟩

/-- Thread `0` is active and steps at every position; no other thread is ever active. -/
theorem loopRun_fairScheduling : fairScheduling loopRun := by
  intro i hinf
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · exact TrProp.always_eventually_iff.mpr fun n _ =>
      ⟨n, Nat.le_refl n, active_iff.mpr ⟨_, rfl, rfl, not_crashed _ _⟩,
        stepOf_iff.mpr (loopRun_traceStep n)⟩
  · obtain ⟨m, -, hm⟩ := TrProp.always_eventually_iff.mp hinf 0 (Nat.le_refl _)
    obtain ⟨e, he, -⟩ := active_iff.mp hm
    simp only [loopRun] at he
    rw [List.getElem?_eq_none (by simp [Trace.now]; omega)] at he
    cases he

/-- The non-strict move is unsound: assuming it at `heapSig`, the fair run of the loop satisfies
"eventually `False`". -/
theorem absurd (hmove : OblMoveNonstrict heapSig) : False :=
  unsound hmove loopRun loopRun_isBehavior loopRun_fairScheduling rfl rfl

/--
info: 'LantanaTest.Limits.NonstrictMove.absurd' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms absurd

end LantanaTest.Limits.NonstrictMove

end
