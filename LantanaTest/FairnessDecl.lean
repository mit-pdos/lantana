/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana

/-! Tests for the declared fairness assumptions (`Lantana.ProgramLogic.Fairness`,
`Lantana.HeapLang.Fairness`): a declaration of HeapLang with one fair choice, the steps that are
never granted, the moves of a `chooseNat` step, the counters along a run, HeapLang's rules for
`chooseNat` under the declaration, and the axioms of the main theorems. -/

namespace LantanaTest.FairnessDecl

open Iris Iris.BI Lantana Lantana.HeapLang
open Iris.ProgramLogic (Language fill)

/-! A declaration: thread `0`'s `chooseNat` is a fair choice, granted when the result is `0`.  It
is a local instance. -/

/-- Thread `0`'s `chooseNat`, granted when the result is `0`. -/
local instance zeroGranted : FairChoices Unit := ⟨fun _ => ⟨0, (· = 0)⟩⟩

/-! A load is never granted. -/

example (l : Loc) (v : Val) (σ : State) (hl : σ.get? l = some v) (K : List ECtxItem)
    (tp : ThreadPool Exp) (i : ThreadId) (hi : tp[i]? = some (fill K (.load (.ofVal (.lit l)))))
    (f : Unit) :
    Fairness.Assumptions.move (tp, σ) (tp.set i (fill K (.ofVal v)) ++ [], σ) f ≠ .reset :=
  move_ne_reset_of_baseStep (.loadS l v σ hl) nofun hi f

/-! A pure step is never granted. -/

theorem ifTrue_purePrimStep (e₁ e₂ : Exp) :
    Language.PurePrimStep (Exp.if (.ofVal (.lit (.bool true))) e₁ e₂) e₁ :=
  pureStep_of_baseStep (fun σ => .ifTrueS e₁ e₂ σ) (fun h => by cases h; simp)

example (e₁ e₂ : Exp) (i : ThreadId) :
    NeverGranted (Ectx := List ECtxItem) (Idx := Unit) i
      (Exp.if (.ofVal (.lit (.bool true))) e₁ e₂) :=
  neverGranted_of_purePrimStep (ifTrue_purePrimStep e₁ e₂)

/-! The moves of a `chooseNat` step: thread `0`'s choice is granted by `0` and refused by `1`;
a choice of another thread grants nothing. -/

example (tp : ThreadPool Exp) (K : List ECtxItem) (σ : State)
    (hi : tp[0]? = some (fill K .chooseNat)) :
    Fairness.Assumptions.move (tp, σ) (tp.set 0 (fill K (.ofVal (.lit (.int 0)))), σ) () =
      .reset :=
  ((FairChoices.movesAt_move 0 hi ()).1 rfl).1 rfl

example (tp : ThreadPool Exp) (K : List ECtxItem) (σ : State)
    (hi : tp[0]? = some (fill K .chooseNat)) :
    Fairness.Assumptions.move (tp, σ) (tp.set 0 (fill K (.ofVal (.lit (.int 1)))), σ) () =
      .drop :=
  ((FairChoices.movesAt_move 1 hi ()).1 rfl).2 Nat.one_ne_zero

example (tp : ThreadPool Exp) (K : List ECtxItem) (σ : State) (n : Nat)
    (hi : tp[1]? = some (fill K .chooseNat)) :
    Fairness.Assumptions.Ungranted (Idx := Unit) (tp, σ)
      (tp.set 1 (fill K (.ofVal (.lit (.int n)))), σ) :=
  (FairChoices.movesAt_move n hi).grantsOnly.mono fun _ h => Nat.zero_ne_one h

/-! With no fair choice, every step qualifies and every run is fair; at `Exp` and `State` the
declaration at `Empty` is the one derived from the fair choices. -/

example (i : ThreadId) (e : Exp) : NeverGranted (Ectx := List ECtxItem) (Idx := Empty) i e :=
  NeverGranted.of_empty i e

example (τ : Trace (Cfg Exp State)) : Fairness.Assumptions.hold (Idx := Empty) τ :=
  Fairness.Assumptions.hold_empty τ

example : FairChoices Empty := inferInstance

example : (inferInstance : Fairness.Assumptions Empty Exp State) = FairChoices.toAssumptions :=
  rfl

/-! A run: thread `0` chooses `0`, then stays a value.  The first step resets the counter, the
others leave it; the zero function is a counter, and the moves relate it. -/

/-- Thread `0` chooses `0`, then stays a value. -/
def chooseRun (σ : State) : Trace (Cfg Exp State) where
  pos := 0
  seq n := if n = 0 then ([.chooseNat], σ) else ([.ofVal (.lit (.int 0))], σ)

theorem chooseRun_move_zero (σ : State) :
    Fairness.Assumptions.move ((chooseRun σ).seq 0) ((chooseRun σ).seq 1) () = .reset :=
  Fairness.FairnessAssumption.counterMove_eq_reset_iff.2 ⟨⟨[], rfl⟩, [], 0, rfl, rfl, rfl⟩

theorem chooseRun_move_succ (σ : State) (m : Nat) :
    Fairness.Assumptions.move ((chooseRun σ).seq (m + 1)) ((chooseRun σ).seq (m + 1 + 1)) () =
      .stay :=
  Fairness.FairnessAssumption.counterMove_eq_stay_iff.2 fun ⟨K, h₁⟩ => by
    change ((chooseRun σ).seq (m + 1)).1[0]? = some (fill K .chooseNat) at h₁
    simp only [chooseRun, Nat.add_one_ne_zero, ite_false, List.getElem?_cons_zero,
      Option.some.injEq] at h₁
    exact Iris.ProgramLogic.EctxItemLanguage.baseStep_fill_eq_val_absurd (obs := [])
      (BaseStep.chooseNatS 0 σ) h₁

theorem chooseRun_isCounter (σ : State) (f : Unit) :
    (Fairness.Assumptions.get f).isCounter (fun _ => 0) (chooseRun σ) := by
  cases f
  refine Fairness.FairnessAssumption.isCounter_iff_counterMove.2 fun m _ => ?_
  have hmv : Fairness.Assumptions.move ((chooseRun σ).seq m) ((chooseRun σ).seq (m + 1)) () ≠
      .drop := by
    cases m with
    | zero => rw [chooseRun_move_zero]; nofun
    | succ m => rw [chooseRun_move_succ]; nofun
  exact ⟨fun _ => rfl, fun h => absurd h hmv, fun _ => rfl⟩

theorem chooseRun_hold (σ : State) : Fairness.Assumptions.hold (Idx := Unit) (chooseRun σ) :=
  fun f => Fairness.FairnessAssumption.holds_of_counter (chooseRun_isCounter σ f)

example (σ : State) (m : Nat) (f : Unit) :
    (Fairness.Assumptions.move ((chooseRun σ).seq m) ((chooseRun σ).seq (m + 1)) f).Rel 0 0 :=
  Fairness.Assumptions.move_rel (δ := fun _ _ => 0) (chooseRun_isCounter σ) (Nat.zero_le m) f

example (σ : State) (m : Nat) (f : Unit) :
    ((Fairness.Assumptions.get f).counterMove ((chooseRun σ).seq m)
      ((chooseRun σ).seq (m + 1))).Rel 0 0 :=
  (chooseRun_isCounter σ f).counterMove_rel (Nat.zero_le m)

/-! Along a fair run, the counters let the fairness witnesses follow every step. -/

example (τ : Trace (Cfg Exp State)) (h : Fairness.Assumptions.hold (Idx := Unit) τ) :
    ∃ δ : Unit → Nat → Nat, ∀ m, τ.pos ≤ m → ∀ FW₁, Model.FairInvLb (fun f => δ f m) FW₁ →
      ∃ FW₂, Model.FairWitnesses.Move (Fairness.Assumptions.move (τ.seq m) (τ.seq (m + 1)))
        FW₁ FW₂ ∧ Model.FairInvLb (fun f => δ f (m + 1)) FW₂ :=
  have ⟨δ, hδ⟩ := Fairness.Assumptions.exists_counters h
  ⟨δ, fun _ hm _ hFW => Model.FairInvLb.exists_move (Fairness.Assumptions.move_rel hδ hm) hFW⟩

/-! HeapLang's rules under the declaration: a load and a pure step as ever, `chooseNat` by a
thread other than `0`, which has no fair choice, and by thread `0`, with the count of its choice
and a witness, or with the count alone. -/

section Rules

variable {GF : BundledGFunctors} [ModelGS Unit GF] [HeapGS GF] [TemporalInterp Exp State GF]
variable {s : Stuckness} {i : ThreadId} {E : CoPset} {C : List ECtxItem} {G R : Oids} {o : Fuel}

example (l : Loc) (dq : DFrac) (v : Val) :
    ⊢@{IProp GF} l{{{ threadExpr i C (.load (.val (.lit (.loc l)))) ∗ stepPre i G R ∗
          l ↦{dq} some v }}}
        (Exp.load (.val (.lit (.loc l)))) @ s; i; E
      l{{{ RET v; threadExpr i C (.val v) ∗ stepPost i G R o ∗ l ↦{dq} some v }}} :=
  lwp_load l dq v

example (Φ : Val → IProp GF) :
    threadExpr i C hl(if #true then #1 else #2) ∗ thCarriers i G ∗
      Obl.fuels G ((1 : Nat) : Measure) ∗ Wit.layers R ∗
      (threadExpr i C hl(#1) -∗ thCarriers i G -∗ Wit.creds R -∗ £ₒ o -∗
        |={E}=>m lWP hl(#1) @ s; i; E {{ Φ }})
      ⊢ lWP hl(if #true then #1 else #2) @ s; i; E {{ Φ }} :=
  lwp_pure_step 1 _ _ _ Φ trivial (by omega)

example (hi : i ≠ 0) :
    ⊢@{IProp GF} l{{{ threadExpr i C .chooseNat ∗ stepPre i G R }}} Exp.chooseNat @ s; i; E
      l{{{ (n : Nat), RET Val.lit (.int n); threadExpr i C (.val (.lit (.int n))) ∗
        stepPost i G R o }}} :=
  lwp_chooseNat fun _ h => hi h.symm

example {e : Nat} {k : FairWitnessId} :
    ⊢@{IProp GF} l{{{ threadExpr 0 C .chooseNat ∗ stepPre 0 G R ∗ Fair.count () e ∗
          Fair.wit k () e }}}
        Exp.chooseNat @ s; 0; E
      l{{{ (n : Nat), RET Val.lit (.int n); threadExpr 0 C (.val (.lit (.int n))) ∗
        stepPost 0 G R o ∗
        (⌜n = 0⌝ ∗ Fair.count () (e + 1) ∨ ⌜n ≠ 0⌝ ∗ Fair.count () e ∗ Fair.cred k 1) }}} :=
  lwp_chooseNat_fair rfl fun _ _ => rfl

example {e : Nat} :
    ⊢@{IProp GF} l{{{ threadExpr 0 C .chooseNat ∗ stepPre 0 G R ∗ Fair.count () e }}}
        Exp.chooseNat @ s; 0; E
      l{{{ (n : Nat), RET Val.lit (.int n); threadExpr 0 C (.val (.lit (.int n))) ∗
        stepPost 0 G R o ∗ (⌜n = 0⌝ ∗ Fair.count () (e + 1) ∨ ⌜n ≠ 0⌝ ∗ Fair.count () e) }}} :=
  lwp_chooseNat_count rfl fun _ _ => rfl

end Rules

/-! The axioms of the main theorems. -/

/--
info: 'Lantana.Fairness.FairnessAssumption.isCounter.counterMove_rel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Lantana.Fairness.FairnessAssumption.isCounter.counterMove_rel

/--
info: 'Lantana.Fairness.Assumptions.exists_counters' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Lantana.Fairness.Assumptions.exists_counters

/--
info: 'Lantana.Fairness.Assumptions.move_rel' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Lantana.Fairness.Assumptions.move_rel

/--
info: 'Lantana.NeverGranted.of_empty' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Lantana.NeverGranted.of_empty

/--
info: 'Lantana.HeapLang.move_ne_reset_of_baseStep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Lantana.HeapLang.move_ne_reset_of_baseStep

/--
info: 'Lantana.HeapLang.neverGranted_of_purePrimStep' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Lantana.HeapLang.neverGranted_of_purePrimStep

/--
info: 'Lantana.lwp_lift_step_gen' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Lantana.lwp_lift_step_gen

/--
info: 'Lantana.lwp_adequacy_temporal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Lantana.lwp_adequacy_temporal

/--
info: 'Lantana.lwp_adequacy_safety' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Lantana.lwp_adequacy_safety

end LantanaTest.FairnessDecl
