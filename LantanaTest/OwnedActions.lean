/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ProgramLogic

/-! Tests for fairness assumptions owned by threads (`Fairness.OwnedActions`), over a language of
its own with two kinds of thread: a picker, which returns any number, and a tosser, which returns
`0` or `1`.  The picker (thread `0`) owns an assumption for every number, "the pick returns
`k`", and the tosser (thread `1`) owns one, "the toss returns `0`".  The laws are proved, a step
of the picker grants only the picker's assumptions, the initial counts split by owner, a count
goes out of the picker's counts and back, and a pick goes through
`lwp_lift_step_or_crashed_si_owned`: it grants the assumption of its result and refuses the
others, and the picker's counts come back with that one count incremented. -/

namespace LantanaTest.OwnedActions

open Iris Iris.BI Iris.ProofMode Lantana
open Iris.ProgramLogic (toVal Language PrimStep EvContext)
open Iris.ProgramLogic.EvContext (fill)
open Fairness.FairnessAssumption (CounterMove GrantsOnly counterMove_eq_reset_iff
  counterMove_eq_drop_iff)

/-! ## The language -/

/-- The expressions: the picker, the tosser, a returned number. -/
inductive Exp where
  | pick
  | toss
  | ret (n : Nat)
  deriving DecidableEq

/-- The steps of a thread: a pick returns any number, a toss returns `0` or `1`. -/
inductive Step : Exp → Exp → Prop where
  | pick (n : Nat) : Step .pick (.ret n)
  | toss (b : Bool) : Step .toss (.ret b.toNat)

/-- The value of an expression: a returned number. -/
def Exp.toVal : Exp → Option Nat
  | .ret n => some n
  | _ => none

instance : Language Exp Unit Empty Nat where
  primStep | (e, _), _, (e', _, efs) => Step e e' ∧ efs = []
  toVal := Exp.toVal
  ofVal := .ret
  coe_of_toVal_eq_some {e _} h := by
    cases e <;> simp only [Exp.toVal, reduceCtorEq, Option.some.injEq] at h
    rw [h]
  toVal_coe _ := rfl
  val_stuck h := by
    obtain ⟨h, -⟩ := h
    cases h <;> rfl

/-- The trivial evaluation contexts. -/
instance : EvContext Exp Unit where
  empty := ()
  comp _ _ := ()
  fill _ e := e
  fill_empty _ := rfl
  fill_comp _ _ _ := rfl
  fill_inj h := h

/-- A step of the language. -/
theorem primStep_iff {e e' : Exp} {σ σ' : Unit} {obs : List Empty} {efs : List Exp} :
    PrimStep.primStep (e, σ) obs (e', σ', efs) ↔ Step e e' ∧ efs = [] :=
  .rfl

/-- No thread is ever crashed. -/
instance : Crash Exp Unit Empty Nat where
  crashed _ _ := False
  crashed_not_val := False.elim

/-! ## The declaration -/

/-- The assumptions: a pick returns `k`, for every `k`; a toss returns `0`. -/
inductive Choice where
  | pick (k : Nat)
  | heads
  deriving DecidableEq

/-- The picker is thread `0`, the tosser thread `1`. -/
def Choice.owner : Choice → ThreadId
  | .pick _ => 0
  | .heads => 1

/-- The thread at `i` is at `e`, and its step returns `n`. -/
def returns (i : ThreadId) (e : Exp) (n : Nat) : Fairness.Action (Cfg Exp Unit) where
  enabled c := c.1[i]? = some e
  grant c c' := ThreadSystem.step i c c' ∧ c'.1[i]? = some (.ret n)

/-- The action of a choice. -/
def Choice.action : Choice → Fairness.Action (Cfg Exp Unit)
  | .pick k => returns 0 .pick k
  | .heads => returns 1 .toss 0

instance : Fairness.OwnedActions Choice Exp Unit where
  owner := Choice.owner
  action := Choice.action
  ownGrant f := by cases f <;> exact fun h => h.1
  grant_changes f c c' hen hg := by
    cases f <;>
    · simp only [Choice.action, returns, Choice.owner] at hen hg ⊢
      rw [hen, hg.2]
      simp

example : Fairness.Assumptions Choice Exp Unit := inferInstance

/-! ## A step grants only its thread's assumptions -/

/-- A step of the picker grants no assumption of the tosser. -/
example (tp : ThreadPool Exp) (e₂ : Exp) (efs : List Exp) :
    GrantsOnly (fun f : Choice => f.owner = 0)
      (Fairness.Assumptions.move (tp, ()) (tp.set 0 e₂ ++ efs, ())) :=
  (Fairness.OwnedActions.grantsOnly_move tp () () 0 e₂ efs).mono fun _ h => h.1

/-- The form with an evaluation context is the same lemma. -/
example (tp : ThreadPool Exp) (K : Unit) (e₂ : Exp) (efs : List Exp) :
    GrantsOnly (fun f : Choice => f.owner = 1 ∧ (f.action).enabled (tp, ()))
      (Fairness.Assumptions.move (tp, ()) (tp.set 1 (fill K e₂) ++ efs, ())) :=
  Fairness.OwnedActions.grantsOnly_move tp () () 1 (fill K e₂) efs

/-- The move of the toss stays at a transition that is not a step of the tosser. -/
example {c c' : Cfg Exp Unit} (hs : ¬ ThreadSystem.step 1 c c') :
    Fairness.Assumptions.move c c' Choice.heads = .stay :=
  Fairness.OwnedActions.move_eq_stay_of_not_step hs

/-- The declared assumptions hold where every action is strongly fair. -/
example {τ : Trace (Cfg Exp Unit)} (h : ∀ f : Choice, f.action.strongFair τ) :
    Fairness.Assumptions.hold (Idx := Choice) τ :=
  Fairness.OwnedActions.hold_of_strongFair h

/-- The picker's step from a pick to `n` is a pick. -/
theorem threadStep_pick {tp : ThreadPool Exp} (hi : tp[0]? = some .pick) (n : Nat) :
    ThreadSystem.step 0 (tp, ()) (tp.set 0 (.ret n), ()) :=
  ⟨[], .inl (by
    simpa using ThreadStep.step (σ₂ := ()) (efs := []) hi (primStep_iff.2 ⟨.pick n, rfl⟩))⟩

/-- At the picker's step to `n`, the assumption of `n` is granted. -/
theorem move_pick_self {tp : ThreadPool Exp} (hi : tp[0]? = some .pick) (n : Nat) :
    Fairness.Assumptions.move (tp, ()) (tp.set 0 (.ret n), ()) (Choice.pick n) = .reset := by
  have hlt : 0 < tp.length := (List.getElem?_eq_some_iff.mp hi).1
  exact counterMove_eq_reset_iff.2
    ⟨⟨threadStep_pick hi n, hi⟩, threadStep_pick hi n, List.getElem?_set_self hlt⟩

/-- At the picker's step to `n`, the assumption of every other number is refused. -/
theorem move_pick_ne {tp : ThreadPool Exp} (hi : tp[0]? = some .pick) {n k : Nat} (hk : k ≠ n) :
    Fairness.Assumptions.move (tp, ()) (tp.set 0 (.ret n), ()) (Choice.pick k) = .drop := by
  have hlt : 0 < tp.length := (List.getElem?_eq_some_iff.mp hi).1
  refine counterMove_eq_drop_iff.2 ⟨⟨threadStep_pick hi n, hi⟩, fun ⟨_, h⟩ => hk ?_⟩
  change (tp.set 0 (.ret n))[0]? = some (.ret k) at h
  rw [List.getElem?_set_self hlt] at h
  cases h
  rfl

/-- The grants of the picker's step to `n`, for the picker's assumptions. -/
theorem grants_pick {tp : ThreadPool Exp} (hi : tp[0]? = some .pick) (n k : Nat) :
    (Fairness.Assumptions.move (tp, ()) (tp.set 0 (.ret n), ()) (Choice.pick k)).grants =
      if k = n then 1 else 0 := by
  by_cases hk : k = n
  · subst hk
    rw [move_pick_self hi, ite_eq_left rfl]
    rfl
  · rw [move_pick_ne hi hk, ite_eq_right hk]
    rfl

/-! ## The counts of the owners -/

section Counts

variable {GF : BundledGFunctors} [ModelGS Choice GF]

/-- The initial counts split by owner: the picker's, the tosser's, and those of the threads not
yet forked, which own nothing. -/
example : Fair.counts (fun (_ : Choice) => some 0) ⊢@{IProp GF}
    Fair.countsOn (fun f : Choice => f.owner = 0) (fun _ => 0) ∗
      Fair.countsOn (fun f : Choice => f.owner = 1) (fun _ => 0) ∗
      Fair.countsOn (fun f : Choice => 2 ≤ f.owner) (fun _ => 0) :=
  (Fair.countsOn_true (fun (_ : Choice) => 0)).2.trans <|
    (Fair.countsOn_congr (fun f => iff_of_true trivial (Nat.zero_le f.owner))
      fun _ _ => rfl).1.trans <|
    (Fair.countsOn_le_owner Choice.owner 0 _).1.trans <|
    sep_mono_right (Fair.countsOn_le_owner Choice.owner 1 _).1

/-- A count out of the picker's counts for a wait, its lower bound, and back at one more. -/
example (c : Choice → Nat) (k : Nat) :
    Fair.countsOn (fun f : Choice => f.owner = 0) c ⊢@{IProp GF}
      Fair.granted (Choice.pick k) (c (.pick k)) ∗ Fair.count (Choice.pick k) (c (.pick k)) ∗
        (Fair.count (Choice.pick k) (c (.pick k) + 1) -∗
          Fair.countsOn (fun f : Choice => f.owner = 0)
            (fun f => if f = .pick k then c f + 1 else c f)) := by
  iintro Hc
  ihave #Hg := Fair.countsOn_granted (S := fun f : Choice => f.owner = 0) (f := .pick k) rfl $$ Hc
  icases (Fair.countsOn_take (S := fun f : Choice => f.owner = 0) (f := .pick k) rfl).1 $$ Hc
    with ⟨Hk, Hc⟩
  iframe Hg Hk
  iintro Hk
  iapply Fair.countsOn_insert (S := fun f : Choice => f.owner = 0) (f := .pick k) (c := c)
    (c' := fun f => if f = .pick k then c f + 1 else c f) (e := c (.pick k) + 1) rfl
    (ite_eq_left rfl) (fun g hg => ite_eq_right hg)
  iframe Hk Hc

end Counts

/-! ## A pick through the lifting lemma -/

section Lifting

variable {GF : BundledGFunctors} [ModelGS Choice GF] [TemporalGS Exp Unit Empty GF]

/-- The program logic of the language: a state interpretation that says nothing. -/
noncomputable instance : LantanaGS Exp Unit Empty Nat GF where
  toStateInterp := ⟨fun _ _ _ => iprop(True)⟩
  forkPost _ _ := iprop(True)

variable [TemporalInterp Exp Unit Empty GF]
variable {s : Stuckness} {E : CoPset}

/-- The picker's counts handed in to its pick come back with the count of the result
incremented. -/
theorem lwp_pick (G : OblIds) (c : Choice → Nat) :
    thCarriers 0 G ∗ Obl.fuels G 1 ∗ Fair.countsOn (fun f : Choice => f.owner = 0) c ⊢@{IProp GF}
      lWP Exp.pick @ s; 0; E {{ n, thCarriers 0 G ∗
        Fair.countsOn (fun f : Choice => f.owner = 0)
          (fun f => c f + if f = .pick n then 1 else 0) }} := by
  iintro ⟨HG, HF, Hc⟩
  iapply lwp_lift_step_or_crashed_si_owned rfl (KeepsCrashed.of_never (fun _ _ h => h) 0 _)
  iintro %K %σ₁ %es %tp %_ %hi Hσ
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  isplitr
  · ipureintro
    cases s
    · exact ⟨[], .ret 0, (), [], .pick 0, rfl⟩
    · trivial
  iexists G, G
  iframe HG
  isplitl [HF]
  · ileft
    iframe HF
    ipureintro
    rfl
  iexists ∅, ∅, fun f : Choice => f.owner = 0, c
  iframe Hc
  isplitr
  · ipureintro
    exact fun _ h _ => h
  isplitr
  · iapply Wit.layers_empty
  isplitr
  · iapply Fair.witnesses_empty
  iintro %es' %e₂ %σ₂ %efs %hstep
  obtain ⟨hs, rfl⟩ := hstep
  cases hs with
  | pick n =>
  imodintro
  isplitr
  · iapply true_intro (P := iprop(emp))
    iempintro
  iintro HG - Hc - -
  iapply alc_intro
  imod Hclose
  imodintro
  iapply mupd_intro
  isplitl
  · iapply lwp_value'
    iframe HG
    iapply Fair.countsOn_congr (fun _ => .rfl) ?_ $$ Hc
    rintro (k | _) hk
    · cases σ₁
      cases σ₂
      have h : (Fairness.Assumptions.move (tp, ()) (tp.set 0 (fill K (.ret n)), ())
          (Choice.pick k)).grants = if k = n then 1 else 0 := grants_pick hi n k
      rw [List.append_nil, h]
      by_cases hkn : k = n <;> simp [hkn]
    · cases hk
  · iempintro

end Lifting

/-! ## Axioms -/

#print axioms Fairness.OwnedActions.grantsOnly_move
#print axioms Fairness.OwnedActions.hold_iff_strongFair
#print axioms lwp_lift_step_gen_si_owned
#print axioms lwp_lift_step_or_crashed_si_owned
#print axioms Fair.countsOn_union
#print axioms Fair.countsOn_take
#print axioms Fair.countsOn_insert
#print axioms lwp_pick

end LantanaTest.OwnedActions
