/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ProgramLogic

/-! Tests for fairness assumptions owned by threads (`Fairness.OwnedActions`), over a language
with a picker, which owns an assumption "the pick returns `k`" for every number, and a tosser,
which owns "the toss returns `0`": the laws, the split of the counts by owner, and a pick and a
skip through each lifting lemma with the suffix `_owned`, and through the general forms with
the counts handed in by `Fair.countsOn_hand_in`.  See `docs/fairness.md`, §1. -/

namespace LantanaTest.OwnedActions

open Iris Iris.BI Iris.ProofMode Lantana
open Iris.ProgramLogic (toVal Language PrimStep EvContext)
open Iris.ProgramLogic.EvContext (fill)
open Fairness.FairnessAssumption (CounterMove GrantsOnly counterMove_eq_reset_iff
  counterMove_eq_drop_iff)

/-! ## The language -/

/-- The expressions: the picker with a step to skip, the picker, the tosser, a returned number. -/
inductive Exp where
  | skip
  | pick
  | toss
  | ret (n : Nat)
  deriving DecidableEq

/-- The steps of a thread: a skip goes to the pick, a pick returns any number, a toss returns `0`
or `1`. -/
inductive Step : Exp → Exp → Prop where
  | skip : Step .skip .pick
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

/-- At the picker's skip, none of its assumptions is enabled. -/
theorem not_enabled_skip {tp : ThreadPool Exp} (hi : tp[0]? = some .skip) (σ : Unit) {f : Choice}
    (hf : f.owner = 0) : ¬ f.action.enabled (tp, σ) := by
  cases f with
  | pick k =>
    change ¬ tp[0]? = some .pick
    rw [hi]
    exact fun h => Exp.noConfusion (Option.some.inj h)
  | heads => exact absurd hf (by decide)

/-- The picker's skip grants nothing. -/
theorem ungranted_skip {tp : ThreadPool Exp} (hi : tp[0]? = some .skip) (σ₁ σ₂ : Unit) (e₂ : Exp)
    (efs : List Exp) :
    Fairness.Assumptions.Ungranted (Idx := Choice) (tp, σ₁) (tp.set 0 e₂ ++ efs, σ₂) := fun f h =>
  let ⟨hown, hen⟩ := Fairness.OwnedActions.grantsOnly_move tp σ₁ σ₂ 0 e₂ efs f h
  not_enabled_skip hi σ₁ hown hen

/-! ## The counts of the owners -/

section Counts

variable {GF : WorldSig} [ModelGS Choice GF]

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

/-- The picker's counts handed in to its pick to `n` come back with the count of `n`
incremented. -/
theorem countsOn_pick {tp : ThreadPool Exp} (hi : tp[0]? = some .pick) (n : Nat) (σ₁ σ₂ : Unit)
    (c : Choice → Nat) :
    Fair.countsOn (fun f : Choice => f.owner = 0) (fun f => c f +
        (Fairness.Assumptions.move (tp, σ₁) (tp.set 0 (.ret n) ++ [], σ₂) f).grants) ⊢@{IProp GF}
      Fair.countsOn (fun f : Choice => f.owner = 0)
        (fun f => c f + if f = .pick n then 1 else 0) := by
  cases σ₁
  cases σ₂
  refine (Fair.countsOn_congr (fun _ => .rfl) ?_).1
  rintro (k | _) hk
  · rw [List.append_nil, grants_pick hi n k]
    by_cases hkn : k = n <;> simp [hkn]
  · cases hk

end Counts

/-! ## Steps through the lifting lemmas -/

section Lifting

variable {GF : WorldSig} [InvGS GF] [ModelGS Choice GF]
  [TemporalGS Exp Unit Empty GF]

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
  iapply Lantana.fupd_mask_intro Std.LawfulSet.empty_subset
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
  imod Hclose
  imodintro
  iapply mupd_intro
  isplitl
  · iapply lwp_value'
    iframe HG
    iapply countsOn_pick hi n σ₁ σ₂ c $$ Hc
  · iempintro

/-- `lwp_pick` through `lwp_lift_step_nodes_si_late_owned`, with the bill presented after the
step. -/
theorem lwp_pick_late (G : OblIds) (c : Choice → Nat) :
    thCarriers 0 G ∗ Obl.fuels G 1 ∗ Fair.countsOn (fun f : Choice => f.owner = 0) c ⊢@{IProp GF}
      lWP Exp.pick @ s; 0; E {{ n, thCarriers 0 G ∗
        Fair.countsOn (fun f : Choice => f.owner = 0)
          (fun f => c f + if f = .pick n then 1 else 0) }} := by
  iintro ⟨HG, HF, Hc⟩
  iapply lwp_lift_step_nodes_si_late_owned rfl
  iintro %K %σ₁ %es %tp %_ %hi Hσ
  iapply Lantana.fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  isplitr
  · ipureintro
    cases s
    · exact ⟨[], .ret 0, (), [], .pick 0, rfl⟩
    · trivial
  iintro %es' %e₂ %σ₂ %efs %hstep
  obtain ⟨hs, rfl⟩ := hstep
  cases hs with
  | pick n =>
  imodintro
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
  iintro HG - Hc - -
  imodintro
  isplitr
  · iapply true_intro (P := iprop(emp))
    iempintro
  iapply mupd_intro
  iapply Th.nodes_unchanged _ (Cfg.crashed_eq_of_never (fun _ _ h => h) _ _)
  iapply mupd_fupd_left
  imod Hclose
  imodintro
  iapply mupd_intro
  isplitl
  · iapply lwp_value'
    iframe HG
    iapply countsOn_pick hi n σ₁ σ₂ c $$ Hc
  · iempintro

/-- `lwp_pick` through `lwp_lift_step_nodes_fupd`, in the shape of Iris-Lean's `wp_lift_step`, with
the picker's counts handed in by `Fair.countsOn_hand_in`. -/
theorem lwp_pick_fupd (G : OblIds) (c : Choice → Nat) :
    thCarriers 0 G ∗ Obl.fuels G 1 ∗ Fair.countsOn (fun f : Choice => f.owner = 0) c ⊢@{IProp GF}
      lWP Exp.pick @ s; 0; E {{ n, thCarriers 0 G ∗
        Fair.countsOn (fun f : Choice => f.owner = 0)
          (fun f => c f + if f = .pick n then 1 else 0) }} := by
  iintro ⟨HG, HF, Hc⟩
  iapply lwp_lift_step_nodes_fupd rfl
  iintro %K %σ₁ %es %tp %_ %hi Hσ
  iapply Lantana.fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  isplitr
  · ipureintro
    cases s
    · exact ⟨[], .ret 0, (), [], .pick 0, rfl⟩
    · trivial
  iintro %es' %e₂ %σ₂ %efs %hstep
  obtain ⟨hs, rfl⟩ := hstep
  cases hs with
  | pick n =>
  imodintro
  iexists G, G
  iframe HG
  isplitl [HF]
  · ileft
    iframe HF
    ipureintro
    rfl
  iapply Fair.countsOn_hand_in (Fairness.OwnedActions.grantsOnly_move tp σ₁ σ₂ 0 _ [])
  iexists ∅, ∅, fun f : Choice => f.owner = 0, c
  iframe Hc
  isplitr
  · ipureintro
    exact fun _ h _ => h
  isplitr
  · iapply Wit.layers_empty
  isplitr
  · iapply Fair.witnesses_empty
  iintro HG - Hc - -
  imod Hclose
  imodintro
  isplitr
  · iapply true_intro (P := iprop(emp))
    iempintro
  iapply Th.nodes_unchanged _ (Cfg.crashed_eq_of_never (fun _ _ h => h) _ _)
  imodintro
  isplitl
  · iapply lwp_value'
    iframe HG
    iapply countsOn_pick hi n σ₁ σ₂ c $$ Hc
  · iempintro

/-- The picker's skip through `lwp_lift_step_or_crashed_fupd` and `Fair.countsOn_hand_in`: the
picker holds the count of `pick k` itself and hands in the rest of its counts, which come back
unchanged since none of its assumptions is enabled at the skip. -/
theorem lwp_skip (G : OblIds) (c : Choice → Nat) (k : Nat) (Ψ : Nat → IProp GF) :
    thCarriers 0 G ∗ Obl.fuels G 1 ∗ Fair.count (Choice.pick k) (c (.pick k)) ∗
      Fair.countsOn (fun f : Choice => f.owner = 0 ∧ f ≠ .pick k) c ∗
      (thCarriers 0 G -∗ Fair.countsOn (fun f : Choice => f.owner = 0) c -∗
        lWP Exp.pick @ s; 0; E {{ Ψ }}) ⊢@{IProp GF}
      lWP Exp.skip @ s; 0; E {{ Ψ }} := by
  iintro ⟨HG, HF, Hk, Hc, H⟩
  iapply lwp_lift_step_or_crashed_fupd rfl (KeepsCrashed.of_never (fun _ _ h => h) 0 _)
  iintro %K %σ₁ %es %tp %_ %hi Hσ
  iapply Lantana.fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  isplitr
  · ipureintro
    cases s
    · exact ⟨[], .pick, (), [], .skip, rfl⟩
    · trivial
  iintro %es' %e₂ %σ₂ %efs %hstep
  obtain ⟨hs, rfl⟩ := hstep
  cases hs
  imodintro
  iexists G, G
  iframe HG
  isplitl [HF]
  · ileft
    iframe HF
    ipureintro
    rfl
  iapply Fair.countsOn_hand_in (Fairness.OwnedActions.grantsOnly_move tp σ₁ σ₂ 0 _ [])
  iexists ∅, ∅, fun f : Choice => f.owner = 0 ∧ f ≠ .pick k, c
  iframe Hc
  isplitr
  · ipureintro
    exact fun f hf hen => (not_enabled_skip hi σ₁ hf hen).elim
  isplitr
  · iapply Wit.layers_empty
  isplitr
  · iapply Fair.witnesses_empty
  iintro HG - Hc - -
  imod Hclose
  imodintro
  isplitr
  · iapply true_intro (P := iprop(emp))
    iempintro
  isplitl
  · iapply H $$ HG
    iapply Fair.countsOn_insert (S := fun f : Choice => f.owner = 0) (f := .pick k) (c := c)
      (c' := c) (e := c (.pick k)) rfl rfl (fun _ _ => rfl)
    iframe Hk
    iapply (Fair.countsOn_congr (fun _ => .rfl) fun f _ => ?_).1 $$ Hc
    rw [CounterMove.grants_of_ne_reset (ungranted_skip hi σ₁ σ₂ _ _ f), Nat.add_zero]
  · iempintro

/-- `lwp_skip` through `lwp_lift_step_or_crashed_fupd_mupd_owned`: in front of the step, the
picker allocates a fairness witness of `pick k` from the count it holds, and hands it on. -/
theorem lwp_skip_wit (G : OblIds) (c : Choice → Nat) (k : Nat) (Ψ : Nat → IProp GF) :
    thCarriers 0 G ∗ Obl.fuels G 1 ∗ Fair.count (Choice.pick k) (c (.pick k)) ∗
      Fair.countsOn (fun f : Choice => f.owner = 0 ∧ f ≠ .pick k) c ∗
      (thCarriers 0 G -∗ Fair.countsOn (fun f : Choice => f.owner = 0) c -∗
        (∃ w e, ⌜c (.pick k) ≤ e⌝ ∗ Fair.wit w (Choice.pick k) e) -∗
        lWP Exp.pick @ s; 0; E {{ Ψ }}) ⊢@{IProp GF}
      lWP Exp.skip @ s; 0; E {{ Ψ }} := by
  iintro ⟨HG, HF, Hk, Hc, H⟩
  ihave #Hg := Fair.count_granted (Choice.pick k) (c (.pick k)) $$ Hk
  iapply lwp_lift_step_or_crashed_fupd_mupd_owned rfl
    (KeepsCrashed.of_never (fun _ _ h => h) 0 _)
  iintro %K %n %σ₁ %es %tp %_ %hi Hσ
  iapply Lantana.fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  imod Fair.wit_alloc_mupdBase n (Choice.pick k) (c (.pick k)) $$ Hg with ⟨%w, %e, %hle, #Hw⟩
  imodintro
  isplitr
  · ipureintro
    cases s
    · exact ⟨[], .pick, (), [], .skip, rfl⟩
    · trivial
  iintro %es' %e₂ %σ₂ %efs %hstep
  obtain ⟨hs, rfl⟩ := hstep
  cases hs
  imodintro
  iexists G, G
  iframe HG
  isplitl [HF]
  · ileft
    iframe HF
    ipureintro
    rfl
  iexists ∅, ∅, fun f : Choice => f.owner = 0 ∧ f ≠ .pick k, c
  iframe Hc
  isplitr
  · ipureintro
    exact fun f hf hen => (not_enabled_skip hi σ₁ hf hen).elim
  isplitr
  · iapply Wit.layers_empty
  isplitr
  · iapply Fair.witnesses_empty
  iintro HG - Hc - -
  imod Hclose
  imodintro
  isplitr
  · iapply true_intro (P := iprop(emp))
    iempintro
  isplitl
  · iapply H $$ HG [Hk Hc]
    · iapply Fair.countsOn_insert (S := fun f : Choice => f.owner = 0) (f := .pick k) (c := c)
        (c' := c) (e := c (.pick k)) rfl rfl (fun _ _ => rfl)
      iframe Hk
      iapply (Fair.countsOn_congr (fun _ => .rfl) fun f _ => ?_).1 $$ Hc
      rw [CounterMove.grants_of_ne_reset (ungranted_skip hi σ₁ σ₂ _ _ f), Nat.add_zero]
    iexists w, e
    iframe Hw
    ipureintro
    exact hle
  · iempintro

/-- The picker's skip through `lwp_lift_step_or_crashed_fupd`, with no count handed in: the
skip grants nothing. -/
theorem lwp_skip_ungranted (G : OblIds) (Ψ : Nat → IProp GF) :
    thCarriers 0 G ∗ Obl.fuels G 1 ∗ (thCarriers 0 G -∗ lWP Exp.pick @ s; 0; E {{ Ψ }})
      ⊢@{IProp GF} lWP Exp.skip @ s; 0; E {{ Ψ }} := by
  iintro ⟨HG, HF, H⟩
  iapply lwp_lift_step_or_crashed_fupd rfl (KeepsCrashed.of_never (fun _ _ h => h) 0 _)
  iintro %K %σ₁ %es %tp %_ %hi Hσ
  iapply Lantana.fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  isplitr
  · ipureintro
    cases s
    · exact ⟨[], .pick, (), [], .skip, rfl⟩
    · trivial
  iintro %es' %e₂ %σ₂ %efs %hstep
  obtain ⟨hs, rfl⟩ := hstep
  cases hs
  imod Fair.counts_none (Idx := Choice) with Hc
  imodintro
  iexists G, G
  iframe HG
  isplitl [HF]
  · ileft
    iframe HF
    ipureintro
    rfl
  iexists ∅, ∅, fun _ => none
  iframe Hc
  isplitr
  · ipureintro
    exact (ungranted_skip hi σ₁ σ₂ _ _).mono fun _ => False.elim
  isplitr
  · iapply Wit.layers_empty
  isplitr
  · iapply Fair.witnesses_empty
  iintro HG - - - -
  imod Hclose
  imodintro
  isplitr
  · iapply true_intro (P := iprop(emp))
    iempintro
  isplitl
  · iapply H $$ HG
  · iempintro

end Lifting

/-! ## Axioms -/

/--
info: 'Lantana.Fairness.OwnedActions.grantsOnly_move' depends on axioms: [propext, Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Fairness.OwnedActions.grantsOnly_move

/--
info: 'Lantana.Fairness.OwnedActions.hold_iff_strongFair' depends on axioms: [propext,
 Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Fairness.OwnedActions.hold_iff_strongFair

/--
info: 'Lantana.lwp_lift_step_nodes_si_owned' depends on axioms: [propext, Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lwp_lift_step_nodes_si_owned

/--
info: 'Lantana.lwp_lift_step_or_crashed_si_owned' depends on axioms: [propext, Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lwp_lift_step_or_crashed_si_owned

/--
info: 'Lantana.lwp_lift_step_or_crashed_fupd' depends on axioms: [propext, Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lwp_lift_step_or_crashed_fupd

/--
info: 'Lantana.lwp_lift_step_nodes_si_late_owned' depends on axioms: [propext, Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lwp_lift_step_nodes_si_late_owned

/--
info: 'Lantana.Fair.countsOn_hand_in' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Fair.countsOn_hand_in

/--
info: 'Lantana.Fair.countsOn_union' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Fair.countsOn_union

/--
info: 'Lantana.Fair.countsOn_take' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Fair.countsOn_take

/--
info: 'Lantana.Fair.countsOn_insert' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Fair.countsOn_insert

/--
info: '_private.LantanaTest.OwnedActions.0.LantanaTest.OwnedActions.lwp_pick' depends on axioms:
 [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lwp_pick

/--
info: '_private.LantanaTest.OwnedActions.0.LantanaTest.OwnedActions.lwp_pick_late' depends on
 axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lwp_pick_late

/--
info: '_private.LantanaTest.OwnedActions.0.LantanaTest.OwnedActions.lwp_pick_fupd' depends on
 axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lwp_pick_fupd

/--
info: '_private.LantanaTest.OwnedActions.0.LantanaTest.OwnedActions.lwp_skip' depends on axioms:
 [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lwp_skip

/--
info: '_private.LantanaTest.OwnedActions.0.LantanaTest.OwnedActions.lwp_skip_wit' depends on axioms:
 [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lwp_skip_wit

/--
info: '_private.LantanaTest.OwnedActions.0.LantanaTest.OwnedActions.lwp_skip_ungranted' depends on
 axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lwp_skip_ungranted

/--
info: 'Lantana.lwp_lift_step_or_crashed_fupd_mupd' depends on axioms: [propext, Classical.choice,
 Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Lantana.lwp_lift_step_or_crashed_fupd_mupd

/--
info: 'Lantana.lwp_lift_step_or_crashed_fupd_mupd_owned' depends on axioms: [propext,
 Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Lantana.lwp_lift_step_or_crashed_fupd_mupd_owned

end LantanaTest.OwnedActions
