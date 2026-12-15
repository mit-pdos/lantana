/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ProgramLogic.Lifting
public import Lantana.Trace.Ranks.TemporalFormulaRules
public import Lantana.Trace.Ranks.Adequacy.Safety
public import Lantana.Trace.Ranks.AtWorld

/-! Tests for the custody of the state interpretation (`lwp_stateInterp_mupd`,
`lwp_stateInterp_mupd_gen`, `mupd_of_stateInterp`) with the base forms of the forest operations
(`Obl.new_mupdBase`), over a language of workers whose state interpretation is a ledger of the
threads' bills: a thread creates an obligation between two steps, or before a call of a call
specification (`create_call`, at `lWP[J]`), another creates one with a
`finallyI` while an invariant is open, and safety follows from the ledger
(`lwp_adequacy_safety_si_late`).  See `docs/program-logic.md`, §3. -/

@[expose] public noncomputable section

namespace LantanaTest.Custody

open Iris Iris.BI Iris.ProofMode Iris.Std
open Lantana
open NoStepIndex (HasRank Rank)
open Iris.ProgramLogic (toVal Language PrimStep EvContext)

/-! ## The language -/

/-- The expressions: a worker with `n` steps of work left before it finishes, the value. -/
inductive Exp where
  | work (n : Nat)
  | ret
  deriving DecidableEq

/-- The state: nothing. -/
abbrev St := Unit

/-- The steps of a thread, with their events and forked threads. -/
inductive Step : Exp → St → List Unit → Exp → St → List Exp → Prop where
  /-- The worker works. -/
  | work (n : Nat) : Step (.work (n + 1)) () [] (.work n) () []
  /-- The worker finishes. -/
  | finish : Step (.work 0) () [] .ret () []

/-- The value of an expression: `ret` is the only one. -/
def Exp.toVal : Exp → Option Unit
  | .ret => some ()
  | _ => none

instance instLanguage : Language Exp St Unit Unit where
  primStep | (e, σ), es, (e', σ', efs) => Step e σ es e' σ' efs
  toVal := Exp.toVal
  ofVal _ := .ret
  coe_of_toVal_eq_some {e _} h := by cases e <;> first | rfl | cases h
  toVal_coe _ := rfl
  val_stuck h := by cases h <;> rfl

/-- The trivial evaluation contexts. -/
instance instEvContext : EvContext Exp Unit where
  empty := ()
  comp _ _ := ()
  fill _ e := e
  fill_empty _ := rfl
  fill_comp _ _ _ := rfl
  fill_inj h := h

/-- No thread is ever crashed. -/
instance instCrash : Crash Exp St Unit Unit where
  crashed _ _ := False
  crashed_not_val h := h.elim

/-- The language declares no fairness assumption. -/
instance : Fairness.Assumptions Empty Exp St := ⟨nofun, nofun⟩

theorem fill_eq (K : Unit) (e : Exp) : EvContext.fill K e = e := rfl

theorem primStep_iff {e e' : Exp} {σ σ' : St} {es : List Unit} {efs : List Exp} :
    PrimStep.primStep (e, σ) es (e', σ', efs) ↔ Step e σ es e' σ' efs :=
  .rfl

theorem not_crashed (tp : ThreadPool Exp) (σ : St) (j : ThreadId) : ¬ Cfg.Crashed (tp, σ) j :=
  fun ⟨_, _, h⟩ => h

/-- The steps that a program has left: the fuel it needs. -/
def cost : Exp → Nat
  | .work n => n + 1
  | .ret => 0

/-! ## The ledger -/

section Ledger
variable {GF : WorldSig} [ModelGS Empty GF]

/-- The entry of thread `j` running `e`: its bill `B`, with the fuel of `B` that `e` needs. -/
abbrev entry (j : ThreadId) (e : Exp) : IProp GF :=
  iprop(∃ B, thCarriers j B ∗ Obl.fuels B (cost e : Measure))

/-- The ledger of a pool: the entry of every thread. -/
def ledger (tp : ThreadPool Exp) : IProp GF := iprop([∗list] j ↦ e ∈ tp, entry j e)

/-- The state interpretation: the ledger. -/
instance instStateInterp : StateInterp Exp St Unit GF := ⟨fun _ _ tp => ledger tp⟩

/-- The program logic of the language: forked threads have the postcondition `True`. -/
instance instLantanaGS [TemporalGS Exp St Unit GF] : LantanaGS Exp St Unit Unit GF where
  toTemporalGS := inferInstance
  toStateInterp := instStateInterp
  forkPost _ _ := iprop(True)

theorem stateInterp_eq (σ : St) (es : List Unit) (tp : ThreadPool Exp) :
    (stateInterp σ es tp : IProp GF) = ledger tp :=
  rfl

/-- The entry of a thread of the pool comes out of the ledger, and goes back for any program. -/
theorem ledger_acc {tp : ThreadPool Exp} {i : ThreadId} {e : Exp} (hi : tp[i]? = some e) :
    ledger (GF := GF) tp ⊢ entry i e ∗ ∀ e', entry i e' -∗ ledger (tp.set i e') := by
  unfold ledger
  exact BigSepL.bigSepL_insert_acc hi

/-- The entry of a thread of the pool comes out of the ledger, and goes back for the same
program. -/
theorem ledger_acc_self {tp : ThreadPool Exp} {i : ThreadId} {e : Exp} (hi : tp[i]? = some e) :
    ledger (GF := GF) tp ⊢ entry i e ∗ (entry i e -∗ ledger tp) := by
  obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp hi
  have h := (ledger_acc (GF := GF) hi).trans (sep_mono_right (forall_elim e))
  have hset : tp.set i e = tp := by rw [← heq]; exact List.set_getElem_self hlt
  rwa [hset] at h

end Ledger

/-! ## Custody and the step -/

section Steps
variable {GF : WorldSig} [InvGS GF] [ModelGS Empty GF] [TemporalGS Exp St Unit GF]
  [TemporalInterp Exp St Unit GF] {i : ThreadId} {E : CoPset} {Φ : Unit → IProp GF}

/-- A thread running `work m` creates an obligation below itself by `lwp_stateInterp_mupd`: its
bill comes out of the ledger, `Obl.new_mupdBase` adds the new obligation with the fuel that the
program needs, and the bill goes back. -/
theorem create (m : Nat) (K : OblIds) (ℓ : Layer) :
    thKids i K ⊢ (∀ k, ⌜k ∉ K⌝ -∗ thKids i (K.insert k) -∗ oblKids k ∅ -∗ Obl.assigned k 1 -∗
        Wit.layer k ℓ -∗ lWP (Exp.work m) @ i; E {{ Φ }}) -∗
      lWP (Exp.work m) @ i; E {{ Φ }} := by
  iintro Hk Hcont
  iapply lwp_stateInterp_mupd rfl
  iintro %K' %n %σ %es %tp %_ %hi Hs
  rw [stateInterp_eq, fill_eq] at *
  icases ledger_acc_self hi $$ Hs with ⟨⟨%B, HB, HF⟩, Hs⟩
  iapply Lantana.fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  imod Obl.new_mupdBase n (.thread i) K B ℓ (cost (Exp.work m) : Measure) $$ [] Hk HB
    with ⟨%k, %hk, Hk, HB, Hkk, Ha, Hf, Hw⟩
  · iapply Par.le_thread
  imodintro
  imod Hclose
  imodintro
  isplitl [Hs HB HF Hf]
  · iapply Hs
    iexists B.insert k
    iframe HB
    iapply Obl.fuels_insert B k ℓ $$ Hf HF
  · iapply Hcont $$ %k %hk Hk Hkk Ha Hw

/-- Custody at a call specification: a thread whose program runs against the call specification
`J` creates the obligation in the same way (`lwp_stateInterp_mupd` at `lWP[J]`), and then calls
`J` (`lwp_call`), whose continuation is client code against `J`. -/
theorem create_call {J : lwp.CallSpec_gen Exp Unit (IProp GF)} (m : Nat) (K : OblIds)
    (ℓ : Layer) :
    thKids i K ⊢ (∀ k, ⌜k ∉ K⌝ -∗ thKids i (K.insert k) -∗ oblKids k ∅ -∗ Obl.assigned k 1 -∗
        Wit.layer k ℓ -∗ J.call (lwp.client Stuckness.NotStuck J) (i, E, Exp.work m, Φ)) -∗
      lWP[J] (Exp.work m) @ i; E {{ Φ }} := by
  iintro Hk Hcont
  iapply lwp_stateInterp_mupd rfl
  iintro %K' %n %σ %es %tp %_ %hi Hs
  rw [stateInterp_eq, fill_eq] at *
  icases ledger_acc_self hi $$ Hs with ⟨⟨%B, HB, HF⟩, Hs⟩
  iapply Lantana.fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  imod Obl.new_mupdBase n (.thread i) K B ℓ (cost (Exp.work m) : Measure) $$ [] Hk HB
    with ⟨%k, %hk, Hk, HB, Hkk, Ha, Hf, Hw⟩
  · iapply Par.le_thread
  imodintro
  imod Hclose
  imodintro
  isplitl [Hs HB HF Hf]
  · iapply Hs
    iexists B.insert k
    iframe HB
    iapply Obl.fuels_insert B k ℓ $$ Hf HF
  · iapply lwp_call
    iapply Hcont $$ %k %hk Hk Hkk Ha Hw

/-- A step of `work (m + 1)` by `lwp_lift_step_gen_si_late`: the bill and the fuel of one step of
each of its obligations come out of the ledger, the fuel pays the step, and the bill goes back
with the fuel that `work m` needs. -/
theorem step (m : Nat) :
    lWP (Exp.work m) @ i; E {{ Φ }} ⊢ lWP (Exp.work (m + 1)) @ i; E {{ Φ }} := by
  iintro Hwp
  iapply lwp_lift_step_gen_si_late rfl
  iintro %K %σ₁ %es %tp %_ %hi Hs
  rw [stateInterp_eq, fill_eq] at *
  icases ledger_acc hi $$ Hs with ⟨⟨%G, HG, HF⟩, Hs⟩
  iapply Lantana.fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  isplitr
  · ipureintro
    exact ⟨[], .work m, (), [], .work m⟩
  iintro %es' %e₂ %σ₂ %efs %hstep
  rcases primStep_iff.mp hstep with _ | _
  simp only [cost]
  icases Obl.fuels_succ G (m + 1) $$ HF with ⟨HF, HF1⟩
  imod Fair.counts_none (Idx := Empty) with Hc
  imodintro
  iexists G, G
  iframe HG
  isplitl [HF1]
  · ileft
    iframe HF1
    ipureintro
    rfl
  iexists ∅, ∅, fun _ => none
  iframe Hc
  isplitr
  · ipureintro
    exact nofun
  isplitr
  · iapply Wit.layers_empty
  isplitr
  · iapply Fair.witnesses_empty
  iintro HG - - - -
  imodintro
  rw [stateInterp_eq]
  simp only [fill_eq, List.append_nil, List.length_nil, Nat.add_zero]
  isplitl [Hs HG HF]
  · iapply Hs
    iexists G
    simp only [cost]
    iframe HG HF
  iapply mupd_intro
  isplitr
  · iapply Th.nodes_none
    exact fun j _ h => not_crashed _ _ j h.2
  iintro -
  iapply mupd_fupd_left
  imod Hclose
  imodintro
  iapply mupd_intro
  isplitl
  · iexact Hwp
  · iapply BigSepL.bigSepL_nil.mpr
    iempintro

/-- The last step, from `work 0` to the value, by `lwp_lift_step_gen_si_late`: the bill and the
fuel of one step of each of its obligations come out of the ledger, the fuel pays the step, and
the bill goes back with no fuel. -/
theorem finish : Φ () ⊢ lWP (Exp.work 0) @ i; E {{ Φ }} := by
  iintro HΦ
  iapply lwp_lift_step_gen_si_late rfl
  iintro %K %σ₁ %es %tp %_ %hi Hs
  rw [stateInterp_eq, fill_eq] at *
  icases ledger_acc hi $$ Hs with ⟨⟨%G, HG, HF⟩, Hs⟩
  iapply Lantana.fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  isplitr
  · ipureintro
    exact ⟨[], .ret, (), [], .finish⟩
  iintro %es' %e₂ %σ₂ %efs %hstep
  rcases primStep_iff.mp hstep with _ | _
  simp only [cost]
  icases Obl.fuels_succ G 0 $$ HF with ⟨HF, HF1⟩
  imod Fair.counts_none (Idx := Empty) with Hc
  imodintro
  iexists G, G
  iframe HG
  isplitl [HF1]
  · ileft
    iframe HF1
    ipureintro
    rfl
  iexists ∅, ∅, fun _ => none
  iframe Hc
  isplitr
  · ipureintro
    exact nofun
  isplitr
  · iapply Wit.layers_empty
  isplitr
  · iapply Fair.witnesses_empty
  iintro HG - - - -
  imodintro
  rw [stateInterp_eq]
  simp only [fill_eq, List.append_nil, List.length_nil, Nat.add_zero]
  isplitl [Hs HG HF]
  · iapply Hs
    iexists G
    simp only [cost]
    iframe HG HF
  iapply mupd_intro
  isplitr
  · iapply Th.nodes_none
    exact fun j _ h => not_crashed _ _ j h.2
  iintro -
  iapply mupd_fupd_left
  imod Hclose
  imodintro
  iapply mupd_intro
  isplitl
  · iapply lwp_value' (Expr := Exp) (v := ())
    iexact HΦ
  · iapply BigSepL.bigSepL_nil.mpr
    iempintro

/-- A thread creates an obligation below itself, then steps, paying one unit of fuel of each
obligation of its bill, the new one among them. -/
example (m : Nat) (K : OblIds) (ℓ : Layer) :
    thKids i K ⊢ (∀ k, ⌜k ∉ K⌝ -∗ thKids i (K.insert k) -∗ oblKids k ∅ -∗ Obl.assigned k 1 -∗
        Wit.layer k ℓ -∗ lWP (Exp.work m) @ i; E {{ Φ }}) -∗
      lWP (Exp.work (m + 1)) @ i; E {{ Φ }} := by
  iintro Hk Hcont
  iapply create (m + 1) K ℓ $$ Hk
  iintro %k %hk Hk Hkk Ha Hw
  iapply step m
  iapply Hcont $$ %k %hk Hk Hkk Ha Hw

/-- Custody without the thread's fact, for any expression, from `mupd_of_stateInterp` and
`mupd_lwp`. -/
example (e : Exp) :
    (∀ (n : Nat) (σ : St) (es : List Unit) (tp : ThreadPool Exp),
      stateInterp σ es tp ={E,∅}=∗ |=[n]=>m |={∅,E}=>
        stateInterp σ es tp ∗ lWP e @ i; E {{ Φ }}) ⊢@{IProp GF}
      lWP e @ i; E {{ Φ }} :=
  mupd_of_stateInterp.trans mupd_lwp

end Steps

/-! ## Custody with an invariant open -/

section Finally
variable {GF : WorldSig} [InvGS GF] [ModelGS Empty GF] [TemporalGS Exp St Unit GF]
  {i : ThreadId} {E : CoPset} {Φ : Unit → IProp GF}

/-- The namespace of the invariant of a thread's children. -/
def kidsN : Namespace := nroot.@"custody_kids"

/-- The namespace of the obligation invariants of the children's `finallyI`. -/
def finallyN : Namespace := nroot.@"custody_finally"

/-- The invariant of the children of thread `i`: its children predicate, and a `finallyI` of `Q`
on each child. -/
def kidsInv (i : ThreadId) (Q : IProp GF) {r' : GF.I} [HasRank Q r'] : IProp GF :=
  iprop(∃ K, thKids i K ∗ [∗set] k ∈ K, finallyI (Expr := Exp) (State := St) finallyN k 1 Q)

instance kidsInv_hasRank (i : ThreadId) (Q : IProp GF) {r' : GF.I} [HasRank Q r'] :
    HasRank (kidsInv i Q) (Rank.succ r') := by
  unfold kidsInv; infer_instance

/-- A thread running `work m` creates a child with a `finallyI` of `Q` on it while the invariant
of its children is open, by `lwp_stateInterp_mupd_gen`. -/
theorem create_finallyI (m : Nat) (ℓ : Layer) (Q : IProp GF) {r' : GF.I}
    [HasRank Q r'] (hN : ↑kidsN ⊆ E) :
    inv kidsN (kidsInv i Q) ⊢
      (∀ k, oblKids k ∅ -∗ Wit.layer k ℓ -∗ lWP (Exp.work m) @ i; E {{ Φ }}) -∗
      lWP (Exp.work m) @ i; E {{ Φ }} := by
  iintro #HI Hcont
  iapply lwp_stateInterp_mupd_gen (E' := E \ ↑kidsN) rfl
  iintro %K' %n %σ %es %tp %_ %hi Hs
  rw [stateInterp_eq, fill_eq] at *
  icases ledger_acc_self hi $$ Hs with ⟨⟨%B, HB, HF⟩, Hs⟩
  imod inv_acc hN $$ HI with ⟨HK, Hclose⟩
  iunfold kidsInv at HK
  icases HK with ⟨%K, Hk, Hfs⟩
  iapply Lantana.fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hback
  imod Obl.new_mupdBase n (.thread i) K B ℓ (cost (Exp.work m) : Measure) $$ [] Hk HB
    with ⟨%k, %hk, Hk, HB, Hkk, Ha, Hf, Hw⟩
  · iapply Par.le_thread
  imodintro
  imod Hback
  imodintro
  isplitl [Hs HB HF Hf]
  · iapply Hs
    iexists B.insert k
    iframe HB
    iapply Obl.fuels_insert B k ℓ $$ Hf HF
  imod untilI_init (N := finallyN) (P := iprop(True)) (Q := Q) $$ Ha [] with Hfin
  · itrivial
  imod Hclose $$ [Hk Hfs Hfin] with -
  · iunfold kidsInv
    iexists K.insert k
    iframe Hk
    rw [OblIds.insert_eq_singleton_union, ← LawfulSet.insert_union]
    iapply (BigSepS.bigSepS_insert hk).2
    iframe Hfs
    unfold finallyI
    iexact Hfin
  imodintro
  iapply Hcont $$ %k Hkk Hw

/-- A thread creates a child with a `finallyI` while the invariant of its children is open, then
steps, paying one unit of fuel of each obligation of its bill, the new one among them. -/
example (m : Nat) (ℓ : Layer) (Q : IProp GF) {r' : GF.I} [HasRank Q r']
    (hN : ↑kidsN ⊆ E) :
    inv kidsN (kidsInv i Q) ⊢
      (∀ k, oblKids k ∅ -∗ Wit.layer k ℓ -∗ lWP (Exp.work m) @ i; E {{ Φ }}) -∗
      lWP (Exp.work (m + 1)) @ i; E {{ Φ }} := by
  iintro #HI Hcont
  iapply create_finallyI (m + 1) ℓ Q hN $$ HI
  iintro %k Hkk Hw
  iapply step m
  iapply Hcont $$ %k Hkk Hw

end Finally

/-! ## Adequacy with the ledger -/

section Adequacy
variable {GF : WorldSig} [InvGS GF] [TemporalGpreS Empty Exp St Unit GF]

/-- From the pool `[work 1]`, no thread is ever stuck, by `lwp_adequacy_safety_si_late`: the
ledger at the start is made of the bill that adequacy hands out, which the forms that ask for the
state interpretation first cannot have. -/
example (τ : Trace (EventCfg Exp St Unit)) (hbeh : isBehavior τ) (hfair : fairScheduling τ)
    (hpos : τ.pos = 0) (hinit : (τ.seq 0).cfg = ([.work 1], ())) :
    safetyIris (Val := Unit) 0 (fun _ _ => True) τ := by
  refine lwp_adequacy_safety_si_late (GF := GF) (Idx := Empty) () [.work 1] 0 (fun _ _ => True) τ
    hbeh hfair (Fairness.Assumptions.hold_empty _) hpos hinit Nat.zero_lt_one ?_
  intro _ _
  rw [show List.range [Exp.work 1].length = [0] from rfl]
  iintro HT -
  icases BigSepL.bigSepL_singleton.mp $$ HT with ⟨HN, HB⟩
  icases HN $$ %(not_crashed [Exp.work 1] () 0) with ⟨HA, HK⟩
  imodintro
  iexists instStateInterp, (fun _ _ => iprop(True)), (fun _ _ => iprop(True))
  isplit
  · ipureintro
    exact fun _ => pure_intro trivial
  isplitl [HB]
  · rw [stateInterp_eq]
    unfold ledger
    iapply BigSepL.bigSepL_singleton.mpr
    iexists ∅
    iframe HB
    iapply Obl.fuels_empty
  imod Th.terminate ⊤ 0 $$ HA HK with HD
  iapply mupd_intro
  iapply BigSepL.bigSepL_singleton.mpr
  iapply step 0
  iapply finish
  unfold lwp.liftTerm
  iframe HD

end Adequacy

/-! The custody rules, the adequacy theorems `_si_late` and the base forms `_mupdBase` depend only
on the standard axioms. -/

/--
info: 'Lantana.lwp_adequacy_temporal_si_late' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lwp_adequacy_temporal_si_late

/--
info: 'Lantana.lwp_adequacy_safety_si_late' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lwp_adequacy_safety_si_late

/--
info: 'Lantana.lwp_adequacy_temporal_safety_si_late' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lwp_adequacy_temporal_safety_si_late

/--
info: 'Lantana.lwp_adequacy_temporal_notStuck_si_late' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lwp_adequacy_temporal_notStuck_si_late

/--
info: 'Lantana.lwp_stateInterp_mupd_gen' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lwp_stateInterp_mupd_gen

/--
info: 'Lantana.lwp_stateInterp_mupd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lwp_stateInterp_mupd

/--
info: 'Lantana.mupd_of_stateInterp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms mupd_of_stateInterp

/--
info: 'Lantana.Th.terminate_mupdBase' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Th.terminate_mupdBase

/--
info: 'Lantana.Obl.new_mupdBase' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Obl.new_mupdBase

/--
info: 'Lantana.Obl.new_discharged_mupdBase' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Obl.new_discharged_mupdBase

/--
info: 'Lantana.Obl.move_mupdBase' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Obl.move_mupdBase

/--
info: 'Lantana.Obl.move_up_mupdBase' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Obl.move_up_mupdBase

/--
info: 'Lantana.Fair.wit_alloc_mupdBase' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Fair.wit_alloc_mupdBase

/--
info: 'Lantana.Th.carriers_kids_subset_mupdBase' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Th.carriers_kids_subset_mupdBase

/--
info: 'Lantana.Th.carriers_resync_mupdBase' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Th.carriers_resync_mupdBase

/--
info: 'Lantana.Th.carriers_erase_discharged_mupdBase' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Th.carriers_erase_discharged_mupdBase

/--
info: 'Lantana.Obl.check_witness_mupdBase' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Obl.check_witness_mupdBase

/--
info: 'Lantana.Obl.discharge_leaf_mupdBase' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Obl.discharge_leaf_mupdBase

/--
info: 'Lantana.Obl.kids_rank_mupdBase' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms Obl.kids_rank_mupdBase

end LantanaTest.Custody
