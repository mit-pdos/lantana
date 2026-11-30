/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LantanaTest.CrashGroup.Group

/-! # A group of workers crashed together: the killer

`killer_spec`: the killer's step that sets the state to `false` crashes the group. Once the step
is known, and before its later, it opens the membership invariant for the outer half of the
record of the members and the registry by `crash_open`; after the later, `crash_close` discharges
every promise of the group with the dead state, hands the members' nodes in, and the membership
invariant is closed dead. A step that gives up opens nothing.
-/

@[expose] public noncomputable section

namespace LantanaTest.CrashGroup

open Iris Iris.BI Iris.ProofMode Iris.Std
open Ordinals Ordinal Lantana Lantana.Model Lantana.CrashRegistry
open Iris.ProgramLogic (toVal Language PrimStep EvContext EvContextOps)

section Killer
variable {GF : BundledGFunctors} [ModelGS Empty GF] [GroupGS GF]

omit [GroupGS GF] in
/-- A thread that pays nothing: its bill is empty. -/
theorem bill_empty (i : ThreadId) (tp : ThreadPool Exp) (σ : St) :
    ⊢@{IProp GF} Obl.fuels ∅ 1 ∗ ⌜(∅ : OblIds) = ∅⌝ ∨
      ⌜Cfg.Crashed (tp, σ) i ∧ (∅ : OblIds) = ∅⌝ := by
  ileft
  isplitl
  · iunfold Obl.fuels
    iapply BigSepS.bigSepS_empty.mpr
    iempintro
  · ipureintro
    rfl

/-- A thread at the value ends its thread. -/
theorem ret_done (E : CoPset) (i : ThreadId) :
    thActive i ⊢@{IProp GF} thKids i ∅ -∗ |={E}=>m lWP Exp.ret @ i; E {{ fun _ => Th.done i }} := by
  iintro Ha Hk
  imodintro
  iapply (lwp_value_mupd_of_toVal rfl).mpr
  iapply Th.terminate E i $$ Ha Hk

omit [ModelGS Empty GF] in
/-- The state interpretation keeps the shape of the pool. -/
theorem groupInterp_shape (σ : St) (tp : ThreadPool Exp) :
    groupInterp (GF := GF) σ tp ⊢ ⌜Shape tp⌝ := by
  unfold groupInterp
  iintro ⟨%hS, -⟩
  ipureintro
  exact hS

/-- The threads that the killer's step crashes are workers that have not returned. -/
theorem kill_crashes {tp : ThreadPool Exp} {σ : St} {js : List ThreadId} (hS : Shape tp)
    (h₁ : 1 ∈ js ∨ tp[1]? = some .ret) (h₂ : 2 ∈ js ∨ tp[2]? = some .ret) :
    ∀ j, j < tp.length → (¬Cfg.Crashed (tp, σ) j ∧ Cfg.Crashed (tp.set 0 .ret, false) j) →
      j ∈ js := by
  rintro j - ⟨-, h⟩
  obtain ⟨⟨n, hn⟩, -⟩ := crashed_cfg_iff.mp h
  have hj0 : 0 ≠ j := by
    rintro rfl
    have hlt : 0 < tp.length := by simpa using (List.getElem?_eq_some_iff.mp hn).1
    rw [List.getElem?_set_self hlt] at hn
    cases hn
  rw [List.getElem?_set_ne hj0] at hn
  rcases hS j n hn with rfl | rfl
  · exact h₁.resolve_right fun h => by rw [hn] at h; cases h
  · exact h₂.resolve_right fun h => by rw [hn] at h; cases h

variable [CrashRegistryG GF Tag]

/-- The killer kills or gives up. -/
theorem killer_spec (γ : Names) :
    registry (groupS (GF := GF)) γ ⊢ inv membersN (memInv γ) -∗ thActive 0 -∗ thKids 0 ∅ -∗
      thCarriers 0 ∅ -∗ lWP Exp.kill @ 0; ⊤ {{ fun _ => Th.done 0 }} := by
  iintro #Hr #HI Ha Hk HG
  iapply lwp_step (rfl : toVal Exp.kill = none)
  iintro %σ₁ %es %tp %hi Hs
  unfold stepBody
  rw [stateInterp_eq]
  ihave %hS := groupInterp_shape σ₁ tp $$ Hs
  have hkeep : ∀ σ, Cfg.Crashed (tp.set 0 .ret, σ) = Cfg.Crashed (tp, σ) := fun _ =>
    crashed_set_eq hi (fun _ h => Exp.noConfusion h) (fun _ h => Exp.noConfusion h)
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hcl₀
  isplitr
  · ipureintro
    exact ⟨[], .ret, σ₁, [], .giveUp σ₁, rfl⟩
  iintro %e₂ %σ₂ %hst
  cases hst with
  | giveUp =>
    -- nothing crashes
    imodintro
    iexists ∅, ∅
    iframe HG
    isplitr
    · iapply bill_empty
    iintro HG
    iapply alc_intro
    imodintro
    isplitl [Hs]
    · rw [stateInterp_eq]
      iapply groupInterp_set hi Exp.noConfusion (fun _ h => Exp.noConfusion h) $$ Hs
    imodintro
    iapply Th.nodes_unchanged _ (hkeep σ₁)
    imod Hcl₀ with -
    iapply ret_done ⊤ 0 $$ Ha Hk
  | kill =>
    imod Hcl₀ with -
    imod inv_acc_timeless membersN_subset $$ HI with ⟨HM, HMcl⟩
    iunfold memInv at HM
    icases HM with (⟨%js, Hm, Ht₁, Ht₂⟩ | #HD)
    · -- the members are known: the registry is opened for the crash
      ihave %h₁ := tieOf_state $$ Hs Ht₁
      ihave %h₂ := tieOf_state $$ Hs Ht₂
      imod crash_open (S := groupS) registryN_subset $$ Hr Hm with (⟨#HD, Hcl⟩ | ⟨%tags, -, Hc⟩)
      · -- the group is already dead
        icases dead_groupS.1 $$ HD with #HD
        ihave %hσ := deadRec_state σ₁ tp $$ Hs HD
        subst hσ
        imod Hcl with -
        imod HMcl $$ [] with -
        · iapply memInv_dead $$ HD
        iapply fupd_mask_intro Std.LawfulSet.empty_subset
        iintro Hcl₁
        iexists ∅, ∅
        iframe HG
        isplitr
        · iapply bill_empty
        iintro HG
        iapply alc_intro
        imodintro
        isplitl [Hs]
        · rw [stateInterp_eq]
          iapply groupInterp_set hi Exp.noConfusion (fun _ h => Exp.noConfusion h) $$ Hs
        imodintro
        iapply Th.nodes_unchanged _ (hkeep false)
        imod Hcl₁ with -
        iapply ret_done ⊤ 0 $$ Ha Hk
      · -- the crash
        imod groupInterp_kill hi $$ Hs with ⟨Hs, #HD⟩
        imodintro
        iexists ∅, ∅
        iframe HG
        isplitr
        · iapply bill_empty
        iintro HG
        iapply alc_later.2
        iapply alc_intro
        inext
        imodintro
        isplitl [Hs]
        · rw [stateInterp_eq]
          iexact Hs
        iapply crash_close registryN_subset guar_deadRec_goal (kill_crashes hS h₁ h₂)
          $$ Hc HD [HD]
        · iapply dead_groupS.2 $$ HD
        iintro - - -
        iapply mupd_fupd_left
        imod HMcl $$ [] with -
        · iapply memInv_dead $$ HD
        imodintro
        iapply ret_done ⊤ 0 $$ Ha Hk
    · -- the group is already dead
      ihave %hσ := deadRec_state σ₁ tp $$ Hs HD
      subst hσ
      imod HMcl $$ [] with -
      · iapply memInv_dead $$ HD
      iapply fupd_mask_intro Std.LawfulSet.empty_subset
      iintro Hcl₁
      iexists ∅, ∅
      iframe HG
      isplitr
      · iapply bill_empty
      iintro HG
      iapply alc_intro
      imodintro
      isplitl [Hs]
      · rw [stateInterp_eq]
        iapply groupInterp_set hi Exp.noConfusion (fun _ h => Exp.noConfusion h) $$ Hs
      imodintro
      iapply Th.nodes_unchanged _ (hkeep false)
      imod Hcl₁ with -
      iapply ret_done ⊤ 0 $$ Ha Hk

end Killer

end LantanaTest.CrashGroup
