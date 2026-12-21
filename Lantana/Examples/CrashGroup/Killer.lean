/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Examples.CrashGroup.Group
public import Lantana.Extensions.CrashRegistry.Crash
public import Lantana.ProofMode.Temporal

/-! # A group of workers crashed together: the killer

The killer's step that sets the state to `false` crashes the group. Once the step is known, the
killer opens the membership invariant and the registry; in the step's update it discharges every
promise of the group with the dead state, hands the members' nodes in, and closes the membership
invariant dead. A step that gives up opens nothing. See `docs/adequacy.md`, §6.1.

## Main statements
`bill_empty`, `ret_done`, `kill_crashes`, `killer_spec` -/

@[expose] public noncomputable section

namespace Lantana.CrashGroup

open Iris Iris.BI Iris.ProofMode Iris.Std Iris.Std.LawfulSet NoStepIndex NoStepIndex.Formula
open Lantana.Model Lantana.CrashRegistry
open Iris.ProgramLogic (toVal Language PrimStep EvContext)
open Ordinals (Ordinal)

section Steps
variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)] [ModelIn Empty B]

theorem bill_empty (i : ThreadId) (tp : ThreadPool Exp) (σ : St) :
    ⊢@{iProp B GF} Obl.fuels ∅ 1 ∗ ⌜(∅ : OblIds) = ∅⌝ ∨
      ⌜Cfg.Crashed (tp, σ) i ∧ (∅ : OblIds) = ∅⌝ := by
  ileft
  isplitl
  · iapply Obl.fuels_empty
  · ipureintro
    rfl

variable {U : Type 3 → Type 3} [InvIn GF U] [TraceIn Exp St Empty B] [FactsIn B]
  {β : Bound Ordinal.{2}} {d : Label Ordinal.{2} B GF U → iProp B GF}
  {J : LCallSpec B GF Exp Unit} {r g : LConf B GF Exp Unit → iProp B GF}

/-- A thread without children at the value ends: it trades its running handle for its end. -/
theorem ret_done (E : NSet Name) (i : ThreadId) :
    thActive i ⊢ thKids i ∅ -∗ mupd β d E E (glwp β d J r g i E Exp.ret fun _ => Th.done i) := by
  iintro Ha Hk
  imod Th.terminate (β := β) (d := d) E i $$ Ha Hk with Hd
  iapply mupd_intro
  iapply glwp_value (v := ())
  iexact Hd

end Steps

section Pool
variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)] [FactsIn B]

theorem groupInterp_shape (σ : St) (tp : ThreadPool Exp) :
    groupInterp (B := B) (GF := GF) σ tp ⊢ ⌜Shape tp⌝ := by
  unfold groupInterp
  iintro ⟨%hS, -⟩
  ipureintro
  exact hS

end Pool

/-- The threads that the killing step crashes are members of the group. -/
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

section Killer
variable {S A : Signature.{3}} {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3}
  [∀ X, UCMRA (GF X)] [InvIn GF (Form S A)] {r : Ordinal.{2}} {L : Level S A B GF r}
  [FragmentIn handles.{3} S] [Handles L] {Ops : TyOps.{2}} [Connectives L (Ty.El (Ops := Ops))]
  [ModelIn Empty B] [TraceIn Exp St Empty B] [FactsIn B]
  [Component (GenMap (GhostVarR (List Member))) B] [GhostMapIn Parent OblIds ParentMap B]
  [GhostMapIn OblId (Tag × Parent) OblMap B]
  [Component (GenMap (MonoList (DiscreteO (OblId × Tag)))) B] {s : Ordinal.{0}} {G : L.Know}
  {J : LCallSpec B GF Exp Unit} {rh gh : LConf B GF Exp Unit → iProp B GF}

/-- The killer kills or gives up. -/
theorem killer_spec (γ : Names) :
    registry (groupS L s) γ ⊢ memHandle L γ -∗ thActive 0 -∗ thKids 0 ∅ -∗ thCarriers 0 ∅ -∗
      glwp L.bound (L.dec G) J rh gh 0 ⊤ Exp.kill fun _ => Th.done 0 := by
  iintro #Hr #HI Ha Hk HG
  iapply glwp_step (rfl : toVal Exp.kill = none)
  iintro %σ₁ %es %tp %hi Hs
  unfold stepBody
  rw [stateInterp_eq]
  ihave %hS := groupInterp_shape σ₁ tp $$ Hs
  have hkeep : ∀ σ, Cfg.Crashed (tp.set 0 .ret, σ) = Cfg.Crashed (tp, σ) := fun _ =>
    crashed_set_eq hi (fun _ h => Exp.noConfusion h) (fun _ h => Exp.noConfusion h)
  iapply NoStepIndex.fupd_mask_intro empty_subset
  iintro Hcl₀
  isplitr
  · ipureintro
    exact ⟨[], .ret, σ₁, [], .giveUp σ₁, rfl⟩
  iintro %e₂ %σ₂ %hst
  cases hst with
  | giveUp =>
    imodintro
    iexists ∅, ∅
    iframe HG
    isplitr
    · iapply bill_empty
    iintro HG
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
    iinv HI with HM HMcl
    iunfold memInv at HM
    icases HM with (⟨%js, Hm, Ht₁, Ht₂⟩ | #HD)
    · ihave %h₁ := tieOf_state $$ Hs Ht₁
      ihave %h₂ := tieOf_state $$ Hs Ht₂
      imod crash_open (Y := groupS L s) registryN_subset $$ Hr Hm
        with (⟨#HD, Hcl⟩ | ⟨%tags, -, Hc⟩)
      · icases groupS_dead.1 $$ HD with #HD
        ihave %hσ := deadRec_state σ₁ tp $$ Hs HD
        subst hσ
        imod Hcl with -
        imod HMcl $$ [] with -
        · iapply memInv_dead $$ HD
        iapply NoStepIndex.fupd_mask_intro empty_subset
        iintro Hcl₁
        iexists ∅, ∅
        iframe HG
        isplitr
        · iapply bill_empty
        iintro HG
        imodintro
        isplitl [Hs]
        · rw [stateInterp_eq]
          iapply groupInterp_set hi Exp.noConfusion (fun _ h => Exp.noConfusion h) $$ Hs
        imodintro
        iapply Th.nodes_unchanged _ (hkeep false)
        imod Hcl₁ with -
        iapply ret_done ⊤ 0 $$ Ha Hk
      · imod groupInterp_kill hi $$ Hs with ⟨Hs, #HD⟩
        imodintro
        iexists ∅, ∅
        iframe HG
        isplitr
        · iapply bill_empty
        iintro HG
        imodintro
        isplitl [Hs]
        · rw [stateInterp_eq]
          iexact Hs
        iapply crash_close registryN_subset guar_deadRec_goal (kill_crashes hS h₁ h₂)
          $$ Hc HD [HD]
        · iapply groupS_dead.2 $$ HD
        iintro - - -
        imod HMcl $$ [] with -
        · iapply memInv_dead $$ HD
        iapply ret_done ⊤ 0 $$ Ha Hk
    · ihave %hσ := deadRec_state σ₁ tp $$ Hs HD
      subst hσ
      imod HMcl $$ [] with -
      · iapply memInv_dead $$ HD
      iapply NoStepIndex.fupd_mask_intro empty_subset
      iintro Hcl₁
      iexists ∅, ∅
      iframe HG
      isplitr
      · iapply bill_empty
      iintro HG
      imodintro
      isplitl [Hs]
      · rw [stateInterp_eq]
        iapply groupInterp_set hi Exp.noConfusion (fun _ h => Exp.noConfusion h) $$ Hs
      imodintro
      iapply Th.nodes_unchanged _ (hkeep false)
      imod Hcl₁ with -
      iapply ret_done ⊤ 0 $$ Ha Hk

end Killer

end Lantana.CrashGroup
