/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Examples.CrashGroup.Killer
public import Lantana.Extensions.CrashRegistry.Operations
public import Lantana.ProofMode.Cofix

/-! # A group of workers crashed together: a worker

Worker `i` holds the promise `done i`, which pays its steps. Before its first step it opens the
registry: if the group is dead it loops; otherwise it makes the promise `mid i` below `done i`,
whose left side is a resource of its own, which it reads at its first step of work. At its last
step it records that it has returned, discharges `mid i` and then `done i`, ends its membership
and terminates. At every step, a crashed worker finds the dead state in the state interpretation
and loops, by coinduction (`lwp_cofix`). See `docs/adequacy.md`, §6.1.

## Main statements
`crashed_step`, `crashed_loop`, `work_step`, `finish_step`, `worker_pending`, `worker_read`,
`worker_spec` -/

@[expose] public noncomputable section

namespace Lantana.CrashGroup

open Iris Iris.BI Iris.ProofMode Iris.Std Iris.Std.LawfulSet LawfulPartialMap NoStepIndex
open NoStepIndex.Formula
open Lantana.Model Lantana.CrashRegistry
open Iris.ProgramLogic (toVal Language PrimStep EvContext)
open Ordinals (Ordinal)

/-- The registry is in the whole mask. -/
theorem registryN_subset_top : (↑registryN : NSet Name) ⊆ ⊤ := by solve_ndisj

/-! ## The steps -/

section Steps
variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)]
  {U : Type 3 → Type 3} [InvIn GF U] [ModelIn Empty B] [TraceIn Exp St Empty B] [FactsIn B]
  {β : Bound Ordinal.{2}} {d : Label Ordinal.{2} B GF U → iProp B GF}
  {J : LCallSpec B GF Exp Unit} {rh gh g : LConf B GF Exp Unit → iProp B GF} {i : ThreadId}
  {Φ : Unit → iProp B GF}

/-- A crashed worker's step: it loops, for free. -/
theorem crashed_step {n : Nat} {D : OblIds} {es : List Empty} {tp : ThreadPool Exp}
    (hi : tp[i]? = some (.work n)) :
    deadRec ⊢@{iProp B GF} groupInterp false tp -∗ thCarriers i D -∗
      (∀ D', thCarriers i D' -∗ glwp β d J g g i ⊤ (Exp.work n) Φ) -∗
      stepBody β d J i ⊤ (.work n) Φ false es tp g := by
  iintro #HD Hs HG IH
  unfold stepBody
  iapply NoStepIndex.fupd_mask_intro empty_subset
  iintro Hcl
  isplitr
  · ipureintro
    exact ⟨[], .work n, false, [], .idle n, rfl⟩
  iintro %e₂ %σ₂ %hst
  obtain ⟨rfl, rfl⟩ : e₂ = .work n ∧ σ₂ = false := by
    cases hst
    exact ⟨rfl, rfl⟩
  imodintro
  iexists D, ∅
  iframe HG
  isplitr
  · iright
    ipureintro
    exact ⟨crashed_cfg_iff.mpr ⟨⟨n, hi⟩, rfl⟩, rfl⟩
  iintro HG
  rw [List.set_eq_of_getElem? hi]
  imodintro
  isplitl [Hs]
  · rw [stateInterp_eq]
    iexact Hs
  imodintro
  iapply Th.nodes_unchanged _ rfl
  imod Hcl with -
  imodintro
  iapply IH $$ HG

/-- A crashed worker loops for ever. -/
theorem crashed_loop (i : ThreadId) (Φ : Unit → iProp B GF) :
    deadRec ⊢@{iProp B GF} ∀ n D, thCarriers i D -∗ glwp β d J rh gh i ⊤ (Exp.work n) Φ := by
  iintro #HD %n %D HG
  lwp_cofix as IH generalizing %n %D
  iapply glwp_step (rfl : toVal (Exp.work n) = none)
  iintro %σ₁ %es %tp %hi Hs
  rw [stateInterp_eq]
  ihave %hσ := deadRec_state σ₁ tp $$ Hs HD
  subst hσ
  iapply crashed_step hi $$ HD Hs HG
  iintro %D' HG
  iapply IH $$ %n %D' HG

/-- An alive worker's step of work, paid by its bill: what it opens before the step, with the
state interpretation, it closes after the step. -/
theorem work_step {m : Nat} {D : OblIds} {es : List Empty} {tp : ThreadPool Exp}
    (hi : tp[i]? = some (.work (m + 1))) :
    groupInterp (B := B) (GF := GF) true tp ⊢ thCarriers i D -∗ Obl.fuels D 1 -∗
      (groupInterp true tp -∗ fupd β d ⊤ ∅ iprop(groupInterp true tp ∗
        fupd β d ∅ ⊤ iprop(thCarriers i D -∗ glwp β d J g g i ⊤ (Exp.work m) Φ))) -∗
      stepBody β d J i ⊤ (.work (m + 1)) Φ true es tp g := by
  iintro Hs HG HF H
  unfold stepBody
  imod H $$ Hs with ⟨Hs, H⟩
  imodintro
  isplitr
  · ipureintro
    exact ⟨[], .work m, true, [], .work m, rfl⟩
  iintro %e₂ %σ₂ %hst
  obtain ⟨rfl, rfl⟩ : e₂ = .work m ∧ σ₂ = true := by
    cases hst
    exact ⟨rfl, rfl⟩
  imodintro
  iexists D, D
  iframe HG
  isplitl [HF]
  · ileft
    iframe HF
    ipureintro
    rfl
  iintro HG
  imodintro
  isplitl [Hs]
  · rw [stateInterp_eq]
    iapply groupInterp_set hi Exp.noConfusion (fun _ _ => ⟨m + 1, rfl⟩) $$ Hs
  imodintro
  iapply Th.nodes_unchanged _ (crashed_set_eq_worker hi (.work m))
  imod H with H
  imodintro
  iapply H $$ HG

end Steps

/-! ## The worker -/

section Worker
variable {S A : Signature.{3}} {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3}
  [∀ X, UCMRA (GF X)] [InvIn GF (Form S A)] {r : Ordinal.{2}} {L : Level S A B GF r}
  [FragmentIn handles.{3} S] [Handles L] {Ops : TyOps.{2}} [Connectives L (Ty.El (Ops := Ops))]
  [ModelIn Empty B] [TraceIn Exp St Empty B] [FactsIn B]
  [Component (GenMap (GhostVarR (List Member))) B] [GhostMapIn Parent OblIds ParentMap B]
  [GhostMapIn OblId (Tag × Parent) OblMap B]
  [Component (GenMap (MonoList (DiscreteO (OblId × Tag)))) B] {s : Ordinal.{0}} {G : L.Know}
  {J : LCallSpec B GF Exp Unit} {rh gh : LConf B GF Exp Unit → iProp B GF} {i : ThreadId}

/-- The last step of a worker whose promise `mid i` is pending: it records that it has returned,
discharges both promises, ends its membership and terminates. -/
theorem finish_step (γ : Names) (kd km : OblId) (P : iProp B GF) :
    registry (groupS L s) γ ⊢ memHandle L γ -∗
      promisePers (groupS L s) kd (.done i) iprop(True) -∗
      promisePers (groupS L s) km (.mid i) P -∗
      own γ kd (Tag.done i) (.thread i) -∗ kids γ (.thread i) {kd} -∗
      own γ km (Tag.mid i) (.obl kd) -∗ kids γ (.obl kd) {km} -∗ kids γ (.obl km) ∅ -∗
      thCarriers i {kd} -∗ Obl.fuels {kd} 1 -∗
      glwp L.bound (L.dec G) J rh gh i ⊤ (Exp.work 0) fun _ => Th.done i := by
  iintro #Hr #HI #Ud #Um Hownd Hkt Hownm Hkd Hkm HG HF
  iapply glwp_step (rfl : toVal (Exp.work 0) = none)
  iintro %σ₁ %es %tp %hi Hs
  rw [stateInterp_eq]
  cases σ₁
  · icases deadRec_of_state tp $$ Hs with ⟨Hs, #HD⟩
    iapply crashed_step hi $$ HD Hs HG
    iintro %D' HG
    iapply crashed_loop i _ $$ HD %0 %D' HG
  unfold stepBody
  iinv HI with HM HMcl
  iunfold memInv at HM
  icases HM with (⟨%js, Hm, Ht₁, Ht₂⟩ | #HD)
  rotate_left
  · ihave %h := deadRec_state true tp $$ Hs HD
    cases h
  imod registry_acc ((groupS L s).regN_subset registryN_subset) $$ Hr with ⟨H, Hclose⟩
  icases H with (⟨%tags, Ho, Hl⟩ | #HD)
  rotate_left
  · icases groupS_dead.1 $$ HD with #HD
    ihave %h := deadRec_state true tp $$ Hs HD
    cases h
  icases get?_of_own $$ Ho Hownd with ⟨%hkd, Ho, Hownd⟩
  icases get?_of_own $$ Ho Hownm with ⟨%hkm, Ho, Hownm⟩
  have hne : km ≠ kd := fun h => by
    rw [h, hkd] at hkm
    cases hkm
  have hkd' : get? (delete tags km) kd = some (.done i) := by
    rw [get?_delete_ne hne]
    exact hkd
  imod promise_discharge_mupd (R := retRec i)
    ((groupS L s).oblN_ndot_subset_diff registryN_subset km) $$ Ho Hownm Hkm Hkd Um [] with HP
  · iapply guar_retRec_goal (t := Tag.mid i) (i := i) rfl
  iapply NoStepIndex.fupd_mask_intro empty_subset
  iintro Hcl
  isplitr
  · ipureintro
    exact ⟨[], .ret, true, [], .finish, rfl⟩
  iintro %e₂ %σ₂ %hst
  obtain ⟨rfl, rfl⟩ : e₂ = .ret ∧ σ₂ = true := by
    cases hst
    exact ⟨rfl, rfl⟩
  imod groupInterp_finish hi $$ Hs with ⟨Hs, #Hret⟩
  imodintro
  iexists {kd}, {kd}
  iframe HG
  isplitl [HF]
  · ileft
    iframe HF
    ipureintro
    rfl
  iintro HG
  icases HP with ⟨-, Hdis⟩
  imodintro
  isplitl [Hs]
  · rw [stateInterp_eq]
    iexact Hs
  imodintro
  iapply Th.nodes_unchanged _ (crashed_set_eq_worker hi .finish)
  imod Hcl with -
  imod Hdis $$ Hret with ⟨Ho, Hkd, -, #Dm⟩
  rw [OblIds.erase_singleton]
  imod promise_discharge_drop ((groupS L s).oblN_ndot_subset_diff registryN_subset kd)
    $$ Ho Hownd Hkd Hkt Ud [] Hret with ⟨Ho, Hkt, -, #Dd⟩
  · iapply guar_retRec_goal (t := Tag.done i) (i := i) rfl
  rw [OblIds.erase_singleton]
  imod member_end $$ Ho Hm Hkt with ⟨Ho, Hm, Ha, Kt⟩
  imod Th.terminate ((⊤ \ ↑membersN) \ ↑(groupS L s).regN) i $$ Ha Kt with #Hdone
  imod Hclose $$ [Ho Hl] with -
  · ileft
    iexists delete (delete tags km) kd
    iframe Ho
    icases (groupS_link tags).1 $$ Hl with ⟨Hl₁, Hl₂⟩
    iapply (groupS_link _).2
    isplitl [Hl₁]
    · iapply linkOf_delete_done hkd' $$ Hret
      iapply linkOf_delete_mid hkm $$ Hl₁
    · iapply linkOf_delete_done hkd' $$ Hret
      iapply linkOf_delete_mid hkm $$ Hl₂
  imod HMcl $$ [Hm Ht₁ Ht₂] with -
  · iunfold memInv
    ileft
    iexists js.filter (· ≠ i)
    iframe Hm
    isplitl [Ht₁]
    · iapply tieOf_filter $$ Hret Ht₁
    · iapply tieOf_filter $$ Hret Ht₂
  imodintro
  iapply glwp_value (v := ())
  iexact Hdone

/-- A worker whose promise `mid i` is pending works until its last step. -/
theorem worker_pending (γ : Names) (kd km : OblId) (P : iProp B GF) :
    registry (groupS L s) γ ⊢ memHandle L γ -∗
      promisePers (groupS L s) kd (.done i) iprop(True) -∗
      promisePers (groupS L s) km (.mid i) P -∗
      ∀ n : Nat, own γ kd (Tag.done i) (.thread i) -∗ kids γ (.thread i) {kd} -∗
        own γ km (Tag.mid i) (.obl kd) -∗ kids γ (.obl kd) {km} -∗ kids γ (.obl km) ∅ -∗
        thCarriers i {kd} -∗ Obl.fuels {kd} ((n + 1 : Nat) : Measure) -∗
        glwp L.bound (L.dec G) J rh gh i ⊤ (Exp.work n) fun _ => Th.done i := by
  iintro #Hr #HI #Ud #Um %n Hownd Hkt Hownm Hkd Hkm HG HF
  lwp_cofix as IH generalizing %n
  cases n with
  | zero =>
    icases Obl.fuels_add 0 1 _ $$ HF with ⟨-, HF⟩
    iapply finish_step γ kd km P $$ Hr HI Ud Um Hownd Hkt Hownm Hkd Hkm HG HF
  | succ m =>
    iapply glwp_step (rfl : toVal (Exp.work (m + 1)) = none)
    iintro %σ₁ %es %tp %hi Hs
    rw [stateInterp_eq]
    cases σ₁
    · icases deadRec_of_state tp $$ Hs with ⟨Hs, #HD⟩
      iapply crashed_step hi $$ HD Hs HG
      iintro %D' HG
      iapply crashed_loop i _ $$ HD %(m + 1) %D' HG
    icases Obl.fuels_add (m + 1) 1 _ $$ HF with ⟨HF, HF₁⟩
    iapply work_step hi $$ Hs HG HF₁
    iintro Hs
    iapply NoStepIndex.fupd_mask_intro empty_subset
    iintro Hcl
    iframe Hs
    imod Hcl with -
    imodintro
    iintro HG
    iapply IH $$ %m Hownd Hkt Hownm Hkd Hkm HG HF

/-- A worker whose promise `mid i` is pending and not yet read reads its left side at its first
step of work. -/
theorem worker_read (γ : Names) (kd km : OblId) (P : iProp B GF) (n : Nat) :
    registry (groupS L s) γ ⊢ memHandle L γ -∗
      promisePers (groupS L s) kd (.done i) iprop(True) -∗
      promisePers (groupS L s) km (.mid i) P -∗
      own γ kd (Tag.done i) (.thread i) -∗ kids γ (.thread i) {kd} -∗
      own γ km (Tag.mid i) (.obl kd) -∗ kids γ (.obl kd) {km} -∗ kids γ (.obl km) ∅ -∗
      thCarriers i {kd} -∗ Obl.fuels {kd} ((n + 1 : Nat) : Measure) -∗
      glwp L.bound (L.dec G) J rh gh i ⊤ (Exp.work n) fun _ => Th.done i := by
  iintro #Hr #HI #Ud #Um Hownd Hkt Hownm Hkd Hkm HG HF
  cases n with
  | zero =>
    icases Obl.fuels_add 0 1 _ $$ HF with ⟨-, HF⟩
    iapply finish_step γ kd km P $$ Hr HI Ud Um Hownd Hkt Hownm Hkd Hkm HG HF
  | succ m =>
    iapply glwp_step (rfl : toVal (Exp.work (m + 1)) = none)
    iintro %σ₁ %es %tp %hi Hs
    rw [stateInterp_eq]
    cases σ₁
    · icases deadRec_of_state tp $$ Hs with ⟨Hs, #HD⟩
      iapply crashed_step hi $$ HD Hs HG
      iintro %D' HG
      iapply crashed_loop i _ $$ HD %(m + 1) %D' HG
    icases Obl.fuels_add (m + 1) 1 _ $$ HF with ⟨HF, HF₁⟩
    iapply work_step hi $$ Hs HG HF₁
    iintro Hs
    imod registry_acc ((groupS L s).regN_subset registryN_subset_top) $$ Hr with ⟨H, Hclose⟩
    icases H with (⟨%tags, Ho, Hl⟩ | #HD)
    rotate_left
    · icases groupS_dead.1 $$ HD with #HD
      ihave %h := deadRec_state true tp $$ Hs HD
      cases h
    imod promise_acc ((groupS L s).oblN_ndot_subset_diff registryN_subset_top km)
      $$ Ho Hownm Um with ⟨Ho, Hownm, HP⟩
    iapply NoStepIndex.fupd_mask_intro empty_subset
    iintro Hcl
    iframe Hs
    icases HP with ⟨HL, HPcl⟩
    imod Hcl with -
    imod HPcl $$ HL with -
    imod Hclose $$ [Ho Hl] with -
    · ileft
      iexists tags
      iframe Ho Hl
    imodintro
    iintro HG
    iapply worker_pending γ kd km P $$ Hr HI Ud Um %m Hownd Hkt Hownm Hkd Hkm HG HF

/-- A worker with its promise `done i` and a resource `P` of its own, of a rank in the bound of
the level: before its first step, it opens the registry, and makes the promise `mid i` with the
left side `P`, or finds the group dead and loops. -/
theorem worker_spec (γ : Names) (kd : OblId) (P : iProp B GF) {r' : Ordinal.{2}} [HasRank P r']
    [RankIn r' L.bound] (n : Nat) :
    registry (groupS L s) γ ⊢ memHandle L γ -∗
      promisePers (groupS L s) kd (.done i) iprop(True) -∗
      own γ kd (Tag.done i) (.thread i) -∗ kids γ (.thread i) {kd} -∗ kids γ (.obl kd) ∅ -∗
      thCarriers i {kd} -∗ Obl.fuels {kd} ((n + 1 : Nat) : Measure) -∗ P -∗
      glwp L.bound (L.dec G) J rh gh i ⊤ (Exp.work n) fun _ => Th.done i := by
  iintro #Hr #HI #Ud Hownd Hkt Hkd HG HF HP
  iapply mupd_glwp
  imod registry_acc ((groupS L s).regN_subset registryN_subset_top) $$ Hr with ⟨H, Hclose⟩
  icases H with (⟨%tags, Ho, Hl⟩ | #HD)
  · icases get?_of_own $$ Ho Hownd with ⟨%hkd, Ho, Hownd⟩
    icases layer_lookup hkd $$ Ho with ⟨Ho, #Wd⟩
    icases promise_create (G := G) (E := ⊤ \ ↑(groupS L s).regN) (Tag.mid i) P $$ Ho Hkd
      with ⟨Kp, Hcr⟩
    ihave #Hle := Par.le_obl kd (ℓq := (groupS L s).layer (.done i))
      (ℓ := (groupS L s).layer (.mid i)) (Ordinals.Ordinal.le_refl _) $$ Wd
    imod Obl.new _ (.obl kd) ∅ ∅ _ 1 $$ Hle Kp [] with ⟨%km, -, Kp, -, Kk, Oa, -, #Wm⟩
    · iempintro
    imod Hcr $$ %km Kp Kk Oa Wm [] HP with ⟨%hfresh, Ho, Hkd, Hownm, Hkm, #Um⟩
    · iapply guar_groupS_left
    imod Hclose $$ [Ho Hl] with -
    · ileft
      iexists insert tags km (.mid i)
      iframe Ho
      icases (groupS_link tags).1 $$ Hl with ⟨Hl₁, Hl₂⟩
      iapply (groupS_link _).2
      isplitl [Hl₁]
      · iapply linkOf_insert _ hfresh $$ Hl₁
      · iapply linkOf_insert _ hfresh $$ Hl₂
    imodintro
    rw [OblIds.insert_empty km]
    iapply worker_read γ kd km P n $$ Hr HI Ud Um Hownd Hkt Hownm Hkd Hkm HG HF
  · imod Hclose $$ [] with -
    · iright
      iexact HD
    imodintro
    iapply crashed_loop i _ $$ [] %n %{kd} HG
    iapply groupS_dead.1 $$ HD

end Worker

end Lantana.CrashGroup
