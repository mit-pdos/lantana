/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LantanaTest.CrashGroup.Killer

/-! # A group of workers crashed together: a worker

Worker `i` holds the promise `done i`, which pays its steps. `worker_spec`: before its first
step it opens the registry; if the group is dead, it loops (`crashed_loop`); otherwise it makes
the promise `mid i` below `done i`, whose left side is a resource `L` of its own. `worker_read`:
at its first step of work it reads `L` (`promise_acc`). `worker_pending`: it works until its
last step, `finish_step`, where it records that it has returned, discharges `mid i` with `L`
returned (`promise_discharge`) and then `done i` (`promise_discharge_drop`), ends its membership
(`member_end`) and terminates. At every step, a crashed worker finds the dead state in the state
interpretation and loops.
-/

@[expose] public noncomputable section

namespace LantanaTest.CrashGroup

open Iris Iris.BI Iris.ProofMode Iris.Std LawfulPartialMap
open Ordinals Ordinal Lantana Lantana.Model Lantana.CrashRegistry
open scoped Lantana.TrSpec Lantana.TrProp
open Iris.ProgramLogic (toVal Language PrimStep EvContext EvContextOps)

theorem insert_empty (k : OblId) : (∅ : OblIds).insert k = {k} :=
  Std.ExtTreeSet.ext_mem fun _ => by simp

theorem erase_singleton (k : OblId) : ({k} : OblIds).erase k = ∅ :=
  Std.ExtTreeSet.ext_mem fun _ => by simp

theorem registryN_subset_top : (↑registryN : CoPset) ⊆ ⊤ := fun _ _ => CoPset.mem_full

section Worker
variable {GF : BundledGFunctors} [ModelGS Empty GF] [GroupGS GF]
variable {i : ThreadId} {Φ : Unit → IProp GF}

/-! ## The steps -/

/-- A crashed worker's step: it loops, for free. -/
theorem crashed_step {n : Nat} {B : OblIds} {es : List Empty} {tp : ThreadPool Exp}
    (hi : tp[i]? = some (.work n)) :
    deadRec ⊢@{IProp GF} groupInterp false tp -∗ thCarriers i B -∗
      ▷ (∀ B', thCarriers i B' -∗ lWP (Exp.work n) @ i; ⊤ {{ Φ }}) -∗
      stepBody .NotStuck i ⊤ (.work n) Φ false es tp := by
  iintro #HD Hs HG IH
  unfold stepBody
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hcl
  isplitr
  · ipureintro
    exact ⟨[], .work n, false, [], .idle n, rfl⟩
  iintro %e₂ %σ₂ %hst
  obtain ⟨rfl, rfl⟩ : e₂ = .work n ∧ σ₂ = false := by
    cases hst
    exact ⟨rfl, rfl⟩
  imodintro
  iexists B, ∅
  iframe HG
  isplitr
  · iright
    ipureintro
    exact ⟨crashed_cfg_iff.mpr ⟨⟨n, hi⟩, rfl⟩, rfl⟩
  iintro HG
  iapply alc_later.2
  iapply alc_intro
  inext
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
theorem crashed_loop (i : ThreadId) (Φ : Unit → IProp GF) :
    deadRec ⊢@{IProp GF} ∀ n B, thCarriers i B -∗ lWP (Exp.work n) @ i; ⊤ {{ Φ }} := by
  iintro #HD
  iloeb as IH
  iintro %n %B HG
  iapply lwp_step (rfl : toVal (Exp.work n) = none)
  iintro %σ₁ %es %tp %hi Hs
  rw [stateInterp_eq]
  ihave %hσ := deadRec_state σ₁ tp $$ Hs HD
  subst hσ
  iapply crashed_step hi $$ HD Hs HG
  inext
  iintro %B' HG
  iapply IH $$ %n %B' HG

/-- An alive worker's step of work, paid by its bill: what it opens before the step, with the
state interpretation, it closes after the step's later. -/
theorem work_step {m : Nat} {G : OblIds} {es : List Empty} {tp : ThreadPool Exp}
    (hi : tp[i]? = some (.work (m + 1))) :
    groupInterp (GF := GF) true tp ⊢ thCarriers i G -∗ Obl.fuels G 1 -∗
      (groupInterp true tp -∗ |={⊤,∅}=> (groupInterp true tp ∗
        ▷ |={∅,⊤}=> (thCarriers i G -∗ lWP (Exp.work m) @ i; ⊤ {{ Φ }}))) -∗
      stepBody .NotStuck i ⊤ (.work (m + 1)) Φ true es tp := by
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
  iexists G, G
  iframe HG
  isplitl [HF]
  · ileft
    iframe HF
    ipureintro
    rfl
  iintro HG
  iapply alc_later.2
  iapply alc_intro
  inext
  imodintro
  isplitl [Hs]
  · rw [stateInterp_eq]
    iapply groupInterp_set hi Exp.noConfusion (fun _ _ => ⟨m + 1, rfl⟩) $$ Hs
  imodintro
  iapply Th.nodes_unchanged _ (crashed_set_eq_worker hi (.work m))
  imod H with H
  imodintro
  iapply H $$ HG

/-! ## The worker -/

variable [CrashRegistryG GF Tag]

/-- The mask inside the membership invariant and the registry. -/
abbrev innerMask : CoPset := (⊤ \ ↑membersN) \ ↑(groupS (GF := GF)).regN

/-- The last step of a worker whose promise `mid i` is pending: it records that it has returned,
discharges both promises, ends its membership and terminates. -/
theorem finish_step (γ : Names) (kd km : OblId) (L : IProp GF) :
    registry (groupS (GF := GF)) γ ⊢ inv membersN (memInv γ) -∗
      promisePers groupS kd (.done i) iprop(True) (retRec i) -∗
      promisePers groupS km (.mid i) L (retRec i) -∗
      own γ kd (Tag.done i) (.thread i) -∗ kids γ (.thread i) {kd} -∗
      own γ km (Tag.mid i) (.obl kd) -∗ kids γ (.obl kd) {km} -∗ kids γ (.obl km) ∅ -∗
      thCarriers i {kd} -∗ Obl.fuels {kd} 1 -∗
      lWP (Exp.work 0) @ i; ⊤ {{ fun _ => Th.done i }} := by
  iintro #Hr #HI #Ud #Um Hownd Hkt Hownm Hkd Hkm HG HF
  iapply lwp_step (rfl : toVal (Exp.work 0) = none)
  iintro %σ₁ %es %tp %hi Hs
  rw [stateInterp_eq]
  cases σ₁
  · icases deadRec_of_state tp $$ Hs with ⟨Hs, #HD⟩
    iapply crashed_step hi $$ HD Hs HG
    inext
    iintro %B' HG
    iapply crashed_loop i _ $$ HD %0 %B' HG
  unfold stepBody
  imod inv_acc_timeless membersN_subset $$ HI with ⟨HM, HMcl⟩
  iunfold memInv at HM
  icases HM with (⟨%js, Hm, Ht₁, Ht₂⟩ | #HD)
  rotate_left
  · ihave %h := deadRec_state true tp $$ Hs HD
    cases h
  imod registry_acc ((groupS (GF := GF)).regN_subset registryN_subset) $$ Hr with ⟨H, Hclose⟩
  icases H with (⟨%tags, Ho, Hl⟩ | #HD)
  rotate_left
  · icases dead_groupS.1 $$ HD with #HD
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
  -- the discharge of `mid i` before the step
  imod promise_discharge (R := retRec i)
    ((groupS (GF := GF)).oblN_ndot_subset_diff registryN_subset km) $$ Ho Hownm Hkm Hkd Um []
    with HP
  · inext
    iapply guar_retRec_goal (t := Tag.mid i) (i := i) rfl
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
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
  iapply alc_later.2
  iapply alc_intro
  inext
  icases HP with ⟨-, Hdis⟩
  imodintro
  isplitl [Hs]
  · rw [stateInterp_eq]
    iexact Hs
  imodintro
  iapply Th.nodes_unchanged _ (crashed_set_eq_worker hi .finish)
  imod Hcl with -
  -- after the step: the discharges, the end of the membership and the termination
  ispecialize Hdis $$ Hret %(innerMask (GF := GF) \ ↑((groupS (GF := GF)).oblN.@km))
  imod Hdis with H
  imod H with ⟨Ho, Hkd, -, #Dm⟩
  rw [erase_singleton]
  imod promise_discharge_drop ((groupS (GF := GF)).oblN_ndot_subset_diff registryN_subset kd)
    $$ Ho Hownd Hkd Hkt Ud [] Hret with ⟨Ho, Hkt, -, #Dd⟩
  · inext
    iapply guar_retRec_goal (t := Tag.done i) (i := i) rfl
  rw [erase_singleton]
  imod member_end $$ Ho Hm Hkt with ⟨Ho, Hm, Ha, Kt⟩
  imod Th.terminate ((⊤ \ ↑membersN) \ ↑(groupS (GF := GF)).regN) i $$ Ha Kt with #Hdone
  imod Hclose $$ [Ho Hl] with -
  · ileft
    iexists delete (delete tags km) kd
    iframe Ho
    icases (link_groupS tags).1 $$ Hl with ⟨Hl₁, Hl₂⟩
    iapply (link_groupS _).2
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
  iapply (lwp_value_mupd_of_toVal rfl).mpr
  imodintro
  iexact Hdone

/-- A worker whose promise `mid i` is pending works until its last step. -/
theorem worker_pending (γ : Names) (kd km : OblId) (L : IProp GF) :
    registry (groupS (GF := GF)) γ ⊢ inv membersN (memInv γ) -∗
      promisePers groupS kd (.done i) iprop(True) (retRec i) -∗
      promisePers groupS km (.mid i) L (retRec i) -∗
      ∀ n : Nat, own γ kd (Tag.done i) (.thread i) -∗ kids γ (.thread i) {kd} -∗
        own γ km (Tag.mid i) (.obl kd) -∗ kids γ (.obl kd) {km} -∗ kids γ (.obl km) ∅ -∗
        thCarriers i {kd} -∗ Obl.fuels {kd} ((n + 1 : Nat) : Measure) -∗
        lWP (Exp.work n) @ i; ⊤ {{ fun _ => Th.done i }} := by
  iintro #Hr #HI #Ud #Um
  iloeb as IH
  iintro %n Hownd Hkt Hownm Hkd Hkm HG HF
  cases n with
  | zero =>
    icases Obl.fuels_succ _ 0 $$ HF with ⟨-, HF⟩
    iapply finish_step γ kd km L $$ Hr HI Ud Um Hownd Hkt Hownm Hkd Hkm HG HF
  | succ m =>
    iapply lwp_step (rfl : toVal (Exp.work (m + 1)) = none)
    iintro %σ₁ %es %tp %hi Hs
    rw [stateInterp_eq]
    cases σ₁
    · icases deadRec_of_state tp $$ Hs with ⟨Hs, #HD⟩
      iapply crashed_step hi $$ HD Hs HG
      inext
      iintro %B' HG
      iapply crashed_loop i _ $$ HD %(m + 1) %B' HG
    icases Obl.fuels_succ _ (m + 1) $$ HF with ⟨HF, HF₁⟩
    iapply work_step hi $$ Hs HG HF₁
    iintro Hs
    iapply fupd_mask_intro Std.LawfulSet.empty_subset
    iintro Hcl
    iframe Hs
    inext
    imod Hcl with -
    imodintro
    iintro HG
    iapply IH $$ %m Hownd Hkt Hownm Hkd Hkm HG HF

/-- A worker whose promise `mid i` is pending and not yet read reads its left side at its first
step of work. -/
theorem worker_read (γ : Names) (kd km : OblId) (L : IProp GF) (n : Nat) :
    registry (groupS (GF := GF)) γ ⊢ inv membersN (memInv γ) -∗
      promisePers groupS kd (.done i) iprop(True) (retRec i) -∗
      promisePers groupS km (.mid i) L (retRec i) -∗
      own γ kd (Tag.done i) (.thread i) -∗ kids γ (.thread i) {kd} -∗
      own γ km (Tag.mid i) (.obl kd) -∗ kids γ (.obl kd) {km} -∗ kids γ (.obl km) ∅ -∗
      thCarriers i {kd} -∗ Obl.fuels {kd} ((n + 1 : Nat) : Measure) -∗
      lWP (Exp.work n) @ i; ⊤ {{ fun _ => Th.done i }} := by
  iintro #Hr #HI #Ud #Um Hownd Hkt Hownm Hkd Hkm HG HF
  cases n with
  | zero =>
    icases Obl.fuels_succ _ 0 $$ HF with ⟨-, HF⟩
    iapply finish_step γ kd km L $$ Hr HI Ud Um Hownd Hkt Hownm Hkd Hkm HG HF
  | succ m =>
    iapply lwp_step (rfl : toVal (Exp.work (m + 1)) = none)
    iintro %σ₁ %es %tp %hi Hs
    rw [stateInterp_eq]
    cases σ₁
    · icases deadRec_of_state tp $$ Hs with ⟨Hs, #HD⟩
      iapply crashed_step hi $$ HD Hs HG
      inext
      iintro %B' HG
      iapply crashed_loop i _ $$ HD %(m + 1) %B' HG
    icases Obl.fuels_succ _ (m + 1) $$ HF with ⟨HF, HF₁⟩
    iapply work_step hi $$ Hs HG HF₁
    iintro Hs
    imod registry_acc ((groupS (GF := GF)).regN_subset registryN_subset_top) $$ Hr
      with ⟨H, Hclose⟩
    icases H with (⟨%tags, Ho, Hl⟩ | #HD)
    rotate_left
    · icases dead_groupS.1 $$ HD with #HD
      ihave %h := deadRec_state true tp $$ Hs HD
      cases h
    imod promise_acc ((groupS (GF := GF)).oblN_ndot_subset_diff registryN_subset_top km)
      $$ Ho Hownm Um with ⟨Ho, Hownm, HP⟩
    iapply fupd_mask_intro Std.LawfulSet.empty_subset
    iintro Hcl
    iframe Hs
    inext
    icases HP with ⟨HL, HPcl⟩
    imod Hcl with -
    imod HPcl $$ [HL] with -
    · inext
      iexact HL
    imod Hclose $$ [Ho Hl] with -
    · ileft
      iexists tags
      iframe Ho Hl
    imodintro
    iintro HG
    iapply worker_pending γ kd km L $$ Hr HI Ud Um %m Hownd Hkt Hownm Hkd Hkm HG HF

/-- A worker with its promise `done i` and a resource `L` of its own: before its first step, it
opens the registry, and makes the promise `mid i` with the left side `L`, or finds the group
dead and loops. -/
theorem worker_spec (γ : Names) (kd : OblId) (L : IProp GF) (n : Nat) :
    registry (groupS (GF := GF)) γ ⊢ inv membersN (memInv γ) -∗
      promisePers groupS kd (.done i) iprop(True) (retRec i) -∗
      own γ kd (Tag.done i) (.thread i) -∗ kids γ (.thread i) {kd} -∗ kids γ (.obl kd) ∅ -∗
      thCarriers i {kd} -∗ Obl.fuels {kd} ((n + 1 : Nat) : Measure) -∗ ▷ L -∗
      lWP (Exp.work n) @ i; ⊤ {{ fun _ => Th.done i }} := by
  iintro #Hr #HI #Ud Hownd Hkt Hkd HG HF HL
  iapply mupd_lwp
  imod registry_acc ((groupS (GF := GF)).regN_subset registryN_subset_top) $$ Hr
    with ⟨H, Hclose⟩
  icases H with (⟨%tags, Ho, Hl⟩ | #HD)
  · icases get?_of_own $$ Ho Hownd with ⟨%hkd, Ho, Hownd⟩
    icases layer_lookup hkd $$ Ho with ⟨Ho, #Wd⟩
    icases promise_create_fresh (E := ⊤ \ ↑(groupS (GF := GF)).regN) (Tag.mid i) L (retRec i)
      $$ Ho Hkd with ⟨Kp, Hcr⟩
    ihave #Hle := Par.le_obl (GF := GF) kd (ℓq := (groupS (GF := GF)).layer (.done i))
      (ℓ := (groupS (GF := GF)).layer (.mid i)) (Ordinals.Ordinal.le_refl _) $$ Wd
    imod Obl.new (Expr := Exp) (State := St) _ (.obl kd) ∅ ∅ _ 1 $$ Hle Kp []
      with ⟨%km, -, Kp, -, Kk, Oa, -, #Wm⟩
    · iempintro
    imod Hcr $$ %km Kp Kk Oa Wm [] [] HL with ⟨%hfresh, Ho, Hkd, Hownm, Hkm, #Um⟩
    · inext
      iapply guar_left
    · inext
      iapply guar_retRec_goal (t := Tag.mid i) (i := i) rfl
    imod Hclose $$ [Ho Hl] with -
    · ileft
      iexists insert tags km (.mid i)
      iframe Ho
      icases (link_groupS tags).1 $$ Hl with ⟨Hl₁, Hl₂⟩
      iapply (link_groupS _).2
      isplitl [Hl₁]
      · iapply linkOf_insert _ hfresh $$ Hl₁
      · iapply linkOf_insert _ hfresh $$ Hl₂
    imodintro
    rw [insert_empty km]
    iapply worker_read γ kd km L n $$ Hr HI Ud Um Hownd Hkt Hownm Hkd Hkm HG HF
  · imod Hclose $$ [] with -
    · iright
      iexact HD
    imodintro
    iapply crashed_loop i _ $$ [] %n %{kd} HG
    iapply dead_groupS.1 $$ HD

end Worker

end LantanaTest.CrashGroup
