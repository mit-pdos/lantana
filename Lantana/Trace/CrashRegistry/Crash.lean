/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Trace.CrashRegistry.Basic

/-! # The crash registry: the crash of a group

The thread that crashes a group, the killer, holds `members γ js`, its half of the record of the
members, and empties the registry in its crashing step. `crash_acc` takes from the opened
registry the nodes of the members, the registry's halves of the promises' assignments with their
children, and the promises' persistent parts under the opening's later. `crash` discharges the
whole forest in one model update with the killer's fact `X`, which guarantees the goal of every
tag and is given back; the promises' left sides are dropped. `crash_nodes` hands the members'
emptied nodes in as the nodes of the threads that the step crashes.

On a step lifted with `lwp_lift_step_gen_si_late_owned`, two lemmas handle the masks.
`crash_open` runs before the step: it opens the registry, takes what the crash needs, and brings
the mask down to empty, keeping the two closings; it hands all of it out as `crashing`, under a
later that the step's later removes. The dead case is left to the caller. In the step's tail at
the empty mask, the mask goes up again, `crash` runs, the mask comes down for the hand-in of the
nodes, and the registry is closed dead. A machine whose state interpretation after the step
needs what its own closing returns applies `crash_close_si` to the whole tail, state
interpretation included, and runs its closing there; a machine that builds its state
interpretation without its closing applies `crash_close` to the tail's model update, after the
state interpretation.
-/

@[expose] public noncomputable section

namespace Lantana

open Iris Iris.BI Iris.ProofMode Iris.Std LawfulPartialMap
open Iris.ProgramLogic (Language)
open Lantana.Model
open scoped Lantana.TrSpec Lantana.TrProp

namespace CrashRegistry

variable {Expr State Event Val : Type} {GF : BundledGFunctors} [Language Expr State Event Val]
variable [Crash Expr State Event Val] {Idx : Type} [ModelGS Idx GF] [TemporalGS Expr State Event GF]
  [StateInterp Expr State Event GF] [Fairness.Assumptions Idx Expr State]
variable {Tag : Type}

section Crash
variable {S : Spec Expr State Event (GF := GF) Tag} {γ : Names} {E : CoPset} {tags : OblMap Tag}
  {js : List ThreadId} {R : OblMap (Tag × Parent)} {C : ParentMap OblIds} {l : List (OblId × Tag)}

omit [TemporalGS Expr State Event GF] [StateInterp Expr State Event GF] in
/-- A big separating conjunction over the registered promises is one over the registered tags. -/
theorem bigSepM_tagsOf (Φ : OblId → IProp GF) :
    ([∗map] k ↦ _x ∈ R, Φ k) ⊣⊢ [∗map] k ↦ _t ∈ tagsOf R, Φ k := by
  have h : (FiniteMap.dom_set R : OblIds) = FiniteMap.dom_set (tagsOf R) :=
    Std.ExtTreeSet.ext_mem fun {k} => by
      rw [LawfulFiniteMap.mem_dom_set, LawfulFiniteMap.mem_dom_set, get?_tagsOf, Option.isSome_map]
  refine (BigSepM.bigSepM_dom (S := OblIds)).trans ?_
  rw [h]
  exact (BigSepM.bigSepM_dom (S := OblIds)).symm

variable [CrashRegistryG GF Tag]

/-- Before the crashing step: the nodes of the members, the registry's halves of the promises'
assignments with their children, and the promises' persistent parts under the later. -/
theorem crash_acc :
    opened S γ tags ⊢ members γ js -∗
      ∃ (R : OblMap (Tag × Parent)) (C : ParentMap OblIds) (l : List (OblId × Tag)),
        ⌜Wf js R C l ∧ tagsOf R = tags⌝ ∗
        ([∗list] j ∈ nodeThreads C, thActive j ∗ thKids j (kidsOf C (.thread j))) ∗
        ([∗map] k ↦ _x ∈ R, Obl.assigned k (Qp.half 1) ∗ oblKids k (kidsOf C (.obl k))) ∗
        ▷ ([∗map] k ↦ x ∈ R, ∃ P Q, promisePers S k x.1 P Q) := by
  unfold opened core
  iintro ⟨%l, -, ⟨%js', %R, %C, %⟨hwf, htags⟩, Hm, -, -, HN, HR⟩, HB⟩ Hm'
  icases members_agree γ js' js $$ Hm Hm' with %rfl
  icases nodes_split hwf $$ HN with ⟨Hth, HK⟩
  iexists R, C, l
  iframe Hth
  isplitr
  · ipureintro
    exact ⟨hwf, htags⟩
  isplitl [HR HK]
  · iapply (BiEntails.of_eq (BigSepM.bigSepM_sep_eq (m := R)
      (Φ := fun k _ => Obl.assigned (GF := GF) k (Qp.half 1))
      (Ψ := fun k _ => Par.kids (GF := GF) (.obl k) (kidsOf C (.obl k))))).2
    iframe HK
    iapply BigSepM.bigSepM_mono_of_forall (fun {_ _} => sep_elim_left) $$ HR
  inext
  iapply BigSepM.bigSepM_forall_elim
  iintro %k %x %hx
  iapply BigSepL.bigSepL_mem (Φ := fun x : OblId × Tag => iprop(∃ P Q, promisePers S x.1 x.2 P Q))
    (hwf.mem_log k x.1 x.2 hx) $$ HB

omit [CrashRegistryG GF Tag] in
/-- After the crashing step, in one model update: the forest is discharged with the killer's
fact `X`, which is given back; the left sides of the promises are dropped. -/
theorem crash {X : IProp GF} (hwf : Wf js R C l) (hE : ↑S.oblN ⊆ E)
    (hX : ∀ t, ⊢ X ⊨ₜ S.goal t) :
    ([∗list] j ∈ nodeThreads C, thKids j (kidsOf C (.thread j))) ⊢
      ([∗map] k ↦ _x ∈ R, Obl.assigned k (Qp.half 1) ∗ oblKids k (kidsOf C (.obl k))) -∗
      ([∗map] k ↦ x ∈ R, ∃ P Q, promisePers S k x.1 P Q) -∗ X -∗
      |={E}=>m X ∗ ([∗list] j ∈ nodeThreads C, thKids j ∅) ∗
        [∗map] k ↦ _x ∈ R, Obl.discharged k := by
  iintro Hjs HA HB HX
  -- the members' formulas, as functions of the promise
  ihave HB : [∗map] k ↦ x ∈ R, ∃ PQ : IProp GF × IProp GF,
      promisePers S k x.1 PQ.1 PQ.2 $$ [HB]
  · iapply BigSepM.bigSepM_mono_of_forall ?_ $$ HB
    intro k x
    iintro ⟨%P, %Q, #H⟩
    iexists (P, Q)
    iexact H
  icases bigSepM_skolem (iprop(True), iprop(True)) R _ $$ HB with ⟨%f, HB⟩
  imod untilIGuarPers_discharge_forest_threads (N₀ := S.oblN) (S := promises R)
    (P := fun k => (f k).1) (Q := fun k => (f k).2)
    (G₁ := fun k => (get? R k).elim TrSpec.true fun x => S.left x.1)
    (G₂ := fun k => (get? R k).elim TrSpec.true fun x => S.goal x.1) hE (nodeThreads C)
    (fun j => kidsOf C (.thread j)) (fun k => kidsOf C (.obl k)) hwf.thread_kids_subset
    hwf.obl_kids_subset hwf.covered $$ Hjs [HA HB] HX with ⟨HX, Hjs, HD⟩
  · unfold promises
    iapply (BigSepM.bigSepM_dom (S := OblIds) (Φ := fun k =>
      iprop((X ⊨ₜ (get? R k).elim TrSpec.true fun x => S.goal x.1) ∗
        Obl.assigned k (Qp.half 1) ∗ oblKids k (kidsOf C (.obl k)) ∗
        untilIGuarPers (S.oblN.@k) k (f k).1 (f k).2
          ((get? R k).elim TrSpec.true fun x => S.left x.1)
          ((get? R k).elim TrSpec.true fun x => S.goal x.1)))).1
    ihave HAB := (BiEntails.of_eq (BigSepM.bigSepM_sep_eq (m := R)
      (Φ := fun k _ => iprop(Obl.assigned (GF := GF) k (Qp.half 1) ∗
        Par.kids (GF := GF) (.obl k) (kidsOf C (.obl k))))
      (Ψ := fun k x => promisePers S k x.1 (f k).1 (f k).2))).2 $$ [HA HB]
    · iframe HA HB
    iapply BigSepM.bigSepM_mono ?_ $$ HAB
    intro k x hx
    simp only [hx, Option.elim, promisePers]
    iintro ⟨⟨Oa, Kk⟩, #U⟩
    iframe Oa Kk U
    iapply hX x.1
  imodintro
  iframe HX Hjs
  unfold promises
  iapply (BigSepM.bigSepM_dom (S := OblIds) (Φ := fun k => Obl.discharged (GF := GF) k)).2 $$ HD

omit [TemporalGS Expr State Event GF] [StateInterp Expr State Event GF] [CrashRegistryG GF Tag] in
/-- The hand-in: the members' emptied nodes cover the threads the step crashes. -/
theorem crash_nodes {tc : Nat} {φ : ThreadId → Prop} (hwf : Wf js R C l)
    (hφ : ∀ j, j < tc → φ j → j ∈ js) :
    ([∗list] j ∈ nodeThreads C, thActive j ∗ thKids j ∅) ⊢@{IProp GF} Th.nodes tc φ := by
  let p : ThreadId → Bool := fun j => decide (j < tc)
  have hmem : ∀ j, j ∈ (nodeThreads C).filter p ↔ j < tc ∧ j ∈ nodeThreads C := fun j => by
    simp only [p, List.mem_filter, decide_eq_true_eq]
    exact And.comm
  refine (BigSepL.bigSepL_submseteq (Φ := fun j => iprop(thActive j ∗ thKids j ∅))
    (List.filter_append_perm p (nodeThreads C))).trans ?_
  refine (Th.nodes_list tc (φ := fun j => j ∈ nodeThreads C)
    (nodeThreads_nodup.filter p) hmem).1.trans ?_
  refine BigSepL.bigSepL_mono fun {_ j} hj => ?_
  have hlt : j < tc := List.mem_range.1 (List.mem_of_getElem? hj)
  iintro H %h
  iapply H
  ipureintro
  exact hwf.mem_nodeThreads.2 (hφ j hlt h)

/-! ## The crash on a step -/

variable (S) in
/-- What the crash of a live group with the members `js` and the registered tags `tags` takes
after the crashing step, the registry having been opened from the mask `E`: the bookkeeping, the
nodes of the members, the registry's halves of the promises' assignments with their children, the
promises' persistent parts, the closing of the mask from empty, and the closing of the registry
with the dead state. -/
def crashing (E : CoPset) (js : List ThreadId) (tags : OblMap Tag) : IProp GF :=
  iprop(∃ (R : OblMap (Tag × Parent)) (C : ParentMap OblIds) (l : List (OblId × Tag)),
    ⌜Wf js R C l ∧ tagsOf R = tags⌝ ∗
    ([∗list] j ∈ nodeThreads C, thActive j ∗ thKids j (kidsOf C (.thread j))) ∗
    ([∗map] k ↦ _x ∈ R, Obl.assigned k (Qp.half 1) ∗ oblKids k (kidsOf C (.obl k))) ∗
    ([∗map] k ↦ x ∈ R, ∃ P Q, promisePers S k x.1 P Q) ∗
    (|={∅, E \ ↑S.regN}=> emp) ∗ (S.dead ={E \ ↑S.regN, E}=∗ True))

/-- Before the crashing step: the registry opened and the mask brought down to empty; either the
group is dead, with the closing of the mask, or the link at the registered tags is handed out
with what the crash takes after the step, under the step's later. -/
theorem crash_open (hN : ↑S.N ⊆ E) :
    registry S γ ⊢ members γ js -∗ |={E, ∅}=>
      (S.dead ∗ |={∅, E}=> True) ∨ ∃ tags, S.link tags ∗ ▷ crashing S E js tags := by
  iintro #Hr Hm
  imod registry_acc (S.regN_subset hN) $$ Hr with ⟨H, Hclose⟩
  iapply fupd_mask_intro LawfulSet.empty_subset
  iintro Hcl₀
  icases H with (⟨%tags, Ho, Hl⟩ | #HD)
  · icases crash_acc $$ Ho Hm with ⟨%R, %C, %l, %h, Hth, HA, HB⟩
    iright
    iexists tags
    iframe Hl
    unfold crashing
    inext
    iexists R, C, l
    iframe Hth HA HB Hcl₀
    isplitr
    · ipureintro
      exact h
    iintro #HD
    iapply Hclose
    iright
    iexact HD
  · ileft
    iframe HD
    imod Hcl₀ with -
    iapply Hclose
    iright
    iexact HD

omit [CrashRegistryG GF Tag] in
/-- The whole tail of a crashing step, at the empty mask: with the killer's fact `X` and the
dead state, the registry is closed dead, the machine's closing runs from `E` to a mask `E₁` that
holds the promises' namespaces and returns `P` (its state interpretation) with the continuation,
the forest is discharged at `E₁`, the members' nodes are handed in, and the continuation gets `X`
back, the discharged promises and what the step gives after the hand-in. -/
theorem crash_close_si {X P W Q : IProp GF} {E₁ E' : CoPset} {tc : Nat} {φ : ThreadId → Prop}
    (hE₁ : ↑S.oblN ⊆ E₁) (hX : ∀ t, ⊢ X ⊨ₜ S.goal t) (hφ : ∀ j, j < tc → φ j → j ∈ js) :
    crashing S E js tags ⊢ X -∗ S.dead -∗
      (|={E, E₁}=> P ∗
        (X -∗ ([∗map] k ↦ _t ∈ tags, Obl.discharged k) -∗ W -∗ |={E₁, E'}=>m Q)) -∗
      |={∅}=> P ∗ |={∅}=>m (Th.nodes tc φ ∗ (W -∗ |={∅, E'}=>m Q)) := by
  unfold crashing
  iintro ⟨%R, %C, %l, %⟨hwf, htags⟩, Hth, HA, HB, Hcl₀, Hcl⟩ HX #HD Hk
  subst htags
  icases BigSepL.bigSepL_sep_eqv.1 $$ Hth with ⟨Ha, Hth⟩
  imod Hcl₀ with -
  imod Hcl $$ HD with -
  imod Hk with ⟨HP, Hk⟩
  iapply fupd_mask_intro LawfulSet.empty_subset
  iintro Hcl₁
  iframe HP
  iapply mupd_fupd_acc_gen (E₂ := E₁) (E₃ := E₁)
  imod Hcl₁ with -
  imodintro
  imod crash hwf hE₁ hX $$ Hth HA HB HX with ⟨HX, Hth, #HDs⟩
  iapply Lantana.mupd_intro
  iapply fupd_mask_intro LawfulSet.empty_subset
  iintro Hcl₂
  isplitl [Ha Hth]
  · iapply crash_nodes hwf hφ
    iapply BigSepL.bigSepL_sep_eqv.2
    iframe Ha Hth
  iintro HW
  imod Hcl₂ with -
  iapply Hk $$ HX [] HW
  iapply (bigSepM_tagsOf (R := R) (fun k => Obl.discharged (GF := GF) k)).1 $$ HDs

omit [CrashRegistryG GF Tag] in
/-- The model update of the tail of a crashing step, at the empty mask: with the killer's fact
`X` and the dead state, the forest is discharged and the members' nodes are handed in; the
continuation gets `X` back, the discharged promises and what the step gives after the hand-in,
at the mask `E` with the registry closed dead. -/
theorem crash_close {X W Q : IProp GF} {E' : CoPset} {tc : Nat} {φ : ThreadId → Prop}
    (hN : ↑S.N ⊆ E) (hX : ∀ t, ⊢ X ⊨ₜ S.goal t) (hφ : ∀ j, j < tc → φ j → j ∈ js) :
    crashing S E js tags ⊢ X -∗ S.dead -∗
      (X -∗ ([∗map] k ↦ _t ∈ tags, Obl.discharged k) -∗ W -∗ |={E, E'}=>m Q) -∗
      |={∅}=>m (Th.nodes tc φ ∗ (W -∗ |={∅, E'}=>m Q)) := by
  iintro Hc HX HD Hk
  imod crash_close_si (P := iprop(emp)) (nclose_subseteq' _ hN) hX hφ $$ Hc HX HD [Hk]
    with ⟨-, H⟩
  · iframe Hk
  iexact H

end Crash

end CrashRegistry

end Lantana
