/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana

/-! Tests for the crash registry's foundation: a small group allocated, registered, opened
without a credit and closed; its guarantee; the layer lookup; a member's bill resynchronised
with the children the registry lends; the nodes split into the shape of the forest rule and
discharged with the bookkeeping's side conditions; an until taken apart into its share and its
persistent part and discharged at once; and the axioms of the main lemmas. -/

namespace LantanaTest.CrashRegistry

open Iris Iris.BI Iris.ProofMode Iris.Std Lantana Lantana.CrashRegistry
open Iris.ProgramLogic (Language)
open Lantana.Model
open scoped Lantana.TrProp Lantana.TrSpec

variable {Expr State Event Val : Type} {GF : BundledGFunctors} [Language Expr State Event Val]
  [Crash Expr State Event Val] {Idx : Type} [ModelGS Idx GF] [TemporalGS Expr State Event GF]
  [StateInterp Expr State Event GF] [Fairness.Assumptions Idx Expr State]

/-- A small group: tags `Bool`, trivial readings, layer `0`, the link and the dead state `True`. -/
noncomputable def smallSpec (N : Namespace) : Spec Expr State Event (GF := GF) Bool where
  N := N
  left _ := TrSpec.true
  goal _ := TrSpec.true
  layer _ := 0
  link _ := iprop(True)
  linkSpec _ := TrSpec.true
  guar_link _ := guar_true
  dead := iprop(True)
  deadSpec := TrSpec.true
  guar_dead := guar_true

variable [CrashRegistryG GF Bool]

/-- A group allocated and registered, its registry opened without a credit and closed again. -/
example (N : Namespace) (E : CoPset) (hN : ↑N ⊆ E) (js : List ThreadId) :
    ([∗list] j ∈ js, thActive j ∗ thKids j ∅) ⊢@{IProp GF}
      |={E}=>m ∃ γ, registry (smallSpec (Expr := Expr) (State := State) (Event := Event) N) γ ∗
        members γ js ∗ [∗list] j ∈ js, isMember γ j ∗ kids γ (.thread j) ∅ := by
  iintro Hjs
  imod alloc (S := smallSpec N) js $$ Hjs with ⟨%γ, Ho, Hm, Hrec⟩
  imod register (E := E) $$ Ho [] with #R
  · exact true_intro
  imod registry_acc ((smallSpec N).regN_subset hN) $$ R with ⟨H, Hclose⟩
  imod Hclose $$ H with -
  imodintro
  iexists γ
  iframe R Hm Hrec

/-- The registry guarantees the always of its content's reading. -/
example (N : Namespace) (γ : Names) :
    ⊢@{IProp GF} registry (smallSpec (Expr := Expr) (State := State) (Event := Event) N) γ ⊨ₜ
      □ₛ spec (smallSpec N) :=
  guar_alwaysIGuar

/-- The content guarantees its reading. -/
example (N : Namespace) (γ : Names) :
    ⊢@{IProp GF} content (smallSpec (Expr := Expr) (State := State) (Event := Event) N) γ ⊨ₜ
      spec (smallSpec N) :=
  guar_content

/-- The layer of a registered promise, looked up by its tag, with the registry kept open. -/
example (N : Namespace) (γ : Names) (tags : OblMap Bool) (k : OblId)
    (hk : get? tags k = some true) :
    opened (smallSpec (Expr := Expr) (State := State) (Event := Event) N) γ tags ⊢@{IProp GF}
      opened (smallSpec N) γ tags ∗ Wit.layer k 0 :=
  layer_lookup hk

/-- A member's bill resynchronised with the children that the registry lends by the record. -/
example (S : Spec Expr State Event (GF := GF) Bool) (γ : Names) (tags : OblMap Bool)
    (j : ThreadId) (K B : OblIds) (E : CoPset) :
    opened S γ tags ∗ kids γ (.thread j) K ∗ thCarriers j B ⊢
      |={E}=>m opened S γ tags ∗ kids γ (.thread j) K ∗ thCarriers j K := by
  iintro ⟨Ho, Hk, HB⟩
  icases kids_lend $$ Ho Hk with ⟨Kj, Hback⟩
  imod Th.carriers_resync E j B K $$ HB Kj with ⟨HB, Kj⟩
  imodintro
  iframe HB
  iapply Hback $$ Kj

/-- The nodes split into the shape of the forest rule, whose side conditions come from the
bookkeeping: with the whole assignments, the forest is discharged and the threads' nodes are
empty. -/
example {js : List ThreadId} {R : OblMap (Bool × Parent)} {C : ParentMap OblIds}
    {l : List (OblId × Bool)} (hwf : Wf js R C l) (E : CoPset) :
    ([∗map] p ↦ K ∈ C, Par.kids p K ∗ nodeHandle p) ∗
      ([∗set] k ∈ promises R, Obl.assigned k 1) ⊢@{IProp GF}
      |={E}=>m ([∗list] j ∈ nodeThreads C, thActive j ∗ thKids j ∅) ∗
        [∗set] k ∈ promises R, Obl.discharged k := by
  iintro ⟨HN, HA⟩
  icases nodes_split hwf $$ HN with ⟨Hth, HK⟩
  icases BigSepL.bigSepL_sep_eqv.1 $$ Hth with ⟨Ha, Hk⟩
  ihave HK : [∗set] k ∈ promises R, oblKids k (kidsOf C (.obl k)) $$ [HK]
  · unfold promises
    iapply (BigSepM.bigSepM_dom (Φ := fun k => oblKids k (kidsOf C (.obl k)))).1 $$ HK
  imod Obl.discharge_forest_threads E (nodeThreads C) (fun j => kidsOf C (.thread j))
    (promises R) (fun k => kidsOf C (.obl k)) hwf.thread_kids_subset hwf.obl_kids_subset
    hwf.covered $$ Hk [HK HA] with ⟨Hk, HD⟩
  · iapply BigSepS.bigSepS_sep.2
    iframe HK HA
  imodintro
  iframe HD
  iapply BigSepL.bigSepL_sep_eqv.2
  iframe Ha Hk

/-- An until taken apart, its share for one party and its persistent part for another, and
discharged at once with the left formula dropped. -/
example (N : Namespace) (k : OblId) (P Q : IProp GF) (p : Parent) (K : OblIds) (hk : k ∈ K)
    (E : CoPset) (hN : ↑N ⊆ E) :
    untilI (Expr := Expr) (State := State) (Event := Event) N k 1 P Q ∗ Par.kids p K ∗
      oblKids k ∅ ∗ Q ⊢ |={E}=>m Q ∗ Par.kids p (K.erase k) ∗ Obl.discharged k := by
  rw [untilI_eq]
  iintro ⟨U, Kp, Kk, HQ⟩
  icases untilIGuar_split $$ U with ⟨Oa, #U⟩
  iapply untilIGuarPers_discharge_drop p K hN hk $$ U Oa Kp Kk [] HQ
  inext
  iapply guar_canon

/-- The left formula of an until read from its persistent part and the share, which comes back
at once, and the until joined again. -/
example (N : Namespace) (k : OblId) (P Q : IProp GF) (E : CoPset) (hN : ↑N ⊆ E) :
    untilI (Expr := Expr) (State := State) (Event := Event) N k 1 P Q ⊢
      |={E, E \ ↑N}=> untilI (Expr := Expr) (State := State) (Event := Event) N k 1 P Q ∗
        ▷ (P ∗ (▷ P ={E \ ↑N, E}=∗ True)) := by
  rw [untilI_eq]
  iintro U
  icases untilIGuar_split $$ U with ⟨Oa, #U⟩
  imod untilIGuarPers_acc hN $$ U Oa with ⟨Oa, H⟩
  imodintro
  iframe H
  iapply untilIGuar_join $$ Oa U

/-! ## Axioms -/

/-- info: 'Lantana.CrashRegistry.registry_acc' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lantana.CrashRegistry.registry_acc

/-- info: 'Lantana.CrashRegistry.alloc' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lantana.CrashRegistry.alloc

/-- info: 'Lantana.CrashRegistry.register' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lantana.CrashRegistry.register

/-- info: 'Lantana.CrashRegistry.guar_content' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lantana.CrashRegistry.guar_content

/-- info: 'Lantana.CrashRegistry.layer_lookup' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lantana.CrashRegistry.layer_lookup

/-- info: 'Lantana.CrashRegistry.kids_lend' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lantana.CrashRegistry.kids_lend

/-- info: 'Lantana.CrashRegistry.nodes_split' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lantana.CrashRegistry.nodes_split

/-- info: 'Lantana.CrashRegistry.Wf.covered' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lantana.CrashRegistry.Wf.covered

/-- info: 'Lantana.later_exists_auth_own' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lantana.later_exists_auth_own

/-- info: 'Lantana.untilIGuarPers_discharge_drop' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lantana.untilIGuarPers_discharge_drop

/-- info: 'Lantana.untilIGuarPers_discharge' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lantana.untilIGuarPers_discharge

/-- info: 'Lantana.untilIGuarPers_acc' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lantana.untilIGuarPers_acc

/-- info: 'Lantana.untilIGuarPers_discharge_forest_threads' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lantana.untilIGuarPers_discharge_forest_threads

end LantanaTest.CrashRegistry
