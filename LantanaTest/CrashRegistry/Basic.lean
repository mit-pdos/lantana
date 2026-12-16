/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Trace.Ranks.CrashRegistry
public import Lantana.Trace.Ranks.AtWorld

/-! Tests for the crash registry's foundation: a small group, its promises' formulas of any rank
`s`, allocated, registered, opened and closed; its guarantee; the layer lookup; a member's bill
resynchronised with the children the registry lends; the nodes split into the shape of the forest
rule and discharged with the bookkeeping's side conditions; an until taken apart into its share
and its persistent part and discharged at once; and the axioms of the main lemmas. -/

namespace LantanaTest.CrashRegistry

open Iris Iris.BI Iris.ProofMode Iris.Std Lantana Lantana.CrashRegistry
open NoStepIndex (HasRank Rank)
open Iris.ProgramLogic (Language)
open Lantana.Model
open scoped Lantana.TrProp

variable {Expr State Event Val : Type} {GF : WorldSig} [Language Expr State Event Val]
  [Crash Expr State Event Val] {Idx : Type} [InvGS GF]
  [ModelGS Idx GF] [TemporalGS Expr State Event GF]
  [StateInterp Expr State Event GF] [Fairness.Assumptions Idx Expr State]

/-- A small group whose promises' formulas have rank at most `s`: tags `Bool`, trivial readings,
layer `0`, the link and the dead state `True`. -/
noncomputable def smallSpec (N : Namespace) (s : GF.I) :
    Spec Expr State Event GF Bool s where
  N := N
  left _ := ⌜True⌝ₜ
  goal _ := ⌜True⌝ₜ
  layer _ := 0
  labels c := c.1 ≤ s
  link _ := iprop(True)
  linkSpec _ := ⌜True⌝ₜ
  guar_link _ := guarAt_true
  dead := iprop(True)
  deadSpec := ⌜True⌝ₜ
  guar_dead := guarAt_true

instance (N : Namespace) (s : GF.I) :
    (smallSpec (Expr := Expr) (State := State) (Event := Event) N s).Ranked where
  labels_iff _ := .rfl
  link_hasRank _ := by unfold smallSpec; infer_instance
  dead_hasRank := by unfold smallSpec; infer_instance

variable [CrashRegistryG GF Bool]

/-- A group allocated and registered, its registry opened and closed again. -/
example (N : Namespace) (s : GF.I) (E : CoPset) (hN : ↑N ⊆ E) (js : List ThreadId) :
    ([∗list] j ∈ js, thActive j ∗ thKids j ∅) ⊢@{IProp GF}
      |={E}=>m ∃ γ,
        registry (smallSpec (Expr := Expr) (State := State) (Event := Event) N s) γ ∗
        members γ js ∗ [∗list] j ∈ js, kids γ (.thread j) ∅ := by
  iintro Hjs
  imod alloc (S := smallSpec N s) js $$ Hjs with ⟨%γ, Ho, Hm, Hrec⟩
  imod register (E := E) $$ Ho [] with #R
  · exact true_intro
  imod registry_acc ((smallSpec N s).regN_subset hN) $$ R with ⟨H, Hclose⟩
  imod Hclose $$ H with -
  imodintro
  iexists γ
  iframe R Hm Hrec

/-- The registry, of rank `succ (succ s)`, guarantees the always of its content's reading. -/
example (N : Namespace) (s : GF.I) (γ : Names) :
    ⊢@{IProp GF} registry (smallSpec (Expr := Expr) (State := State) (Event := Event) N s) γ ⊨ₜ
      □ₜ spec (smallSpec (Expr := Expr) (State := State) (Event := Event) N s) :=
  guarAt_alwaysIGuarAt (Rank.lt_succ _)

/-- The content, of rank `succ s`, guarantees its reading. -/
example (N : Namespace) (s : GF.I) (γ : Names) :
    ⊢@{IProp GF} content (smallSpec (Expr := Expr) (State := State) (Event := Event) N s) γ ⊨ₜ
      spec (smallSpec (Expr := Expr) (State := State) (Event := Event) N s) :=
  guarAt_content

/-- The layer of a registered promise, looked up by its tag, with the registry kept open. -/
example (N : Namespace) (s : GF.I) (γ : Names) (tags : OblMap Bool) (k : OblId)
    (hk : get? tags k = some true) :
    live (smallSpec (Expr := Expr) (State := State) (Event := Event) N s) γ tags ⊢@{IProp GF}
      live (smallSpec N s) γ tags ∗ Wit.layer k 0 :=
  layer_lookup hk

/-- A member's bill resynchronised with the children that the registry lends by the record. -/
example {s : GF.I} (S : Spec Expr State Event GF Bool s) (γ : Names) (tags : OblMap Bool)
    (j : ThreadId) (K B : OblIds) (E : CoPset) :
    live S γ tags ∗ kids γ (.thread j) K ∗ thCarriers j B ⊢@{IProp GF}
      |={E}=>m live S γ tags ∗ kids γ (.thread j) K ∗ thCarriers j K := by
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
example (N : Namespace) (k : OblId) (P Q : IProp GF) {r r' : GF.I} [HasRank P r]
    [HasRank Q r'] (p : Parent) (K : OblIds) (hk : k ∈ K) (E : CoPset) (hN : ↑N ⊆ E) :
    untilI (Expr := Expr) (State := State) (Event := Event) N k 1 P Q ∗ Par.kids p K ∗
      oblKids k ∅ ∗ Q ⊢ |={E}=>m Q ∗ Par.kids p (K.erase k) ∗ Obl.discharged k := by
  rw [untilI_eq]
  iintro ⟨U, Kp, Kk, HQ⟩
  icases untilIGuar_split $$ U with ⟨Oa, #U⟩
  iapply untilIGuarPers_discharge_drop p K hN hk $$ U Oa Kp Kk [] HQ
  iapply guarAt_canon_of_le Q (Rank.le_max_right r r')

/-- The left formula of an until read from its persistent part and the share, which comes back
at once, and the until joined again. -/
example (N : Namespace) (k : OblId) (P Q : IProp GF) {r r' : GF.I} [HasRank P r]
    [HasRank Q r'] (E : CoPset) (hN : ↑N ⊆ E) :
    untilI (Expr := Expr) (State := State) (Event := Event) N k 1 P Q ⊢
      |={E, E \ ↑N}=> untilI (Expr := Expr) (State := State) (Event := Event) N k 1 P Q ∗
        (P ∗ (P ={E \ ↑N, E}=∗ True)) := by
  rw [untilI_eq]
  iintro U
  icases untilIGuar_split $$ U with ⟨Oa, #U⟩
  imod untilIGuarPers_acc hN $$ U Oa with ⟨Oa, H⟩
  imodintro
  iframe H
  iapply untilIGuar_join (guarAt_canon_of_le Q (Rank.le_max_right r r')) $$ Oa U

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

/-- info: 'Lantana.CrashRegistry.guarAt_content' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Lantana.CrashRegistry.guarAt_content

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
