/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Trace.CrashRegistry.Crash
public import Lantana.Trace.Ranks.CrashRegistry.Basic

/-! # The crash registry at the ranks of the tower: the crash of a group

The crash of a group with a killer's fact `X` of rank at most `s`, its guarantees at its own
rank: `crash` discharges the forest, and `crash_close_si` and `crash_close` are the tail of a
crashing step. -/

@[expose] public noncomputable section

namespace Lantana

open Iris Iris.BI Iris.ProofMode Iris.Std NoStepIndex
open Iris.ProgramLogic (Language)
open Lantana.Model
open scoped Lantana.TrProp

namespace CrashRegistry

variable {Expr State Event Val : Type} {GF : WorldSig} [Language Expr State Event Val]
variable [Crash Expr State Event Val] {Idx : Type} [InvGS GF] [ModelGS_gen Idx GF.G]
  [TemporalGS_gen Expr State Event GF.I GF.G]
  [StateInterp_gen Expr State Event (IProp GF)] [Fairness.Assumptions Idx Expr State]
variable {Tag : Type} {s : GF.I}
variable {S : Spec_gen Expr State Event (IProp GF) Tag s} {γ : Names} {E : CoPset}
  {tags : OblMap Tag} {js : List ThreadId} {R : OblMap (Tag × Parent)} {C : ParentMap OblIds}
  {l : List (OblId × Tag)}

/-- After the crashing step, in one model update: the forest is discharged with the killer's
fact `X` of rank at most `s`, which is given back; the left sides of the promises are dropped. -/
theorem crash {X : IProp GF} {r : GF.I} [HasRank X r] (hwf : Wf js R C l) (hE : ↑S.oblN ⊆ E)
    (hr : r ≤ s) (hX : ∀ t, ⊢ X ⊨ₜ S.goal t) :
    ([∗list] j ∈ nodeThreads C, thKids j (kidsOf C (.thread j))) ⊢
      ([∗map] k ↦ _x ∈ R, Obl.assigned k (Qp.half 1) ∗ oblKids k (kidsOf C (.obl k))) -∗
      ([∗map] k ↦ x ∈ R, ∃ P Q, promisePers S k x.1 P Q) -∗ X -∗
      |={E}=>m X ∗ ([∗list] j ∈ nodeThreads C, thKids j ∅) ∗
        [∗map] k ↦ _x ∈ R, Obl.discharged k :=
  crash_at hwf hE fun t => (hX t).trans (guarAt_mono_rank hr)

variable [CrashRegistryG_gen GF.G Tag]

omit [CrashRegistryG_gen GF.G Tag] in
/-- The whole tail of a crashing step, at the empty mask: the registry is closed dead, the
machine's closing returns `P` (its state interpretation), the forest is discharged with the
killer's fact `X` of rank at most `s`, and the members' nodes are handed in. -/
theorem crash_close_si {X P W Q : IProp GF} {r : GF.I} [HasRank X r] {E₁ E' : CoPset} {tc : Nat}
    {φ : ThreadId → Prop} (hE₁ : ↑S.oblN ⊆ E₁) (hr : r ≤ s) (hX : ∀ t, ⊢ X ⊨ₜ S.goal t)
    (hφ : ∀ j, j < tc → φ j → j ∈ js) :
    crashing S E js tags ⊢ X -∗ S.dead -∗
      (|={E, E₁}=> P ∗
        (X -∗ ([∗map] k ↦ _t ∈ tags, Obl.discharged k) -∗ W -∗ |={E₁, E'}=>m Q)) -∗
      |={∅}=> P ∗ |={∅}=>m (Th.nodes tc φ ∗ (W -∗ |={∅, E'}=>m Q)) :=
  crash_close_si_at hE₁ (fun t => (hX t).trans (guarAt_mono_rank hr)) hφ

omit [CrashRegistryG_gen GF.G Tag] in
/-- The model update of the tail of a crashing step, at the empty mask: with the killer's fact
`X` of rank at most `s` and the dead state, the forest is discharged and the members' nodes are
handed in; the continuation gets `X` back, the discharged promises and what the step gives after
the hand-in, at the mask `E` with the registry closed dead. -/
theorem crash_close {X W Q : IProp GF} {r : GF.I} [HasRank X r] {E' : CoPset} {tc : Nat}
    {φ : ThreadId → Prop} (hN : ↑S.N ⊆ E) (hr : r ≤ s) (hX : ∀ t, ⊢ X ⊨ₜ S.goal t)
    (hφ : ∀ j, j < tc → φ j → j ∈ js) :
    crashing S E js tags ⊢ X -∗ S.dead -∗
      (X -∗ ([∗map] k ↦ _t ∈ tags, Obl.discharged k) -∗ W -∗ |={E, E'}=>m Q) -∗
      |={∅}=>m (Th.nodes tc φ ∗ (W -∗ |={∅, E'}=>m Q)) :=
  crash_close_at hN (fun t => (hX t).trans (guarAt_mono_rank hr)) hφ

end CrashRegistry

end Lantana
