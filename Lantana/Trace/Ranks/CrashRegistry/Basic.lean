/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Trace.CrashRegistry.Basic
public import Lantana.Trace.Ranks.TemporalFormulaRules
public import Lantana.Trace.Ranks.TemporalFormulaRun
public import Lantana.BaseLogic.Ranks

/-! # The crash registry at the ranks of the tower

A group whose promises fit at the rank `s` is ranked (`Spec_gen.Ranked`): its labels are those of
rank at most `s`, and its link and dead state have the least rank.  The records and the
first-order part have the least rank, the persistent part of a promise, the live registry and
the content the rank above `s` (`promisePers_hasRank`, `content_hasRank`), and the registry, its
content stored natively, the rank above that (`registry_hasRank`); `guar_content` is the
guarantee of the content at its rank. -/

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

/-- A group whose promises fit at the rank `s`: its labels are those of rank at most `s`, and
its link and dead state have the least rank. -/
class Spec_gen.Ranked (S : Spec_gen Expr State Event (IProp GF) Tag s) : Prop where
  /-- The labels of the group are those of rank at most `s`. -/
  labels_iff : ∀ c, S.labels c ↔ c.1 ≤ s
  /-- The link has the least rank. -/
  link_hasRank : ∀ tags, HasRank (S.link tags) Rank.zero
  /-- The dead state has the least rank. -/
  dead_hasRank : HasRank S.dead Rank.zero

attribute [instance] Spec_gen.Ranked.link_hasRank Spec_gen.Ranked.dead_hasRank

/-- The native label of a body of rank at most `s` is a label of a ranked group. -/
theorem Spec_gen.Ranked.labels_native {S : Spec_gen Expr State Event (IProp GF) Tag s} [S.Ranked]
    {X : IProp GF} {r : GF.I} [HasRank X r] (hr : r ≤ s) :
    S.labels (⟨r, .inl (repr r X)⟩ : Label GF.I (GRes GF.G) GF.F GF.U) :=
  (Spec_gen.Ranked.labels_iff _).2 hr

/-! ## The records -/

section Records
variable [GhostVarG_gen GF.G (List Member)]

instance members_hasRank (γ : Names) (js : List ThreadId) :
    HasRank (members (PROP := IProp GF) γ js) Rank.zero := by
  unfold members; infer_instance

end Records

instance kids_hasRank (γ : Names) (p : Parent) (K : OblIds) :
    HasRank (kids (PROP := IProp GF) γ p K) Rank.zero := by
  unfold kids; infer_instance

instance kidsAuth_hasRank (γ : Names) (C : ParentMap OblIds) :
    HasRank (kidsAuth (PROP := IProp GF) γ C) Rank.zero := by
  unfold kidsAuth; infer_instance

variable [CrashRegistryG_gen GF.G Tag]

instance own_hasRank (γ : Names) (k : OblId) (t : Tag) (p : Parent) :
    HasRank (own (PROP := IProp GF) γ k t p) Rank.zero := by
  unfold own; infer_instance

instance recordAuth_hasRank (γ : Names) (R : OblMap (Tag × Parent)) :
    HasRank (recordAuth (PROP := IProp GF) γ R) Rank.zero := by
  unfold recordAuth; infer_instance

instance logAuth_hasRank (γ : Names) (l : List (OblId × Tag)) :
    HasRank (logAuth (PROP := IProp GF) γ l) Rank.zero := by
  unfold logAuth; infer_instance

instance nodeHandle_hasRank (p : Parent) :
    HasRank (nodeHandle (PROP := IProp GF) p) Rank.zero := by
  cases p <;> unfold nodeHandle <;> infer_instance

/-! ## The registry -/

section Registry
variable (S : Spec_gen Expr State Event (IProp GF) Tag s) [S.Ranked]

/-- The persistent part of a promise of a ranked group has the rank above `s`. -/
instance promisePers_hasRank (k : OblId) (t : Tag) (P Q : IProp GF) :
    HasRank (promisePers S k t P Q) (Rank.succ s) := by
  unfold promisePers
  refine ⟨Fits.exists fun c => Fits.exists fun _ => Fits.exists fun hc => ?_⟩
  exact (untilIGuarPers_fits s _ k P _ _).mono
    (Rank.succ_le_succ_iff.2 ((Spec_gen.Ranked.labels_iff c).1 hc))

instance core_hasRank (γ : Names) (tags : OblMap Tag) (l : List (OblId × Tag)) :
    HasRank (core S γ tags l) Rank.zero := by
  unfold core; infer_instance

instance live_hasRank (γ : Names) (tags : OblMap Tag) :
    HasRank (live S γ tags) (Rank.succ s) := by
  unfold live; infer_instance

instance content_hasRank (γ : Names) : HasRank (content S γ) (Rank.succ s) := by
  unfold content; infer_instance

/-- The registry of a ranked group, its content stored natively. -/
instance registry_hasRank (γ : Names) :
    HasRank (registry S γ) (Rank.succ (Rank.succ s)) := by
  unfold registry; infer_instance

variable {S} {γ : Names}

/-- The content of the registry guarantees its reading. -/
theorem guar_content : ⊢ content S γ ⊨ₜ spec S :=
  guarAt_content

end Registry

end CrashRegistry

end Lantana
