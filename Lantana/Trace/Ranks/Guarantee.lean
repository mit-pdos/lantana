/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Trace.Guarantee
public import Lantana.BaseLogic.Ranks
public import Lantana.ProgramLogic.Ranks

/-! # Guarantees at the rank of the content

In the tower, the levels are the ranks (`Level.ofRank`). `P ⊨ₜ G` (`guar`) is the guarantee
`P ⊨ₜ[s] G` at the rank `s` found for `P`, and `TrProp.canon Q` the canonical property
`TrProp.canonAt s Q` at the rank found for `Q`. -/

@[expose] public noncomputable section

namespace Lantana

open Iris Iris.BI Iris.ProofMode NoStepIndex
open Iris.ProgramLogic (Language)
open Lantana.Model
open scoped Lantana.TrProp

variable {Expr State Event Val : Type} {GF : WorldSig}

section Records
variable {Idx : Type} [InvGS GF] [ModelGS_gen Idx GF.G] [TemporalGS_gen Expr State Event GF.I GF.G]
  [Language Expr State Event Val] [Crash Expr State Event Val]
  [StateInterp_gen Expr State Event (IProp GF)]
  [Fairness.Assumptions Idx Expr State]

/-- `P ⊨ₜ G`: the guarantee at the level `s`, the rank found for `P`. -/
@[reducible] def guar (P : IProp GF) {s : GF.I} [HasRank P s]
    (G : TrProp (EventCfg Expr State Event)) : IProp GF :=
  guarAt s P G

@[inherit_doc] scoped infix:25 " ⊨ₜ " => guar

theorem guar_eq_guarAt (P : IProp GF) {s : GF.I} [HasRank P s]
    (G : TrProp (EventCfg Expr State Event)) : (P ⊨ₜ G) = (P ⊨ₜ[s] G) :=
  rfl

theorem guar_intro (P : IProp GF) {s : GF.I} [HasRank P s]
    (G : TrProp (EventCfg Expr State Event)) :
    iprop(□ ∀ (h : List (HistEntry Expr State Event)) (n : Nat) (σ : State) (tp : ThreadPool Expr)
      (m : List MEvent) (i : Nat) (Ω : Obligations) (W : Witnesses)
      (FW : FairWitMap (Idx × FairWitness)) (tc : Nat) (crashed : ThreadId → Prop),
    historyInterp h n σ tp ∗ modelInterp m i Ω W FW n tc crashed ∗ P -∗ record s G n) ⊢
      P ⊨ₜ G :=
  guarAt_intro s P G

theorem guar_elim (P : IProp GF) {s : GF.I} [HasRank P s] (G : TrProp (EventCfg Expr State Event))
    (h : List (HistEntry Expr State Event)) (n : Nat) (σ : State) (tp : ThreadPool Expr)
    (m : List MEvent) (i : Nat) (Ω : Obligations) (W : Witnesses)
    (FW : FairWitMap (Idx × FairWitness)) (tc : Nat) (crashed : ThreadId → Prop) :
    (P ⊨ₜ G) ⊢ historyInterp h n σ tp ∗ modelInterp m i Ω W FW n tc crashed ∗ P -∗
      record s G n :=
  guarAt_elim s P G h n σ tp m i Ω W FW tc crashed

theorem guar_elim_keep (P : IProp GF) {s : GF.I} [HasRank P s]
    (G : TrProp (EventCfg Expr State Event)) (h : List (HistEntry Expr State Event)) (n : Nat)
    (σ : State) (tp : ThreadPool Expr) (m : List MEvent) (i : Nat) (Ω : Obligations)
    (W : Witnesses) (FW : FairWitMap (Idx × FairWitness)) (tc : Nat)
    (crashed : ThreadId → Prop) :
    (P ⊨ₜ G) ⊢ historyInterp h n σ tp ∗ modelInterp m i Ω W FW n tc crashed ∗ P -∗
      record s G n ∗ historyInterp h n σ tp ∗ modelInterp m i Ω W FW n tc crashed ∗ P :=
  guarAt_elim_keep s P G h n σ tp m i Ω W FW tc crashed

end Records

section Canon
variable {Idx : Type} [InvGS GF] [ModelGS_gen Idx GF.G] [TemporalGS_gen Expr State Event GF.I GF.G]
  [Language Expr State Event Val] [Crash Expr State Event Val]
  [StateInterp_gen Expr State Event (IProp GF)]
  [Fairness.Assumptions Idx Expr State]

/-- The canonical trace property guaranteed by `Q`, at the rank found for `Q`. -/
def TrProp.canon (Q : IProp GF) {s : GF.I} [HasRank Q s] : TrProp (EventCfg Expr State Event) :=
  TrProp.canonAt s Q

theorem TrProp.canon_eq_canonAt (Q : IProp GF) {s : GF.I} [HasRank Q s] :
    TrProp.canon (Expr := Expr) (State := State) Q = TrProp.canonAt s Q :=
  rfl

end Canon

end Lantana
