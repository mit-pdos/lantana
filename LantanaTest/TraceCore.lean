/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Trace

/-! Tests for the core of the trace layer, over any world with the instances of the layer: the
invariant terms of the formulas, with the guarantees of their contents, make the interpretations
of their registry entries, and a record entry reads the record at its position (E3); inference
at the rank found for a formula, from instances of its parts with rank side conditions
(`RankLe`), also at a symbolic rank and at a goal rank that is not normalised (E1); and
`guar_or` at the common rank of a state fact of rank zero and a proposition of rank
`succ zero`. -/

namespace LantanaTest.TraceCore

open Iris Iris.BI Iris.ProofMode Lantana
open NoStepIndex (HasRank Fits Rank)
open Iris.ProgramLogic (Language)
open Lantana.Model
open scoped Lantana.TrProp

variable {Expr State Event Val : Type} {GF : WorldSig} [Language Expr State Event Val]
  [Crash Expr State Event Val] {Idx : Type} [InvGS GF] [ModelGS Idx GF.G]
  [TemporalGS Expr State Event GF.I GF.G]
  [StateInterp Expr State Event (IProp GF)] [Fairness.Assumptions Idx Expr State]

/-! ## E3: the registry entries of the formulas -/

section E3
variable (N : Namespace) (k : OblId) (P Q : IProp GF)
  (G G₁ G₂ : TrProp (EventCfg Expr State Event))

/-- The obligation invariant of `untilIGuarPers` at level `s`, with a guarantee of `P` at `s`,
makes the interpretation of the `.until` entry at `⟨P, HasRank.fits⟩`. -/
example {s r : GF.I} [HasRank P r] (n : Nat) :
    untilIGuarPers s N k P G₁ G₂ ∗ (P ⊨ₜ[s] G₁) ⊢
      regEntryInterp (Expr := Expr) (State := State) n (.until s N k G₁ G₂) := by
  unfold untilIGuarPers regEntryInterp
  iintro ⟨⟨%j, %j', %p, %st, %v, %Ω, %fu, %o, -, -, -, #HI, -⟩, #HG₁⟩
  iexists r, ⟨P, HasRank.fits⟩
  isplitl []
  · iexact HI
  · iexact HG₁

/-- The invariant of `alwaysIGuar`, with the guarantee of `P`, makes the interpretation of the
`.always` entry at `⟨P, HasRank.fits⟩`. -/
example {s : GF.I} [HasRank P s] (n : Nat) :
    alwaysIGuar N P G ∗ (P ⊨ₜ G) ⊢
      regEntryInterp (Expr := Expr) (State := State) n (.always s N G) := by
  rw [alwaysIGuar_unfold]
  unfold regEntryInterp
  iintro ⟨⟨%j, %j', %p, %st, -, -, -, #HI⟩, #HG⟩
  iexists s, ⟨P, HasRank.fits⟩
  isplitl []
  · iexact HI
  · iexact HG

/-- A `.record` entry at position `n` reads the record of its formula at `n`. -/
example {s : GF.I} (n : Nat) :
    regEntryInterp (Expr := Expr) (State := State) (GF := GF) n (.record s G) =
      record (Val := Val) (Idx := Idx) s G n :=
  rfl

end E3

/-! ## E1: inference at the rank found, with rank side conditions

The instances of the parts `B`, `C x` and `R` hold at every rank above their own (`RankLe`), as
the instances of the examples' definitions do. -/

section E1

variable {A A' B R : IProp GF} {φ φ' : State → ThreadPool Expr → Prop}
  {G G₁ G₂ : TrProp (EventCfg Expr State Event)}

/-- Ranks zero and `succ zero`: the conjunction is at `succ zero`. -/
example [HasRank A Rank.zero] [StateFact A φ] [HasRank B (Rank.succ Rank.zero)]
    [∀ s, [RankLe (Rank.succ Rank.zero) s] → IntoGuarAt s B G] :
    ⊢@{IProp GF} iprop(A ∗ B) ⊨ₜ (TrProp.state φ ∧ₜ G) :=
  IntoGuarAt.into_guar

/-- A disjunction. -/
example [HasRank A Rank.zero] [StateFact A φ] [HasRank B (Rank.succ Rank.zero)]
    [∀ s, [RankLe (Rank.succ Rank.zero) s] → IntoGuarAt s B G] :
    ⊢@{IProp GF} iprop(A ∨ B) ⊨ₜ (TrProp.state φ ∨ₜ G) :=
  IntoGuarAt.into_guar

/-- Under an existential, a conjunction of a family. -/
example {X : Type} {C : X → IProp GF} [∀ x, HasRank (C x) (Rank.succ Rank.zero)]
    {H : X → TrProp (EventCfg Expr State Event)}
    [∀ x s, [RankLe (Rank.succ Rank.zero) s] → IntoGuarAt s (C x) (H x)]
    [HasRank A Rank.zero] [StateFact A φ] :
    ⊢@{IProp GF} iprop(∃ x, A ∗ C x) ⊨ₜ (∃ₜ x, TrProp.state φ ∧ₜ H x) :=
  IntoGuarAt.into_guar

/-- A symbolic rank beside a rank-zero conjunct, and beside one of rank `succ zero`. -/
example {r : GF.I} [HasRank R r] [∀ s, [RankLe r s] → IntoGuarAt s R G] [HasRank A Rank.zero]
    [StateFact A φ] :
    ⊢@{IProp GF} iprop(A ∗ R) ⊨ₜ (TrProp.state φ ∧ₜ G) :=
  IntoGuarAt.into_guar

example {r : GF.I} [HasRank R r] [∀ s, [RankLe r s] → IntoGuarAt s R G₁]
    [HasRank B (Rank.succ Rank.zero)] [∀ s, [RankLe (Rank.succ Rank.zero) s] → IntoGuarAt s B G₂] :
    ⊢@{IProp GF} iprop(R ∗ B) ⊨ₜ (G₁ ∧ₜ G₂) :=
  IntoGuarAt.into_guar

/-- Nested: the inner conjunction is checked at the rank of the whole. -/
example {r : GF.I} [HasRank R r] [∀ s, [RankLe r s] → IntoGuarAt s R G₁] [HasRank A Rank.zero]
    [StateFact A φ] [HasRank A' Rank.zero] [StateFact A' φ'] :
    ⊢@{IProp GF} iprop((A ∨ A') ∗ R) ⊨ₜ ((TrProp.state φ ∨ₜ TrProp.state φ') ∧ₜ G₁) :=
  IntoGuarAt.into_guar

omit [InvGS GF] in
/-- `A ∗ A'` at the rank `Rank.max Rank.zero Rank.zero`, which is not normalised. -/
theorem sep_max_zero (A A' : IProp GF) [HasRank A Rank.zero] [HasRank A' Rank.zero] :
    HasRank iprop(A ∗ A') (Rank.max (Rank.zero : GF.I) Rank.zero) :=
  ⟨HasRank.fits_of_le (Rank.le_max_left _ _)⟩

/-- A goal rank that is not normalised, from an instance that instance search does not find. -/
example [HasRank A Rank.zero] [StateFact A φ] [HasRank A' Rank.zero] [StateFact A' φ'] :
    ⊢ @guar Expr State Event Val GF Idx _ _ _ _ _ _ _ iprop(A ∗ A') _ (sep_max_zero A A')
      (TrProp.state φ ∧ₜ TrProp.state φ') :=
  IntoGuarAt.into_guar

end E1

/-! ## `guar_or` at the common rank -/

section Or

variable {A B : IProp GF} {φ : State → ThreadPool Expr → Prop}
  {G : TrProp (EventCfg Expr State Event)}

example [HasRank A Rank.zero] [HasRank B (Rank.succ Rank.zero)] :
    HasRank iprop(A ∨ B) (Rank.succ (Rank.zero : GF.I)) := inferInstance

/-- A state fact of rank zero or a proposition of rank `succ zero`, at `succ zero`. -/
example [HasRank A Rank.zero] [StateFact A φ] [HasRank B (Rank.succ Rank.zero)] :
    (B ⊨ₜ G) ⊢ iprop(A ∨ B) ⊨ₜ (TrProp.state φ ∨ₜ G) := by
  iintro #HB
  iapply guar_or (Rank.zero_le _) Rank.le_rfl $$ [] HB
  iapply guar_stateFact

end Or

end LantanaTest.TraceCore
