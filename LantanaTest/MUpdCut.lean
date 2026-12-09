/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.BaseLogic.Model.Cut
public import Lantana.BaseLogic.Invariants

/-! Tests for the model updates over a cut (`Lantana/BaseLogic/Model/Cut.lean`): the ranks found
by instance search; a model update over the cut at `b` stored in an invariant, taken out once
with an exclusive token and run over the whole domain, then the same opened over a larger cut
and lifted; a persistent stored update, put back; last, the rules of `mupd` used over a cut. -/

namespace LantanaTest.MUpdCut

open Iris Iris.BI Iris.ProofMode Lantana Lantana.Model
open Fairness.FairnessAssumption (CounterMove)

variable {GF : WorldSig} {Idx : Type} [InvGS GF] [InvDomain GF]
  [ModelGS Idx GF] [FullDomain GF] {N : Namespace}

/-! ## Ranks -/

example (n : Nat) (P : IProp GF) {r b : GF.I} [HasRank P r] :
    HasRank (letI := InvDomain.cut b; mupd n P) (Rank.max b r) :=
  inferInstance

example (n tc : Nat) (crashed : ThreadId → Prop) (mv : Idx → CounterMove) (i : ThreadId)
    (P : IProp GF) {r b : GF.I} [HasRank P r] :
    HasRank (letI := InvDomain.cut b; mprog n tc crashed mv i P) (Rank.max b r) :=
  inferInstance

example (n₁ n₂ tc₁ tc₂ : Nat) (crashed₁ crashed₂ : ThreadId → Prop) (P : IProp GF) {r b : GF.I}
    [HasRank P r] :
    HasRank (letI := InvDomain.cut b; mphys n₁ n₂ tc₁ tc₂ crashed₁ crashed₂ P) (Rank.max b r) :=
  inferInstance

/-- The handle of a stored update, with a token beside it. -/
example (n : Nat) (P T : IProp GF) {r b : GF.I} [HasRank P r] [HasRank T Rank.zero] :
    HasRank (inv N iprop((letI := InvDomain.cut b; mupd n P) ∨ T)) (Rank.succ (Rank.max b r)) :=
  inferInstance

/-! ## Storing an update and running it -/

/-- An update over the cut at `b`, stored with an exclusive token `T` beside it, is taken out
once and run over the whole domain; the invariant is closed with the token. -/
example (n : Nat) (P T : IProp GF) {r b : GF.I} [HasRank P r] [HasRank T Rank.zero]
    (hT : T ∗ T ⊢ False) :
    inv N iprop((letI := InvDomain.cut b; mupd n P) ∨ T) ∗ T ⊢ |={⊤}=> mupd n P := by
  iintro ⟨#Hinv, HT⟩
  iinv Hinv with (HU | HT') Hclose
  · imod Hclose $$ [HT]
    · iright
      iexact HT
    imodintro
    iapply mupd_lift_cut (FullDomain.cut_subset_dom b)
    iexact HU
  · iexfalso
    iapply hT
    iframe

omit [InvDomain GF] [FullDomain GF] in
/-- The same opened over the cut at `c > b`: the rank of the body must be in that domain, by
hand; the stored update is lifted to the cut at `c`. -/
theorem run_stored_cut (n : Nat) (P T : IProp GF) {r b c : GF.I} [HasRank P r]
    [HasRank T Rank.zero] (hrb : r ≤ b) (hbc : b < c) (hT : T ∗ T ⊢ False) :
    inv N iprop((letI := InvDomain.cut b; mupd n P) ∨ T) ∗ T ⊢
      letI : InvDomain GF := InvDomain.cut c; iprop(|={⊤}=> mupd n P) := by
  letI : InvDomain GF := InvDomain.cut c
  haveI : InDomain GF (Rank.max b r) :=
    InDomain.cut_of_lt (Rank.max_lt hbc (Rank.lt_of_le_of_lt hrb hbc))
  iintro ⟨#Hinv, HT⟩
  iinv Hinv with (HU | HT') Hclose
  · imod Hclose $$ [HT]
    · iright
      iexact HT
    imodintro
    iapply mupd_lift_cut (D := InvDomain.cut c) (NoStepIndex.cut_mono (Rank.le_of_lt hbc))
    iexact HU
  · iexfalso
    iapply hT
    iframe

/-- The run over the cut at `c`, lifted to the whole domain. -/
example (n : Nat) (P T : IProp GF) {r b c : GF.I} [HasRank P r] [HasRank T Rank.zero]
    (hrb : r ≤ b) (hbc : b < c) (hT : T ∗ T ⊢ False) :
    inv N iprop((letI := InvDomain.cut b; mupd n P) ∨ T) ∗ T ⊢ |={⊤}=> mupd n P :=
  (run_stored_cut n P T hrb hbc hT).trans <|
    (fupd_lift_cut (FullDomain.cut_subset_dom c) CoPset.subseteq_top).trans <|
    fupd_mono (mupd_lift_cut (FullDomain.cut_subset_dom c) n P)

/-- A persistent stored update is put back. -/
example (n : Nat) (P : IProp GF) {r b : GF.I} [HasRank P r] :
    inv N iprop(□ (letI := InvDomain.cut b; mupd n P)) ⊢ |={⊤}=> mupd n P := by
  iintro #Hinv
  iinv Hinv with #HU Hclose
  imod Hclose $$ HU
  imodintro
  iapply mupd_lift_cut (FullDomain.cut_subset_dom b)
  iexact HU

/-! ## The rules of the model update over a cut -/

/-- A rule over the cut takes the cut's instance from a `letI` around the proof term. -/
example (n : Nat) (P : IProp GF) (b : GF.I) : P ⊢ letI := InvDomain.cut b; mupd n P :=
  letI := InvDomain.cut b; mupd_intro n P

/-- In the proof mode, after the lifting, the rules of the cut are named with their instance. -/
example (n : Nat) (P Q : IProp GF) (b : GF.I) :
    (letI := InvDomain.cut b; mupd n P) ∗ (P -∗ Q) ⊢ mupd n Q := by
  iintro ⟨HP, HPQ⟩
  iapply mupd_lift_cut (FullDomain.cut_subset_dom b)
  iapply (letI := InvDomain.cut b; mupd_bind n P Q) $$ [HPQ] HP
  iintro HP
  iapply (letI := InvDomain.cut b; mupd_intro n Q)
  iapply HPQ $$ HP

end LantanaTest.MUpdCut
