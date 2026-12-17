/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LantanaTest.Trace.Cameras
public import Lantana.ProgramLogic.Combined.Formula
public import NoStepIndex.ProgramLogic.Formula.Invariants

/-! Tests for closed worlds (`Lantana/BaseLogic/Ranks/ClosedWorld.lean`), with `Iris` and `Lantana`
open and no instance or rank written: at a closed world of one camera, numerals in binders,
comparisons of ranks by `rank_decide`, invariants nested three deep, soundness; at the closed
world of the same camera with names, its ranks and the reading of its names; at a world of
formulas, a native invariant at the label of the native code of its body; at the closed
world of `LantanaTest.Trace.Cameras`, the interpretation in context, and the model allocated with a
model update that opens an invariant, run against the model. -/

namespace LantanaTest.BaseLogic.Ranks.ClosedWorld

open Iris Iris.BI Iris.ProofMode Lantana

/-- One camera, the tokens of cancelable invariants, lifted to `Type 1`. -/
noncomputable def oneCamera : GSig.{1} := fun
  | 0 => ⟨ULift.{1} Qp⟩
  | _ => ⟨ULift.{1} Unit⟩

/-- The closed world of `oneCamera`, at the ranks `Ordinal.{0}`. -/
noncomputable abbrev OneGF : WorldSig.{0} := WorldSig.closed oneCamera

noncomputable instance : CInvG OneGF := ⟨ElemG.ofEqLift 0 rfl⟩

variable {N : Namespace}

/-! ## Ranks -/

/-- `decide` does not compare ordinals; `rank_decide` compares the numbers of finite ranks. -/
example : (Rank.succ (Rank.succ 2) : OneGF.I) = 4 := by
  fail_if_success decide
  rank_decide

example : (Rank.succ 2 : OneGF.I) < 4 ∧ ¬(5 : OneGF.I) ≤ 4 ∧ (Rank.zero : OneGF.I) ≠ 1 := by
  rank_decide

example : max Rank.zero Rank.zero < (Rank.succ (Rank.succ Rank.zero) : OneGF.I) := by
  rank_decide

example : (max 3 (Rank.succ 2) : OneGF.I) = 3 ∧ (1 + 2 : OneGF.I) = max 3 0 := by
  rank_decide

/-- A maximum of numerals is computed by instance search; the ranks found are compared by
`rank_decide`. -/
example (P Q : IProp OneGF) [HasRank P 1] [HasRank Q 3] : HasRank iprop(P ∗ Q) 3 := inferInstance

example (P : IProp OneGF) [HasRank P 2] : Fits 5 (inv N (inv N P)) :=
  HasRank.fits_of_le (by rank_decide)

/-- A numeral in a binder: the propositions of rank `2`, `IPropAt OneGF 2`. -/
example (Q : IProp OneGF) [HasRank Q 2] : Q ={⊤}=∗ inv N iprop(∃ P : IPropAt OneGF 2, P.1) := by
  iintro HQ
  iapply inv_alloc N ⊤ _ $$ [HQ]
  iexists ⟨Q, HasRank.fits⟩
  iexact HQ

example (Φ : Nat → IProp OneGF) [∀ n, HasRank (Φ n) 2] :
    HasRank iprop(∀ n, Φ n ∗ ∃ P : IPropAt OneGF (Rank.succ 1), P.1) 2 :=
  inferInstance

/-! ## Invariants -/

/-- Three invariants, each in the next, allocated and opened with no rank written. The masks
of the openings are disjoint by hypotheses. -/
example (P Q : IProp OneGF) {r : OneGF.I} [HasRank P r] : P ∗ (P -∗ P ∗ Q) ⊢ |={⊤}=> Q := by
  have h₂ : (↑(N.@2) : CoPset) ⊆ ⊤ \ ↑(N.@3) := fun _ hp => CoPset.in_diff.2
    ⟨CoPset.mem_full, fun h => ndot_ne_disjoint N (show (2 : Nat) ≠ 3 by decide) _ ⟨hp, h⟩⟩
  have h₁ : (↑(N.@1) : CoPset) ⊆ (⊤ \ ↑(N.@3)) \ ↑(N.@2) := fun _ hp => CoPset.in_diff.2
    ⟨CoPset.in_diff.2 ⟨CoPset.mem_full,
      fun h => ndot_ne_disjoint N (show (1 : Nat) ≠ 3 by decide) _ ⟨hp, h⟩⟩,
      fun h => ndot_ne_disjoint N (show (1 : Nat) ≠ 2 by decide) _ ⟨hp, h⟩⟩
  iintro ⟨HP, Huse⟩
  imod inv_alloc (N.@1) ⊤ P $$ HP with #H₁
  imod inv_alloc (N.@2) ⊤ (inv (N.@1) P) $$ H₁ with #H₂
  imod inv_alloc (N.@3) ⊤ (inv (N.@2) (inv (N.@1) P)) $$ H₂ with #H₃
  iinv H₃ with #H₂' Hclose₃
  iinv H₂' with #H₁' Hclose₂
  iinv H₁' with HP Hclose₁
  icases Huse $$ HP with ⟨HP, HQ⟩
  imod Hclose₁ $$ HP
  imod Hclose₂ $$ H₁'
  imod Hclose₃ $$ H₂'
  imodintro
  iexact HQ

/-- Soundness at the closed world: a pure fact stored in an invariant, read under the update. -/
example (φ : Prop) (hφ : φ) : φ := by
  refine fupd_soundness_emp OneGF ?_
  imod inv_alloc N ⊤ iprop(⌜φ⌝) $$ [] with #Hinv
  · ipureintro
    exact hφ
  iinv Hinv with %h Hclose
  imod Hclose $$ []
  · ipureintro
    exact h
  imodintro
  ipureintro
  exact h

/-! ## A closed world with names -/

/-- The closed world of `oneCamera` with the naturals as names at every rank. -/
noncomputable abbrev NatGF : WorldSig.{0} := WorldSig.closedWith oneCamera Nat

example : (Rank.succ 2 : NatGF.I) < 4 ∧ (max 3 (Rank.succ 2) : NatGF.I) = 3 := by
  rank_decide

example (P Q : IProp NatGF) [HasRank P 1] [HasRank Q 3] : HasRank iprop(P ∗ Q) 3 := inferInstance

/-- A name is a label by coercion, read by the interpretation of the names. -/
example (D : (r : NatGF.I) → Nat → IProp NatGF) (n : Nat) :
    WorldSig.closedWith.interp D 2 n = D 2 n := rfl

/-! ## A world of formulas -/

section Formulas

open NoStepIndex.Formula (Encoded Signature)

variable {GS : GSig.{1}} {Expr Val : Type} [Iris.ProgramLogic.ToVal Expr Val] {S : Signature.{1}}
  {r : (WorldSig.formulas GS Expr Val S).I} (L : Formula.LevelAt GS Expr Val S r)
  [InvGS (WorldSig.formulas GS Expr Val S)] (P : IProp (WorldSig.formulas GS Expr Val S))
  [HasRank P r]

/-- A native invariant is at the label of the native code of its body. -/
example : inv N P = invL N
    ((WorldSig.formulas GS Expr Val S).label r (Encoded.native (L := L) P HasRank.fits).form) :=
  rfl

/-- So it is the handle of that code (`Encoded.native_handle`). -/
example : inv N P = (Encoded.native (L := L) P HasRank.fits).handle (Mask.localNames ↑N) :=
  inv_eq_invP

end Formulas

/-! ## The model at the closed world of `LantanaTest.Trace.Cameras` -/

section Model

open Lantana.Model

/-- The closed world of the tests. -/
noncomputable abbrev TestGF : WorldSig := Trace.Cameras.modelSig Empty Empty Empty Empty

/-- With an interpretation in context, the fancy update is at it, not at the world's. -/
example [G : InvGS TestGF] (P : IProp TestGF) :
    iprop(|={⊤}=> P) = InvGS.fupd (G := G) ⊤ ⊤ P :=
  rfl

/-- The model is allocated at ghost names; over them, a fancy model update opens an invariant of
the world and is run against the model; soundness reads the fact. -/
example (φ : Prop) (hφ : φ) : φ := by
  refine fupd_soundness_emp TestGF ?_
  imod inv_alloc N ⊤ iprop(⌜φ⌝) $$ [] with #Hinv
  · ipureintro
    exact hφ
  imod modelInterp_alloc_names (Idx := Empty) 0 (fun _ => False)
    with ⟨%γ, HM, -⟩
  letI : ModelGS Empty TestGF := ModelGS.ofNames γ
  have hU : inv N iprop(⌜φ⌝) ⊢@{IProp TestGF} mupdFancy ⊤ ⊤ 0 iprop(⌜φ⌝) := by
    iintro #Hinv
    unfold mupdFancy
    iinv Hinv with %h Hclose
    imod Hclose $$ []
    · ipureintro
      exact h
    iapply Lantana.fupd_mask_intro Std.LawfulSet.empty_subset
    iintro Hback
    iapply mupdBase_intro
    imod Hback
    imodintro
    ipureintro
    exact h
  have hLb : OWitInvLb (fun _ a => a) (∅ : Obligations) (∅ : Witnesses) := MapForall2.empty
  ihave Hu := hU $$ Hinv
  unfold mupdFancy
  imod Hu
  imod mupdBase_modelInterp_run 0 (fun _ a => a)
    ⟨fun _ _ _ _ h => h, fun _ a => le_fairMeasureUb a⟩ (fun _ => 0) _ $$ Hu
    %([(0, ∅)] : List MEvent) %0 %(∅ : Obligations) %(∅ : Witnesses)
    %(∅ : FairWitMap (Empty × FairWitness)) %0 %(fun _ => False) %⟨hLb, fairInvLb_empty _⟩ HM
    with ⟨Hφ, -⟩
  imod Hφ
  iexact Hφ

end Model

end LantanaTest.BaseLogic.Ranks.ClosedWorld
