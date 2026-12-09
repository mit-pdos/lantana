/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LantanaTest.Cameras

/-! Tests for closed worlds (`Lantana/BaseLogic/ClosedWorld.lean`), with `Iris` and `Lantana`
open, the full domain declared once per world and no other instance or rank written: at a
closed world of one camera, numerals in binders, comparisons of ranks by `decide` and
`rank_decide`, invariants nested three deep, soundness; at the closed world of
`LantanaTest.Cameras`, the interpretation and domain in context, and the model allocated with a
model update that opens an invariant, run against the model. -/

namespace LantanaTest.ClosedWorld

open Iris Iris.BI Iris.ProofMode Lantana

/-- One camera, the tokens of cancelable invariants. -/
noncomputable def oneCamera : GSig.{0} := fun
  | 0 => ⟨Qp⟩
  | _ => ⟨Unit⟩

/-- The closed world of `oneCamera`. -/
noncomputable abbrev OneGF : WorldSig := WorldSig.closed oneCamera

noncomputable instance : CInvG OneGF := ⟨NoStepIndex.ElemG.ofEq 0 rfl⟩

noncomputable local instance : InvDomain OneGF := InvDomain.full

variable {N : Namespace}

/-! ## Ranks -/

example : (Rank.succ (Rank.succ 2) : OneGF.I) = 4 := by decide

example : (Rank.succ 2 : OneGF.I) < 4 ∧ ¬(5 : OneGF.I) ≤ 4 ∧ (Rank.zero : OneGF.I) ≠ 1 := by decide

/-- `decide` does not evaluate the classical `Rank.max`; `rank_decide` rewrites it into `max`
first. -/
example : Rank.max Rank.zero Rank.zero < (Rank.succ (Rank.succ Rank.zero) : OneGF.I) := by
  fail_if_success decide
  rank_decide

example : (Rank.max 3 (Rank.succ 2) : OneGF.I) = 3 := by rank_decide

example : (Rank.succ (Rank.succ 2) : NatRank) = 4 ∧ Rank.max (2 : NatRank) 3 = 3 := by rank_decide

/-- The `simp` lemmas give numerals, `+ 1` and `max`. -/
example (r : OneGF.I) : Rank.max (Rank.succ r) Rank.zero = max (r + 1) 0 := by simp

/-- The ranks found by instance search are compared by `decide`. -/
example (P Q : IProp OneGF) [HasRank P 1] [HasRank Q 3] : HasRank iprop(P ∗ Q) 3 := inferInstance

example (P : IProp OneGF) [HasRank P 2] : Fits 5 (inv N (inv N P)) := HasRank.fits_of_le (by decide)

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

/-! ## The model at the closed world of `LantanaTest.Cameras` -/

section Model

open Lantana.Model

/-- The closed world of the tests. -/
noncomputable abbrev TestGF : WorldSig := Cameras.modelSig Empty Empty Empty Empty

noncomputable local instance : InvDomain TestGF := InvDomain.full

/-- With an interpretation and a domain in context, the fancy update is at them, not at the
world's and the file's. -/
example [G : InvGS TestGF] [D : InvDomain TestGF] (P : IProp TestGF) :
    iprop(|={⊤}=> P) = (@InvDomain.invGS TestGF G D).fupd ⊤ ⊤ P :=
  rfl

/-- The model is allocated at ghost names; over them, a fancy model update opens an invariant of
the world and is run against the model; soundness reads the fact. -/
example (φ : Prop) (hφ : φ) : φ := by
  refine fupd_soundness_emp TestGF ?_
  imod inv_alloc N ⊤ iprop(⌜φ⌝) $$ [] with #Hinv
  · ipureintro
    exact hφ
  imod modelInterp_alloc_names (GF := TestGF) (Idx := Empty) 0 (fun _ => False) with ⟨%γ, HM, -⟩
  letI := ModelGS.ofNames (GF := TestGF) (Idx := Empty) γ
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

end LantanaTest.ClosedWorld
