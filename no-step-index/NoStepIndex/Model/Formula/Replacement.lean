import NoStepIndex.Model.Formula.Theory
import NoStepIndex.Model.Logic.Polarity

/-! # Replacement at the keys of one fragment

A predicate of the knowledge that moves along a polarity of the keys (`Moves`,
`Model/Logic/Polarity.lean`) goes from a knowledge `K` to `K` with the keys of one fragment
replaced by a family `X` on its local claims (`replaceLocal`), and back. The keys of the other
slots are unchanged, so the bridges are stated at the local claims only: from `K` to `X` at the
positive ones and from `X` to `K` at the negative ones (`Moves.to_replaceLocal`), or the converse
(`Moves.of_replaceLocal`). A library gives its own family: the calls give the plain weakest
preconditions at what is known (`ProgramLogic/Formula/Replacement.lean`). With no claim of one
sign, a predicate goes from what is known to every global knowledge, or back
(`Theory.Global.positive`, `Theory.Global.negative`). See `docs/two-foundations.md` §5,
"Positions and replacement". -/

namespace NoStepIndex
open Iris Iris.BI ORA Formula

universe u v x w

/-- At a claim, the family with the keys of one fragment replaced is `P` at a local claim whose
injection is the claim, or `G` at the claim. -/
theorem Formula.replaceLocal_cases {S A : Signature.{x}} {X : Type x} {F : Fragment.{x}}
    {Y : Sort w} [h : FragmentIn F A] (G : Claim S A X → Y) (P : Args F X (Form S A X) → Y)
    (k : Claim S A X) :
    (∃ a, Claim.inject a = k ∧ replaceLocal G P k = P a) ∨ replaceLocal G P k = G k := by
  obtain ⟨i, hi⟩ := h
  subst hi
  obtain ⟨j, b⟩ := k
  by_cases hj : j = i
  · subst hj
    exact .inl ⟨b, rfl, replaceLocal_inject (h := ⟨j, rfl⟩) G P b⟩
  · exact .inr (replaceLocal_of_ne (h := ⟨i, rfl⟩) G P hj)

variable {I : Type u} [Rank I] {S A : Signature.{max u v}} {B : Type v} [UCMRA B]
  {GF : Type (max u v) → Type (max u v)} [∀ X, UCMRA (GF X)] {r : I}

open Formula.Notation

/-! ## The keys of one fragment -/

section OneFragment
variable {F : Fragment.{max u v}} [FragmentIn F A] {s : Polarity Key} {P : PredK} {K : Know}
  {X : Local F → IProp I B GF}

/-- A knowledge and the same with the keys of one fragment replaced by `X` are related along `s`
under `□ Q`, given the bridges at the local claims. -/
theorem Polarity.rel_replaceLocal {Q : IProp I B GF}
    (hpos : ∀ a, s.pos (Claim.inject a) → □ Q ∗ K (Claim.inject a) ⊢ X a)
    (hneg : ∀ a, s.neg (Claim.inject a) → □ Q ∗ X a ⊢ K (Claim.inject a)) :
    s.Rel Q K (replaceLocal K X) := by
  constructor <;> intro k hk <;> rcases replaceLocal_cases K X k with ⟨a, rfl, e⟩ | e <;> rw [e]
  · exact hpos a hk
  · exact sep_elim_right
  · exact hneg a hk
  · exact sep_elim_right

/-- Replacing the keys of one fragment: a predicate that moves goes from `K` to `K` with the local
claims replaced by `X`, given the bridges at the local claims of each sign. -/
theorem Moves.to_replaceLocal (hP : Moves s P)
    (hpos : ∀ a, s.pos (Claim.inject a) → K (Claim.inject a) ⊢ X a)
    (hneg : ∀ a, s.neg (Claim.inject a) → X a ⊢ K (Claim.inject a)) :
    P K ⊢ P (replaceLocal K X) := by
  refine hP.elim (fun k hk => ?_) (fun k hk => ?_) <;>
    rcases replaceLocal_cases K X k with ⟨a, rfl, e⟩ | e <;> rw [e]
  · exact hpos a hk
  · exact hneg a hk

/-- The converse of `Moves.to_replaceLocal`, with the bridges of the two signs exchanged. -/
theorem Moves.of_replaceLocal (hP : Moves s P)
    (hpos : ∀ a, s.pos (Claim.inject a) → X a ⊢ K (Claim.inject a))
    (hneg : ∀ a, s.neg (Claim.inject a) → K (Claim.inject a) ⊢ X a) :
    P (replaceLocal K X) ⊢ P K := by
  refine hP.elim (fun k hk => ?_) (fun k hk => ?_) <;>
    rcases replaceLocal_cases K X k with ⟨a, rfl, e⟩ | e <;> rw [e]
  · exact hpos a hk
  · exact hneg a hk

end OneFragment

/-! ## What is known and a global knowledge -/

section Global
variable {L : Level S A B GF r} {T : Theory L} {G : Know} {s : Polarity Key} {P : PredK}

/-- A predicate that moves along a polarity with no negative claim goes from what is known to
every global knowledge. -/
theorem Formula.Theory.Global.positive (hG : T.Global G) (hP : Moves s P) (h : ∀ k, ¬ s.neg k) :
    P T.known ⊢ P G :=
  hP.elim (fun k _ => hG.known_le k) fun k hk => (h k hk).elim

theorem Formula.Theory.Global.negative (hG : T.Global G) (hP : Moves s P) (h : ∀ k, ¬ s.pos k) :
    P G ⊢ P T.known :=
  hP.elim (fun k hk => (h k hk).elim) fun k _ => hG.known_le k

end Global

end NoStepIndex
