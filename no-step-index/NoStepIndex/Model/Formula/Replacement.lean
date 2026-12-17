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
(`Theory.Generated.positive`, `Theory.Generated.negative`). See `docs/two-foundations.md` §5,
"Positions and replacement". -/

namespace NoStepIndex
open Iris Iris.BI ORA Formula

universe u v

variable {I : Type u} [Rank I] {S A : Signature.{max u v}} {B : Type v} [UCMRA B]
  {GF : Type (max u v) → Type (max u v)} [∀ X, UCMRA (GF X)] {r : I}

open Formula.Notation

/-! ## The keys of one fragment -/

section OneFragment
variable {F : Fragment.{max u v}} [FragmentIn F A] {s : Polarity Cl} {P : PredK} {K : Know}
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

section Generated
variable {L : Level S A B GF r} {T : Theory L} {G : Know} {s : Polarity Cl} {P : PredK}

/-- A predicate that moves along a polarity with no negative claim goes from what is known to
every global knowledge. -/
theorem Formula.Theory.Generated.positive (hG : T.Generated G) (hP : Moves s P)
    (h : ∀ k, ¬ s.neg k) : P T.known ⊢ P G :=
  hP.elim (fun k _ => hG.known_le k) fun k hk => (h k hk).elim

theorem Formula.Theory.Generated.negative (hG : T.Generated G) (hP : Moves s P)
    (h : ∀ k, ¬ s.pos k) : P G ⊢ P T.known :=
  hP.elim (fun k hk => (h k hk).elim) fun k _ => hG.known_le k

end Generated

end NoStepIndex
