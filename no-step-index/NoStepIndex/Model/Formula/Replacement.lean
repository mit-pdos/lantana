import NoStepIndex.Model.Formula.Theory
import NoStepIndex.Model.Logic.Polarity

/-! # Replacement at the keys of one fragment

A knowledge with the keys of one fragment replaced by a family `X` on its local claims
(`replaceLocal`; the test of the slot is classical). A predicate of the knowledge that moves along
a polarity of the keys (`Moves`, `Model/Logic/Polarity.lean`) goes from a knowledge `K` to that
replacement of `K`, and back. The keys of the other slots are unchanged, so the bridges are stated
at the local claims only: from `K` to `X` at the positive ones and from `X` to `K` at the negative
ones (`Moves.to_replaceLocal`), or the converse (`Moves.of_replaceLocal`). A polarity of the local
claims lifts to the keys (`Polarity.inject`). A library gives its own
family: the calls give the plain weakest preconditions at what is known
(`ProgramLogic/Formula/Replacement.lean`). With no claim of one sign, a predicate goes from what is
known to every global knowledge, or back (`Theory.Generated.positive`,
`Theory.Generated.negative`). See `docs/two-foundations.md` §5, "Positions and replacement". -/

namespace NoStepIndex
open Iris Iris.BI ORA Formula

universe u v w x

namespace Formula

section Replace
variable {S A : Signature.{x}} {X : Type x} {F : Fragment.{x}}

open Classical in
/-- The family that is `P` at the claims of the fragment `F`, through its injection, and `G` at
the claims of the other slots: a knowledge with the keys of one fragment replaced. -/
noncomputable def replaceLocal {Y : Sort w} [h : FragmentIn F A] (G : Claim S A X → Y)
    (P : Args F X (Form S A X) → Y) : Claim S A X → Y := by
  obtain ⟨i, hi⟩ := h
  subst hi
  exact fun k => if hk : k.1 = i then P (hk ▸ k.2) else G k

/-- At an injected claim the replaced family is `P`. -/
theorem replaceLocal_inject {Y : Sort w} [h : FragmentIn F A] (G : Claim S A X → Y)
    (P : Args F X (Form S A X) → Y) (a : Args F X (Form S A X)) :
    replaceLocal G P (Claim.inject a) = P a := by
  obtain ⟨i, hi⟩ := h
  subst hi
  exact dite_eq_left rfl

/-- At a claim of another slot the replaced family is `G`. -/
theorem replaceLocal_of_ne {Y : Sort w} [h : FragmentIn F A] (G : Claim S A X → Y)
    (P : Args F X (Form S A X) → Y) {k : Claim S A X} (hk : k.1 ≠ h.slot) :
    replaceLocal G P k = G k := by
  obtain ⟨i, hi⟩ := h
  subst hi
  exact dite_eq_right hk

/-- At a claim, the family with the keys of one fragment replaced is `P` at a local claim whose
injection is the claim, or `G` at the claim. -/
theorem replaceLocal_cases {Y : Sort w} [h : FragmentIn F A] (G : Claim S A X → Y)
    (P : Args F X (Form S A X) → Y) (k : Claim S A X) :
    (∃ a, Claim.inject a = k ∧ replaceLocal G P k = P a) ∨ replaceLocal G P k = G k := by
  obtain ⟨i, hi⟩ := h
  subst hi
  obtain ⟨j, b⟩ := k
  by_cases hj : j = i
  · subst hj
    exact .inl ⟨b, rfl, replaceLocal_inject (h := ⟨j, rfl⟩) G P b⟩
  · exact .inr (replaceLocal_of_ne (h := ⟨i, rfl⟩) G P hj)

end Replace

end Formula

section Inject
variable {S A : Signature.{x}} {X : Type x} {F : Fragment.{x}} [FragmentIn F A]
  {t : Polarity (Args F X (Form S A X))} {a : Args F X (Form S A X)}

/-- The polarity of the claims whose positive and negative claims are the injections of those of
the polarity `t` of the local claims of one fragment. -/
def Polarity.inject (t : Polarity (Args F X (Form S A X))) : Polarity (Claim S A X) :=
  ⟨fun k => ∃ a, Claim.inject a = k ∧ t.pos a, fun k => ∃ a, Claim.inject a = k ∧ t.neg a⟩

theorem Polarity.inject_pos : t.inject.pos (Claim.inject a) ↔ t.pos a :=
  ⟨fun ⟨_, hb, h⟩ => Claim.inject_injective hb ▸ h, fun h => ⟨a, rfl, h⟩⟩

theorem Polarity.inject_neg : t.inject.neg (Claim.inject a) ↔ t.neg a :=
  ⟨fun ⟨_, hb, h⟩ => Claim.inject_injective hb ▸ h, fun h => ⟨a, rfl, h⟩⟩

theorem Moves.claim_inject {PROP : Type _} [BI PROP] (h : t.pos a) :
    Moves t.inject (fun (G : Claim S A X → PROP) => G (Claim.inject a)) :=
  Moves.claim ⟨a, rfl, h⟩

end Inject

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
