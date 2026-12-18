module

public import NoStepIndex.Model.Formula.Theory
public import NoStepIndex.Model.Knowledge.Polarity

/-! # Replacement at the claims of one fragment

How a library replaces its own claims in a predicate of the knowledge and leaves the others: a
knowledge with the claims of one fragment replaced by a family `H` on its local claims
(`replaceLocal`; the test of the slot is classical). The claims of the other slots are unchanged,
so the replacement asks the bridges at the local claims only (`Polarity.replaces_replaceLocal`),
and a predicate that moves along a polarity of the claims (`Model/Knowledge/Polarity.lean`) goes
to it and back (`Moves.to_replaceLocal`, `Moves.of_replaceLocal`). A polarity of the local claims
lifts to the claims (`Polarity.inject`). The calls give their plain weakest preconditions as `H`
(`ProgramLogic/Formula/Replacement.lean`). See `docs/two-foundations.md` §5, "Positions and
replacement". -/

@[expose] public section

namespace NoStepIndex
open Iris Iris.BI ORA Formula

universe u v w x

namespace Formula

section Replace
variable {S A : Signature.{x}} {X : Type x} {F : Fragment.{x}}

open Classical in
/-- The family that is `H` at the claims of the fragment `F`, through its injection, and `G` at
the claims of the other slots: a knowledge with the claims of one fragment replaced. -/
noncomputable def replaceLocal {Y : Sort w} [h : FragmentIn F A] (G : Claim S A X → Y)
    (H : Args F X (Form S A X) → Y) : Claim S A X → Y := by
  obtain ⟨i, hi⟩ := h
  subst hi
  exact fun c => if hc : c.1 = i then H (hc ▸ c.2) else G c

/-- At an injected claim the replaced family is `H`. -/
theorem replaceLocal_inject {Y : Sort w} [h : FragmentIn F A] (G : Claim S A X → Y)
    (H : Args F X (Form S A X) → Y) (a : Args F X (Form S A X)) :
    replaceLocal G H (Claim.inject a) = H a := by
  obtain ⟨i, hi⟩ := h
  subst hi
  exact dite_eq_left rfl

/-- At a claim of another slot the replaced family is `G`. -/
theorem replaceLocal_of_ne {Y : Sort w} [h : FragmentIn F A] (G : Claim S A X → Y)
    (H : Args F X (Form S A X) → Y) {c : Claim S A X} (hc : c.1 ≠ h.slot) :
    replaceLocal G H c = G c := by
  obtain ⟨i, hi⟩ := h
  subst hi
  exact dite_eq_right hc

/-- At a claim, the family with the claims of one fragment replaced is `H` at a local claim whose
injection is the claim, or `G` at the claim. -/
theorem replaceLocal_cases {Y : Sort w} [h : FragmentIn F A] (G : Claim S A X → Y)
    (H : Args F X (Form S A X) → Y) (c : Claim S A X) :
    (∃ a, Claim.inject a = c ∧ replaceLocal G H c = H a) ∨ replaceLocal G H c = G c := by
  obtain ⟨i, hi⟩ := h
  subst hi
  obtain ⟨i', b⟩ := c
  by_cases hi' : i' = i
  · subst hi'
    exact .inl ⟨b, rfl, replaceLocal_inject (h := ⟨i', rfl⟩) G H b⟩
  · exact .inr (replaceLocal_of_ne (h := ⟨i, rfl⟩) G H hi')

end Replace

end Formula

section Inject
variable {S A : Signature.{x}} {X : Type x} {F : Fragment.{x}} [FragmentIn F A]
  {t : Polarity (Args F X (Form S A X))} {a : Args F X (Form S A X)}

/-- The polarity of the claims whose positive and negative claims are the injections of those of
the polarity `t` of the local claims of one fragment. -/
def Polarity.inject (t : Polarity (Args F X (Form S A X))) : Polarity (Claim S A X) :=
  ⟨fun c => ∃ a, Claim.inject a = c ∧ t.pos a, fun c => ∃ a, Claim.inject a = c ∧ t.neg a⟩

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

/-! ## The claims of one fragment -/

section OneFragment
variable {F : Fragment.{max u v}} [FragmentIn F A] {s : Polarity (Claim S A (Carrier B GF r))}
  {P : (Claim S A (Carrier B GF r) → IProp I B GF) → IProp I B GF}
  {G : Claim S A (Carrier B GF r) → IProp I B GF}
  {H : Args F (Carrier B GF r) (Form S A (Carrier B GF r)) → IProp I B GF}

/-- The knowledge `G` with the claims of one fragment replaced by `H` replaces `G` along `s` exactly
when `H` replaces `G` at the local claims. -/
theorem Polarity.replaces_replaceLocal :
    s.replaces G (replaceLocal G H) ⊣⊢
      iprop((∀ a, ⌜s.pos (Claim.inject a)⌝ → G (Claim.inject a) -∗ H a) ∧
        (∀ a, ⌜s.neg (Claim.inject a)⌝ → H a -∗ G (Claim.inject a))) := by
  refine ⟨and_mono (forall_intro fun a => ?_) (forall_intro fun a => ?_),
    and_intro (forall_intro fun c => ?_) (forall_intro fun c => ?_)⟩
  · exact (forall_elim (Claim.inject a)).trans (by rw [replaceLocal_inject])
  · exact (forall_elim (Claim.inject a)).trans (by rw [replaceLocal_inject])
  all_goals rcases replaceLocal_cases G H c with ⟨a, rfl, h⟩ | h <;> rw [h]
  · exact and_elim_l.trans (forall_elim a)
  · exact imp_intro (wand_intro sep_elim_right)
  · exact and_elim_r.trans (forall_elim a)
  · exact imp_intro (wand_intro sep_elim_right)

/-- Replacing the claims of one fragment: a predicate that moves goes from `G` to `G` with the
local claims replaced by `H`, given the bridges at the local claims of each sign. -/
theorem Moves.to_replaceLocal (hP : Moves s P)
    (hpos : ∀ a, s.pos (Claim.inject a) → G (Claim.inject a) ⊢ H a)
    (hneg : ∀ a, s.neg (Claim.inject a) → H a ⊢ G (Claim.inject a)) :
    P G ⊢ P (replaceLocal G H) := by
  refine hP.elim (fun c hc => ?_) (fun c hc => ?_) <;>
    rcases replaceLocal_cases G H c with ⟨a, rfl, h⟩ | h <;> rw [h]
  · exact hpos a hc
  · exact hneg a hc

/-- The converse of `Moves.to_replaceLocal`, with the bridges of the two signs exchanged. -/
theorem Moves.of_replaceLocal (hP : Moves s P)
    (hpos : ∀ a, s.pos (Claim.inject a) → H a ⊢ G (Claim.inject a))
    (hneg : ∀ a, s.neg (Claim.inject a) → G (Claim.inject a) ⊢ H a) :
    P (replaceLocal G H) ⊢ P G := by
  refine hP.elim (fun c hc => ?_) (fun c hc => ?_) <;>
    rcases replaceLocal_cases G H c with ⟨a, rfl, h⟩ | h <;> rw [h]
  · exact hpos a hc
  · exact hneg a hc

end OneFragment

/-! ## What is known and a generated knowledge -/

section Generated
variable {L : Level S A B GF r} {T : Theory L} {G : L.Know} {s : Polarity L.Claim} {P : L.PredK}

/-- A predicate that moves along a polarity with no negative claim goes from what is known to
every generated knowledge. -/
theorem Formula.Theory.Generated.positive (hG : T.Generated G) (hP : Moves s P)
    (h : ∀ c, ¬ s.neg c) : P T.known ⊢ P G :=
  hP.elim (fun c _ => hG.known_le c) fun c hc => (h c hc).elim

theorem Formula.Theory.Generated.negative (hG : T.Generated G) (hP : Moves s P)
    (h : ∀ c, ¬ s.pos c) : P G ⊢ P T.known :=
  hP.elim (fun c hc => (h c hc).elim) fun c _ => hG.known_le c

end Generated

end NoStepIndex

end
