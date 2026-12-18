module

public import NoStepIndex.ProgramLogic.Knowledge.Positions
public import NoStepIndex.Model.Knowledge.Polarity

/-! # Replacement at a family of claims

Withdraw and deposit at any family of claims, against any ambient call specification: a predicate
of the knowledge that moves along a polarity (`Model/Knowledge/Polarity.lean`) goes from what is
known to the plain weakest preconditions at what is known (`Claims.withdraw`), and back
(`Claims.deposit`). A known claim gives its plain weakest precondition (`Claims.known_plain`), so
withdraw is free at the positive claims and deposit at the negative ones; at the others they ask a
bridge back to the known claim, which fails in general (`ProgramLogic/Knowledge/Positions.lean`).
The bridges may be a persistent proposition, and so rest on the persistent hypotheses of a proof
(`Claims.withdraw_persistent`, `Claims.deposit_persistent`). See `docs/two-foundations.md` §5,
"Positions and replacement". -/

@[expose] public section

namespace NoStepIndex
open Iris BI Iris.ProofMode Registry
open Iris.ProgramLogic Iris.ProgramLogic.Language

namespace Claims

variable {PROP : Type _} [BI PROP] [BIAffine PROP] [BIUpdate PROP] {Nm K : Type _}
  [Registry PROP Nm K]
variable {Expr State Obs Val : Type _} [Language Expr State Obs Val] [ProgramG PROP State Val]
variable {C : Type _} {A : Claims PROP Nm K Expr Val C} {S : NSet Nm}
  {J : CallSpec PROP Nm Expr Val} {G : C → PROP} {s : Polarity C} {P : (C → PROP) → PROP}

/-- The plain weakest preconditions at what is known replace what is known along `s` exactly
where a bridge holds at every negative claim. -/
theorem replaces_known_plain :
    s.replaces (A.known S J) (A.plain S J (A.known S J)) ⊣⊢
      iprop(∀ c, ⌜s.neg c⌝ → A.plain S J (A.known S J) c -∗ A.known S J c) :=
  ⟨and_elim_r, and_intro
    (forall_intro fun _ => imp_intro (wand_intro (sep_elim_right.trans known_plain))) .rfl⟩

/-- What is known replaces the plain weakest preconditions at what is known along `s` exactly
where a bridge holds at every positive claim. -/
theorem replaces_plain_known :
    s.replaces (A.plain S J (A.known S J)) (A.known S J) ⊣⊢
      iprop(∀ c, ⌜s.pos c⌝ → A.plain S J (A.known S J) c -∗ A.known S J c) :=
  ⟨and_elim_l, and_intro .rfl
    (forall_intro fun _ => imp_intro (wand_intro (sep_elim_right.trans known_plain)))⟩

/-- Withdraw with the bridges as a persistent proposition: a predicate that moves, at what is
known, gives itself at the plain weakest preconditions at what is known. -/
theorem withdraw_persistent (hP : Moves s P) :
    □ (∀ c, ⌜s.neg c⌝ → A.plain S J (A.known S J) c -∗ A.known S J c) ∗ P (A.known S J) ⊢
      P (A.plain S J (A.known S J)) :=
  (sep_mono_left (intuitionistically_mono replaces_known_plain.2)).trans (hP _ _)

/-- Deposit with the bridges as a persistent proposition: a predicate that moves, at the plain
weakest preconditions at what is known, gives itself at what is known. -/
theorem deposit_persistent (hP : Moves s P) :
    □ (∀ c, ⌜s.pos c⌝ → A.plain S J (A.known S J) c -∗ A.known S J c) ∗
        P (A.plain S J (A.known S J)) ⊢
      P (A.known S J) :=
  (sep_mono_left (intuitionistically_mono replaces_plain_known.2)).trans (hP _ _)

/-- Withdraw: `Moves.elim`, with a known claim run at the positive claims (`Claims.known_plain`)
and a bridge at every negative claim. -/
theorem withdraw (hP : Moves s P)
    (h : ∀ c, s.neg c → A.plain S J (A.known S J) c ⊢ A.known S J c) :
    P (A.known S J) ⊢ P (A.plain S J (A.known S J)) :=
  hP.elim (fun _ _ => known_plain) h

/-- Deposit: `Moves.elim`, with a bridge at every positive claim and a known claim run at the
negative claims. -/
theorem deposit (hP : Moves s P)
    (h : ∀ c, s.pos c → A.plain S J (A.known S J) c ⊢ A.known S J c) :
    P (A.plain S J (A.known S J)) ⊢ P (A.known S J) :=
  hP.elim h fun _ _ => known_plain

theorem positive (hP : Moves s P) (h : ∀ c, ¬ s.neg c) :
    P (A.known S J) ⊢ P (A.plain S J (A.known S J)) :=
  withdraw hP fun c hc => (h c hc).elim

theorem negative (hP : Moves s P) (h : ∀ c, ¬ s.pos c) :
    P (A.plain S J (A.known S J)) ⊢ P (A.known S J) :=
  deposit hP fun c hc => (h c hc).elim

/-- A predicate that moves along a polarity with no negative claim goes from what is known to every
generated knowledge. -/
theorem Generated.positive (hG : A.Generated S J G) (hP : Moves s P) (h : ∀ c, ¬ s.neg c) :
    P (A.known S J) ⊢ P G :=
  hP.elim (fun c _ => hG.known_le c) fun c hc => (h c hc).elim

theorem Generated.negative (hG : A.Generated S J G) (hP : Moves s P) (h : ∀ c, ¬ s.pos c) :
    P G ⊢ P (A.known S J) :=
  hP.elim (fun c hc => (h c hc).elim) fun c _ => hG.known_le c

end Claims

end NoStepIndex

end
