module

public import NoStepIndex.ProgramLogic.Formula.Calls
public import NoStepIndex.Model.Formula.Replacement

/-! # Replacement at the calls

Withdraw and deposit at the call claims of a theory, as at a family of claims
(`ProgramLogic/Knowledge/Replacement.lean`): the family that a predicate of the knowledge is moved
to is what is known with each call claim replaced by its plain weakest precondition at what is
known (`Theory.plainKnown`), the claims of the other libraries as they are known. A known call
runs, so what is known entails that family at every claim (`Theory.known_le_plainKnown`). A
predicate that moves along a polarity of the claims is withdrawn to it given a bridge at the
negative call claims (`Theory.withdraw`) and deposited back given one at the positive call claims
(`Theory.deposit`), the bridges also as a persistent proposition. See `docs/two-foundations.md`
§5, "Positions and replacement". -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Formula
open Iris Iris.BI ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language

universe u v l

variable {I : Type u} [Rank I] {Expr Val : Type l}
  {S A : Signature.{max u v l}}
  {B : Type (max v l)} [UCMRA B] {GF : Type (max u v l) → Type (max u v l)}
  [∀ X, UCMRA (GF X)] {r : I} [InvIn GF (Form S A)]
  {State Obs : Type _} [Language Expr State Obs Val] [ProgramG (IProp I B GF) State Val]
  {L : Level S A B GF r} (T : Theory L) {J : CallSpec (IProp I B GF) Name Expr Val}

open Formula.Notation

/-- What is known with each call claim replaced by its plain weakest precondition at what is
known; the claims of the other slots are as they are known. -/
def Theory.plainKnown [FragmentIn (calls.{max u v} Expr Val) A] [Calls T J] : Know :=
  replaceLocal T.known T.plain

section Installed
variable [FragmentIn (calls.{max u v} Expr Val) A] [Calls T J]

theorem Theory.plainKnown_inject (a : Local (calls.{max u v} Expr Val)) :
    T.plainKnown (Claim.inject a) = T.plain a :=
  replaceLocal_inject _ _ a

theorem Theory.plainKnown_of_ne {c : Cl} (hc : c.1 ≠ FragmentIn.slot (calls.{max u v} Expr Val)) :
    T.plainKnown c = T.known c :=
  replaceLocal_of_ne _ _ hc

/-- What is known entails, at every claim, the same with the call claims run. -/
theorem Theory.known_le_plainKnown (c : Cl) : T.known c ⊢ T.plainKnown c := by
  rcases replaceLocal_cases T.known T.plain c with ⟨a, rfl, h⟩ | h
  · exact (T.known_plain a).trans (BiEntails.of_eq h).2
  · exact (BiEntails.of_eq h).2

variable {s : Polarity Cl} {P : PredK}

/-- The call claims run replace what is known along `s` exactly where a bridge holds at every
negative call claim. -/
theorem Theory.replaces_known_plainKnown :
    s.replaces T.known T.plainKnown ⊣⊢
      iprop(∀ a, ⌜s.neg (Claim.inject a)⌝ → T.plain a -∗ T.known (Claim.inject a)) :=
  Polarity.replaces_replaceLocal.trans ⟨and_elim_r, and_intro
    (forall_intro fun a => imp_intro (wand_intro (sep_elim_right.trans (T.known_plain a)))) .rfl⟩

/-- What is known replaces the call claims run along `s` exactly where a bridge holds at every
positive call claim. -/
theorem Theory.replaces_plainKnown_known :
    s.replaces T.plainKnown T.known ⊣⊢
      iprop(∀ a, ⌜s.pos (Claim.inject a)⌝ → T.plain a -∗ T.known (Claim.inject a)) :=
  Polarity.replaces_flip.symm.trans (T.replaces_known_plainKnown (s := s.flip))

/-- Withdraw with the bridges as a persistent proposition: a predicate that moves, at what is
known, gives itself with the call claims run. -/
theorem Theory.withdraw_persistent (hP : Moves s P) :
    □ (∀ a, ⌜s.neg (Claim.inject a)⌝ → T.plain a -∗ T.known (Claim.inject a)) ∗ P T.known ⊢
      P T.plainKnown :=
  (sep_mono_left (intuitionistically_mono T.replaces_known_plainKnown.2)).trans (hP _ _)

/-- Deposit with the bridges as a persistent proposition: a predicate that moves, with the call
claims run, gives itself at what is known. -/
theorem Theory.deposit_persistent (hP : Moves s P) :
    □ (∀ a, ⌜s.pos (Claim.inject a)⌝ → T.plain a -∗ T.known (Claim.inject a)) ∗ P T.plainKnown ⊢
      P T.known :=
  (sep_mono_left (intuitionistically_mono T.replaces_plainKnown_known.2)).trans (hP _ _)

/-- Withdraw: `Moves.to_replaceLocal`, with a known call claim run at the positive call claims
(`Theory.known_plain`) and a bridge at every negative one. -/
theorem Theory.withdraw (hP : Moves s P)
    (bridge : ∀ a, s.neg (Claim.inject a) → T.plain a ⊢ T.known (Claim.inject a)) :
    P T.known ⊢ P T.plainKnown :=
  hP.to_replaceLocal (fun a _ => T.known_plain a) bridge

/-- Deposit: `Moves.of_replaceLocal`, with a bridge at every positive call claim and a known call
claim run at the negative ones. -/
theorem Theory.deposit (hP : Moves s P)
    (bridge : ∀ a, s.pos (Claim.inject a) → T.plain a ⊢ T.known (Claim.inject a)) :
    P T.plainKnown ⊢ P T.known :=
  hP.of_replaceLocal bridge fun a _ => T.known_plain a

/-- `Theory.withdraw` along a polarity of the local call claims. -/
theorem Theory.withdraw_inject {t : Polarity (Local (calls.{max u v} Expr Val))}
    (hP : Moves t.inject P)
    (bridge : ∀ a, t.neg a → T.plain a ⊢ T.known (Claim.inject a)) :
    P T.known ⊢ P T.plainKnown :=
  T.withdraw hP fun _ ha => bridge _ (Polarity.inject_neg.1 ha)

/-- `Theory.deposit` along a polarity of the local call claims. -/
theorem Theory.deposit_inject {t : Polarity (Local (calls.{max u v} Expr Val))}
    (hP : Moves t.inject P)
    (bridge : ∀ a, t.pos a → T.plain a ⊢ T.known (Claim.inject a)) :
    P T.plainKnown ⊢ P T.known :=
  T.deposit hP fun _ ha => bridge _ (Polarity.inject_pos.1 ha)

theorem Theory.positive (hP : Moves s P)
    (h : ∀ a : Local (calls.{max u v} Expr Val), ¬ s.neg (Claim.inject a)) :
    P T.known ⊢ P T.plainKnown :=
  T.withdraw hP fun a ha => (h a ha).elim

theorem Theory.negative (hP : Moves s P)
    (h : ∀ a : Local (calls.{max u v} Expr Val), ¬ s.pos (Claim.inject a)) :
    P T.plainKnown ⊢ P T.known :=
  T.deposit hP fun a ha => (h a ha).elim

end Installed

end Formula
end NoStepIndex

end
