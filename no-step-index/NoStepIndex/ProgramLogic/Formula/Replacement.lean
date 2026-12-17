module

public import NoStepIndex.ProgramLogic.Formula.Calls
public import NoStepIndex.Model.Formula.Replacement

/-! # Replacement at the calls

The rules of a known call by its position (`ProgramLogic/Knowledge/Positions.lean`), extended to
every predicate of the knowledge that moves along a polarity of the claims. The family that it is
moved to is what is known with each call claim replaced by its plain weakest precondition at what
is known (`Theory.plainKnown`), the claims of the other libraries as they are known. A known call
runs, so what is known entails that family at every claim (`Theory.known_le_plainKnown`). A
predicate is withdrawn to it given a bridge at the negative call claims and deposited back given
one at the positive call claims, the bridges under a persistent context
(`Theory.withdraw_persistent`, `Theory.deposit_persistent`) or with none (`Theory.withdraw`,
`Theory.deposit`), also along a polarity of the local call claims (`Theory.withdraw_inject`,
`Theory.deposit_inject`), and with no bridge for one sign (`Theory.positive`, `Theory.negative`).
See `docs/two-foundations.md` §5, "Positions and replacement". -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Formula
open Iris Iris.BI ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language

universe u v l

variable {I : Type u} [Rank I] {M : Type (max u v)} {Expr Val : Type l}
  {S A : Signature.{max u v l}}
  {B : Type (max v l)} [UCMRA B] {GF : Type (max u v l) → Type (max u v l)}
  [∀ X, UCMRA (GF X)] {r : I} [InvIn GF (Form S A)]
  {State Obs : Type _} [Language Expr State Obs Val] [ProgramG (IProp I B GF) State Val]
  {L : Level S A B GF r} (T : Theory L) {masks : MaskMap r M}
  {J : CallSpec (IProp I B GF) (IName I) Expr Val}

open Formula.Notation

/-- What is known with each call claim replaced by its plain weakest precondition at what is
known; the claims of the other slots are as they are known. -/
def Theory.plainKnown [FragmentIn (calls M Expr Val) A] [Calls T masks J] : Know :=
  replaceLocal T.known T.plain

section Installed
variable [FragmentIn (calls M Expr Val) A] [Calls T masks J]

theorem Theory.plainKnown_inject (a : Local (calls M Expr Val)) :
    T.plainKnown (Claim.inject a) = T.plain a :=
  replaceLocal_inject _ _ a

theorem Theory.plainKnown_of_ne {c : Cl} (hc : c.1 ≠ FragmentIn.slot (calls M Expr Val)) :
    T.plainKnown c = T.known c :=
  replaceLocal_of_ne _ _ hc

/-- What is known entails, at every claim, the same with the call claims run. -/
theorem Theory.known_le_plainKnown (c : Cl) : T.known c ⊢ T.plainKnown c := by
  rcases replaceLocal_cases T.known T.plain c with ⟨a, rfl, h⟩ | h
  · exact (T.known_plain a).trans (BiEntails.of_eq h).2
  · exact (BiEntails.of_eq h).2

variable {s : Polarity Cl} {P : PredK}

/-- Withdraw under the context `□ Q`: a predicate that moves, at what is known, gives itself with
the call claims run, given under `□ Q` a bridge at every negative call claim. -/
theorem Theory.withdraw_persistent {Q : IProp I B GF} (hP : Moves s P)
    (bridge : ∀ a, s.neg (Claim.inject a) → □ Q ∗ T.plain a ⊢ T.known (Claim.inject a)) :
    □ Q ∗ P T.known ⊢ P T.plainKnown :=
  hP (Polarity.rel_replaceLocal (fun a _ => sep_elim_right.trans (T.known_plain a)) bridge)

/-- Deposit under the context `□ Q`: a predicate that moves, with the call claims run, gives
itself at what is known, given under `□ Q` a bridge at every positive call claim. -/
theorem Theory.deposit_persistent {Q : IProp I B GF} (hP : Moves s P)
    (bridge : ∀ a, s.pos (Claim.inject a) → □ Q ∗ T.plain a ⊢ T.known (Claim.inject a)) :
    □ Q ∗ P T.plainKnown ⊢ P T.known :=
  hP (Polarity.rel_replaceLocal (s := s.flip)
    (fun a _ => sep_elim_right.trans (T.known_plain a)) bridge).flip

/-- Withdraw: `Theory.withdraw_persistent` with no context. -/
theorem Theory.withdraw (hP : Moves s P)
    (bridge : ∀ a, s.neg (Claim.inject a) → T.plain a ⊢ T.known (Claim.inject a)) :
    P T.known ⊢ P (T.plainKnown) :=
  emp_sep.2.trans <| (sep_mono_left intuitionistically_emp.2).trans <|
    T.withdraw_persistent (Q := iprop(emp)) hP fun a ha => sep_elim_right.trans (bridge a ha)

/-- Deposit: `Theory.deposit_persistent` with no context. -/
theorem Theory.deposit (hP : Moves s P)
    (bridge : ∀ a, s.pos (Claim.inject a) → T.plain a ⊢ T.known (Claim.inject a)) :
    P (T.plainKnown) ⊢ P T.known :=
  emp_sep.2.trans <| (sep_mono_left intuitionistically_emp.2).trans <|
    T.deposit_persistent (Q := iprop(emp)) hP fun a ha => sep_elim_right.trans (bridge a ha)

/-- `Theory.withdraw` along a polarity of the local call claims. -/
theorem Theory.withdraw_inject {t : Polarity (Local (calls M Expr Val))} (hP : Moves t.inject P)
    (bridge : ∀ a, t.neg a → T.plain a ⊢ T.known (Claim.inject a)) :
    P T.known ⊢ P (T.plainKnown) :=
  T.withdraw hP fun _ ha => bridge _ (Polarity.inject_neg.1 ha)

/-- `Theory.deposit` along a polarity of the local call claims. -/
theorem Theory.deposit_inject {t : Polarity (Local (calls M Expr Val))} (hP : Moves t.inject P)
    (bridge : ∀ a, t.pos a → T.plain a ⊢ T.known (Claim.inject a)) :
    P (T.plainKnown) ⊢ P T.known :=
  T.deposit hP fun _ ha => bridge _ (Polarity.inject_pos.1 ha)

theorem Theory.positive (hP : Moves s P)
    (h : ∀ a : Local (calls M Expr Val), ¬ s.neg (Claim.inject a)) :
    P T.known ⊢ P (T.plainKnown) :=
  T.withdraw hP fun a ha => (h a ha).elim

theorem Theory.negative (hP : Moves s P)
    (h : ∀ a : Local (calls M Expr Val), ¬ s.pos (Claim.inject a)) :
    P (T.plainKnown) ⊢ P T.known :=
  T.deposit hP fun a ha => (h a ha).elim

end Installed

end Formula
end NoStepIndex

end
