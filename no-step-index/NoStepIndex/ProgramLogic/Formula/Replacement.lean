import NoStepIndex.ProgramLogic.Formula.Calls
import NoStepIndex.Model.Formula.Replacement

/-! # Replacement at the calls

The rules of a known call by its position (`ProgramLogic/Knowledge/Positions.lean`), extended to
every predicate of the knowledge that moves along a polarity of the keys. The family that it is
moved to is what is known with each call claim replaced by its plain weakest precondition at what
is known (`Theory.plainKnown`), the keys of the other libraries as they are known. A known call
runs, so what is known entails that family at every key (`Theory.known_le_plainKnown`); a
predicate is withdrawn to it given a bridge at the negative call claims (`Theory.withdraw`) and
deposited back given one at the positive call claims (`Theory.deposit`). See
`docs/two-foundations.md` §5, "Positions and replacement". -/

noncomputable section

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
  {L : Level S A B GF r} (T : Theory L) (masks : MaskMap r M)
  (J : CallSpec (IProp I B GF) (IName I) Expr Val)

open Formula.Notation

/-- What is known with each call claim replaced by its plain weakest precondition at what is
known; the keys of the other slots are as they are known. -/
def Theory.plainKnown [FragmentIn (calls M Expr Val) A] : Know :=
  replaceLocal T.known (T.plain masks J)

section Installed
variable [FragmentIn (calls M Expr Val) A]

theorem Theory.plainKnown_inject (a : Local (calls M Expr Val)) :
    T.plainKnown masks J (Claim.inject a) = T.plain masks J a :=
  replaceLocal_inject _ _ a

theorem Theory.plainKnown_of_ne {k : Cl} (hk : k.1 ≠ FragmentIn.slot (calls M Expr Val)) :
    T.plainKnown masks J k = T.known k :=
  replaceLocal_of_ne _ _ hk

variable [Calls T masks J]

/-- What is known entails, at every key, the same with the call claims run. -/
theorem Theory.known_le_plainKnown (k : Cl) : T.known k ⊢ T.plainKnown masks J k := by
  rcases replaceLocal_cases T.known (T.plain masks J) k with ⟨a, rfl, e⟩ | e
  · exact (T.known_plain masks J a).trans (BiEntails.of_eq e).2
  · exact (BiEntails.of_eq e).2

variable {s : Polarity Cl} {P : PredK}

/-- Withdraw: a predicate that moves, at what is known, gives itself with the call claims run,
given a bridge at every negative call claim. -/
theorem Theory.withdraw (hP : Moves s P)
    (bridge : ∀ a, s.neg (Claim.inject a) → T.plain masks J a ⊢ T.known (Claim.inject a)) :
    P T.known ⊢ P (T.plainKnown masks J) :=
  hP.to_replaceLocal (fun a _ => T.known_plain masks J a) bridge

/-- Deposit: a predicate that moves, with the call claims run, gives itself at what is known,
given a bridge at every positive call claim. -/
theorem Theory.deposit (hP : Moves s P)
    (bridge : ∀ a, s.pos (Claim.inject a) → T.plain masks J a ⊢ T.known (Claim.inject a)) :
    P (T.plainKnown masks J) ⊢ P T.known :=
  hP.of_replaceLocal bridge fun a _ => T.known_plain masks J a

theorem Theory.positive (hP : Moves s P)
    (h : ∀ a : Local (calls M Expr Val), ¬ s.neg (Claim.inject a)) :
    P T.known ⊢ P (T.plainKnown masks J) :=
  T.withdraw masks J hP fun a ha => (h a ha).elim

theorem Theory.negative (hP : Moves s P)
    (h : ∀ a : Local (calls M Expr Val), ¬ s.pos (Claim.inject a)) :
    P (T.plainKnown masks J) ⊢ P T.known :=
  T.deposit masks J hP fun a ha => (h a ha).elim

end Installed

end Formula
end NoStepIndex

end
