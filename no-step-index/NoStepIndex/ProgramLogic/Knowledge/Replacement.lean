import NoStepIndex.ProgramLogic.Knowledge.Positions
import NoStepIndex.Model.Logic.Polarity

/-! # Replacement at a family of claims

A predicate of the knowledge that moves along a polarity (`Moves`, `Model/Logic/Polarity.lean`) is
withdrawn from what is known to the plain weakest preconditions at what is known, or deposited
back, at any family of claims against any ambient call specification, given a bridge at the claims
of one sign (`ProgramLogic/Knowledge/Positions.lean`). See `docs/two-foundations.md` §5,
"Positions and replacement". -/

namespace NoStepIndex
open Iris BI Iris.ProofMode Registry
open Iris.ProgramLogic Iris.ProgramLogic.Language

namespace Claims

variable {PROP : Type _} [BI PROP] [BIAffine PROP] [BIUpdate PROP] {Nm K : Type _}
  [Registry PROP Nm K]
variable {Expr State Obs Val : Type _} [Language Expr State Obs Val] [ProgramG PROP State Val]
variable {C : Type _} {A : Claims PROP Nm K Expr Val C} {S : NSet Nm}
  {J : CallSpec PROP Nm Expr Val} {G : C → PROP} {s : Polarity C} {P : (C → PROP) → PROP}

/-- What is known and the plain weakest preconditions at what is known are related along `s` under
`□ Q`, given a bridge at every negative claim. So `hP (Claims.rel_withdraw h)` is
`□ Q ∗ P (A.known S J) ⊢ P (A.plain S J (A.known S J))`. -/
theorem rel_withdraw {Q : PROP}
    (h : ∀ c, s.neg c → □ Q ∗ A.plain S J (A.known S J) c ⊢ A.known S J c) :
    s.Rel Q (A.known S J) (A.plain S J (A.known S J)) :=
  ⟨fun _ _ => sep_elim_right.trans known_plain, h⟩

/-- The plain weakest preconditions at what is known and what is known are related along `s` under
`□ Q`, given a bridge at every positive claim. -/
theorem rel_deposit {Q : PROP}
    (h : ∀ c, s.pos c → □ Q ∗ A.plain S J (A.known S J) c ⊢ A.known S J c) :
    s.Rel Q (A.plain S J (A.known S J)) (A.known S J) :=
  ⟨h, fun _ _ => sep_elim_right.trans known_plain⟩

/-- Withdraw: a predicate that moves, at what is known, gives itself at the plain weakest
preconditions at what is known, given a bridge at every negative claim (`h`). -/
theorem withdraw (hP : Moves s P)
    (h : ∀ c, s.neg c → A.plain S J (A.known S J) c ⊢ A.known S J c) :
    P (A.known S J) ⊢ P (A.plain S J (A.known S J)) :=
  hP.elim (fun _ _ => known_plain) h

/-- Deposit: a predicate that moves, at the plain weakest preconditions at what is known, gives
itself at what is known, given a bridge at every positive claim (`h`). -/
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
