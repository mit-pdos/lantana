module

public import NoStepIndex.ProgramLogic.Knowledge.Positions
public import NoStepIndex.Model.Knowledge.Polarity

/-! # Replacement at a family of claims

A predicate of the knowledge that moves along a polarity (`Moves`,
`Model/Knowledge/Polarity.lean`) is withdrawn from what is known to the plain weakest
preconditions at what is known, or deposited back, at any family of claims against any ambient
call specification, given a bridge at the claims of one sign
(`ProgramLogic/Knowledge/Positions.lean`), the bridge also under a persistent context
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

/-- Withdraw under the context `□ Q`: a predicate that moves, at what is known, gives itself at
the plain weakest preconditions at what is known, given under `□ Q` a bridge at every negative
claim (`h`). -/
theorem withdraw_persistent {Q : PROP} (hP : Moves s P)
    (h : ∀ c, s.neg c → □ Q ∗ A.plain S J (A.known S J) c ⊢ A.known S J c) :
    □ Q ∗ P (A.known S J) ⊢ P (A.plain S J (A.known S J)) :=
  hP (rel_withdraw h)

/-- Deposit under the context `□ Q`: a predicate that moves, at the plain weakest preconditions at
what is known, gives itself at what is known, given under `□ Q` a bridge at every positive claim
(`h`). -/
theorem deposit_persistent {Q : PROP} (hP : Moves s P)
    (h : ∀ c, s.pos c → □ Q ∗ A.plain S J (A.known S J) c ⊢ A.known S J c) :
    □ Q ∗ P (A.plain S J (A.known S J)) ⊢ P (A.known S J) :=
  hP (rel_deposit h)

/-- Withdraw: `Claims.withdraw_persistent` with no context. -/
theorem withdraw (hP : Moves s P)
    (h : ∀ c, s.neg c → A.plain S J (A.known S J) c ⊢ A.known S J c) :
    P (A.known S J) ⊢ P (A.plain S J (A.known S J)) :=
  emp_sep.2.trans <| (sep_mono_left intuitionistically_emp.2).trans <|
    withdraw_persistent (Q := iprop(emp)) hP fun c hc => sep_elim_right.trans (h c hc)

/-- Deposit: `Claims.deposit_persistent` with no context. -/
theorem deposit (hP : Moves s P)
    (h : ∀ c, s.pos c → A.plain S J (A.known S J) c ⊢ A.known S J c) :
    P (A.plain S J (A.known S J)) ⊢ P (A.known S J) :=
  emp_sep.2.trans <| (sep_mono_left intuitionistically_emp.2).trans <|
    deposit_persistent (Q := iprop(emp)) hP fun c hc => sep_elim_right.trans (h c hc)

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
