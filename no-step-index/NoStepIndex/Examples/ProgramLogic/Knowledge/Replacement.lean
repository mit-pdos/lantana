module

public import NoStepIndex.ProgramLogic.Knowledge.Replacement

/-! # The rules of one claim, as cases of replacement

The rules of one claim by its position are cases of the rules of replacement
(`ProgramLogic/Knowledge/Replacement.lean`) at every family of claims, at a predicate of the
knowledge with one claim or with a wand between two (`docs/two-foundations.md` §5, "Positions and
replacement"; `docs/consistent-knowledge.md` §2.6). -/

@[expose] public section

namespace NoStepIndex
namespace Knowledge.Replacement
open Iris BI Iris.ProofMode Registry
open Iris.ProgramLogic Iris.ProgramLogic.Language

variable {PROP : Type _} [BI PROP] [BIAffine PROP] [BIUpdate PROP] {Ce Nm K : Type _}
  [Registry PROP Ce Nm K]
variable {Expr State Obs Val : Type _} [Language Expr State Obs Val] [ProgramG PROP State Val]
variable {C : Type _} {A : Claims PROP Nm K Expr Val C} {S : NSet Ce}
  {J : CallSpec PROP Nm Expr Val}

/-- A negative position is deposited with no bridge: `Claims.negative` at one claim. -/
example {c : C} (Q : PROP) :
    (A.plain S J (A.known S J) c -∗ Q) ⊢ (A.known S J c -∗ Q) :=
  Claims.negative (s := ⟨fun _ => False, (· = c)⟩) (P := fun G => iprop(G c -∗ Q))
    (Moves.wand (Moves.claim rfl) (Moves.const Q)) fun _ h => h

/-- A wand between two claims is deposited with a bridge at its output only (`Claims.deposit`):
its input is negative, its output positive. -/
example {c c' : C} (h : A.plain S J (A.known S J) c' ⊢ A.known S J c') :
    (A.plain S J (A.known S J) c -∗ A.plain S J (A.known S J) c') ⊢
      (A.known S J c -∗ A.known S J c') :=
  Claims.deposit (s := ⟨(· = c'), (· = c)⟩) (P := fun G => iprop(G c -∗ G c'))
    (Moves.wand (Moves.claim rfl) (Moves.claim rfl)) fun _ hc => hc ▸ h

/-- `Claims.mixed_elim` is two moves, `Claims.positive` at the output and `Moves.elim` at the
input: two, since `c` and `c'` may be one claim, in both positions. -/
example {c c' : C} {Q : PROP} (h : Q ⊢ A.known S J c) :
    (A.known S J c -∗ A.known S J c') ⊢ (Q -∗ A.plain S J (A.known S J) c') :=
  (Claims.positive (s := ⟨(· = c'), fun _ => False⟩) (P := fun G => iprop(A.known S J c -∗ G c'))
      (Moves.wand (Moves.const _) (Moves.claim rfl)) fun _ h => h).trans <|
    Moves.elim (s := ⟨fun _ => False, (· = c)⟩) (G' := fun _ => Q)
      (P := fun G => iprop(G c -∗ A.plain S J (A.known S J) c'))
      (Moves.wand (Moves.claim rfl) (Moves.const _)) (fun _ h => h.elim) fun _ hc => hc ▸ h

end Knowledge.Replacement
end NoStepIndex

end
