import NoStepIndex.ProgramLogic.Knowledge.Replacement

/-! # The rules of one claim, as cases of replacement

The rules of one claim by its position are cases of the rules of replacement
(`ProgramLogic/Knowledge/Replacement.lean`), at every family of claims: at a predicate of the
knowledge with one claim, or with a wand between two (`docs/two-foundations.md` §5, "Positions
and replacement"; `docs/consistent-knowledge.md` §2.6).

* A proposition that takes the known claim is deposited from one that takes the plain weakest
  precondition with no bridge: `Claims.negative` at one claim in a negative position.
* A wand between two claims is deposited with a bridge at its output: `Claims.deposit`.
* `Claims.mixed_elim` (`ProgramLogic/Knowledge/Positions.lean`) is `Claims.positive` at its
  output, then `Moves.elim` at its input. -/

namespace NoStepIndex
namespace Knowledge.Replacement
open Iris BI Iris.ProofMode Registry
open Iris.ProgramLogic Iris.ProgramLogic.Language

variable {PROP : Type _} [BI PROP] [BIAffine PROP] [BIUpdate PROP] {Nm K : Type _}
  [Registry PROP Nm K]
variable {Expr State Obs Val : Type _} [Language Expr State Obs Val] [ProgramG PROP State Val]
variable {C : Type _} {A : Claims PROP Nm K Expr Val C} {S : NSet Nm}
  {J : CallSpec PROP Nm Expr Val}

/-- **A negative position is deposited with no bridge**: `Claims.negative` at one claim in a
negative position. -/
example {c : C} (X : PROP) :
    (A.plain S J (A.known S J) c -∗ X) ⊢ (A.known S J c -∗ X) :=
  Claims.negative (s := ⟨fun _ => False, (· = c)⟩) (P := fun G => iprop(G c -∗ X))
    (Moves.wand (Moves.claim rfl) (Moves.const X)) fun _ h => h

/-- **A wand between two claims is deposited with a bridge at its output**: `Claims.deposit` at
the wand; its input `a` is negative and needs no bridge, its output `b` is positive and needs
one. -/
example {a b : C} (h : A.plain S J (A.known S J) b ⊢ A.known S J b) :
    (A.plain S J (A.known S J) a -∗ A.plain S J (A.known S J) b) ⊢
      (A.known S J a -∗ A.known S J b) :=
  Claims.deposit (s := ⟨(· = b), (· = a)⟩) (P := fun G => iprop(G a -∗ G b))
    (Moves.wand (Moves.claim rfl) (Moves.claim rfl)) fun _ hc => hc ▸ h

/-- `Claims.mixed_elim` is two moves: its output `b` is withdrawn with its input fixed
(`Claims.positive`, no bridge), then its input `a` is replaced by anything that gives the known
claim (`Claims.negative_elim`, as `Moves.elim` from what is known to the constant knowledge
`fun _ => D`). Two moves, since `a` and `b` may be one claim, in both positions. -/
example {a b : C} {D : PROP} (h : D ⊢ A.known S J a) :
    (A.known S J a -∗ A.known S J b) ⊢ (D -∗ A.plain S J (A.known S J) b) :=
  (Claims.positive (s := ⟨(· = b), fun _ => False⟩) (P := fun G => iprop(A.known S J a -∗ G b))
      (Moves.wand (Moves.const _) (Moves.claim rfl)) fun _ h => h).trans <|
    Moves.elim (s := ⟨fun _ => False, (· = a)⟩) (G' := fun _ => D)
      (P := fun G => iprop(G a -∗ A.plain S J (A.known S J) b))
      (Moves.wand (Moves.claim rfl) (Moves.const _)) (fun _ h => h.elim) fun _ hc => hc ▸ h

end Knowledge.Replacement
end NoStepIndex
