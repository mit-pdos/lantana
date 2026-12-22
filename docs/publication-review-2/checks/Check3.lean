import NoStepIndex

/-! # Checks C6–C12: the tactics, the notation and the printing

Predictions made by reading `HeapLang/TacticLemmas.lean`, `HeapLang/Sig/Notation.lean` and
`HeapLang/Sig/Printing.lean`, checked here. Run with `lake env lean <this file>` in `no-step-index/`.
The file states nothing new: every `example` is closed by its own hypothesis; what matters is the
goal that `trace_state` prints, the message of `#check_failure`, and the line `PANIC` on stderr. -/

open NoStepIndex Iris Iris.BI Iris.ProofMode
open Iris.ProgramLogic Iris.ProgramLogic.Language.Notation
open Iris.HeapLang (Loc Exp Val BinOp)
open HeapLangNotation
open Ordinals (Ordinal)

section C6
/-! ## C6. A step at an equality test that is not between integers

`pureExec_binop` (`HeapLang/TacticLemmas.lean:184`) has priority `high`, above Iris-Lean's
`instPureExecEqOp` (`default + 10`, result `#(v₁ == v₂)`); the simp set evaluates its result
`(BinOp.eval op v₁ v₂).getD v₁` at two integers and at a location and an integer only. -/

variable {B : Type} [UCMRA B] {GF : Type 1 → Type 1} [∀ X, UCMRA (GF X)]
  {U : Type 1 → Type 1} [InvIn GF U] [HeapLangIn B]
variable {β : Bound Ordinal.{0}} {d : Label Ordinal.{0} B GF U → iProp B GF} {E : NSet Name}

/-- Two booleans: the step leaves `(BinOp.eq.eval #true #true).getD #true`; `wp_pures` stops. -/
example (Φ : Val → iProp B GF)
    (H : ⊢ twp β d E
      hl(if &((BinOp.eval .eq hl_val(#true) hl_val(#true)).getD hl_val(#true)) then #1 else #2) Φ) :
    ⊢ twp β d E hl(if #true = #true then #1 else #2) Φ := by
  wp_pures
  trace_state
  fail_if_success wp_if
  exact H

/-- Two locations. -/
example (l : Loc) (Φ : Val → iProp B GF)
    (H : ⊢ twp β d E
      hl(if &((BinOp.eval .eq hl_val(#l) hl_val(#l)).getD hl_val(#l)) then #1 else #2) Φ) :
    ⊢ twp β d E hl(if #l = #l then #1 else #2) Φ := by
  wp_pures
  trace_state
  fail_if_success wp_if
  exact H

/-- Unit. -/
example (Φ : Val → iProp B GF)
    (H : ⊢ twp β d E
      hl(if &((BinOp.eval .eq hl_val(#()) hl_val(#())).getD hl_val(#())) then #1 else #2) Φ) :
    ⊢ twp β d E hl(if #() = #() then #1 else #2) Φ := by
  wp_pures
  trace_state
  fail_if_success wp_if
  exact H

/-- A value that is a variable: `wp_pures` succeeds and leaves the goal as it was. `wp_op` asks
the side condition `(BinOp.eq.eval v #()).isSome`, where Iris-Lean asks `v.compareSafe #()`
(next example: taken from the context here), and its result is not evaluated either. -/
example (v : Val) (Φ : Val → iProp B GF)
    (H : ⊢ twp β d E hl(if &v = #() then #1 else #2) Φ) :
    ⊢ twp β d E hl(if &v = #() then #1 else #2) Φ := by
  wp_pures
  trace_state
  exact H

example (v : Val) (Φ : Val → iProp B GF)
    (hv : (BinOp.eval .eq v hl_val(#())).isSome = true)
    (H : ⊢ twp β d E hl(if &((BinOp.eval .eq v hl_val(#())).getD v) then #1 else #2) Φ) :
    ⊢ twp β d E hl(if &v = #() then #1 else #2) Φ := by
  wp_op
  trace_state
  exact H

/-- For comparison, two integers: decided. -/
example (Φ : Val → iProp B GF) (H : ⊢ Φ hl_val(#1)) :
    ⊢ twp β d E hl(if #3 = #3 then #1 else #2) Φ := by
  wp_pures
  iapply H
end C6

section C7
/-! ## C7. The implicit arguments of a lemma stated as a triple cannot be named

The triple notation writes `G`, `r`, `g` in a quotation (`HeapLang/Sig/Notation.lean:236`), so
they carry the macro's scope. `#check` prints them as `G`, `r`, `g`. -/

#check @NoStepIndex.Examples.Twice.tickClient_spec

#check_failure (NoStepIndex.Examples.Twice.tickClient_spec (S := heapSig) (G := heapSig.known))
end C7

section C8
/-! ## C8. Under the scope `Sig`, nested wands are printed twice at each level

`delabWandFupdAt` (`HeapLang/Sig/Printing.lean:236`) prints both sides of every wand before it
tests whether the right side is an update. Ten nested wands print; eleven and more are elided. -/

variable {S : Sig}

/-- Fourteen wands, the scope closed: printed in full. -/
example (P Q : S.iProp)
    (H : ⊢ P -∗ P -∗ P -∗ P -∗ P -∗ P -∗ P -∗ P -∗ P -∗ P -∗ P -∗ P -∗ P -∗ P -∗ Q) :
    ⊢ P -∗ P -∗ P -∗ P -∗ P -∗ P -∗ P -∗ P -∗ P -∗ P -∗ P -∗ P -∗ P -∗ P -∗ Q := by
  trace_state
  exact H

open scoped Sig

/-- Ten wands, the scope open: printed in full. -/
example (P Q : S.iProp)
    (H : ⊢ P -∗ P -∗ P -∗ P -∗ P -∗ P -∗ P -∗ P -∗ P -∗ P -∗ Q) :
    ⊢ P -∗ P -∗ P -∗ P -∗ P -∗ P -∗ P -∗ P -∗ P -∗ P -∗ Q := by
  trace_state
  exact H

/-- Eleven wands, the scope open: `P -∗ ⋯ -∗ ⋯`. -/
example (P Q : S.iProp)
    (H : ⊢ P -∗ P -∗ P -∗ P -∗ P -∗ P -∗ P -∗ P -∗ P -∗ P -∗ P -∗ Q) :
    ⊢ P -∗ P -∗ P -∗ P -∗ P -∗ P -∗ P -∗ P -∗ P -∗ P -∗ P -∗ Q := by
  trace_state
  exact H

/-- Fourteen wands, the scope open: `⋯ -∗ ⋯`. -/
example (P Q : S.iProp)
    (H : ⊢ P -∗ P -∗ P -∗ P -∗ P -∗ P -∗ P -∗ P -∗ P -∗ P -∗ P -∗ P -∗ P -∗ P -∗ Q) :
    ⊢ P -∗ P -∗ P -∗ P -∗ P -∗ P -∗ P -∗ P -∗ P -∗ P -∗ P -∗ P -∗ P -∗ P -∗ Q := by
  trace_state
  exact H
end C8

section C9
/-! ## C9. Printing the bare constant `Formula.Theory.known` under the scope panics

`delabTheoryKnown` (`HeapLang/Sig/Printing.lean:543`) reads argument 10 before it tests the number
of arguments. The output is right; a line `PANIC at Lean.Expr.getRevArg!` is written to stderr. -/

open scoped Sig
#check @Formula.Theory.known
end C9

section C10
/-! ## C10. `inv` is a keyword where the scope `Sig` is open

`scoped syntax:lead "inv " term:max ppSpace term:max : term` (`HeapLang/Sig/Notation.lean:131`). -/

open Lean in
/-- Whether `fun (inv : Nat) => inv` parses as a term in the current scope. -/
def parsesInvBinder : CoreM Unit := do
  match Parser.runParserCategory (← getEnv) `term "fun (inv : Nat) => inv" with
  | .ok _ => logInfo "`fun (inv : Nat) => inv` parses"
  | .error e => logInfo m!"`fun (inv : Nat) => inv` does not parse: {e}"

#eval parsesInvBinder

open scoped Sig in
#eval parsesInvBinder
end C10

section C11
/-! ## C11. A claim form outside `known(…)`

Two of the three claim forms have a macro that refuses them with a message; the third,
`WP e [{ v, q }] at n`, has none (`HeapLang/Sig/Notation.lean:140-145, 321-326`). -/

open scoped Sig
open Iris.HeapLang (Exp)
variable {S : Sig}

set_option linter.unusedVariables false in
#check_failure fun (e : Exp) => (iprop({{ True }} e {{ v, True }}) : S.iProp)
set_option linter.unusedVariables false in
#check_failure fun (e : Exp) => (iprop(WP e [{ v, True }] at 3) : S.iProp)
end C11

section C12
/-! ## C12. `pp.explicit` does not show what the interface's notation hides

The delaborators of `HeapLang/Sig/Printing.lean` guard `pp.notation` only; those of `code(…)`
guard `pp.explicit` too (`ProofMode/CodeNotation.lean:405`). In the goal printed here every
instance is explicit except inside `WP e {{ Φ }}`. -/

open scoped Sig
open Iris.HeapLang (Exp Val)
variable {S : Sig}

set_option pp.explicit true in
example (e : Exp) (Φ : Val → S.iProp) (H : ⊢ WP e {{ Φ }}) : ⊢ WP e {{ Φ }} := by
  trace_state
  exact H
end C12
