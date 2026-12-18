module

public import NoStepIndex.Model.Formula.Sum
public import NoStepIndex.Model.Formula.Code
public import NoStepIndex.ProgramLogic.Formula.WeakestPre

/-! # Total call claims

The claims of total correctness about programs, a library of claims beside the calls
(`ProgramLogic/Formula/Calls.lean`), with the same shape: one fragment of the asks
(`totalCalls`), whose operation is a mask, an expression and a measure, a natural number, and whose
children are a precondition and a postcondition. A total call claim is a triple
(`totalTripleClaim`; of codes, `Code.totalTripleClaim`), and the one with no precondition is the
case of the precondition `True` (`Code.totalCallClaim`). It is frozen at a knowledge `G` as a call
claim is: a family of claims of `ProgramLogic/Knowledge/Claims.lean` at `G` (`totalCallsClaims`,
by `Level.claimsAt`) whose decoder, preconditions and postconditions are read at `G`. Its validity
is the measured validity of `ProgramLogic/Knowledge/TotalClaims.lean`, ordered by the measures,
under the bound of the level (`totalCallsValidity`): a total call claim is valid at `G` when it
gives its total weakest precondition at `G` under its precondition if the claims of `G` of smaller
measures give theirs. A total weakest precondition runs no claim of its own measure, so the measure
takes the place of the guard of the calls. The validity preserves fitting with every injection, and
the library declares it (`totalCalls_validityFor`).

A theory has the total weakest precondition of its level at what is known (`Theory.twp`; at a
knowledge, `Level.twpAt`, `ProgramLogic/Formula/WeakestPre.lean`), and the total weakest
precondition of a total call claim under its precondition at a knowledge and at what is known
(`Level.totalAt`, `Theory.total`). Where the total calls are installed (`TotalCalls`), what is
known is totally consistent for the family frozen at it (`Theory.totalCallsClaims_consistent`), so
a known total call claim gives its total weakest precondition under its precondition at what is
known, by induction on the measure (`Theory.known_total`; of codes, `Theory.known_twp_triple`,
`Theory.known_twp`), and a total call claim is introduced by its total weakest precondition at
every generated knowledge at which the total call claims of smaller measures run
(`Theory.known_of_twp_triple`, `Theory.known_of_twp`): the rules `Theory.known_plain`,
`Theory.known_wp_triple` and `Theory.known_of_wp_triple` of the calls. The total calls and the
calls install beside each other in a theory of a sum of ask signatures (`Model/Formula/Sum.lean`).
See `docs/total-correctness-calls.md`.

## Main statements

`Theory.known_total`, `Theory.known_of_twp_triple` -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Formula
open Iris Iris.BI
open Iris.ProgramLogic Iris.ProgramLogic.Language
open Ordinals (Ordinal)

/-! ## The fragment of the total calls -/

/-- The operation of a total call claim: a mask, an expression and a measure. It is in `Type 1`,
as the operation of a call claim (`CallOp`). -/
structure TotalCallOp (Expr : Type) : Type 1 where
  /-- The mask, a set of names. -/
  mask : NSet Name
  /-- The expression. -/
  expr : Expr
  /-- The measure: a total call claim runs the total call claims of smaller measures. -/
  measure : Nat

/-- The fragment of the total calls: an operation is a mask, an expression and a measure, and its
children are the precondition and the postcondition at each value (`CallPos`). -/
abbrev totalCalls (Expr Val : Type) : Fragment.{1} :=
  ⟨TotalCallOp Expr, fun _ _ => CallPos Val⟩

/-! ## Total call claims -/

section TotalCallClaims
variable {Expr Val : Type} {X Y : Type 1}

/-- The total triple claim about `e` at the mask `E` of the measure `n` with the precondition `P`
and the postcondition `Q`. -/
abbrev totalTripleClaim (E : NSet Name) (e : Expr) (n : Nat) (P : Y) (Q : Val → Y) :
    Args (totalCalls Expr Val) X Y :=
  ⟨⟨E, e, n⟩, fun | .pre => P | .post v => Q v⟩

/-- The mask of a total call claim. -/
abbrev totalCallMask (a : Args (totalCalls Expr Val) X Y) : NSet Name :=
  a.op.mask

/-- The expression of a total call claim. -/
abbrev totalCallExpr (a : Args (totalCalls Expr Val) X Y) : Expr :=
  a.op.expr

/-- The precondition of a total call claim. -/
abbrev totalCallPre (a : Args (totalCalls Expr Val) X Y) : Y :=
  a.kids .pre

/-- The postcondition of a total call claim at the value `v`. -/
abbrev totalCallPost (a : Args (totalCalls Expr Val) X Y) (v : Val) : Y :=
  a.kids (.post v)

/-- The order of the total call claims: by their measures. -/
abbrev TotalCallsLt (a b : Args (totalCalls Expr Val) X Y) : Prop :=
  a.op.measure < b.op.measure

/-- The order of the measures is well-founded. -/
theorem totalCallsLt_wf : WellFounded (TotalCallsLt : Args (totalCalls Expr Val) X Y → _ → Prop) :=
  (measure fun a : Args (totalCalls Expr Val) X Y => a.op.measure).wf

end TotalCallClaims

section TotalCalls
variable {Expr Val : Type} {S A : Signature.{1}} {B : Type} [UCMRA B] {GF : Type 1 → Type 1}
  [∀ X, UCMRA (GF X)] {r : Ordinal.{0}}

/-! ## Codes -/

namespace Code
variable {L : Level S A B GF r}

/-- The total triple claim about `e` at the mask `E` of the measure `n` whose precondition is the
code `p` and whose postcondition is the family of codes `q`: the claim keeps the formulas, the codes
their meanings. -/
abbrev totalTripleClaim (E : NSet Name) (e : Expr) (n : Nat) (p : Code L) (q : Val → Code L) :
    L.Local (totalCalls Expr Val) :=
  Formula.totalTripleClaim E e n p.form fun v => (q v).form

/-- The total call claim about `e` at the mask `E` of the measure `n` whose postcondition is the
family of codes `p`: the total triple claim whose precondition is `True`. -/
abbrev totalCallClaim (E : NSet Name) (e : Expr) (n : Nat) (p : Val → Code L) :
    L.Local (totalCalls Expr Val) :=
  totalTripleClaim E e n (.native iprop(True) (fits_true r)) p

/-- The precondition of the total triple claim of codes reads, at every knowledge, as the meaning
of its code. -/
theorem eval_totalCallPre_totalTripleClaim (G : L.Know) (E : NSet Name) (e : Expr) (n : Nat)
    (p : Code L) (q : Val → Code L) :
    L.eval G (totalCallPre (totalTripleClaim E e n p q)) = p.pred G :=
  p.read G

/-- The postcondition of the total triple claim of codes reads, at every knowledge, as the
meanings of its codes. -/
theorem eval_totalCallPost_totalTripleClaim (G : L.Know) (E : NSet Name) (e : Expr) (n : Nat)
    (p : Code L) (q : Val → Code L) (v : Val) :
    L.eval G (totalCallPost (totalTripleClaim E e n p q) v) = (q v).pred G :=
  (q v).read G

/-- The postcondition of the claim of a family of codes reads, at every knowledge, as the
meanings of the codes. -/
theorem eval_totalCallPost_totalCallClaim (G : L.Know) (E : NSet Name) (e : Expr) (n : Nat)
    (p : Val → Code L) (v : Val) :
    L.eval G (totalCallPost (totalCallClaim E e n p) v) = (p v).pred G :=
  (p v).read G

variable [FragmentIn (totalCalls Expr Val) A]

/-- The ask of the total call claim `a`, whose meaning is the knowledge at its claim. -/
abbrev totalCall (a : L.Local (totalCalls Expr Val)) : Code L :=
  ofClaim (Claim.inject a)

end Code

/-! ## The family frozen at a knowledge, and the validity -/

variable {State Obs : Type _} [Language Expr State Obs Val] [ProgramG B GF State Val]
variable (L : Level S A B GF r)

/-- The total call claims frozen at the knowledge `G`: the family of claims at `G` of their masks,
their expressions, their preconditions and their postconditions. -/
abbrev totalCallsClaims (G : L.Know) :
    Claims B GF (Form S A) Expr Val (L.Local (totalCalls Expr Val)) :=
  L.claimsAt G totalCallMask totalCallExpr totalCallPre totalCallPost

variable [InvIn GF (Form S A)]

variable (Expr Val) in
/-- The validity of the total calls: a total call claim is valid at `G` with the injection `ι`
when it is totally valid in the family frozen at `G`, whose knowledge is `G` at the injected
claims, for the order of the measures, under the bound of the level. -/
def totalCallsValidity : Validity L (totalCalls Expr Val) where
  valid ι G a := (totalCallsClaims L G).tvalid TotalCallsLt L.bound (fun b => G (ι b)) a

/-- The total calls of the expressions `Expr`, a fragment of the ask signature, are installed in
the theory `T`: the validity at their slot is `totalCallsValidity Expr Val L`. The expressions are
given, and the language determines the rest; no instance gives the class from the membership of
the validity, which would ask `Language ?Expr State ?Obs Val` with the expressions unknown. A
theory of a family of validities installs the total calls in one line, where instance search finds
the rest: `instance : TotalCalls T Expr := ⟨inferInstance⟩`. -/
class TotalCalls {L : Level S A B GF r} (T : Theory L) (Expr : Type) {Val : Type}
    {State Obs : Type _} [Language Expr State Obs Val] [ProgramG B GF State Val]
    [FragmentIn (totalCalls Expr Val) A] : Prop where
  /-- The validity of the total calls is installed in the theory. -/
  installed : ValidityIn T (totalCallsValidity Expr Val L)

attribute [instance] TotalCalls.installed

/-- The library of the total calls declares their validity, at every level. -/
instance totalCalls_validityFor :
    ValidityFor (totalCalls Expr Val) L (totalCallsValidity Expr Val L) :=
  ⟨⟩

/-! ## Preserving fitting -/

section PreservesFits

/-- The validity of the total calls preserves fitting at `Rank.succ r`, for every injection. -/
theorem totalCallsValidity_preservesFits {s : Ordinal.{0}} [ProgramRank B GF State Val s]
    [RankLe s (Rank.succ r)] (ι : L.Local (totalCalls Expr Val) → L.Claim) :
    (totalCallsValidity Expr Val L).PreservesFits ι := fun _ hG a =>
  (L.claimsAt_atRank hG).fits_tvalid (fun b => hG (ι b)) a

/-- The validity of the total calls preserves fitting with every injection: the fitting of the
validities of a sum of ask signatures with the total calls at one part is found from it. -/
instance totalCallsValidity_preservesFitsAll {s : Ordinal.{0}} [ProgramRank B GF State Val s]
    [RankLe s (Rank.succ r)] :
    (totalCallsValidity Expr Val L).PreservesFitsAll :=
  ⟨totalCallsValidity_preservesFits L⟩

end PreservesFits

/-! ## The total weakest preconditions of a theory -/

section Twp
variable {L}

/-- The total weakest precondition of a theory at what is known. -/
abbrev Theory.twp (T : Theory L) (E : NSet Name) (e : Expr) (Φ : Val → iProp B GF) : iProp B GF :=
  L.twpAt T.known E e Φ

variable (L) in
/-- The total weakest precondition of a total call claim at the knowledge `G`, under its
precondition, with its precondition and its postcondition read at `G`. -/
abbrev Level.totalAt (G : L.Know) (a : L.Local (totalCalls Expr Val)) : iProp B GF :=
  iprop(L.eval G (totalCallPre a) -∗
    L.twpAt G (totalCallMask a) (totalCallExpr a) fun v => L.eval G (totalCallPost a v))

/-- The total weakest precondition of a total call claim at what is known. -/
abbrev Theory.total (T : Theory L) (a : L.Local (totalCalls Expr Val)) : iProp B GF :=
  L.totalAt T.known a

end Twp

/-! ## The rules of installed total calls -/

section Installed
variable {L} (T : Theory L) [FragmentIn (totalCalls Expr Val) A] [TotalCalls T Expr]

/-- The total call part of what is known is totally consistent for the family frozen at what is
known. -/
theorem Theory.totalCallsClaims_consistent :
    (totalCallsClaims L T.known).TConsistent TotalCallsLt L.bound
      fun a : L.Local (totalCalls Expr Val) => T.known (Claim.inject a) :=
  T.known_inject_elim (totalCallsValidity Expr Val L)

/-- A known total call claim gives its total weakest precondition at what is known, under its
precondition, with its precondition and its postcondition read there: what is known is totally
consistent, and a claim runs the claims of smaller measures, by induction on the measure. -/
theorem Theory.known_total (a : L.Local (totalCalls Expr Val)) :
    T.known (Claim.inject a) ⊢ T.total a :=
  T.totalCallsClaims_consistent.total totalCallsLt_wf a

variable {T} in
/-- A known total triple claim of codes gives its total weakest precondition at what is known, from
the meaning of its precondition, with the meanings of its postcondition there. -/
theorem Theory.known_twp_triple (E : NSet Name) (e : Expr) (n : Nat) (p : Code L)
    (q : Val → Code L) :
    T.known (Claim.inject (Code.totalTripleClaim E e n p q)) ⊢
      p.pred T.known -∗ T.twp E e fun v => (q v).pred T.known :=
  (T.known_total (Code.totalTripleClaim E e n p q)).trans <| wand_mono
    (BiEntails.of_eq (Code.eval_totalCallPre_totalTripleClaim T.known E e n p q)).2
    (twp_mono fun v =>
      (BiEntails.of_eq (Code.eval_totalCallPost_totalTripleClaim T.known E e n p q v)).1)

variable {T} in
/-- A known total call claim of a family of codes gives its total weakest precondition at what is
known, with the meanings of the codes there. -/
theorem Theory.known_twp (E : NSet Name) (e : Expr) (n : Nat) (p : Val → Code L) :
    T.known (Claim.inject (Code.totalCallClaim E e n p)) ⊢
      T.twp E e fun v => (p v).pred T.known :=
  sep_true_mpr.trans (wand_elim (Theory.known_twp_triple E e n _ p))

/-- Introduction, with the measure: the total triple claim of codes of the measure `n` is known if
its total weakest precondition, under the meaning of its precondition, with the meanings of its
postcondition, holds at every generated knowledge `G` at which the total triple claims of `G` of
smaller measures give theirs. -/
theorem Theory.known_of_twp_triple {P : iProp B GF} {E : NSet Name} {e : Expr} {n : Nat}
    {p : Code L} {q : Val → Code L}
    (h : ∀ G, T.Generated G →
      (∀ (E' : NSet Name) (e' : Expr) (m : Nat) (p' : Code L) (q' : Val → Code L), m < n →
        G (Claim.inject (Code.totalTripleClaim E' e' m p' q')) ⊢
          p'.pred G -∗ L.twpAt G E' e' fun v => (q' v).pred G) →
      P ⊢ p.pred G -∗ L.twpAt G E e fun v => (q v).pred G) :
    P ⊢ T.known (Claim.inject (Code.totalTripleClaim E e n p q)) :=
  T.known_inject_intro (totalCallsValidity Expr Val L) fun G hG =>
    Claims.tvalid_intro fun hrun =>
      (h G hG fun E' e' m p' q' hm => (hrun (Code.totalTripleClaim E' e' m p' q') hm).trans <|
        wand_mono (BiEntails.of_eq (p'.read G)).2
          (twp_mono fun v => (BiEntails.of_eq ((q' v).read G)).1)).trans <|
      wand_mono (BiEntails.of_eq (p.read G)).1
        (twp_mono fun v => (BiEntails.of_eq ((q v).read G)).2)

/-- Introduction, with the measure: the total call claim of a family of codes of the measure `n`
is known if its total weakest precondition, with the meanings of the codes, holds at every
generated knowledge `G` at which the total call claims of `G` of smaller measures give theirs. -/
theorem Theory.known_of_twp {P : iProp B GF} {E : NSet Name} {e : Expr} {n : Nat}
    {p : Val → Code L}
    (h : ∀ G, T.Generated G →
      (∀ (E' : NSet Name) (e' : Expr) (m : Nat) (q : Val → Code L), m < n →
        G (Claim.inject (Code.totalCallClaim E' e' m q)) ⊢
          L.twpAt G E' e' fun v => (q v).pred G) →
      P ⊢ L.twpAt G E e fun v => (p v).pred G) :
    P ⊢ T.known (Claim.inject (Code.totalCallClaim E e n p)) :=
  T.known_of_twp_triple fun G hG hrun => wand_intro <| sep_elim_left.trans <|
    h G hG fun E' e' m q hm => sep_true_mpr.trans (wand_elim (hrun E' e' m _ q hm))

end Installed

end TotalCalls

end Formula
end NoStepIndex

end
