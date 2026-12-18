module

public import NoStepIndex.ProgramLogic.Formula.Calls
public import NoStepIndex.ProgramLogic.Knowledge.TotalClaims

/-! # Total call claims

The claims of total correctness about programs, a library of claims beside the calls
(`ProgramLogic/Formula/Calls.lean`): one fragment of the asks (`totalCalls`), whose operation is a
mask, an expression and a measure, a natural number. A total call claim (of a family of codes,
`Code.totalCallClaim`) is frozen at a knowledge `G` as a call claim is: a family of claims of
`ProgramLogic/Knowledge/Claims.lean` (`totalCallsClaims`) whose decoder and postconditions are
read at `G`. Its validity is the measured validity of `ProgramLogic/Knowledge/TotalClaims.lean`,
ordered by the measures, under the bound of the level (`totalCallsValidity`): a total call claim
is valid at `G` when it gives its total weakest precondition at `G` if the claims of `G` of smaller
measures give theirs. A total weakest precondition runs no claim of its own measure, so the
measure takes the place of the guard of the calls. The validity preserves fitting with every
injection, and the library declares it (`totalCalls_validityFor`).

Where the total calls are installed (`TotalCalls`), a known total call claim gives its total
weakest precondition at what is known, by induction on the measure (`Theory.known_total`,
`Theory.known_twp`), and a total call claim is introduced by its total weakest precondition at
every generated knowledge at which the total call claims of smaller measures run
(`Theory.known_of_twp`). The total calls and the calls install beside each other in a theory of a
sum of ask signatures (`Model/Formula/Sum.lean`). See `docs/total-correctness-calls.md`.

## Main statements

`Theory.known_total`, `Theory.known_of_twp` -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Formula
open Iris Iris.BI ORA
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

/-- The fragment of the total calls: an operation is a mask, an expression and a measure, a
position is a value, and the child at a value is the postcondition there. -/
abbrev totalCalls (Expr Val : Type) : Fragment.{1} :=
  ⟨TotalCallOp Expr, fun _ _ => ULift Val⟩

section TotalCalls
variable {Expr Val : Type} {S A : Signature.{1}} {B : Type} [UCMRA B] {GF : Type 1 → Type 1}
  [∀ X, UCMRA (GF X)] {r : Ordinal.{0}}

open Formula.Notation

/-- The total call claim about `e` at the mask `E` of the measure `n` whose postcondition is the
family of codes `p`: the claim keeps the formulas, the codes their meanings. -/
abbrev Code.totalCallClaim {L : Level S A B GF r} (E : NSet Name) (e : Expr) (n : Nat)
    (p : Val → Code L) : Local (totalCalls Expr Val) :=
  ⟨⟨E, e, n⟩, fun v => (p v.down).form⟩

/-- The order of the total call claims: by their measures. -/
abbrev measureLt {X Y : Type 1} (a b : Args (totalCalls Expr Val) X Y) : Prop :=
  a.op.measure < b.op.measure

/-- The order of the measures is well-founded. -/
theorem measureLt_wf {X Y : Type 1} :
    WellFounded (measureLt (Expr := Expr) (Val := Val) (X := X) (Y := Y)) :=
  (measure fun a : Args (totalCalls Expr Val) X Y => a.op.measure).wf

/-! ## The family frozen at a knowledge, and the validity -/

variable {State Obs : Type _} [Language Expr State Obs Val] [ProgramG B GF State Val]
variable (L : Level S A B GF r)

/-- The total call claims frozen at the knowledge `G`: the decoder at `G`, the mask, the
expression, and the postcondition read at `G`. -/
abbrev totalCallsClaims (G : Cl → iProp B GF) : Claims B GF (Form S A) Expr Val
    (Local (totalCalls Expr Val)) where
  dec _ := L.dec G
  mask a := a.op.mask
  expr a := a.op.expr
  post _ a v := L.eval G (a.kids ⟨v⟩)

variable [InvIn GF (Form S A)]

/-- The validity of the total calls: a total call claim is valid at `G` with the injection `ι`
when it is totally valid in the family frozen at `G`, whose knowledge is `G` at the injected
claims, for the order of the measures, under the bound of the level. -/
def totalCallsValidity : Validity L (totalCalls Expr Val) where
  valid ι G a := (totalCallsClaims L G).tvalid measureLt L.bound (fun b => G (ι b)) a

/-- The total calls, a fragment of the ask signature, are installed in the theory `T`: the validity
at their slot is `totalCallsValidity L`. The theory determines the types of the total calls, so
the rules find them from the installation, and no instance gives the class from the membership of
the validity: it would ask `Language ?Expr State ?Obs Val` with the expressions unknown. A theory
of a family of validities installs the total calls in one line, where instance search finds the
rest: `instance : TotalCalls T := ⟨inferInstance⟩`. -/
class TotalCalls {L : Level S A B GF r} (T : Theory L) {Expr Val : outParam Type}
    {State Obs : outParam (Type _)} [Language Expr State Obs Val] [ProgramG B GF State Val]
    [FragmentIn (totalCalls Expr Val) A] : Prop where
  /-- The validity of the total calls is installed in the theory. -/
  installed : ValidityIn T (totalCallsValidity (Expr := Expr) (Val := Val) L)

attribute [instance] TotalCalls.installed

/-- The library of the total calls declares their validity, at every level. -/
instance totalCalls_validityFor :
    ValidityFor (totalCalls Expr Val) L (totalCallsValidity (Expr := Expr) (Val := Val) L) :=
  ⟨⟩

/-! ## Preserving fitting -/

section PreservesFits

omit [InvIn GF (Form S A)] in
/-- At a knowledge that fits at `Rank.succ r`, the total call claims frozen at it are at the rank
`Rank.succ r`, when the program parameters fit at a rank `s ≤ Rank.succ r`. -/
theorem totalCallsClaims_atRank {s : Ordinal.{0}} [ProgramRank B GF State Val s]
    [hs : RankLe s (Rank.succ r)] {G : Cl → iProp B GF} (hG : FitsAll (Rank.succ r) G) :
    (totalCallsClaims (Expr := Expr) (Val := Val) L G).AtRank (Rank.succ r) where
  toProgramRank := ProgramRank.mono ‹_› hs.le
  decBelow _ _ := haveI := L.stratified hG; (inferInstance : DecBelow (L.dec G) (Rank.succ r))
  fits_post _ _ _ _ := L.fits_eval hG _

/-- The validity of the total calls preserves fitting at `Rank.succ r`, for every injection. -/
theorem totalCallsValidity_preservesFits {s : Ordinal.{0}} [ProgramRank B GF State Val s]
    [RankLe s (Rank.succ r)] (ι : Local (totalCalls Expr Val) → Cl) :
    (totalCallsValidity (Expr := Expr) (Val := Val) L).PreservesFits ι := fun _ hG a =>
  (totalCallsClaims_atRank L hG).fits_tvalid (fun b => hG (ι b)) a

/-- The validity of the total calls preserves fitting with every injection: the fitting of the
validities of a sum of ask signatures with the total calls at one part is found from it. -/
instance totalCallsValidity_preservesFitsAll {s : Ordinal.{0}} [ProgramRank B GF State Val s]
    [RankLe s (Rank.succ r)] :
    (totalCallsValidity (Expr := Expr) (Val := Val) L).PreservesFitsAll :=
  ⟨totalCallsValidity_preservesFits L⟩

end PreservesFits

/-! ## The rules of installed total calls -/

section Installed
variable {L} (T : Theory L) [FragmentIn (totalCalls Expr Val) A]
  [TotalCalls (Expr := Expr) (Val := Val) T]

/-- A known total call claim gives its total weakest precondition at what is known, with its
postcondition read there: what is known is totally consistent, and a claim runs the claims of
smaller measures, by induction on the measure. -/
theorem Theory.known_total (a : Local (totalCalls Expr Val)) :
    T.known (Claim.inject a) ⊢
      T.twpAt T.known a.op.mask a.op.expr fun v => L.eval T.known (a.kids ⟨v⟩) :=
  Claims.TConsistent.total (A := totalCallsClaims L T.known)
    measureLt_wf
    (T.known_inject_elim (totalCallsValidity L)) a

variable {T} in
/-- A known total call claim of a family of codes gives its total weakest precondition at what is
known, with the meanings of the codes there. -/
theorem Theory.known_twp (E : NSet Name) (e : Expr) (n : Nat) (p : Val → Code L) :
    T.known (Claim.inject (Code.totalCallClaim E e n p)) ⊢
      T.twpAt T.known E e fun v => (p v).pred T.known :=
  (T.known_total (Code.totalCallClaim E e n p)).trans <|
    twp_mono fun v => (BiEntails.of_eq ((p v).read T.known)).1

/-- Introduction, with the measure: the total call claim of a family of codes of the measure `n`
is known if its total weakest precondition, with the meanings of the codes, holds at every
generated knowledge `G` at which the total call claims of `G` of smaller measures give theirs. -/
theorem Theory.known_of_twp {P : iProp B GF} {E : NSet Name} {e : Expr} {n : Nat}
    {p : Val → Code L}
    (h : ∀ G, T.Generated G →
      (∀ (E' : NSet Name) (e' : Expr) (m : Nat) (q : Val → Code L), m < n →
        G (Claim.inject (Code.totalCallClaim E' e' m q)) ⊢
          T.twpAt G E' e' fun v => (q v).pred G) →
      P ⊢ T.twpAt G E e fun v => (p v).pred G) :
    P ⊢ T.known (Claim.inject (Code.totalCallClaim E e n p)) :=
  T.known_inject_intro (totalCallsValidity L) fun G hG =>
    Claims.tvalid_intro fun hrun =>
      (h G hG fun E' e' m q hm => (hrun (Code.totalCallClaim E' e' m q) hm).trans
        (twp_mono fun v => (BiEntails.of_eq ((q v).read G)).1)).trans <|
      twp_mono fun v => (BiEntails.of_eq ((p v).read G)).2

end Installed

end TotalCalls

end Formula
end NoStepIndex

end
