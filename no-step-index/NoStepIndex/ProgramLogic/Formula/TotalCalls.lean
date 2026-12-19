module

public import NoStepIndex.Model.Formula.Sum
public import NoStepIndex.Model.Formula.Code
public import NoStepIndex.ProgramLogic.Formula.WeakestPre

/-! # Total call claims

The claims of total correctness about programs, a library of claims beside the calls with the same
shape (`totalCalls`), whose operation also carries a measure, a natural number. A total call claim
is valid at `G` when it gives its total weakest precondition at `G` if the claims of `G` of smaller
measures give theirs (`totalCallsValidity`): a total weakest precondition runs no claim of its own
measure, so the measure takes the place of the guard of the calls. A known total call claim gives
its total weakest precondition at what is known, by induction on the measure (`Theory.known_total`),
and one is introduced with its measure (`Theory.known_of_twp_triple`). See
`docs/total-correctness-calls.md`. -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Formula
open Iris Iris.BI
open Iris.ProgramLogic Iris.ProgramLogic.Language
open Ordinals (Ordinal)

/-! ## The fragment of the total calls -/

/-- The operation of a total call claim: a mask, an expression and a measure. In `Type 1`, as
`CallOp`. -/
structure TotalCallOp (Expr : Type) : Type 1 where
  /-- The mask. -/
  mask : NSet Name
  /-- The expression. -/
  expr : Expr
  /-- The measure: a total call claim runs the total call claims of smaller measures. -/
  measure : Nat

/-- The fragment of the total calls: an operation's children are the precondition and the
postcondition at each value. -/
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

theorem eval_totalCallPre_totalTripleClaim (G : L.Know) (E : NSet Name) (e : Expr) (n : Nat)
    (p : Code L) (q : Val → Code L) :
    L.eval G (totalCallPre (totalTripleClaim E e n p q)) = p.pred G :=
  p.read G

theorem eval_totalCallPost_totalTripleClaim (G : L.Know) (E : NSet Name) (e : Expr) (n : Nat)
    (p : Code L) (q : Val → Code L) (v : Val) :
    L.eval G (totalCallPost (totalTripleClaim E e n p q) v) = (q v).pred G :=
  (q v).read G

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

/-- The total call claims frozen at the knowledge `G`, as a family of claims. -/
abbrev totalCallsClaims (G : L.Know) :
    Claims B GF (Form S A) Expr Val (L.Local (totalCalls Expr Val)) :=
  L.claimsAt G totalCallMask totalCallExpr totalCallPre totalCallPost

variable [InvIn GF (Form S A)]

variable (Expr Val) in
/-- The validity of the total calls: a total call claim is valid at `G` when it is totally valid,
for the order of the measures under the bound of the level, in the family frozen at `G`. -/
def totalCallsValidity : Validity L (totalCalls Expr Val) where
  valid ι G a := (totalCallsClaims L G).tvalid TotalCallsLt L.bound (fun b => G (ι b)) a

/-- The total calls of the expressions `Expr` are installed in the theory `T`. The expressions are
given and the language determines the rest; no instance gives the class from the membership of the
validity, as it would ask `Language ?Expr State ?Obs Val`. A theory installs the total calls by
`instance : TotalCalls T Expr := ⟨inferInstance⟩`. -/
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

theorem totalCallsValidity_preservesFits {s : Ordinal.{0}} [ProgramRank B GF State Val s]
    [RankLe s (Rank.succ r)] (ι : L.Local (totalCalls Expr Val) → L.Claim) :
    (totalCallsValidity Expr Val L).PreservesFits ι := fun _ hG a =>
  (L.claimsAt_atRank hG).fits_tvalid (fun b => hG (ι b)) a

/-- An instance, so that the fitting of the validities of a sum of ask signatures with the total
calls at one part is found. -/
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
precondition. -/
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

theorem Theory.totalCallsClaims_consistent :
    (totalCallsClaims L T.known).TConsistent TotalCallsLt L.bound
      fun a : L.Local (totalCalls Expr Val) => T.known (Claim.inject a) :=
  T.known_inject_elim (totalCallsValidity Expr Val L)

theorem Theory.known_total (a : L.Local (totalCalls Expr Val)) :
    T.known (Claim.inject a) ⊢ T.total a :=
  T.totalCallsClaims_consistent.total totalCallsLt_wf a

variable {T} in
theorem Theory.known_twp_triple (E : NSet Name) (e : Expr) (n : Nat) (p : Code L)
    (q : Val → Code L) :
    T.known (Claim.inject (Code.totalTripleClaim E e n p q)) ⊢
      p.pred T.known -∗ T.twp E e fun v => (q v).pred T.known :=
  (T.known_total (Code.totalTripleClaim E e n p q)).trans <| wand_mono
    (BiEntails.of_eq (Code.eval_totalCallPre_totalTripleClaim T.known E e n p q)).2
    (twp_mono fun v =>
      (BiEntails.of_eq (Code.eval_totalCallPost_totalTripleClaim T.known E e n p q v)).1)

variable {T} in
theorem Theory.known_twp (E : NSet Name) (e : Expr) (n : Nat) (p : Val → Code L) :
    T.known (Claim.inject (Code.totalCallClaim E e n p)) ⊢
      T.twp E e fun v => (p v).pred T.known :=
  sep_true_mpr.trans (wand_elim (Theory.known_twp_triple E e n _ p))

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
