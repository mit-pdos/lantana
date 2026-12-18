module

public import NoStepIndex.Model.Formula.Sum
public import NoStepIndex.Model.Formula.Code
public import NoStepIndex.ProgramLogic.Formula.WeakestPre
public import NoStepIndex.ProgramLogic.Knowledge.Positions

/-! # The weakest precondition as a library of claims

The claims about programs are one fragment of the asks (`calls`): a call claim is a triple, a mask,
an expression, a precondition and a postcondition (`tripleClaim`; of codes, `Code.tripleClaim`),
the form in which the rules for clients are stated; a mask is a set of names. The claim with no
precondition is the triple claim whose precondition is `True` (`Code.callClaim`), and every rule
has its form at it. The validity of the calls freezes the call claims at a knowledge `G`: they are
a family of claims of `ProgramLogic/Knowledge/Claims.lean` at `G` (`callsClaims`, by
`Level.claimsAt`) whose decoder, preconditions and postconditions are read at the whole of `G`,
and a call claim is valid at `G` when it is valid in that family under the bound of the level
(`callsValidity`, `Theory.valid_call`); it preserves fitting with every injection. Where the calls
are installed (`Calls`), a theory has a weakest precondition at a knowledge and at what is known:
the weakest precondition of its level (`Level.gwpAt`, `ProgramLogic/Formula/WeakestPre.lean`)
against the ambient call specification, with no hypothesis, at a mask (`Theory.wpAt`,
`Theory.wp`), and the plain weakest precondition of a call claim under its precondition
(`Theory.plainAt`, `Theory.plain`). Adequacy applies to it as it is, at the full mask `NSet.univ`
with no ambient call, and it holds under every larger bound (`pwp_mono_bound`,
`ProgramLogic/WeakestPre/Simulation.lean`). The call part of what is known is consistent for the
family frozen at it (`Theory.callsClaims_consistent`), so a known call runs from its precondition as
a plain weakest precondition against the ambient call specification alone (`Theory.known_plain`),
what is known closes its licence (`Theory.wp_close`), and no second knowledge is constructed. A
triple claim of codes is introduced by its weakest precondition under the meaning of its
precondition at every generated knowledge (`Theory.known_of_wp_triple`) and runs with the meanings
of the codes (`Theory.known_wp_triple`), as a total call claim does
(`ProgramLogic/Formula/TotalCalls.lean`).

A specification of a library below, by triples, is in the licence of a knowledge when each of its
calls is a run of a call claim of that knowledge whose token and precondition its precondition
gives (`triples_le_callsRelative`), and in the runs of the claims known in the theory
(`Theory.knownRuns`) when they are runs of known claims (`Theory.triples_le_knownRuns`). One rule
gives the validity at a generated knowledge from a weakest precondition under a bound and a decoder
that the level's extend, whose calls are calls of the ambient specification or runs of known
claims (`Theory.Generated.valid_of_fupdLe`); the introductions from another bound and decoder
(`Theory.known_of_fupdLe_triple`) and from runs of known claims of the same theory
(`Theory.known_of_knownRuns_triple`) are its cases. See `docs/two-foundations.md` §5.

## Main statements

`Theory.known_plain`, `Theory.known_wp_triple`, `Theory.known_consequence_triple`,
`Theory.Generated.valid_of_fupdLe`, `Theory.known_of_knownRuns_triple` -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Formula
open Iris Iris.BI Iris.ProofMode ORA Iris.Std.LawfulSet
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Ordinals (Ordinal)

/-! ## The fragment of the calls -/

/-- The operation of a call claim: a mask and an expression. It is in `Type 1`, so that the
fragment is in the signatures of the program logic, which are in the universe of the
propositions. -/
structure CallOp (Expr : Type) : Type 1 where
  /-- The mask, a set of names. -/
  mask : NSet Name
  /-- The expression. -/
  expr : Expr

/-- The fragment of the calls: an operation is a mask and an expression, and its children are the
precondition and the postcondition at each value (`CallPos`). -/
abbrev calls (Expr Val : Type) : Fragment.{1} :=
  ⟨CallOp Expr, fun _ _ => CallPos Val⟩

/-! ## Call claims -/

section CallClaims
variable {Expr Val : Type} {X Y : Type 1}

/-- The triple claim about `e` at the mask `E` with the precondition `P` and the postcondition
`Q`. -/
abbrev tripleClaim (E : NSet Name) (e : Expr) (P : Y) (Q : Val → Y) :
    Args (calls Expr Val) X Y :=
  ⟨⟨E, e⟩, fun | .pre => P | .post v => Q v⟩

/-- The mask of a call claim. -/
abbrev callMask (a : Args (calls Expr Val) X Y) : NSet Name :=
  a.op.mask

/-- The expression of a call claim. -/
abbrev callExpr (a : Args (calls Expr Val) X Y) : Expr :=
  a.op.expr

/-- The precondition of a call claim. -/
abbrev callPre (a : Args (calls Expr Val) X Y) : Y :=
  a.kids .pre

/-- The postcondition of a call claim at the value `v`. -/
abbrev callPost (a : Args (calls Expr Val) X Y) (v : Val) : Y :=
  a.kids (.post v)

end CallClaims

section Calls
variable {Expr Val : Type} {S A : Signature.{1}} {B : Type} [UCMRA B] {GF : Type 1 → Type 1}
  [∀ X, UCMRA (GF X)] {r : Ordinal.{0}}

/-! ## Codes -/

namespace Code
variable {L : Level S A B GF r}

/-- The triple claim about `e` at the mask `E` whose precondition is the code `p` and whose
postcondition is the family of codes `q`: the claim keeps the formulas, the codes their
meanings. -/
abbrev tripleClaim (E : NSet Name) (e : Expr) (p : Code L) (q : Val → Code L) :
    L.Local (calls Expr Val) :=
  Formula.tripleClaim E e p.form fun v => (q v).form

/-- The call claim about `e` at the mask `E` whose postcondition is the family of codes `p`: the
triple claim whose precondition is `True`. -/
abbrev callClaim (E : NSet Name) (e : Expr) (p : Val → Code L) : L.Local (calls Expr Val) :=
  tripleClaim E e (.native iprop(True) (fits_true r)) p

/-- The precondition of the triple claim of codes reads, at every knowledge, as the meaning of its
code. -/
theorem eval_callPre_tripleClaim (G : L.Know) (E : NSet Name) (e : Expr) (p : Code L)
    (q : Val → Code L) :
    L.eval G (callPre (tripleClaim E e p q)) = p.pred G :=
  p.read G

/-- The postcondition of the triple claim of codes reads, at every knowledge, as the meanings of
its codes. -/
theorem eval_callPost_tripleClaim (G : L.Know) (E : NSet Name) (e : Expr) (p : Code L)
    (q : Val → Code L) (v : Val) :
    L.eval G (callPost (tripleClaim E e p q) v) = (q v).pred G :=
  (q v).read G

/-- The precondition of the claim of a family of codes reads, at every knowledge, as `True`. -/
theorem eval_callPre_callClaim (G : L.Know) (E : NSet Name) (e : Expr) (p : Val → Code L) :
    L.eval G (callPre (callClaim E e p)) = iprop(True) :=
  (Code.native iprop(True) (fits_true r)).read G

/-- The postcondition of the claim of a family of codes reads, at every knowledge, as the
meanings of the codes. -/
theorem eval_callPost_callClaim (G : L.Know) (E : NSet Name) (e : Expr) (p : Val → Code L)
    (v : Val) :
    L.eval G (callPost (callClaim E e p) v) = (p v).pred G :=
  (p v).read G

variable [FragmentIn (calls Expr Val) A]

/-- The ask of the call claim `a`, whose meaning is the knowledge at its claim. -/
abbrev call (a : L.Local (calls Expr Val)) : Code L :=
  ofClaim (Claim.inject a)

end Code

/-! ## The family frozen at a knowledge, and the validity -/

variable {State Obs : Type _} [Language Expr State Obs Val] [ProgramG B GF State Val]
variable (L : Level S A B GF r)

/-- The call claims frozen at the knowledge `G`: the family of claims at `G` of their masks, their
expressions, their preconditions and their postconditions. -/
abbrev callsClaims (G : L.Know) : Claims B GF (Form S A) Expr Val (L.Local (calls Expr Val)) :=
  L.claimsAt G callMask callExpr callPre callPost

section Licence
variable [FragmentIn (calls Expr Val) A]

/-- The licence of the knowledge `G`: a run of a call claim, whose token is `G` at its claim. -/
abbrev callsLicence (G : L.Know) : CallSpec B GF Expr Val :=
  (callsClaims L G).licence fun a => G (Claim.inject a)

/-- The call specification relative to `G`: the licence of `G` joined with `J`. -/
abbrev callsRelative (J : CallSpec B GF Expr Val) (G : L.Know) : CallSpec B GF Expr Val :=
  callsLicence L G ∪ J

variable {L} {G : L.Know} {α : Type _} {P : α → iProp B GF} {e : α → Expr} {E : α → NSet Name}
  {Φ : α → Val → iProp B GF}

omit [ProgramG B GF State Val] in
/-- A call specification by triples whose call at `i` is a run of the call claim `ι i`, from the
token and the precondition read at `G` that its precondition gives (`hP`): of its expression, at a
mask that contains its mask, with a postcondition that its postcondition read at `G` gives. It is
in the family over the tokens of the runs of the call claims at `G`. -/
theorem triples_le_family_runOne {tok : L.Local (calls Expr Val) → iProp B GF}
    (ι : α → L.Local (calls Expr Val)) (hP : ∀ i, P i ⊢ tok (ι i) ∗ L.eval G (callPre (ι i)))
    (he : ∀ i, callExpr (ι i) = e i) (hE : ∀ i, callMask (ι i) ⊆ E i)
    (hΦ : ∀ i v, L.eval G (callPost (ι i) v) ⊢ Φ i v) :
    CallSpec.triples P e E Φ ≤
      CallSpec.family tok ((callsClaims L G).runOne fun a => G (Claim.inject a)) := by
  intro W E' e' Q
  rw [Claims.family_runOne_spec]
  iintro ⟨%i, HP, %h, HQ⟩
  obtain ⟨rfl, hE', hv⟩ := h
  iexists ι i
  ihave ⟨Htok, Hpre⟩ := hP i $$ HP
  iframe Htok Hpre
  isplitr
  · ipureintro
    exact ⟨he i, subset_trans (hE i) hE', hv⟩
  · iintro %v Hv
    iapply HQ
    iapply hΦ i v
    iexact Hv

omit [ProgramG B GF State Val] in
/-- A call specification by triples whose call at `i` is a run of the call claim `ι i` of `G`,
from the claim and its precondition read at `G` that its precondition gives, is in the call
specification relative to `G`: a specification of a library below holds with the claims of `G` as
the tokens, where a claim is introduced. -/
theorem triples_le_callsRelative {J : CallSpec B GF Expr Val} (ι : α → L.Local (calls Expr Val))
    (hP : ∀ i, P i ⊢ G (Claim.inject (ι i)) ∗ L.eval G (callPre (ι i)))
    (he : ∀ i, callExpr (ι i) = e i) (hE : ∀ i, callMask (ι i) ⊆ E i)
    (hΦ : ∀ i v, L.eval G (callPost (ι i) v) ⊢ Φ i v) :
    CallSpec.triples P e E Φ ≤ callsRelative L J G :=
  CallSpec.le_trans (triples_le_family_runOne (tok := fun a => G (Claim.inject a)) ι hP he hE hΦ)
    CallSpec.le_union_left

end Licence

variable [InvIn GF (Form S A)]

/-- The validity of the calls against the ambient call specification `J`: a call claim is valid
at `G` with the injection `ι` when it is valid in the family frozen at `G`, whose knowledge is
`G` at the injected claims, under the bound of the level. -/
def callsValidity (J : CallSpec B GF Expr Val) :
    Validity L (calls Expr Val) where
  valid ι G a := (callsClaims L G).valid L.bound J (fun b => G (ι b)) a

/-- The calls, a fragment of the ask signature, are installed in the theory `T` against the
ambient call specification `J`: the validity at their slot is `callsValidity L J`. The theory
determines the call specification and the types of the calls, so the rules find them from the
installation, and no instance gives the class from the membership of the validity: it would ask
`Language ?Expr State ?Obs Val` with the expressions unknown. A theory of a family of validities
installs the calls in one line, where instance search finds the rest:
`instance : Calls T J := ⟨inferInstance⟩`. -/
class Calls {L : Level S A B GF r} (T : Theory L) {Expr Val : outParam Type}
    {State Obs : outParam (Type _)} [Language Expr State Obs Val]
    [ProgramG B GF State Val]
    (J : outParam (CallSpec B GF Expr Val))
    [FragmentIn (calls Expr Val) A] : Prop where
  /-- The validity of the calls is installed in the theory. -/
  installed : ValidityIn T (callsValidity L J)

attribute [instance] Calls.installed

/-! ## Preserving fitting -/

section PreservesFits

/-- The validity of the calls preserves fitting at `Rank.succ r`, for every injection, against a
call specification that preserves fitting there. -/
theorem callsValidity_preservesFits {s : Ordinal.{0}} [ProgramRank B GF State Val s]
    [RankLe s (Rank.succ r)] (J : CallSpec B GF Expr Val)
    [J.PreservesFits (Rank.succ r)] (ι : L.Local (calls Expr Val) → L.Claim) :
    (callsValidity L J).PreservesFits ι := fun _ hG a =>
  (L.claimsAt_atRank hG).fits_valid (fun b => hG (ι b)) a

/-- The validity of the calls preserves fitting with every injection, against a call
specification that preserves fitting: the fitting of the validities of a sum of ask signatures with
the calls at one part is found from it. -/
instance callsValidity_preservesFitsAll {s : Ordinal.{0}} [ProgramRank B GF State Val s]
    [RankLe s (Rank.succ r)] (J : CallSpec B GF Expr Val) [J.PreservesFits (Rank.succ r)] :
    (callsValidity L J).PreservesFitsAll :=
  ⟨callsValidity_preservesFits L J⟩

end PreservesFits

/-! ## The weakest preconditions of a theory -/

section Wp
variable {L} (T : Theory L) {J : CallSpec B GF Expr Val}

/-- The weakest precondition of `T` at the knowledge `G`: that of the level, against the call
specification `J` of the installed calls, with no hypothesis, at the mask `E`. -/
abbrev Theory.wpAt [FragmentIn (calls Expr Val) A] [Calls T J] (G : L.Know)
    (E : NSet Name) (e : Expr) (Φ : Val → iProp B GF) : iProp B GF :=
  L.gwpAt G J ⊥ ⊥ E e Φ

/-- The weakest precondition of `T` at what is known. -/
abbrev Theory.wp [FragmentIn (calls Expr Val) A] [Calls T J] (E : NSet Name)
    (e : Expr) (Φ : Val → iProp B GF) : iProp B GF :=
  T.wpAt T.known E e Φ

/-- The plain weakest precondition of a call claim at the knowledge `G`, under its precondition,
with its precondition and its postcondition read at `G`. -/
abbrev Theory.plainAt [FragmentIn (calls Expr Val) A] [Calls T J] (G : L.Know)
    (a : L.Local (calls Expr Val)) : iProp B GF :=
  iprop(L.eval G (callPre a) -∗ T.wpAt G (callMask a) (callExpr a) fun v => L.eval G (callPost a v))

/-- The plain weakest precondition of a call claim at what is known. -/
abbrev Theory.plain [FragmentIn (calls Expr Val) A] [Calls T J]
    (a : L.Local (calls Expr Val)) : iProp B GF :=
  T.plainAt T.known a

variable [FragmentIn (calls Expr Val) A] [Calls T J]

/-- The plain weakest precondition at `G` of the triple claim of codes is the weakest precondition
under the meaning of the precondition, with the meanings of the postcondition. -/
theorem Theory.plainAt_tripleClaim (G : L.Know) (E : NSet Name) (e : Expr) (p : Code L)
    (q : Val → Code L) :
    T.plainAt G (Code.tripleClaim E e p q) =
      iprop(p.pred G -∗ T.wpAt G E e fun v => (q v).pred G) := by
  rw [Theory.plainAt, Code.eval_callPre_tripleClaim,
    ← funext (Code.eval_callPost_tripleClaim G E e p q)]

theorem Theory.plain_tripleClaim (E : NSet Name) (e : Expr) (p : Code L) (q : Val → Code L) :
    T.plain (Code.tripleClaim E e p q) =
      iprop(p.pred T.known -∗ T.wp E e fun v => (q v).pred T.known) :=
  T.plainAt_tripleClaim T.known E e p q

/-- The plain weakest precondition at `G` of the claim of a family of codes is the weakest
precondition with the meanings of the codes at `G` as its postcondition: under the precondition
`True` it is the weakest precondition, and two propositions that entail each other are equal. -/
theorem Theory.plainAt_callClaim (G : L.Know) (E : NSet Name) (e : Expr)
    (p : Val → Code L) :
    T.plainAt G (Code.callClaim E e p) = T.wpAt G E e fun v => (p v).pred G := by
  rw [Theory.plainAt_tripleClaim]
  exact BI.equiv_iff.2 ⟨sep_true_mpr.trans wand_elim_left, wand_intro sep_elim_left⟩

theorem Theory.plain_callClaim (E : NSet Name) (e : Expr) (p : Val → Code L) :
    T.plain (Code.callClaim E e p) = T.wp E e fun v => (p v).pred T.known :=
  T.plainAt_callClaim T.known E e p

end Wp

/-! ## The runs of the known call claims -/

section KnownRuns
variable {L} [FragmentIn (calls Expr Val) A]

/-- The runs of the call claims known in `T`, with their preconditions and postconditions read at
`G`: the token of a run is what is known of its claim. -/
abbrev Theory.knownRuns (T : Theory L) {J : CallSpec B GF Expr Val} [Calls T J]
    (G : L.Know) : CallSpec B GF Expr Val :=
  CallSpec.family (fun a => T.known (Claim.inject a))
    ((callsClaims L G).runOne fun a => G (Claim.inject a))

variable {T : Theory L} {J : CallSpec B GF Expr Val} [Calls T J] {G : L.Know}

/-- A known triple claim of codes, at a mask that contains its mask, with the meaning of its
precondition at `G`, answers a call of the runs of the known claims with every postcondition that
the meanings of its postcondition at `G` give. -/
theorem Theory.knownRuns_spec_of_known_triple {W : Conf B GF Expr Val → iProp B GF}
    {E E' : NSet Name} {e : Expr} {p : Code L} {q : Val → Code L} {Q : Val → iProp B GF} :
    T.known (Claim.inject (Code.tripleClaim E e p q)) ∗
        iprop(⌜E ⊆ E' ∧ toVal e = none⌝) ∗ p.pred G ∗ (∀ v, (q v).pred G -∗ Q v) ⊢
      (T.knownRuns G).spec W E' e Q := by
  rw [Claims.family_runOne_spec]
  iintro ⟨Hc, %h, Hp, HQ⟩
  iexists Code.tripleClaim E e p q
  iframe Hc
  isplitr
  · ipureintro; exact ⟨rfl, h⟩
  isplitl [Hp]
  · iapply (BiEntails.of_eq (Code.eval_callPre_tripleClaim G E e p q)).2 $$ Hp
  · iintro %v Hv
    iapply HQ
    iapply (BiEntails.of_eq (Code.eval_callPost_tripleClaim G E e p q v)).1 $$ Hv

/-- A known claim of a family of codes, at a mask that contains its mask, answers a call of the
runs of the known claims with every postcondition that the meanings of the codes at `G` give. -/
theorem Theory.knownRuns_spec_of_known {W : Conf B GF Expr Val → iProp B GF}
    {E E' : NSet Name} {e : Expr} {p : Val → Code L} {Q : Val → iProp B GF} :
    T.known (Claim.inject (Code.callClaim E e p)) ∗
        iprop(⌜E ⊆ E' ∧ toVal e = none⌝) ∗ (∀ v, (p v).pred G -∗ Q v) ⊢
      (T.knownRuns G).spec W E' e Q :=
  (sep_mono_right (sep_mono_right true_sep_mpr)).trans Theory.knownRuns_spec_of_known_triple

/-- A call specification by triples whose call at `i` is a run of the call claim `ι i` known in
`T`, from what is known of it and its precondition read at `G` that its precondition gives, is in
the runs of the known claims: a specification of a library below holds with what is known as the
tokens, where libraries of one theory are linked. -/
theorem Theory.triples_le_knownRuns {α : Type _} (ι : α → L.Local (calls Expr Val))
    {P : α → iProp B GF} {e : α → Expr} {E : α → NSet Name} {Φ : α → Val → iProp B GF}
    (hP : ∀ i, P i ⊢ T.known (Claim.inject (ι i)) ∗ L.eval G (callPre (ι i)))
    (he : ∀ i, callExpr (ι i) = e i) (hE : ∀ i, callMask (ι i) ⊆ E i)
    (hΦ : ∀ i v, L.eval G (callPost (ι i) v) ⊢ Φ i v) :
    CallSpec.triples P e E Φ ≤ T.knownRuns G :=
  triples_le_family_runOne (tok := fun a => T.known (Claim.inject a)) ι hP he hE hΦ

/-- At a generated knowledge, the runs of the known claims are runs of its licence: what is known
carries into it. -/
theorem Theory.Generated.knownRuns_le_callsLicence (hG : T.Generated G) :
    T.knownRuns G ≤ callsLicence L G :=
  CallSpec.family_mono fun a => hG.known_le (Claim.inject a)

end KnownRuns

/-! ## The rules of installed calls -/

section Installed
variable {L} (T : Theory L) {J : CallSpec B GF Expr Val} [FragmentIn (calls Expr Val) A] [Calls T J]

/-- The dispatch law of the calls: at the claim of a local call claim, the validity of the theory
is the validity in the family frozen at `G`, whose knowledge is `G` at the claims of the local call
claims. -/
theorem Theory.valid_call (G : L.Know) (a : L.Local (calls Expr Val)) :
    T.valid G (Claim.inject a) =
      (callsClaims L G).valid L.bound J (fun b => G (Claim.inject b)) a :=
  T.valid_inject (callsValidity L J) G a

/-- The call part of what is known is consistent for the family frozen at what is known. -/
theorem Theory.callsClaims_consistent :
    (callsClaims L T.known).Consistent L.bound J fun a => T.known (Claim.inject a) :=
  T.known_inject_elim (callsValidity L J)

/-- A known call claim runs: it gives its plain weakest precondition at what is known, under its
precondition, against `J` alone. -/
theorem Theory.known_plain (a : L.Local (calls Expr Val)) :
    T.known (Claim.inject a) ⊢ T.plain a :=
  (T.callsClaims_consistent).plain a

/-- A known call claim runs from a precondition and to a postcondition given by equations. -/
theorem Theory.known_plain_of_eq {a : L.Local (calls Expr Val)} {P : iProp B GF}
    {Φ : Val → iProp B GF} (hpre : L.eval T.known (callPre a) = P)
    (hpost : ∀ v, L.eval T.known (callPost a v) = Φ v) :
    T.known (Claim.inject a) ⊢ P -∗ T.wp (callMask a) (callExpr a) Φ := by
  obtain rfl := hpre
  obtain rfl : (fun v => L.eval T.known (callPost a v)) = Φ := funext hpost
  exact T.known_plain a

variable {T} in
/-- The triple claim of codes runs from the meaning of its precondition, with the postcondition
that the codes mean at what is known. -/
theorem Theory.known_wp_triple (E : NSet Name) (e : Expr) (p : Code L) (q : Val → Code L) :
    T.known (Claim.inject (Code.tripleClaim E e p q)) ⊢
      p.pred T.known -∗ T.wp E e fun v => (q v).pred T.known :=
  T.known_plain_of_eq (Code.eval_callPre_tripleClaim T.known E e p q)
    (Code.eval_callPost_tripleClaim T.known E e p q)

variable {T} in
/-- The claim of a family of codes runs with the postcondition that the codes mean at what is
known. -/
theorem Theory.known_wp (E : NSet Name) (e : Expr) (p : Val → Code L) :
    T.known (Claim.inject (Code.callClaim E e p)) ⊢
      T.wp E e fun v => (p v).pred T.known :=
  sep_true_mpr.trans (wand_elim (Theory.known_wp_triple E e _ p))

variable {T} in
/-- The triple claim of codes runs from the meaning of its precondition with every postcondition
that the meanings of its postcondition at what is known give. -/
theorem Theory.known_wp_wand_triple {E : NSet Name} {e : Expr} {p : Code L} {q : Val → Code L}
    {Φ : Val → iProp B GF} :
    T.known (Claim.inject (Code.tripleClaim E e p q)) ∗ p.pred T.known ∗
        (∀ v, (q v).pred T.known -∗ Φ v) ⊢
      T.wp E e Φ :=
  sep_assoc.2.trans <| (sep_mono_left (wand_elim (Theory.known_wp_triple E e p q))).trans pwp_wand

variable {T} in
/-- The claim of a family of codes runs with every postcondition that the meanings of the codes
at what is known give. -/
theorem Theory.known_wp_wand {E : NSet Name} {e : Expr} {p : Val → Code L}
    {Φ : Val → iProp B GF} :
    T.known (Claim.inject (Code.callClaim E e p)) ∗ (∀ v, (p v).pred T.known -∗ Φ v) ⊢
      T.wp E e Φ :=
  (sep_mono_right true_sep_mpr).trans Theory.known_wp_wand_triple

/-- What is known closes its licence: a weakest precondition at what is known, relative to what is
known, is one against `J` alone. -/
theorem Theory.wp_close {E : NSet Name} {e : Expr} {Φ : Val → iProp B GF} :
    L.gwpAt T.known (callsRelative L J T.known) ⊥ ⊥ E e Φ ⊢ T.wp E e Φ :=
  T.callsClaims_consistent.pwp_close

section Intro
variable {G : L.Know} {E : NSet Name} {e : Expr} {p : Code L} {q : Val → Code L}

/-- A plain weakest precondition at `G` of the triple claim of codes, under the meaning of its
precondition, is valid at `G`. -/
theorem Theory.valid_of_wp_triple :
    (p.pred G -∗ T.wpAt G E e fun v => (q v).pred G) ⊢
      T.valid G (Claim.inject (Code.tripleClaim E e p q)) := by
  rw [T.valid_call, ← Code.eval_callPre_tripleClaim G E e p q,
    ← funext (Code.eval_callPost_tripleClaim G E e p q)]
  exact Claims.valid_of_plain (A := callsClaims L G) (c := Code.tripleClaim E e p q)

/-- A plain weakest precondition at `G` of the claim of a family of codes is valid at `G`. -/
theorem Theory.valid_of_wp {p : Val → Code L} :
    T.wpAt G E e (fun v => (p v).pred G) ⊢ T.valid G (Claim.inject (Code.callClaim E e p)) :=
  (wand_intro sep_elim_left).trans T.valid_of_wp_triple

/-- Validity by a pure step of the program into the weakest precondition relative to `G`, under
the meaning of the precondition. -/
theorem Theory.valid_of_pure_step_triple [Inhabited State] {e' : Expr} (hstep : e -ᵖ-> e') :
    (p.pred G -∗ L.gwpAt G (callsRelative L J G) ⊥ ⊥ E e' fun v => (q v).pred G) ⊢
      T.valid G (Claim.inject (Code.tripleClaim E e p q)) := by
  rw [T.valid_call, ← Code.eval_callPre_tripleClaim G E e p q,
    ← funext (Code.eval_callPost_tripleClaim G E e p q)]
  exact Claims.valid_of_pure_step (A := callsClaims L G) (c := Code.tripleClaim E e p q) hstep

/-- Validity by a pure step of the program into the weakest precondition relative to `G`. -/
theorem Theory.valid_of_pure_step [Inhabited State] {p : Val → Code L} {e' : Expr}
    (hstep : e -ᵖ-> e') :
    L.gwpAt G (callsRelative L J G) ⊥ ⊥ E e' (fun v => (p v).pred G) ⊢
      T.valid G (Claim.inject (Code.callClaim E e p)) :=
  (wand_intro sep_elim_left).trans (T.valid_of_pure_step_triple hstep)

/-- Introduction: the triple claim of codes is known if, at every generated knowledge, its plain
weakest precondition holds under the meaning of its precondition. -/
theorem Theory.known_of_wp_triple {P : iProp B GF}
    (h : ∀ G, T.Generated G → P ⊢ p.pred G -∗ T.wpAt G E e fun v => (q v).pred G) :
    P ⊢ T.known (Claim.inject (Code.tripleClaim E e p q)) :=
  T.known_intro fun G hG => (h G hG).trans T.valid_of_wp_triple

/-- Introduction: the claim of a family of codes whose plain weakest precondition holds at every
generated knowledge is known. -/
theorem Theory.known_of_wp {p : Val → Code L} {P : iProp B GF}
    (h : ∀ G, T.Generated G → P ⊢ T.wpAt G E e fun v => (p v).pred G) :
    P ⊢ T.known (Claim.inject (Code.callClaim E e p)) :=
  T.known_of_wp_triple fun G hG => wand_intro (sep_elim_left.trans (h G hG))

/-- Introduction by a pure step: at every generated knowledge `G`, under the meaning of the
precondition, the reduct runs relative to `G`. -/
theorem Theory.known_intro_pure_step_triple [Inhabited State] {P : iProp B GF} {e' : Expr}
    (hstep : e -ᵖ-> e')
    (h : ∀ G, T.Generated G →
      P ⊢ p.pred G -∗ L.gwpAt G (callsRelative L J G) ⊥ ⊥ E e' fun v => (q v).pred G) :
    P ⊢ T.known (Claim.inject (Code.tripleClaim E e p q)) :=
  T.known_intro fun G hG => (h G hG).trans (T.valid_of_pure_step_triple hstep)

theorem Theory.known_intro_pure_step [Inhabited State] {p : Val → Code L} {P : iProp B GF}
    {e' : Expr} (hstep : e -ᵖ-> e')
    (h : ∀ G, T.Generated G →
      P ⊢ L.gwpAt G (callsRelative L J G) ⊥ ⊥ E e' fun v => (p v).pred G) :
    P ⊢ T.known (Claim.inject (Code.callClaim E e p)) :=
  T.known_intro_pure_step_triple hstep fun G hG => wand_intro (sep_elim_left.trans (h G hG))

/-- Introduction with the recursive hypothesis, by a pure step: at every generated knowledge `G`
that `P` gives the claim at, under the meaning of the precondition, the reduct runs relative to
`G`. -/
theorem Theory.known_cofix_pure_step_triple [Inhabited State] {P : iProp B GF} {e' : Expr}
    (hstep : e -ᵖ-> e')
    (h : ∀ G, T.Generated G → (P ⊢ G (Claim.inject (Code.tripleClaim E e p q))) →
      P ⊢ p.pred G -∗ L.gwpAt G (callsRelative L J G) ⊥ ⊥ E e' fun v => (q v).pred G) :
    P ⊢ T.known (Claim.inject (Code.tripleClaim E e p q)) :=
  T.known_cofix fun G hG hP => (h G hG hP).trans (T.valid_of_pure_step_triple hstep)

/-- Introduction with the recursive hypothesis, by a pure step: at every generated knowledge `G`
that `P` gives the claim at, the reduct runs relative to `G`. -/
theorem Theory.known_cofix_pure_step [Inhabited State] {p : Val → Code L} {P : iProp B GF}
    {e' : Expr} (hstep : e -ᵖ-> e')
    (h : ∀ G, T.Generated G → (P ⊢ G (Claim.inject (Code.callClaim E e p))) →
      P ⊢ L.gwpAt G (callsRelative L J G) ⊥ ⊥ E e' fun v => (p v).pred G) :
    P ⊢ T.known (Claim.inject (Code.callClaim E e p)) :=
  T.known_cofix_pure_step_triple hstep fun G hG hP => wand_intro (sep_elim_left.trans (h G hG hP))

variable {T} in
/-- Validity at a generated knowledge `G` from a weakest precondition under the bound `β₀` at the
decoder `d`, whose masked updates those under the bound of the level at the decoder at `G` include
(`hw`), under the precondition read at `G`, at a smaller mask and a stronger postcondition, whose
calls are calls of `J` or runs of claims known in `T` (`hJ`). What is known is valid at `G`, so a
run of a known claim in the first step is the step of its validity, the guard, and later runs are
runs of the licence of `G`. A run of a claim of `G` itself is not among them: with it the rule is
unsound (`Examples/ProgramLogic/Knowledge/UnguardedImport.lean`). -/
theorem Theory.Generated.valid_of_fupdLe {G : L.Know} (hG : T.Generated G)
    {β₀ : Bound Ordinal.{0}} {d : Label Ordinal.{0} B GF (Form S A) → iProp B GF}
    {J₀ : CallSpec B GF Expr Val} {E₀ : NSet Name} {a : L.Local (calls Expr Val)}
    {Φ : Val → iProp B GF} (hw : FUpdLe β₀ d L.bound (L.dec G)) (hJ : J₀ ≤ T.knownRuns G ∪ J)
    (hE : E₀ ⊆ callMask a) (hpost : ∀ v, Φ v ⊢ L.eval G (callPost a v)) :
    (L.eval G (callPre a) -∗ pwp β₀ d J₀ ⊥ E₀ (callExpr a) Φ) ⊢ T.valid G (Claim.inject a) := by
  rw [T.valid_call]
  exact (wand_mono_right pwp_unfold.1).trans <| (callsClaims L G).valid_of_fupdLe (c := a) hw
    (CallSpec.le_trans hJ <| CallSpec.union_le (CallSpec.le_trans
      (CallSpec.family_mono (hG.known_inject_le_valid (callsValidity L J)))
      CallSpec.le_union_left) CallSpec.le_union_right)
    (CallSpec.le_trans hJ <| CallSpec.union_le
      (CallSpec.le_trans hG.knownRuns_le_callsLicence CallSpec.le_union_left)
      CallSpec.le_union_right)
    hE hpost

/-- Introduction from another bound and decoder: a weakest precondition under `β₀` at `d`, under
the precondition `P₀`, gives the known triple claim of codes if the masked updates under the bound
of the level at the decoder at every generated knowledge include those under `β₀` at `d`, at a
smaller mask, a weaker precondition and a stronger postcondition. -/
theorem Theory.known_of_fupdLe_triple {β₀ : Bound Ordinal.{0}} {E₀ : NSet Name}
    {d : Label Ordinal.{0} B GF (Form S A) → iProp B GF} {P₀ : iProp B GF}
    {Φ : Val → iProp B GF}
    (hw : ∀ G, T.Generated G → FUpdLe β₀ d L.bound (L.dec G)) (hE : E₀ ⊆ E)
    (hpre : ∀ G, T.Generated G → p.pred G ⊢ P₀)
    (hpost : ∀ G, T.Generated G → ∀ v, Φ v ⊢ (q v).pred G) :
    (P₀ -∗ pwp β₀ d J ⊥ E₀ e Φ) ⊢ T.known (Claim.inject (Code.tripleClaim E e p q)) :=
  T.known_intro fun G hG => (wand_mono_left <| (BiEntails.of_eq
      (Code.eval_callPre_tripleClaim G E e p q)).1.trans (hpre G hG)).trans <|
    hG.valid_of_fupdLe (hw G hG) CallSpec.le_union_right hE fun v =>
      (hpost G hG v).trans (BiEntails.of_eq (Code.eval_callPost_tripleClaim G E e p q v)).2

/-- Introduction from another bound and decoder: a weakest precondition under `β₀` at `d` gives
the known claim if the masked updates under the bound of the level at the decoder at every
generated knowledge include those under `β₀` at `d`, at a smaller mask and a stronger
postcondition. -/
theorem Theory.known_of_fupdLe {p : Val → Code L} {β₀ : Bound Ordinal.{0}} {E₀ : NSet Name}
    {d : Label Ordinal.{0} B GF (Form S A) → iProp B GF} {Φ : Val → iProp B GF}
    (hw : ∀ G, T.Generated G → FUpdLe β₀ d L.bound (L.dec G)) (hE : E₀ ⊆ E)
    (hpost : ∀ G, T.Generated G → ∀ v, Φ v ⊢ (p v).pred G) :
    pwp β₀ d J ⊥ E₀ e Φ ⊢ T.known (Claim.inject (Code.callClaim E e p)) :=
  (wand_intro sep_elim_left).trans <|
    T.known_of_fupdLe_triple (P₀ := iprop(True)) hw hE (fun _ _ => .rfl) hpost

/-- Introduction from runs of known claims: the triple claim of codes is known if, at every
generated knowledge `G`, under the meaning of its precondition, its expression runs, under the
bound of the level at the decoder at `G`, against `J` and the runs of the claims known in `T`, with
the meanings of the postcondition at `G`. It links the libraries of one theory: a program that
calls known claims of the theory, a library below specified by triples among them
(`Theory.triples_le_knownRuns`), gives a known claim (`Claims.known_le_known` at one decoder and
one bound). -/
theorem Theory.known_of_knownRuns_triple {P : iProp B GF}
    (h : ∀ G, T.Generated G →
      P ⊢ p.pred G -∗ L.gwpAt G (T.knownRuns G ∪ J) ⊥ ⊥ E e fun v => (q v).pred G) :
    P ⊢ T.known (Claim.inject (Code.tripleClaim E e p q)) :=
  T.known_intro fun G hG => (h G hG).trans <|
    (wand_mono_left (BiEntails.of_eq (Code.eval_callPre_tripleClaim G E e p q)).1).trans <|
      hG.valid_of_fupdLe (FUpdLe.refl _ _) (CallSpec.le_refl _) subset_refl fun v =>
        (BiEntails.of_eq (Code.eval_callPost_tripleClaim G E e p q v)).2

/-- Introduction from runs of known claims: the claim of a family of codes is known if, at every
generated knowledge `G`, its expression runs, under the bound of the level at the decoder at `G`,
against `J` and the runs of the claims known in `T`, with the meanings of the codes at `G`. -/
theorem Theory.known_of_knownRuns {p : Val → Code L} {P : iProp B GF}
    (h : ∀ G, T.Generated G → P ⊢ L.gwpAt G (T.knownRuns G ∪ J) ⊥ ⊥ E e fun v => (p v).pred G) :
    P ⊢ T.known (Claim.inject (Code.callClaim E e p)) :=
  T.known_of_knownRuns_triple fun G hG => wand_intro (sep_elim_left.trans (h G hG))

end Intro

/-! ### Consequence -/

include J in
/-- Consequence: a known triple claim of `p` and `q` and a resource `R` give the known triple claim
of `p'` and `q'` about the same expression at a larger mask, if at every generated knowledge `R`
and the meaning of `p'` give, after a masked update at the larger mask, the meaning of `p` and a
wand from the meanings of `q` to those of `q'` after a masked update at the mask of the claim of
`p`: the precondition is strengthened and the postcondition weakened. -/
theorem Theory.known_consequence_triple {E E' : NSet Name} {e : Expr} {p p' : Code L}
    {q q' : Val → Code L} {R : iProp B GF} (hE : E ⊆ E')
    (h : ∀ G, T.Generated G → R ∗ p'.pred G ⊢ L.fupdAt G E' E'
      iprop(p.pred G ∗ ∀ v, (q v).pred G -∗ L.fupdAt G E E ((q' v).pred G))) :
    R ∗ T.known (Claim.inject (Code.tripleClaim E e p q)) ⊢
      T.known (Claim.inject (Code.tripleClaim E' e p' q')) := by
  refine T.known_inject_intro (callsValidity L J) fun G hG =>
    (sep_mono_right (hG.known_inject_le_valid (callsValidity L J) _)).trans ?_
  have hpre : R ∗ L.eval G (callPre (Code.tripleClaim E' e p' q')) ⊢
      L.fupdAt G E' E' iprop(L.eval G (callPre (Code.tripleClaim E e p q)) ∗
        ∀ v, L.eval G (callPost (Code.tripleClaim E e p q) v) -∗
          L.fupdAt G E E (L.eval G (callPost (Code.tripleClaim E' e p' q') v))) := by
    simp only [Code.eval_callPre_tripleClaim, Code.eval_callPost_tripleClaim]
    exact h G hG
  exact Claims.valid_consequence (A := callsClaims L G) (c := Code.tripleClaim E e p q)
    (c' := Code.tripleClaim E' e p' q') rfl hE hpre

include J in
/-- Consequence: a known claim of `p` and a resource `R` give the known claim of `q` about the
same expression at a larger mask, if at every generated knowledge `R` and the meanings of `p` give
those of `q` after a masked update at the mask of the claim of `p`. -/
theorem Theory.known_consequence {E E' : NSet Name} {e : Expr} {p q : Val → Code L}
    {R : iProp B GF} (hE : E ⊆ E')
    (h : ∀ G, T.Generated G → ∀ v,
      R ∗ (p v).pred G ⊢ L.fupdAt G E E ((q v).pred G)) :
    R ∗ T.known (Claim.inject (Code.callClaim E e p)) ⊢
      T.known (Claim.inject (Code.callClaim E' e q)) :=
  T.known_consequence_triple hE fun G hG => sep_elim_left.trans <| fupd_intro.trans <|
    fupd_mono <| true_sep_mpr.trans <| sep_mono_right <|
      forall_intro fun v => wand_intro (h G hG v)

/-- A known triple claim of codes runs, from the meaning of its precondition at what is known,
under every bound `β'` at every decoder `d'` whose masked updates include those under the bound of
the level at the decoder at what is known, against every call specification that contains `J`, at
all hypotheses, with no licence. -/
theorem Theory.known_gwp_fupdLe_triple {β' : Bound Ordinal.{0}}
    {d' : Label Ordinal.{0} B GF (Form S A) → iProp B GF}
    {J' : CallSpec B GF Expr Val}
    {X Y : Conf B GF Expr Val → iProp B GF} {E : NSet Name} {e : Expr}
    {p : Code L} {q : Val → Code L} {E' : NSet Name} {Φ : Val → iProp B GF}
    (hw : FUpdLe L.bound (L.dec T.known) β' d') (hJ : J ≤ J') (hE : E ⊆ E') :
    T.known (Claim.inject (Code.tripleClaim E e p q)) ∗ p.pred T.known ∗
        (∀ v, (q v).pred T.known -∗ Φ v) ⊢
      gwp β' d' J' X Y E' e Φ :=
  sep_assoc.2.trans <| (sep_mono_left (wand_elim (Theory.known_wp_triple E e p q))).trans <|
    (pwp_wand_fupdLe (g := Y) hw hJ hE).trans gwp_of_pwp

/-- A known claim of a family of codes runs under every bound `β'` at every decoder `d'` whose
masked updates include those under the bound of the level at the decoder at what is known,
against every call specification that contains `J`, at all hypotheses, with no licence. -/
theorem Theory.known_gwp_fupdLe {β' : Bound Ordinal.{0}}
    {d' : Label Ordinal.{0} B GF (Form S A) → iProp B GF}
    {J' : CallSpec B GF Expr Val}
    {X Y : Conf B GF Expr Val → iProp B GF} {E : NSet Name} {e : Expr}
    {p : Val → Code L} {E' : NSet Name} {Φ : Val → iProp B GF}
    (hw : FUpdLe L.bound (L.dec T.known) β' d') (hJ : J ≤ J') (hE : E ⊆ E') :
    T.known (Claim.inject (Code.callClaim E e p)) ∗ (∀ v, (p v).pred T.known -∗ Φ v) ⊢
      gwp β' d' J' X Y E' e Φ :=
  (sep_mono_right true_sep_mpr).trans (T.known_gwp_fupdLe_triple hw hJ hE)

theorem Theory.mixed_elim {c : L.Claim} {a : L.Local (calls Expr Val)} {Q : iProp B GF}
    (h : Q ⊢ T.known c) :
    (T.known c -∗ T.known (Claim.inject a)) ⊢ (Q -∗ T.plain a) :=
  (wand_mono_left h).trans (wand_mono_right (T.known_plain a))

end Installed

/-! ## The relative licence at a knowledge -/

section Run
variable {L} [FragmentIn (calls Expr Val) A] {G : L.Know} {J' : CallSpec B GF Expr Val}
  {X Y : Conf B GF Expr Val → iProp B GF} {E : NSet Name} {e : Expr} {E' : NSet Name}

/-- Running the triple claim of codes, from its token and the meaning of its precondition, against
a call specification `J'` that contains the licence of `G`, at all hypotheses. -/
theorem gwp_run_triple {p : Code L} {q : Val → Code L} {Φ : Val → iProp B GF}
    (hJ : callsLicence L G ≤ J') (hE : E ⊆ E') (hv : toVal e = none) :
    G (Claim.inject (Code.tripleClaim E e p q)) ∗ p.pred G ∗ (∀ v, (q v).pred G -∗ Φ v) ⊢
      L.gwpAt G J' X Y E' e Φ :=
  (sep_mono_right (sep_mono
    (BiEntails.of_eq (Code.eval_callPre_tripleClaim G E e p q)).2
    (forall_mono fun v => wand_mono_left
      (BiEntails.of_eq (Code.eval_callPost_tripleClaim G E e p q v)).1))).trans
    ((callsClaims L G).gwp_run (c := Code.tripleClaim E e p q) hJ hE hv)

/-- Running the claim of a family of codes, against a call specification `J'` that contains the
licence of `G`, at all hypotheses. -/
theorem gwp_run {p : Val → Code L} {Φ : Val → iProp B GF} (hJ : callsLicence L G ≤ J')
    (hE : E ⊆ E') (hv : toVal e = none) :
    G (Claim.inject (Code.callClaim E e p)) ∗ (∀ v, (p v).pred G -∗ Φ v) ⊢
      L.gwpAt G J' X Y E' e Φ :=
  (sep_mono_right true_sep_mpr).trans (gwp_run_triple hJ hE hv)

theorem gwp_run_post_triple {p : Code L} {q : Val → Code L} (hJ : callsLicence L G ≤ J')
    (hE : E ⊆ E') (hv : toVal e = none) :
    G (Claim.inject (Code.tripleClaim E e p q)) ∗ p.pred G ⊢
      L.gwpAt G J' X Y E' e fun v => (q v).pred G :=
  (sep_mono_right (sep_emp.2.trans (sep_mono_right
    (forall_intro fun _ => wand_intro emp_sep.1)))).trans (gwp_run_triple hJ hE hv)

theorem gwp_run_post {p : Val → Code L} (hJ : callsLicence L G ≤ J') (hE : E ⊆ E')
    (hv : toVal e = none) :
    G (Claim.inject (Code.callClaim E e p)) ⊢
      L.gwpAt G J' X Y E' e fun v => (p v).pred G :=
  sep_true_mpr.trans (gwp_run_post_triple hJ hE hv)

/-- Relative to `G`, a claim of `G` about an expression that is not a value gives, under the
meaning of its precondition, its own weakest precondition by running itself: the reason for the
guard of validity. -/
theorem pwp_of_tripleClaim {J : CallSpec B GF Expr Val} {p : Code L} {q : Val → Code L}
    (hv : toVal e = none) :
    G (Claim.inject (Code.tripleClaim E e p q)) ⊢
      p.pred G -∗ L.gwpAt G (callsRelative L J G) ⊥ ⊥ E e fun v => (q v).pred G :=
  wand_intro (gwp_run_post_triple CallSpec.le_union_left subset_refl hv)

/-- Relative to `G`, a claim of `G` about an expression that is not a value gives its own weakest
precondition by running itself. -/
theorem pwp_of_callClaim {J : CallSpec B GF Expr Val} {p : Val → Code L} (hv : toVal e = none) :
    G (Claim.inject (Code.callClaim E e p)) ⊢
      L.gwpAt G (callsRelative L J G) ⊥ ⊥ E e fun v => (p v).pred G :=
  gwp_run_post CallSpec.le_union_left subset_refl hv

theorem pwp_of_tripleClaim_wand {J : CallSpec B GF Expr Val} {p : Code L} {q : Val → Code L}
    {Φ : Val → iProp B GF} (hE : E ⊆ E') (hv : toVal e = none) :
    G (Claim.inject (Code.tripleClaim E e p q)) ∗ p.pred G ∗ (∀ v, (q v).pred G -∗ Φ v) ⊢
      L.gwpAt G (callsRelative L J G) ⊥ Y E' e Φ :=
  gwp_run_triple CallSpec.le_union_left hE hv

theorem pwp_of_callClaim_wand {J : CallSpec B GF Expr Val} {p : Val → Code L}
    {Φ : Val → iProp B GF} (hE : E ⊆ E') (hv : toVal e = none) :
    G (Claim.inject (Code.callClaim E e p)) ∗ (∀ v, (p v).pred G -∗ Φ v) ⊢
      L.gwpAt G (callsRelative L J G) ⊥ Y E' e Φ :=
  gwp_run CallSpec.le_union_left hE hv

end Run

end Calls

end Formula
end NoStepIndex

end
