module

public import NoStepIndex.Model.Formula.Sum
public import NoStepIndex.Model.Formula.Code
public import NoStepIndex.ProgramLogic.Formula.WeakestPre
public import NoStepIndex.ProgramLogic.Knowledge.Positions

/-! # The weakest precondition as a library of claims

The claims about programs as one fragment of the asks (`calls`), so that a stored contract may
mention them: a call claim is a triple, a mask, an expression, a precondition and a postcondition
(`tripleClaim`; of codes `Code.tripleClaim`, and with the precondition `True` `Code.callClaim`). Its
validity freezes the call claims at a knowledge `G` as a family of claims (`callsClaims`) and asks
validity there (`callsValidity`). Where the calls are installed (`Calls`), a theory has weakest
preconditions at a knowledge and at what is known (`Theory.wpAt`, `Theory.wp`). The call part of
what is known is consistent for the family frozen at it (`Theory.callsClaims_consistent`), so a
known call runs as a plain weakest precondition against the ambient call specification alone, and
no second knowledge is constructed. One guarded rule introduces a claim from a weakest precondition
under another bound and decoder or against runs of known claims, by which libraries are linked
(`Theory.Generated.valid_of_fupdLe`). See `docs/two-foundations.md` §5.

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

/-- The operation of a call claim: a mask and an expression. In `Type 1`, the universe of the
propositions, so that the fragment is in the signatures of the program logic. -/
structure CallOp (Expr : Type) : Type 1 where
  /-- The mask. -/
  mask : NSet Name
  /-- The expression. -/
  expr : Expr

/-- The fragment of the calls: an operation's children are the precondition and the postcondition
at each value. -/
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

theorem eval_callPre_tripleClaim (G : L.Know) (E : NSet Name) (e : Expr) (p : Code L)
    (q : Val → Code L) :
    L.eval G (callPre (tripleClaim E e p q)) = p.pred G :=
  p.read G

theorem eval_callPost_tripleClaim (G : L.Know) (E : NSet Name) (e : Expr) (p : Code L)
    (q : Val → Code L) (v : Val) :
    L.eval G (callPost (tripleClaim E e p q) v) = (q v).pred G :=
  (q v).read G

theorem eval_callPre_callClaim (G : L.Know) (E : NSet Name) (e : Expr) (p : Val → Code L) :
    L.eval G (callPre (callClaim E e p)) = iprop(True) :=
  (Code.native iprop(True) (fits_true r)).read G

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

/-- The call claims frozen at the knowledge `G`, as a family of claims. -/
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
/-- A specification of a library below, by triples, holds with the claims of `G` as the tokens,
where a claim is introduced. -/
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
at `G` when it is valid, under the bound of the level, in the family frozen at `G` whose knowledge
is `G` at the injected claims. -/
def callsValidity (J : CallSpec B GF Expr Val) :
    Validity L (calls Expr Val) where
  valid ι G a := (callsClaims L G).valid L.bound J (fun b => G (ι b)) a

/-- The calls are installed in the theory `T` against the ambient call specification `J`. The
theory determines `J` and the types of the calls, so the rules find them; no instance gives the
class from the membership of the validity, as it would ask `Language ?Expr State ?Obs Val`. A
theory installs the calls by `instance : Calls T J := ⟨inferInstance⟩`. -/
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

theorem callsValidity_preservesFits {s : Ordinal.{0}} [ProgramRank B GF State Val s]
    [RankLe s (Rank.succ r)] (J : CallSpec B GF Expr Val)
    [J.PreservesFits (Rank.succ r)] (ι : L.Local (calls Expr Val) → L.Claim) :
    (callsValidity L J).PreservesFits ι := fun _ hG a =>
  (L.claimsAt_atRank hG).fits_valid (fun b => hG (ι b)) a

/-- An instance, so that the fitting of the validities of a sum of ask signatures with the calls
at one part is found. -/
instance callsValidity_preservesFitsAll {s : Ordinal.{0}} [ProgramRank B GF State Val s]
    [RankLe s (Rank.succ r)] (J : CallSpec B GF Expr Val) [J.PreservesFits (Rank.succ r)] :
    (callsValidity L J).PreservesFitsAll :=
  ⟨callsValidity_preservesFits L J⟩

end PreservesFits

/-! ## The weakest preconditions of a theory -/

section Wp
variable {L} (T : Theory L) {J : CallSpec B GF Expr Val}

/-- The weakest precondition of `T` at the knowledge `G`, against the ambient call specification
of the installed calls. -/
abbrev Theory.wpAt [FragmentIn (calls Expr Val) A] [Calls T J] (G : L.Know)
    (E : NSet Name) (e : Expr) (Φ : Val → iProp B GF) : iProp B GF :=
  L.gwpAt G J ⊥ ⊥ E e Φ

/-- The weakest precondition of `T` at what is known. -/
abbrev Theory.wp [FragmentIn (calls Expr Val) A] [Calls T J] (E : NSet Name)
    (e : Expr) (Φ : Val → iProp B GF) : iProp B GF :=
  T.wpAt T.known E e Φ

/-- The plain weakest precondition of a call claim at the knowledge `G`, under its
precondition. -/
abbrev Theory.plainAt [FragmentIn (calls Expr Val) A] [Calls T J] (G : L.Know)
    (a : L.Local (calls Expr Val)) : iProp B GF :=
  iprop(L.eval G (callPre a) -∗ T.wpAt G (callMask a) (callExpr a) fun v => L.eval G (callPost a v))

/-- The plain weakest precondition of a call claim at what is known. -/
abbrev Theory.plain [FragmentIn (calls Expr Val) A] [Calls T J]
    (a : L.Local (calls Expr Val)) : iProp B GF :=
  T.plainAt T.known a

variable [FragmentIn (calls Expr Val) A] [Calls T J]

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

theorem Theory.knownRuns_spec_of_known {W : Conf B GF Expr Val → iProp B GF}
    {E E' : NSet Name} {e : Expr} {p : Val → Code L} {Q : Val → iProp B GF} :
    T.known (Claim.inject (Code.callClaim E e p)) ∗
        iprop(⌜E ⊆ E' ∧ toVal e = none⌝) ∗ (∀ v, (p v).pred G -∗ Q v) ⊢
      (T.knownRuns G).spec W E' e Q :=
  (sep_mono_right (sep_mono_right true_sep_mpr)).trans Theory.knownRuns_spec_of_known_triple

/-- A specification of a library below, by triples, holds with what is known as the tokens, where
libraries of one theory are linked. -/
theorem Theory.triples_le_knownRuns {α : Type _} (ι : α → L.Local (calls Expr Val))
    {P : α → iProp B GF} {e : α → Expr} {E : α → NSet Name} {Φ : α → Val → iProp B GF}
    (hP : ∀ i, P i ⊢ T.known (Claim.inject (ι i)) ∗ L.eval G (callPre (ι i)))
    (he : ∀ i, callExpr (ι i) = e i) (hE : ∀ i, callMask (ι i) ⊆ E i)
    (hΦ : ∀ i v, L.eval G (callPost (ι i) v) ⊢ Φ i v) :
    CallSpec.triples P e E Φ ≤ T.knownRuns G :=
  triples_le_family_runOne (tok := fun a => T.known (Claim.inject a)) ι hP he hE hΦ

theorem Theory.Generated.knownRuns_le_callsLicence (hG : T.Generated G) :
    T.knownRuns G ≤ callsLicence L G :=
  CallSpec.family_mono fun a => hG.known_le (Claim.inject a)

end KnownRuns

/-! ## The rules of installed calls -/

section Installed
variable {L} (T : Theory L) {J : CallSpec B GF Expr Val} [FragmentIn (calls Expr Val) A] [Calls T J]

/-- The dispatch law of the calls. -/
theorem Theory.valid_call (G : L.Know) (a : L.Local (calls Expr Val)) :
    T.valid G (Claim.inject a) =
      (callsClaims L G).valid L.bound J (fun b => G (Claim.inject b)) a :=
  T.valid_inject (callsValidity L J) G a

theorem Theory.callsClaims_consistent :
    (callsClaims L T.known).Consistent L.bound J fun a => T.known (Claim.inject a) :=
  T.known_inject_elim (callsValidity L J)

theorem Theory.known_plain (a : L.Local (calls Expr Val)) :
    T.known (Claim.inject a) ⊢ T.plain a :=
  (T.callsClaims_consistent).plain a

theorem Theory.known_plain_of_eq {a : L.Local (calls Expr Val)} {P : iProp B GF}
    {Φ : Val → iProp B GF} (hpre : L.eval T.known (callPre a) = P)
    (hpost : ∀ v, L.eval T.known (callPost a v) = Φ v) :
    T.known (Claim.inject a) ⊢ P -∗ T.wp (callMask a) (callExpr a) Φ := by
  obtain rfl := hpre
  obtain rfl : (fun v => L.eval T.known (callPost a v)) = Φ := funext hpost
  exact T.known_plain a

variable {T} in
theorem Theory.known_wp_triple (E : NSet Name) (e : Expr) (p : Code L) (q : Val → Code L) :
    T.known (Claim.inject (Code.tripleClaim E e p q)) ⊢
      p.pred T.known -∗ T.wp E e fun v => (q v).pred T.known :=
  T.known_plain_of_eq (Code.eval_callPre_tripleClaim T.known E e p q)
    (Code.eval_callPost_tripleClaim T.known E e p q)

variable {T} in
theorem Theory.known_wp (E : NSet Name) (e : Expr) (p : Val → Code L) :
    T.known (Claim.inject (Code.callClaim E e p)) ⊢
      T.wp E e fun v => (p v).pred T.known :=
  sep_true_mpr.trans (wand_elim (Theory.known_wp_triple E e _ p))

variable {T} in
theorem Theory.known_wp_wand_triple {E : NSet Name} {e : Expr} {p : Code L} {q : Val → Code L}
    {Φ : Val → iProp B GF} :
    T.known (Claim.inject (Code.tripleClaim E e p q)) ∗ p.pred T.known ∗
        (∀ v, (q v).pred T.known -∗ Φ v) ⊢
      T.wp E e Φ :=
  sep_assoc.2.trans <| (sep_mono_left (wand_elim (Theory.known_wp_triple E e p q))).trans pwp_wand

variable {T} in
theorem Theory.known_wp_wand {E : NSet Name} {e : Expr} {p : Val → Code L}
    {Φ : Val → iProp B GF} :
    T.known (Claim.inject (Code.callClaim E e p)) ∗ (∀ v, (p v).pred T.known -∗ Φ v) ⊢
      T.wp E e Φ :=
  (sep_mono_right true_sep_mpr).trans Theory.known_wp_wand_triple

theorem Theory.wp_close {E : NSet Name} {e : Expr} {Φ : Val → iProp B GF} :
    L.gwpAt T.known (callsRelative L J T.known) ⊥ ⊥ E e Φ ⊢ T.wp E e Φ :=
  T.callsClaims_consistent.pwp_close

section Intro
variable {G : L.Know} {E : NSet Name} {e : Expr} {p : Code L} {q : Val → Code L}

theorem Theory.valid_of_wp_triple :
    (p.pred G -∗ T.wpAt G E e fun v => (q v).pred G) ⊢
      T.valid G (Claim.inject (Code.tripleClaim E e p q)) := by
  rw [T.valid_call, ← Code.eval_callPre_tripleClaim G E e p q,
    ← funext (Code.eval_callPost_tripleClaim G E e p q)]
  exact Claims.valid_of_plain (A := callsClaims L G) (c := Code.tripleClaim E e p q)

theorem Theory.valid_of_wp {p : Val → Code L} :
    T.wpAt G E e (fun v => (p v).pred G) ⊢ T.valid G (Claim.inject (Code.callClaim E e p)) :=
  (wand_intro sep_elim_left).trans T.valid_of_wp_triple

theorem Theory.valid_of_pure_step_triple [Inhabited State] {e' : Expr} (hstep : e -ᵖ-> e') :
    (p.pred G -∗ L.gwpAt G (callsRelative L J G) ⊥ ⊥ E e' fun v => (q v).pred G) ⊢
      T.valid G (Claim.inject (Code.tripleClaim E e p q)) := by
  rw [T.valid_call, ← Code.eval_callPre_tripleClaim G E e p q,
    ← funext (Code.eval_callPost_tripleClaim G E e p q)]
  exact Claims.valid_of_pure_step (A := callsClaims L G) (c := Code.tripleClaim E e p q) hstep

theorem Theory.valid_of_pure_step [Inhabited State] {p : Val → Code L} {e' : Expr}
    (hstep : e -ᵖ-> e') :
    L.gwpAt G (callsRelative L J G) ⊥ ⊥ E e' (fun v => (p v).pred G) ⊢
      T.valid G (Claim.inject (Code.callClaim E e p)) :=
  (wand_intro sep_elim_left).trans (T.valid_of_pure_step_triple hstep)

theorem Theory.known_of_wp_triple {P : iProp B GF}
    (h : ∀ G, T.Generated G → P ⊢ p.pred G -∗ T.wpAt G E e fun v => (q v).pred G) :
    P ⊢ T.known (Claim.inject (Code.tripleClaim E e p q)) :=
  T.known_intro fun G hG => (h G hG).trans T.valid_of_wp_triple

theorem Theory.known_of_wp {p : Val → Code L} {P : iProp B GF}
    (h : ∀ G, T.Generated G → P ⊢ T.wpAt G E e fun v => (p v).pred G) :
    P ⊢ T.known (Claim.inject (Code.callClaim E e p)) :=
  T.known_of_wp_triple fun G hG => wand_intro (sep_elim_left.trans (h G hG))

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

theorem Theory.known_cofix_pure_step_triple [Inhabited State] {P : iProp B GF} {e' : Expr}
    (hstep : e -ᵖ-> e')
    (h : ∀ G, T.Generated G → (P ⊢ G (Claim.inject (Code.tripleClaim E e p q))) →
      P ⊢ p.pred G -∗ L.gwpAt G (callsRelative L J G) ⊥ ⊥ E e' fun v => (q v).pred G) :
    P ⊢ T.known (Claim.inject (Code.tripleClaim E e p q)) :=
  T.known_cofix fun G hG hP => (h G hG hP).trans (T.valid_of_pure_step_triple hstep)

theorem Theory.known_cofix_pure_step [Inhabited State] {p : Val → Code L} {P : iProp B GF}
    {e' : Expr} (hstep : e -ᵖ-> e')
    (h : ∀ G, T.Generated G → (P ⊢ G (Claim.inject (Code.callClaim E e p))) →
      P ⊢ L.gwpAt G (callsRelative L J G) ⊥ ⊥ E e' fun v => (p v).pred G) :
    P ⊢ T.known (Claim.inject (Code.callClaim E e p)) :=
  T.known_cofix_pure_step_triple hstep fun G hG hP => wand_intro (sep_elim_left.trans (h G hG hP))

variable {T} in
/-- The calls may be runs of claims known in `T` (`hJ`): what is known is valid at `G`, so such a
run in the first step is the step of its validity, the guard, and later runs are runs of the
licence of `G`. A run of a claim of `G` itself is not among them: with it the rule is unsound
(`Limits/ProgramLogic/UnguardedImport.lean`). -/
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

theorem Theory.known_of_fupdLe {p : Val → Code L} {β₀ : Bound Ordinal.{0}} {E₀ : NSet Name}
    {d : Label Ordinal.{0} B GF (Form S A) → iProp B GF} {Φ : Val → iProp B GF}
    (hw : ∀ G, T.Generated G → FUpdLe β₀ d L.bound (L.dec G)) (hE : E₀ ⊆ E)
    (hpost : ∀ G, T.Generated G → ∀ v, Φ v ⊢ (p v).pred G) :
    pwp β₀ d J ⊥ E₀ e Φ ⊢ T.known (Claim.inject (Code.callClaim E e p)) :=
  (wand_intro sep_elim_left).trans <|
    T.known_of_fupdLe_triple (P₀ := iprop(True)) hw hE (fun _ _ => .rfl) hpost

/-- It links the libraries of one theory: a program that calls known claims of the theory, a
library below specified by triples among them, gives a known claim. -/
theorem Theory.known_of_knownRuns_triple {P : iProp B GF}
    (h : ∀ G, T.Generated G →
      P ⊢ p.pred G -∗ L.gwpAt G (T.knownRuns G ∪ J) ⊥ ⊥ E e fun v => (q v).pred G) :
    P ⊢ T.known (Claim.inject (Code.tripleClaim E e p q)) :=
  T.known_intro fun G hG => (h G hG).trans <|
    (wand_mono_left (BiEntails.of_eq (Code.eval_callPre_tripleClaim G E e p q)).1).trans <|
      hG.valid_of_fupdLe (FUpdLe.refl _ _) (CallSpec.le_refl _) subset_refl fun v =>
        (BiEntails.of_eq (Code.eval_callPost_tripleClaim G E e p q v)).2

theorem Theory.known_of_knownRuns {p : Val → Code L} {P : iProp B GF}
    (h : ∀ G, T.Generated G → P ⊢ L.gwpAt G (T.knownRuns G ∪ J) ⊥ ⊥ E e fun v => (p v).pred G) :
    P ⊢ T.known (Claim.inject (Code.callClaim E e p)) :=
  T.known_of_knownRuns_triple fun G hG => wand_intro (sep_elim_left.trans (h G hG))

end Intro

/-! ### Consequence -/

include J in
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
theorem Theory.known_consequence {E E' : NSet Name} {e : Expr} {p q : Val → Code L}
    {R : iProp B GF} (hE : E ⊆ E')
    (h : ∀ G, T.Generated G → ∀ v,
      R ∗ (p v).pred G ⊢ L.fupdAt G E E ((q v).pred G)) :
    R ∗ T.known (Claim.inject (Code.callClaim E e p)) ⊢
      T.known (Claim.inject (Code.callClaim E' e q)) :=
  T.known_consequence_triple hE fun G hG => sep_elim_left.trans <| fupd_intro.trans <|
    fupd_mono <| true_sep_mpr.trans <| sep_mono_right <|
      forall_intro fun v => wand_intro (h G hG v)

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

theorem gwp_run_triple {p : Code L} {q : Val → Code L} {Φ : Val → iProp B GF}
    (hJ : callsLicence L G ≤ J') (hE : E ⊆ E') (hv : toVal e = none) :
    G (Claim.inject (Code.tripleClaim E e p q)) ∗ p.pred G ∗ (∀ v, (q v).pred G -∗ Φ v) ⊢
      L.gwpAt G J' X Y E' e Φ :=
  (sep_mono_right (sep_mono
    (BiEntails.of_eq (Code.eval_callPre_tripleClaim G E e p q)).2
    (forall_mono fun v => wand_mono_left
      (BiEntails.of_eq (Code.eval_callPost_tripleClaim G E e p q v)).1))).trans
    ((callsClaims L G).gwp_run (c := Code.tripleClaim E e p q) hJ hE hv)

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

theorem pwp_of_tripleClaim {J : CallSpec B GF Expr Val} {p : Code L} {q : Val → Code L}
    (hv : toVal e = none) :
    G (Claim.inject (Code.tripleClaim E e p q)) ⊢
      p.pred G -∗ L.gwpAt G (callsRelative L J G) ⊥ ⊥ E e fun v => (q v).pred G :=
  wand_intro (gwp_run_post_triple CallSpec.le_union_left subset_refl hv)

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
