/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NoStepIndex.Model.Formula.Sum
public import NoStepIndex.Model.Formula.Code
public import Lantana.ProgramLogic.Formula.WeakestPre
public import Lantana.ProgramLogic.Knowledge.Positions

/-! # The weakest precondition as a library of claims

The claims about programs as one fragment of the asks (`liveCalls`), so that a stored contract
may mention them: a live call claim is a triple, a mask, an expression, and at each thread that
runs it a precondition and a postcondition (`tripleClaim`; of codes `Code.tripleClaim`, and with
the precondition `True` `Code.callClaim`). Its validity freezes the call claims at a knowledge
`G` as a family of claims (`callsClaims`) and asks validity there (`callsValidity`). Where the
live calls are installed (`LiveCalls`), a theory has weakest preconditions at a knowledge and at
what is known (`Theory.lwpAt`, `Theory.lwp`). The call part of what is known is consistent for
the family frozen at it (`Theory.callsClaims_consistent`), so a known call runs as a plain
weakest precondition against the ambient call specification alone, and no second knowledge is
constructed. A first step that is a pure step is paid as every step is: with the thread's token
of the pure step, one unit of fuel of its bill and its witness layers
(`Theory.valid_of_pure_step_triple`). See `docs/two-foundations.md` §5.

## Main statements
`Theory.known_plain`, `Theory.known_lwp_triple`, `Theory.known_cofix_pure_step_triple`,
`Theory.known_consequence_triple`, `glwp_run_triple` -/

@[expose] public noncomputable section

namespace Lantana
namespace Formula
open Iris Iris.BI Iris.ProofMode ORA Iris.Std.LawfulSet NoStepIndex NoStepIndex.Formula
open Iris.ProgramLogic (toVal Language EvContext)
open Iris.ProgramLogic.Language.Notation
open Lantana.Model
open Ordinals (Ordinal)

/-! ## The fragment of the live calls -/

/-- The operation of a live call claim: a mask and an expression. In `Type 3`, the universe of
the propositions, so that the fragment is in the signatures of the program logic. -/
structure LCallOp (Expr : Type) : Type 3 where
  /-- The mask. -/
  mask : NSet Name
  /-- The expression. -/
  expr : Expr

/-- The fragment of the live calls: an operation's children are the precondition at each thread
and the postcondition at each thread and value. -/
abbrev liveCalls (Expr Val : Type) : Fragment.{3} :=
  ⟨LCallOp Expr, fun _ _ => LCallPos Val⟩

/-! ## Call claims -/

section CallClaims
variable {Expr Val : Type} {X Y : Type 3}

/-- The triple claim about `e` at the mask `E` with the precondition `P i` and the postcondition
`Q i` at the thread `i` that runs it. -/
abbrev tripleClaim (E : NSet Name) (e : Expr) (P : ThreadId → Y) (Q : ThreadId → Val → Y) :
    Args (liveCalls Expr Val) X Y :=
  ⟨⟨E, e⟩, fun | .pre i => P i | .post i v => Q i v⟩

/-- The mask of a call claim. -/
abbrev callMask (a : Args (liveCalls Expr Val) X Y) : NSet Name :=
  a.op.mask

/-- The expression of a call claim. -/
abbrev callExpr (a : Args (liveCalls Expr Val) X Y) : Expr :=
  a.op.expr

/-- The precondition of a call claim at the thread `i`. -/
abbrev callPre (a : Args (liveCalls Expr Val) X Y) (i : ThreadId) : Y :=
  a.kids (.pre i)

/-- The postcondition of a call claim at the thread `i` and the value `v`. -/
abbrev callPost (a : Args (liveCalls Expr Val) X Y) (i : ThreadId) (v : Val) : Y :=
  a.kids (.post i v)

end CallClaims

section Calls
variable {Expr Val : Type} {S A : Signature.{3}} {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3}
  [∀ X, UCMRA (GF X)] {r : Ordinal.{2}}

/-! ## Codes -/

namespace Code
variable {L : Level S A B GF r}

/-- The triple claim about `e` at the mask `E` whose precondition at the thread `i` is the code
`p i` and whose postcondition at `i` is the family of codes `q i`: the claim keeps the formulas,
the codes their meanings. -/
abbrev tripleClaim (E : NSet Name) (e : Expr) (p : ThreadId → Code L)
    (q : ThreadId → Val → Code L) : L.Local (liveCalls Expr Val) :=
  Formula.tripleClaim E e (fun i => (p i).form) fun i v => (q i v).form

/-- The call claim about `e` at the mask `E` whose postcondition at the thread `i` is the family
of codes `p i`: the triple claim whose precondition is the native code of `True`. A triple claim
with another code of `True`, such as `code(⌜True⌝)`, is another claim with the same meaning. -/
abbrev callClaim (E : NSet Name) (e : Expr) (p : ThreadId → Val → Code L) :
    L.Local (liveCalls Expr Val) :=
  tripleClaim E e (fun _ => .native iprop(True) (fits_true r)) p

theorem eval_callPre_tripleClaim (G : L.Know) (E : NSet Name) (e : Expr)
    (p : ThreadId → Code L) (q : ThreadId → Val → Code L) (i : ThreadId) :
    L.eval G (callPre (tripleClaim E e p q) i) = (p i).pred G :=
  (p i).read G

theorem eval_callPost_tripleClaim (G : L.Know) (E : NSet Name) (e : Expr)
    (p : ThreadId → Code L) (q : ThreadId → Val → Code L) (i : ThreadId) (v : Val) :
    L.eval G (callPost (tripleClaim E e p q) i v) = (q i v).pred G :=
  (q i v).read G

theorem eval_callPre_callClaim (G : L.Know) (E : NSet Name) (e : Expr)
    (p : ThreadId → Val → Code L) (i : ThreadId) :
    L.eval G (callPre (callClaim E e p) i) = iprop(True) :=
  (Code.native iprop(True) (fits_true r)).read G

theorem eval_callPost_callClaim (G : L.Know) (E : NSet Name) (e : Expr)
    (p : ThreadId → Val → Code L) (i : ThreadId) (v : Val) :
    L.eval G (callPost (callClaim E e p) i v) = (p i v).pred G :=
  (p i v).read G

variable [FragmentIn (liveCalls Expr Val) A]

/-- The ask of the call claim `a`, whose meaning is the knowledge at its claim. -/
abbrev call (a : L.Local (liveCalls Expr Val)) : Code L :=
  Code.ofClaim (Claim.inject a)

end Code

/-! ## The family frozen at a knowledge, and the validity -/

variable {State Event : Type} [Language Expr State Event Val]
variable (L : Level S A B GF r)

/-- The call claims frozen at the knowledge `G`, as a family of claims. -/
abbrev callsClaims (G : L.Know) :
    LClaims B GF (Form S A) Expr Val (L.Local (liveCalls Expr Val)) :=
  L.lclaimsAt G callMask callExpr callPre callPost

section Licence
variable [FragmentIn (liveCalls Expr Val) A]

/-- The licence of the knowledge `G`: a run of a call claim, whose token is `G` at its claim. -/
abbrev callsLicence (G : L.Know) : LCallSpec B GF Expr Val :=
  (callsClaims L G).licence fun a => G (Claim.inject a)

/-- The call specification relative to `G`: the licence of `G` joined with `J`. -/
abbrev callsRelative (J : LCallSpec B GF Expr Val) (G : L.Know) : LCallSpec B GF Expr Val :=
  callsLicence L G ∪ J

variable {L} {G : L.Know} {α : Type _} {P : α → ThreadId → iProp B GF} {e : α → Expr}
  {E : α → NSet Name} {Φ : α → ThreadId → Val → iProp B GF}

/-- A specification by triples holds in the family of the runs of the call claims `ι x`, with
the tokens `tok`, when each precondition gives the token and the precondition of its claim. -/
theorem triples_le_family_runOne {tok : L.Local (liveCalls Expr Val) → iProp B GF}
    (ι : α → L.Local (liveCalls Expr Val))
    (hP : ∀ x i, P x i ⊢ tok (ι x) ∗ L.eval G (callPre (ι x) i))
    (he : ∀ x, callExpr (ι x) = e x) (hE : ∀ x, callMask (ι x) ⊆ E x)
    (hΦ : ∀ x i v, L.eval G (callPost (ι x) i v) ⊢ Φ x i v) :
    LCallSpec.triples P e E Φ ≤
      LCallSpec.family tok ((callsClaims L G).runOne fun a => G (Claim.inject a)) := by
  intro W i E' e' Q
  rw [LClaims.family_runOne_spec]
  iintro ⟨%x, HP, %h, HQ⟩
  obtain ⟨rfl, hE', hv⟩ := h
  iexists ι x
  ihave ⟨Htok, Hpre⟩ := hP x i $$ HP
  iframe Htok Hpre
  isplitr
  · ipureintro
    exact ⟨he x, subset_trans (hE x) hE', hv⟩
  · iintro %v Hv
    iapply HQ
    iapply hΦ x i v
    iexact Hv

/-- A specification of a library below, by triples, holds with the claims of `G` as the tokens,
where a claim is introduced. -/
theorem triples_le_callsRelative {J : LCallSpec B GF Expr Val}
    (ι : α → L.Local (liveCalls Expr Val))
    (hP : ∀ x i, P x i ⊢ G (Claim.inject (ι x)) ∗ L.eval G (callPre (ι x) i))
    (he : ∀ x, callExpr (ι x) = e x) (hE : ∀ x, callMask (ι x) ⊆ E x)
    (hΦ : ∀ x i v, L.eval G (callPost (ι x) i v) ⊢ Φ x i v) :
    LCallSpec.triples P e E Φ ≤ callsRelative L J G :=
  LCallSpec.le_trans
    (triples_le_family_runOne (tok := fun a => G (Claim.inject a)) ι hP he hE hΦ)
    LCallSpec.le_union_left

end Licence

variable [InvIn GF (Form S A)] {Idx : Type} [ModelIn Idx B] {Ectx : Type} [EvContext Expr Ectx]
  [TraceIn Expr State Event B] [LProgramG B GF Expr State Event Val] [Crash Expr State Event Val]
  [Fairness.Assumptions Idx Expr State]

/-- The validity of the live calls against the ambient call specification `J`: a call claim is
valid at `G` when it is valid, under the bound of the level, in the family frozen at `G` whose
knowledge is `G` at the injected claims. -/
def callsValidity (J : LCallSpec B GF Expr Val) : Validity L (liveCalls Expr Val) where
  valid ι G a := (callsClaims L G).valid L.bound J (fun b => G (ι b)) a

end Calls

/-- The live calls are installed in the theory `T` against the ambient call specification `J`.
The theory determines `J`, the language and its program parameters, so the rules find them; no
instance gives the class from the membership of the validity, as it would ask
`Language ?Expr ?State ?Event ?Val`. A theory installs the live calls by
`instance : LiveCalls T J := ⟨inferInstance⟩`. -/
class LiveCalls {S A : Signature.{3}} {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3}
    [∀ X, UCMRA (GF X)] {r : Ordinal.{2}} [InvIn GF (Form S A)] {L : Level S A B GF r}
    (T : Theory L) {Expr Val : outParam Type} {State Event Ectx Idx : outParam Type}
    [Language Expr State Event Val] [EvContext Expr Ectx] [ModelIn Idx B]
    [TraceIn Expr State Event B] [LProgramG B GF Expr State Event Val]
    [Crash Expr State Event Val] [Fairness.Assumptions Idx Expr State]
    (J : outParam (LCallSpec B GF Expr Val)) [FragmentIn (liveCalls Expr Val) A] : Prop where
  /-- The validity of the live calls is installed in the theory. -/
  installed : ValidityIn T (callsValidity L J)

attribute [instance] LiveCalls.installed

section Installed
variable {Expr Val : Type} {S A : Signature.{3}} {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3}
  [∀ X, UCMRA (GF X)] {r : Ordinal.{2}} [InvIn GF (Form S A)] {Idx : Type} [ModelIn Idx B]
  {State Event Ectx : Type} [Language Expr State Event Val] [EvContext Expr Ectx]
  [TraceIn Expr State Event B] [LProgramG B GF Expr State Event Val] [Crash Expr State Event Val]
  [Fairness.Assumptions Idx Expr State]
variable (L : Level S A B GF r)

/-! ## Preserving fitting -/

section PreservesFits

/-- The validity of the live calls preserves fitting at the rank `Rank.succ r`, when the program
parameters and `J` do. -/
theorem callsValidity_preservesFits {s : Ordinal.{2}} [LProgramRank B GF Expr State Event Val s]
    [RankLe s (Rank.succ r)] (J : LCallSpec B GF Expr Val)
    [J.PreservesFits (Rank.succ r)] (ι : L.Local (liveCalls Expr Val) → L.Claim) :
    (callsValidity L J).PreservesFits ι := fun _ hG a =>
  (L.lclaimsAt_atRank hG).fits_valid (fun b => hG (ι b)) a

/-- An instance, so that the fitting of the validities of a sum of ask signatures with the live
calls at one part is found. -/
instance callsValidity_preservesFitsAll {s : Ordinal.{2}}
    [LProgramRank B GF Expr State Event Val s] [RankLe s (Rank.succ r)]
    (J : LCallSpec B GF Expr Val) [J.PreservesFits (Rank.succ r)] :
    (callsValidity L J).PreservesFitsAll :=
  ⟨callsValidity_preservesFits L J⟩

omit [InvIn GF (Form S A)] [TraceIn Expr State Event B] [Crash Expr State Event Val] in
/-- The call specification relative to a knowledge `G` that fits at `Rank.succ r` preserves
fitting at `Rank.succ r`, where the program parameters fit below it and `J` preserves fitting:
the weakest precondition against it fits there (`fits_plwp`). -/
theorem callsRelative_preservesFits [FragmentIn (liveCalls Expr Val) A] {s : Ordinal.{2}}
    [LProgramRank B GF Expr State Event Val s] [RankLe s (Rank.succ r)]
    (J : LCallSpec B GF Expr Val) [J.PreservesFits (Rank.succ r)] {G : L.Know}
    (hG : FitsAll (Rank.succ r) G) : (callsRelative L J G).PreservesFits (Rank.succ r) :=
  haveI : (callsLicence L G).PreservesFits (Rank.succ r) :=
    (L.lclaimsAt_atRank hG).licence_preservesFits
      fun a : L.Local (liveCalls Expr Val) => hG (Claim.inject a)
  inferInstance

end PreservesFits

/-! ## The weakest preconditions of a theory -/

section Lwp
variable {L} (T : Theory L) {J : LCallSpec B GF Expr Val}

/-- The weakest precondition of `T` at the knowledge `G`, of the thread `i`, against the ambient
call specification of the installed live calls. -/
abbrev Theory.lwpAt [FragmentIn (liveCalls Expr Val) A] [LiveCalls T J] (G : L.Know)
    (i : ThreadId) (E : NSet Name) (e : Expr) (Φ : Val → iProp B GF) : iProp B GF :=
  L.glwpAt G J ⊥ ⊥ i E e Φ

/-- The weakest precondition of `T` at what is known. -/
abbrev Theory.lwp [FragmentIn (liveCalls Expr Val) A] [LiveCalls T J] (i : ThreadId)
    (E : NSet Name) (e : Expr) (Φ : Val → iProp B GF) : iProp B GF :=
  Theory.lwpAt T T.known i E e Φ

/-- The plain weakest precondition of a call claim at the knowledge `G`, under its precondition,
at every thread. -/
abbrev Theory.plainAt [FragmentIn (liveCalls Expr Val) A] [LiveCalls T J] (G : L.Know)
    (a : L.Local (liveCalls Expr Val)) : iProp B GF :=
  iprop(∀ i, L.eval G (callPre a i) -∗
    Theory.lwpAt T G i (callMask a) (callExpr a) fun v => L.eval G (callPost a i v))

/-- The plain weakest precondition of a call claim at what is known. -/
abbrev Theory.plain [FragmentIn (liveCalls Expr Val) A] [LiveCalls T J]
    (a : L.Local (liveCalls Expr Val)) : iProp B GF :=
  Theory.plainAt T T.known a

variable [FragmentIn (liveCalls Expr Val) A] [LiveCalls T J]

theorem Theory.plainAt_tripleClaim (G : L.Know) (E : NSet Name) (e : Expr)
    (p : ThreadId → Code L) (q : ThreadId → Val → Code L) :
    Theory.plainAt T G (Code.tripleClaim E e p q) =
      iprop(∀ i, (p i).pred G -∗ Theory.lwpAt T G i E e fun v => (q i v).pred G) := by
  simp only [Theory.plainAt, Code.eval_callPre_tripleClaim, Code.eval_callPost_tripleClaim]

theorem Theory.plain_tripleClaim (E : NSet Name) (e : Expr) (p : ThreadId → Code L)
    (q : ThreadId → Val → Code L) :
    Theory.plain T (Code.tripleClaim E e p q) =
      iprop(∀ i, (p i).pred T.known -∗ Theory.lwp T i E e fun v => (q i v).pred T.known) :=
  Theory.plainAt_tripleClaim T T.known E e p q

theorem Theory.plainAt_callClaim (G : L.Know) (E : NSet Name) (e : Expr)
    (p : ThreadId → Val → Code L) :
    Theory.plainAt T G (Code.callClaim E e p) =
      iprop(∀ i, Theory.lwpAt T G i E e fun v => (p i v).pred G) := by
  rw [Theory.plainAt_tripleClaim]
  exact BI.equiv_iff.2 ⟨forall_mono fun _ => sep_true_mpr.trans wand_elim_left,
    forall_mono fun _ => wand_intro sep_elim_left⟩

theorem Theory.plain_callClaim (E : NSet Name) (e : Expr) (p : ThreadId → Val → Code L) :
    Theory.plain T (Code.callClaim E e p) =
      iprop(∀ i, Theory.lwp T i E e fun v => (p i v).pred T.known) :=
  Theory.plainAt_callClaim T T.known E e p

end Lwp

/-! ## The runs of the known call claims -/

section KnownRuns
variable {L} [FragmentIn (liveCalls Expr Val) A]

/-- The runs of the call claims known in `T`, with their preconditions and postconditions read at
`G`: the token of a run is what is known of its claim. -/
abbrev Theory.knownRuns (T : Theory L) {J : LCallSpec B GF Expr Val} [LiveCalls T J]
    (G : L.Know) : LCallSpec B GF Expr Val :=
  LCallSpec.family (fun a => T.known (Claim.inject a))
    ((callsClaims L G).runOne fun a => G (Claim.inject a))

variable {T : Theory L} {J : LCallSpec B GF Expr Val} [LiveCalls T J] {G : L.Know}

/-- A known triple claim is a run of `Theory.knownRuns`, from its precondition read at `G`. -/
theorem Theory.knownRuns_spec_of_known_triple {W : LConf B GF Expr Val → iProp B GF}
    {i : ThreadId} {E E' : NSet Name} {e : Expr} {p : ThreadId → Code L}
    {q : ThreadId → Val → Code L} {Q : Val → iProp B GF} :
    T.known (Claim.inject (Code.tripleClaim E e p q)) ∗
        iprop(⌜E ⊆ E' ∧ toVal e = none⌝) ∗ (p i).pred G ∗ (∀ v, (q i v).pred G -∗ Q v) ⊢
      (Theory.knownRuns T G).spec W i E' e Q := by
  rw [LClaims.family_runOne_spec]
  iintro ⟨Hc, %h, Hp, HQ⟩
  iexists Code.tripleClaim E e p q
  iframe Hc
  isplitr
  · ipureintro; exact ⟨rfl, h⟩
  isplitl [Hp]
  · iapply (BiEntails.of_eq (Code.eval_callPre_tripleClaim G E e p q i)).2 $$ Hp
  · iintro %v Hv
    iapply HQ
    iapply (BiEntails.of_eq (Code.eval_callPost_tripleClaim G E e p q i v)).1 $$ Hv

/-- A known call claim is a run of `Theory.knownRuns`. -/
theorem Theory.knownRuns_spec_of_known {W : LConf B GF Expr Val → iProp B GF} {i : ThreadId}
    {E E' : NSet Name} {e : Expr} {p : ThreadId → Val → Code L} {Q : Val → iProp B GF} :
    T.known (Claim.inject (Code.callClaim E e p)) ∗
        iprop(⌜E ⊆ E' ∧ toVal e = none⌝) ∗ (∀ v, (p i v).pred G -∗ Q v) ⊢
      (Theory.knownRuns T G).spec W i E' e Q :=
  (sep_mono_right (sep_mono_right true_sep_mpr)).trans Theory.knownRuns_spec_of_known_triple

/-- A specification of a library below, by triples, holds with what is known as the tokens, where
libraries of one theory are linked. -/
theorem Theory.triples_le_knownRuns {α : Type _} (ι : α → L.Local (liveCalls Expr Val))
    {P : α → ThreadId → iProp B GF} {e : α → Expr} {E : α → NSet Name}
    {Φ : α → ThreadId → Val → iProp B GF}
    (hP : ∀ x i, P x i ⊢ T.known (Claim.inject (ι x)) ∗ L.eval G (callPre (ι x) i))
    (he : ∀ x, callExpr (ι x) = e x) (hE : ∀ x, callMask (ι x) ⊆ E x)
    (hΦ : ∀ x i v, L.eval G (callPost (ι x) i v) ⊢ Φ x i v) :
    LCallSpec.triples P e E Φ ≤ Theory.knownRuns T G :=
  triples_le_family_runOne (tok := fun a => T.known (Claim.inject a)) ι hP he hE hΦ

/-- At a generated knowledge, the runs of what is known are in its licence. -/
theorem Theory.Generated.knownRuns_le_callsLicence (hG : T.Generated G) :
    Theory.knownRuns T G ≤ callsLicence L G :=
  LCallSpec.family_mono fun a => hG.known_le (Claim.inject a)

end KnownRuns

/-! ## The rules of installed live calls -/

section Rules
variable {L} (T : Theory L) {J : LCallSpec B GF Expr Val} [FragmentIn (liveCalls Expr Val) A]
  [LiveCalls T J]

/-- The dispatch law of the live calls. -/
theorem Theory.valid_call (G : L.Know) (a : L.Local (liveCalls Expr Val)) :
    T.valid G (Claim.inject a) =
      (callsClaims L G).valid L.bound J (fun b => G (Claim.inject b)) a :=
  T.valid_inject (callsValidity L J) G a

/-- What is known is consistent for the family of the call claims frozen at it. -/
theorem Theory.callsClaims_consistent :
    (callsClaims L T.known).Consistent L.bound J fun a => T.known (Claim.inject a) :=
  T.known_inject_elim (callsValidity L J)

/-- A known call claim is its plain weakest precondition at what is known: at every thread,
against the ambient call specification alone. -/
theorem Theory.known_plain (a : L.Local (liveCalls Expr Val)) :
    T.known (Claim.inject a) ⊢ Theory.plain T a :=
  (Theory.callsClaims_consistent T).plain a

/-- `Theory.known_plain` at a precondition and a postcondition given by their meanings. -/
theorem Theory.known_plain_of_eq {a : L.Local (liveCalls Expr Val)} {P : ThreadId → iProp B GF}
    {Φ : ThreadId → Val → iProp B GF} (hpre : ∀ i, L.eval T.known (callPre a i) = P i)
    (hpost : ∀ i v, L.eval T.known (callPost a i v) = Φ i v) :
    T.known (Claim.inject a) ⊢ ∀ i, P i -∗ Theory.lwp T i (callMask a) (callExpr a) (Φ i) := by
  obtain rfl : (fun i => L.eval T.known (callPre a i)) = P := funext hpre
  obtain rfl : (fun i v => L.eval T.known (callPost a i v)) = Φ :=
    funext fun i => funext (hpost i)
  exact Theory.known_plain T a

variable {T} in
/-- A known triple claim, under its precondition, is the weakest precondition of its expression
at what is known, at every thread. -/
theorem Theory.known_lwp_triple (E : NSet Name) (e : Expr) (p : ThreadId → Code L)
    (q : ThreadId → Val → Code L) :
    T.known (Claim.inject (Code.tripleClaim E e p q)) ⊢
      ∀ i, (p i).pred T.known -∗ Theory.lwp T i E e fun v => (q i v).pred T.known :=
  Theory.known_plain_of_eq T (Code.eval_callPre_tripleClaim T.known E e p q)
    (Code.eval_callPost_tripleClaim T.known E e p q)

variable {T} in
/-- A known call claim is the weakest precondition of its expression at what is known, at every
thread. -/
theorem Theory.known_lwp (E : NSet Name) (e : Expr) (p : ThreadId → Val → Code L) :
    T.known (Claim.inject (Code.callClaim E e p)) ⊢
      ∀ i, Theory.lwp T i E e fun v => (p i v).pred T.known :=
  (Theory.known_lwp_triple E e _ p).trans
    (forall_mono fun _ => sep_true_mpr.trans wand_elim_left)

variable {T} in
/-- A known triple claim runs at the thread `i` from its precondition, at any postcondition that
follows from its own. -/
theorem Theory.known_lwp_wand_triple {E : NSet Name} {e : Expr} {p : ThreadId → Code L}
    {q : ThreadId → Val → Code L} {i : ThreadId} {Φ : Val → iProp B GF} :
    T.known (Claim.inject (Code.tripleClaim E e p q)) ∗ (p i).pred T.known ∗
        (∀ v, (q i v).pred T.known -∗ Φ v) ⊢
      Theory.lwp T i E e Φ :=
  sep_assoc.2.trans <| (sep_mono_left (wand_elim
    ((Theory.known_lwp_triple E e p q).trans (forall_elim i)))).trans plwp_wand

variable {T} in
/-- A known call claim runs at the thread `i`, at any postcondition that follows from its own. -/
theorem Theory.known_lwp_wand {E : NSet Name} {e : Expr} {p : ThreadId → Val → Code L}
    {i : ThreadId} {Φ : Val → iProp B GF} :
    T.known (Claim.inject (Code.callClaim E e p)) ∗ (∀ v, (p i v).pred T.known -∗ Φ v) ⊢
      Theory.lwp T i E e Φ :=
  (sep_mono_right true_sep_mpr).trans Theory.known_lwp_wand_triple

/-- What is known closes the licence of what is known: the weakest precondition relative to it is
one against `J` alone. -/
theorem Theory.plwp_close {i : ThreadId} {E : NSet Name} {e : Expr} {Φ : Val → iProp B GF} :
    L.glwpAt T.known (callsRelative L J T.known) ⊥ ⊥ i E e Φ ⊢ Theory.lwp T i E e Φ :=
  (Theory.callsClaims_consistent T).plwp_close

section Intro
variable {G : L.Know} {E : NSet Name} {e : Expr} {p : ThreadId → Code L}
  {q : ThreadId → Val → Code L}

/-- A triple claim is valid at `G` when, at every thread, its precondition gives the weakest
precondition at `G`. -/
theorem Theory.valid_of_lwp_triple :
    (∀ i, (p i).pred G -∗ Theory.lwpAt T G i E e fun v => (q i v).pred G) ⊢
      T.valid G (Claim.inject (Code.tripleClaim E e p q)) := by
  rw [Theory.valid_call]
  simp only [← Code.eval_callPre_tripleClaim G E e p q,
    ← Code.eval_callPost_tripleClaim G E e p q]
  exact LClaims.valid_of_plain (A := callsClaims L G) (c := Code.tripleClaim E e p q)

/-- A call claim is valid at `G` when its expression has the weakest precondition at `G` at every
thread. -/
theorem Theory.valid_of_lwp {p : ThreadId → Val → Code L} :
    (∀ i, Theory.lwpAt T G i E e fun v => (p i v).pred G) ⊢
      T.valid G (Claim.inject (Code.callClaim E e p)) :=
  (forall_mono fun _ => wand_intro sep_elim_left).trans (Theory.valid_of_lwp_triple T)

/-- A first step that is a pure step to `e'`, paid by the thread as in
`LClaims.valid_of_pure_step`. -/
theorem Theory.valid_of_pure_step_triple [Inhabited State] {ς : ThreadId → Expr → iProp B GF}
    [∀ i, PureExecSI (Ectx := Ectx) ς i] {e' : Expr} (hstep : e -ᵖ-> e')
    (hkeep : ∀ i, KeepsCrashed (Ectx := Ectx) i e)
    (hng : ∀ i, NeverGranted (Ectx := Ectx) (Idx := Idx) i e) :
    (∀ i, (p i).pred G -∗ ς i e ∗ ∃ D, thCarriers i D ∗ Obl.fuels D 1 ∗
      ∃ R, Wit.layers R ∗ (ς i e' -∗ thCarriers i D -∗ Wit.creds R -∗
        L.glwpAt G (callsRelative L J G) ⊥ ⊥ i E e' fun v => (q i v).pred G)) ⊢
      T.valid G (Claim.inject (Code.tripleClaim E e p q)) := by
  rw [Theory.valid_call]
  simp only [← Code.eval_callPre_tripleClaim G E e p q,
    ← Code.eval_callPost_tripleClaim G E e p q]
  exact LClaims.valid_of_pure_step (A := callsClaims L G) (c := Code.tripleClaim E e p q) hstep
    hkeep hng

/-- `Theory.valid_of_pure_step_triple` for a call claim. -/
theorem Theory.valid_of_pure_step [Inhabited State] {ς : ThreadId → Expr → iProp B GF}
    [∀ i, PureExecSI (Ectx := Ectx) ς i] {p : ThreadId → Val → Code L} {e' : Expr}
    (hstep : e -ᵖ-> e') (hkeep : ∀ i, KeepsCrashed (Ectx := Ectx) i e)
    (hng : ∀ i, NeverGranted (Ectx := Ectx) (Idx := Idx) i e) :
    (∀ i, ς i e ∗ ∃ D, thCarriers i D ∗ Obl.fuels D 1 ∗
      ∃ R, Wit.layers R ∗ (ς i e' -∗ thCarriers i D -∗ Wit.creds R -∗
        L.glwpAt G (callsRelative L J G) ⊥ ⊥ i E e' fun v => (p i v).pred G)) ⊢
      T.valid G (Claim.inject (Code.callClaim E e p)) :=
  (forall_mono fun _ => wand_intro sep_elim_left).trans
    (Theory.valid_of_pure_step_triple T hstep hkeep hng)

/-- Introduction of a triple claim by its weakest precondition at every generated knowledge. -/
theorem Theory.known_of_lwp_triple {P : iProp B GF}
    (h : ∀ G, T.Generated G →
      P ⊢ ∀ i, (p i).pred G -∗ Theory.lwpAt T G i E e fun v => (q i v).pred G) :
    P ⊢ T.known (Claim.inject (Code.tripleClaim E e p q)) :=
  T.known_intro fun G hG => (h G hG).trans (Theory.valid_of_lwp_triple T)

/-- Introduction of a call claim by its weakest precondition at every generated knowledge. -/
theorem Theory.known_of_lwp {p : ThreadId → Val → Code L} {P : iProp B GF}
    (h : ∀ G, T.Generated G → P ⊢ ∀ i, Theory.lwpAt T G i E e fun v => (p i v).pred G) :
    P ⊢ T.known (Claim.inject (Code.callClaim E e p)) :=
  T.known_intro fun G hG => (h G hG).trans (Theory.valid_of_lwp T)

/-- Introduction by a first step that is a pure step, paid as in
`Theory.valid_of_pure_step_triple`. -/
theorem Theory.known_intro_pure_step_triple [Inhabited State]
    {ς : ThreadId → Expr → iProp B GF} [∀ i, PureExecSI (Ectx := Ectx) ς i] {P : iProp B GF}
    {e' : Expr} (hstep : e -ᵖ-> e') (hkeep : ∀ i, KeepsCrashed (Ectx := Ectx) i e)
    (hng : ∀ i, NeverGranted (Ectx := Ectx) (Idx := Idx) i e)
    (h : ∀ G, T.Generated G → P ⊢ ∀ i, (p i).pred G -∗ ς i e ∗
      ∃ D, thCarriers i D ∗ Obl.fuels D 1 ∗ ∃ R, Wit.layers R ∗
        (ς i e' -∗ thCarriers i D -∗ Wit.creds R -∗
          L.glwpAt G (callsRelative L J G) ⊥ ⊥ i E e' fun v => (q i v).pred G)) :
    P ⊢ T.known (Claim.inject (Code.tripleClaim E e p q)) :=
  T.known_intro fun G hG =>
    (h G hG).trans (Theory.valid_of_pure_step_triple T hstep hkeep hng)

/-- `Theory.known_intro_pure_step_triple` for a call claim. -/
theorem Theory.known_intro_pure_step [Inhabited State] {ς : ThreadId → Expr → iProp B GF}
    [∀ i, PureExecSI (Ectx := Ectx) ς i] {p : ThreadId → Val → Code L} {P : iProp B GF}
    {e' : Expr} (hstep : e -ᵖ-> e') (hkeep : ∀ i, KeepsCrashed (Ectx := Ectx) i e)
    (hng : ∀ i, NeverGranted (Ectx := Ectx) (Idx := Idx) i e)
    (h : ∀ G, T.Generated G → P ⊢ ∀ i, ς i e ∗
      ∃ D, thCarriers i D ∗ Obl.fuels D 1 ∗ ∃ R, Wit.layers R ∗
        (ς i e' -∗ thCarriers i D -∗ Wit.creds R -∗
          L.glwpAt G (callsRelative L J G) ⊥ ⊥ i E e' fun v => (p i v).pred G)) :
    P ⊢ T.known (Claim.inject (Code.callClaim E e p)) :=
  T.known_intro fun G hG => (h G hG).trans (Theory.valid_of_pure_step T hstep hkeep hng)

/-- Coinduction for one claim by a first step that is a pure step, paid as in
`Theory.valid_of_pure_step_triple`. -/
theorem Theory.known_cofix_pure_step_triple [Inhabited State]
    {ς : ThreadId → Expr → iProp B GF} [∀ i, PureExecSI (Ectx := Ectx) ς i] {P : iProp B GF}
    {e' : Expr} (hstep : e -ᵖ-> e') (hkeep : ∀ i, KeepsCrashed (Ectx := Ectx) i e)
    (hng : ∀ i, NeverGranted (Ectx := Ectx) (Idx := Idx) i e)
    (h : ∀ G, T.Generated G → (P ⊢ G (Claim.inject (Code.tripleClaim E e p q))) →
      P ⊢ ∀ i, (p i).pred G -∗ ς i e ∗ ∃ D, thCarriers i D ∗ Obl.fuels D 1 ∗
        ∃ R, Wit.layers R ∗ (ς i e' -∗ thCarriers i D -∗ Wit.creds R -∗
          L.glwpAt G (callsRelative L J G) ⊥ ⊥ i E e' fun v => (q i v).pred G)) :
    P ⊢ T.known (Claim.inject (Code.tripleClaim E e p q)) :=
  T.known_cofix fun G hG hP =>
    (h G hG hP).trans (Theory.valid_of_pure_step_triple T hstep hkeep hng)

/-- `Theory.known_cofix_pure_step_triple` for a call claim. -/
theorem Theory.known_cofix_pure_step [Inhabited State] {ς : ThreadId → Expr → iProp B GF}
    [∀ i, PureExecSI (Ectx := Ectx) ς i] {p : ThreadId → Val → Code L} {P : iProp B GF}
    {e' : Expr} (hstep : e -ᵖ-> e') (hkeep : ∀ i, KeepsCrashed (Ectx := Ectx) i e)
    (hng : ∀ i, NeverGranted (Ectx := Ectx) (Idx := Idx) i e)
    (h : ∀ G, T.Generated G → (P ⊢ G (Claim.inject (Code.callClaim E e p))) →
      P ⊢ ∀ i, ς i e ∗ ∃ D, thCarriers i D ∗ Obl.fuels D 1 ∗
        ∃ R, Wit.layers R ∗ (ς i e' -∗ thCarriers i D -∗ Wit.creds R -∗
          L.glwpAt G (callsRelative L J G) ⊥ ⊥ i E e' fun v => (p i v).pred G)) :
    P ⊢ T.known (Claim.inject (Code.callClaim E e p)) :=
  T.known_cofix fun G hG hP =>
    (h G hG hP).trans (Theory.valid_of_pure_step T hstep hkeep hng)

end Intro

/-! ### Consequence -/

include J Ectx in
/-- The consequence of a known triple claim: a claim about the same expression at a larger mask
whose precondition, with `R`, gives that of the first and whose postcondition follows from that
of the first; both through masked model updates at the larger mask, as
`LClaims.valid_consequence`. -/
theorem Theory.known_consequence_triple {E E' : NSet Name} {e : Expr} {p p' : ThreadId → Code L}
    {q q' : ThreadId → Val → Code L} {R : iProp B GF} (hE : E ⊆ E')
    (h : ∀ G, T.Generated G → ∀ i, R ∗ (p' i).pred G ⊢ L.mupdAt G E' E'
      iprop((p i).pred G ∗
        ∀ v, (q i v).pred G -∗ L.mupdAt G E' E' ((q' i v).pred G))) :
    R ∗ T.known (Claim.inject (Code.tripleClaim E e p q)) ⊢
      T.known (Claim.inject (Code.tripleClaim E' e p' q')) := by
  refine T.known_inject_intro (callsValidity L J) fun G hG =>
    (sep_mono_right (hG.known_inject_le_valid (callsValidity L J) _)).trans ?_
  have hpre : ∀ i, R ∗ L.eval G (callPre (Code.tripleClaim E' e p' q') i) ⊢
      L.mupdAt G E' E' iprop(L.eval G (callPre (Code.tripleClaim E e p q) i) ∗
        ∀ v, L.eval G (callPost (Code.tripleClaim E e p q) i v) -∗
          L.mupdAt G E' E'
            (L.eval G (callPost (Code.tripleClaim E' e p' q') i v))) := by
    simp only [Code.eval_callPre_tripleClaim, Code.eval_callPost_tripleClaim]
    exact h G hG
  exact LClaims.valid_consequence (A := callsClaims L G) (c := Code.tripleClaim E e p q)
    (c' := Code.tripleClaim E' e p' q') rfl hE hpre

include J Ectx in
/-- The consequence of a known call claim at a larger mask, its postcondition through a masked
model update at the larger mask. -/
theorem Theory.known_consequence {E E' : NSet Name} {e : Expr} {p q : ThreadId → Val → Code L}
    {R : iProp B GF} (hE : E ⊆ E')
    (h : ∀ G, T.Generated G → ∀ i v,
      R ∗ (p i v).pred G ⊢ L.mupdAt G E' E' ((q i v).pred G)) :
    R ∗ T.known (Claim.inject (Code.callClaim E e p)) ⊢
      T.known (Claim.inject (Code.callClaim E' e q)) :=
  Theory.known_consequence_triple T hE fun G hG i => sep_elim_left.trans <| mupd_intro.trans <|
    mupd_mono <| true_sep_mpr.trans <| sep_mono_right <|
      forall_intro fun v => wand_intro (h G hG i v)

/-- A known call claim that follows from a known claim is, from what gives that claim, its plain
weakest precondition. -/
theorem Theory.mixed_elim {c : L.Claim} {a : L.Local (liveCalls Expr Val)} {Q : iProp B GF}
    (h : Q ⊢ T.known c) :
    (T.known c -∗ T.known (Claim.inject a)) ⊢ (Q -∗ Theory.plain T a) :=
  (wand_mono_left h).trans (wand_mono_right (Theory.known_plain T a))

end Rules

/-! ## The relative licence at a knowledge -/

section Run
variable {L} [FragmentIn (liveCalls Expr Val) A] {G : L.Know} {J' : LCallSpec B GF Expr Val}
  {X Y : LConf B GF Expr Val → iProp B GF} {i : ThreadId} {E : NSet Name} {e : Expr}
  {E' : NSet Name}

/-- Running a triple claim of `G`, whose licence is in the call specification, from its
precondition, at any postcondition that follows from its own. -/
theorem glwp_run_triple {p : ThreadId → Code L} {q : ThreadId → Val → Code L}
    {Φ : Val → iProp B GF} (hJ : callsLicence L G ≤ J') (hE : E ⊆ E') (hv : toVal e = none) :
    G (Claim.inject (Code.tripleClaim E e p q)) ∗ (p i).pred G ∗
        (∀ v, (q i v).pred G -∗ Φ v) ⊢
      L.glwpAt G J' X Y i E' e Φ :=
  (sep_mono_right (sep_mono
    (BiEntails.of_eq (Code.eval_callPre_tripleClaim G E e p q i)).2
    (forall_mono fun v => wand_mono_left
      (BiEntails.of_eq (Code.eval_callPost_tripleClaim G E e p q i v)).1))).trans
    ((callsClaims L G).glwp_run (c := Code.tripleClaim E e p q) hJ hE hv)

/-- Running a call claim of `G`, at any postcondition that follows from its own. -/
theorem glwp_run {p : ThreadId → Val → Code L} {Φ : Val → iProp B GF}
    (hJ : callsLicence L G ≤ J') (hE : E ⊆ E') (hv : toVal e = none) :
    G (Claim.inject (Code.callClaim E e p)) ∗ (∀ v, (p i v).pred G -∗ Φ v) ⊢
      L.glwpAt G J' X Y i E' e Φ :=
  (sep_mono_right true_sep_mpr).trans (glwp_run_triple hJ hE hv)

/-- Running a triple claim of `G` from its precondition, at its postcondition. -/
theorem glwp_run_post_triple {p : ThreadId → Code L} {q : ThreadId → Val → Code L}
    (hJ : callsLicence L G ≤ J') (hE : E ⊆ E') (hv : toVal e = none) :
    G (Claim.inject (Code.tripleClaim E e p q)) ∗ (p i).pred G ⊢
      L.glwpAt G J' X Y i E' e fun v => (q i v).pred G :=
  (sep_mono_right (sep_emp.2.trans (sep_mono_right
    (forall_intro fun _ => wand_intro emp_sep.1)))).trans (glwp_run_triple hJ hE hv)

/-- Running a call claim of `G`, at its postcondition. -/
theorem glwp_run_post {p : ThreadId → Val → Code L} (hJ : callsLicence L G ≤ J')
    (hE : E ⊆ E') (hv : toVal e = none) :
    G (Claim.inject (Code.callClaim E e p)) ⊢
      L.glwpAt G J' X Y i E' e fun v => (p i v).pred G :=
  sep_true_mpr.trans (glwp_run_post_triple hJ hE hv)

/-- A triple claim of `G` is, under its precondition, the weakest precondition of its expression
relative to `G`, at every thread. -/
theorem plwp_of_tripleClaim {J : LCallSpec B GF Expr Val} {p : ThreadId → Code L}
    {q : ThreadId → Val → Code L} (hv : toVal e = none) :
    G (Claim.inject (Code.tripleClaim E e p q)) ⊢ ∀ i,
      (p i).pred G -∗ L.glwpAt G (callsRelative L J G) ⊥ ⊥ i E e fun v => (q i v).pred G :=
  forall_intro fun _ =>
    wand_intro (glwp_run_post_triple LCallSpec.le_union_left subset_refl hv)

/-- A call claim of `G` is the weakest precondition of its expression relative to `G`, at every
thread. -/
theorem plwp_of_callClaim {J : LCallSpec B GF Expr Val} {p : ThreadId → Val → Code L}
    (hv : toVal e = none) :
    G (Claim.inject (Code.callClaim E e p)) ⊢
      ∀ i, L.glwpAt G (callsRelative L J G) ⊥ ⊥ i E e fun v => (p i v).pred G :=
  forall_intro fun _ => glwp_run_post LCallSpec.le_union_left subset_refl hv

/-- `plwp_of_tripleClaim` at a larger mask, at any postcondition that follows from its own and
at any guarded hypothesis `Y`. -/
theorem plwp_of_tripleClaim_wand {J : LCallSpec B GF Expr Val} {p : ThreadId → Code L}
    {q : ThreadId → Val → Code L} {Φ : Val → iProp B GF} (hE : E ⊆ E') (hv : toVal e = none) :
    G (Claim.inject (Code.tripleClaim E e p q)) ∗ (p i).pred G ∗
        (∀ v, (q i v).pred G -∗ Φ v) ⊢
      L.glwpAt G (callsRelative L J G) ⊥ Y i E' e Φ :=
  glwp_run_triple LCallSpec.le_union_left hE hv

/-- `plwp_of_callClaim` at a larger mask, at any postcondition that follows from its own and at
any guarded hypothesis `Y`. -/
theorem plwp_of_callClaim_wand {J : LCallSpec B GF Expr Val} {p : ThreadId → Val → Code L}
    {Φ : Val → iProp B GF} (hE : E ⊆ E') (hv : toVal e = none) :
    G (Claim.inject (Code.callClaim E e p)) ∗ (∀ v, (p i v).pred G -∗ Φ v) ⊢
      L.glwpAt G (callsRelative L J G) ⊥ Y i E' e Φ :=
  glwp_run LCallSpec.le_union_left hE hv

end Run

end Installed

end Formula
end Lantana

end
