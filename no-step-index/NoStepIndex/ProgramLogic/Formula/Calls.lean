module

public import NoStepIndex.Model.Formula.Theory
public import NoStepIndex.Model.Formula.Code
public import NoStepIndex.ProgramLogic.Knowledge.AtRank
public import NoStepIndex.ProgramLogic.Knowledge.Positions

/-! # The weakest precondition as a library of claims

The claims about programs are one fragment of the asks (`calls`): a call claim (`callClaim`; of a
family of codes, `Code.callClaim`) is a mask, an expression and a postcondition, the form in which
the rules for clients are stated; a mask is a set of names. The validity of the calls freezes the
call claims at a knowledge `G`: they are a family of claims of `ProgramLogic/Knowledge/Claims.lean`
(`callsClaims`) whose decoder and postconditions are read at the whole of `G`, and a call claim is
valid at `G` when it is valid in that family under the bound of the level (`callsValidity`,
`Theory.valid_call`). Where it is installed (`Calls`), a theory has a weakest precondition at a
knowledge and at what is known (`Theory.wpAt`, `Theory.wp`), under the bound of its level, at a
mask. Adequacy applies to it as it is, at the full mask `NSet.univ` with no ambient call, and it
holds under every larger bound (`pwp_mono_bound`, `ProgramLogic/WeakestPre/Simulation.lean`). The
call part of what is known is consistent for the family frozen at it
(`Theory.callsClaims_consistent`), so a known call runs as a plain weakest precondition against
the ambient call specification alone, and no second knowledge is constructed. See
`docs/two-foundations.md` §5.

## Main statements

`Theory.known_plain`, `Theory.known_wp` -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Formula
open Iris Iris.BI Iris.ProofMode ORA Iris.Std.LawfulSet
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep

/-! ## The fragment of the calls -/

/-- The operation of a call claim: a mask and an expression. It is a type of every universe above
that of the expressions, so that the fragment is in a signature of every such universe. -/
structure CallOp.{m, l} (Expr : Type l) : Type (max m l) where
  /-- The mask, a set of names. -/
  mask : NSet Name
  /-- The expression. -/
  expr : Expr

/-- The fragment of the calls: an operation is a mask and an expression, a position is a value,
and the child at a value is the postcondition there. Its universe comes first: code over a
variable universe of expressions names it (`calls.{max u v} Expr Val`); elsewhere it is
inferred. -/
abbrev calls.{m, l} (Expr Val : Type l) : Fragment.{max m l} :=
  ⟨CallOp.{m} Expr, fun _ _ => ULift.{m} Val⟩

universe u v l m

/-! ## Call claims -/

section CallClaims
variable {Expr Val : Type l} {X Y : Type (max m l)}

/-- The call claim about `e` at the mask `E` with the postcondition `Q`. -/
abbrev callClaim (E : NSet Name) (e : Expr) (Q : Val → Y) : Args (calls.{m} Expr Val) X Y :=
  ⟨⟨E, e⟩, fun v => Q v.down⟩

/-- The mask of a call claim. -/
abbrev callMask (a : Args (calls.{m} Expr Val) X Y) : NSet Name :=
  a.op.mask

/-- The expression of a call claim. -/
abbrev callExpr (a : Args (calls.{m} Expr Val) X Y) : Expr :=
  a.op.expr

/-- The postcondition of a call claim at the value `v`. -/
abbrev callPost (a : Args (calls.{m} Expr Val) X Y) (v : Val) : Y :=
  a.kids ⟨v⟩

end CallClaims

section Calls
variable {I : Type u} [Rank I] {Expr Val : Type l}
  {S A : Signature.{max u v l}}
  {B : Type (max v l)} [UCMRA B] {GF : Type (max u v l) → Type (max u v l)}
  [∀ X, UCMRA (GF X)] {r : I}

open Formula.Notation

/-! ## Codes -/

namespace Code
variable {L : Level S A B GF r}

/-- The call claim about `e` at the mask `E` whose postcondition is the family of codes `p`: the
claim keeps the formulas, the codes their meanings. -/
abbrev callClaim (E : NSet Name) (e : Expr) (p : Val → Code L) :
    Local (calls.{max u v} Expr Val) :=
  Formula.callClaim E e fun v => (p v).form

/-- The postcondition of the claim of a family of codes reads, at every knowledge, as the
meanings of the codes. -/
theorem eval_callPost_callClaim (G : Know) (E : NSet Name) (e : Expr) (p : Val → Code L)
    (v : Val) :
    L.eval G (callPost (callClaim E e p) v) = (p v).pred G :=
  (p v).read G

variable [FragmentIn (calls.{max u v} Expr Val) A]

/-- The ask of the call claim `a`, whose meaning is the knowledge at its claim. -/
abbrev call (a : Local (calls.{max u v} Expr Val)) : Code L :=
  ofClaim (Claim.inject a)

end Code

/-! ## The family frozen at a knowledge, and the validity -/

variable {State Obs : Type _} [Language Expr State Obs Val] [ProgramG (IProp I B GF) State Val]
variable (L : Level S A B GF r)

/-- The call claims frozen at the knowledge `G`: the decoder at `G`, the mask, the expression, and
the postcondition read at `G`. The family over the call claims that it takes as its knowledge
selects which claims run. -/
abbrev callsClaims (G : Know) : Claims I B GF (Form S A) Expr Val
    (Local (calls.{max u v} Expr Val)) where
  dec _ := L.dec G
  mask a := callMask a
  expr a := callExpr a
  post _ a v := L.eval G (callPost a v)

section Licence
variable [FragmentIn (calls.{max u v} Expr Val) A]

/-- The licence of the knowledge `G`: a run of a call claim, whose token is `G` at its claim. -/
abbrev callsLicence (G : Know) : CallSpec (IProp I B GF) Expr Val :=
  (callsClaims L G).licence fun a => G (Claim.inject a)

/-- The call specification relative to `G`: the licence of `G` joined with `J`. -/
abbrev callsRelative (J : CallSpec (IProp I B GF) Expr Val) (G : Know) :
    CallSpec (IProp I B GF) Expr Val :=
  callsLicence L G ∪ J

end Licence

variable [InvIn GF (Form S A)]

/-- The validity of the calls against the ambient call specification `J`: a call claim is valid
at `G` with the injection `ι` when it is valid in the family frozen at `G`, whose knowledge is
`G` at the injected claims, under the bound of the level. -/
def callsValidity (J : CallSpec (IProp I B GF) Expr Val) :
    Validity L (calls.{max u v} Expr Val) where
  valid ι G a := (callsClaims L G).valid L.bound J (fun b => G (ι b)) a

/-- The calls, a fragment of the ask signature, are installed in the theory `T` against the
ambient call specification `J`: the validity at their slot is `callsValidity L J`. The theory
determines the call specification and the types of the calls, so the rules find them from the
installation. -/
class Calls {L : Level S A B GF r} (T : Theory L) {Expr Val : outParam (Type l)}
    {State Obs : outParam (Type _)} [Language Expr State Obs Val]
    [ProgramG (IProp I B GF) State Val]
    (J : outParam (CallSpec (IProp I B GF) Expr Val))
    [FragmentIn (calls.{max u v} Expr Val) A] : Prop where
  /-- The validity of the calls is installed in the theory. -/
  installed : ValidityIn T (callsValidity L J)

attribute [instance] Calls.installed

/-! ## Preserving fitting -/

section PreservesFits

omit [InvIn GF (Form S A)] in
/-- At a knowledge that fits at `Rank.succ r`, the call claims frozen at it are at the rank
`Rank.succ r`, when the program parameters fit at a rank `s ≤ Rank.succ r`. -/
theorem callsClaims_atRank {s : I} [ProgramRank I B GF State Val s]
    [hs : RankLe s (Rank.succ r)] {G : Know} (hG : FitsAll (Rank.succ r) G) :
    (callsClaims (Expr := Expr) (Val := Val) L G).AtRank (Rank.succ r) where
  toProgramRank := ProgramRank.mono ‹_› hs.le
  decBelow _ _ := haveI := L.stratified hG; (inferInstance : DecBelow (L.dec G) (Rank.succ r))
  fits_post _ _ _ _ := L.fits_eval hG _

/-- The validity of the calls preserves fitting at `Rank.succ r`, for every injection, against a
call specification that preserves fitting there. -/
theorem callsValidity_preservesFits {s : I} [ProgramRank I B GF State Val s]
    [RankLe s (Rank.succ r)] (J : CallSpec (IProp I B GF) Expr Val)
    [J.PreservesFits (Rank.succ r)] (ι : Local (calls.{max u v} Expr Val) → Cl) :
    (callsValidity L J).PreservesFits ι := fun _ hG a =>
  (callsClaims_atRank L hG).fits_valid (fun b => hG (ι b)) a

end PreservesFits

/-! ## The weakest precondition at a knowledge -/

section Wp
variable {L} (T : Theory L) {J : CallSpec (IProp I B GF) Expr Val}

/-- The weakest precondition of `T` at the knowledge `G`: under the bound of the level, at the
decoder at `G`, against the call specification `J` of the installed calls, at the mask `E`. -/
abbrev Theory.wpAt [FragmentIn (calls.{max u v} Expr Val) A] [Calls T J] (G : Know)
    (E : NSet Name) (e : Expr) (Φ : Val → IProp I B GF) : IProp I B GF :=
  pwp L.bound (L.dec G) J ⊥ E e Φ

/-- The weakest precondition of `T` at what is known. -/
abbrev Theory.wp [FragmentIn (calls.{max u v} Expr Val) A] [Calls T J] (E : NSet Name)
    (e : Expr) (Φ : Val → IProp I B GF) : IProp I B GF :=
  T.wpAt T.known E e Φ

/-- The plain weakest precondition of a call claim at the knowledge `G`, with its postcondition
read at `G`. -/
abbrev Theory.plainAt [FragmentIn (calls.{max u v} Expr Val) A] [Calls T J] (G : Know)
    (a : Local (calls.{max u v} Expr Val)) : IProp I B GF :=
  T.wpAt G (callMask a) (callExpr a) fun v => L.eval G (callPost a v)

/-- The plain weakest precondition of a call claim at what is known. -/
abbrev Theory.plain [FragmentIn (calls.{max u v} Expr Val) A] [Calls T J]
    (a : Local (calls.{max u v} Expr Val)) : IProp I B GF :=
  T.plainAt T.known a

variable [FragmentIn (calls.{max u v} Expr Val) A] [Calls T J]

/-- The plain weakest precondition at `G` of the claim of a family of codes has the meanings of
the codes at `G` as its postcondition. -/
theorem Theory.plainAt_callClaim (G : Know) (E : NSet Name) (e : Expr) (p : Val → Code L) :
    T.plainAt G (Code.callClaim E e p) = T.wpAt G E e fun v => (p v).pred G := by
  rw [Theory.plainAt, ← funext (Code.eval_callPost_callClaim G E e p)]

theorem Theory.plain_callClaim (E : NSet Name) (e : Expr) (p : Val → Code L) :
    T.plain (Code.callClaim E e p) = T.wp E e fun v => (p v).pred T.known :=
  T.plainAt_callClaim T.known E e p

end Wp

/-! ## The rules of installed calls -/

section Installed
variable {L} (T : Theory L) {J : CallSpec (IProp I B GF) Expr Val}
  [FragmentIn (calls.{max u v} Expr Val) A] [Calls T J]

/-- The dispatch law of the calls: at the claim of a local call claim, the validity of the theory
is the validity in the family frozen at `G`, whose knowledge is `G` at the claims of the local call
claims. -/
theorem Theory.valid_call (G : Know) (a : Local (calls.{max u v} Expr Val)) :
    T.valid G (Claim.inject a) =
      (callsClaims L G).valid L.bound J (fun b => G (Claim.inject b)) a :=
  T.valid_inject (callsValidity L J) G a

/-- The call part of what is known is consistent for the family frozen at what is known. -/
theorem Theory.callsClaims_consistent :
    (callsClaims L T.known).Consistent L.bound J fun a => T.known (Claim.inject a) :=
  T.known_inject_elim (callsValidity L J)

/-- A known call claim runs: it gives its plain weakest precondition at what is known, against
`J` alone. -/
theorem Theory.known_plain (a : Local (calls.{max u v} Expr Val)) :
    T.known (Claim.inject a) ⊢ T.plain a :=
  (T.callsClaims_consistent).plain a

theorem Theory.known_plain_of_eq {a : Local (calls.{max u v} Expr Val)} {Φ : Val → IProp I B GF}
    (h : ∀ v, L.eval T.known (callPost a v) = Φ v) :
    T.known (Claim.inject a) ⊢ T.wp (callMask a) (callExpr a) Φ := by
  obtain rfl : (fun v => L.eval T.known (callPost a v)) = Φ := funext h
  exact T.known_plain a

variable {T} in
/-- The claim of a family of codes runs with the postcondition that the codes mean at what is
known. -/
theorem Theory.known_wp (E : NSet Name) (e : Expr) (p : Val → Code L) :
    T.known (Claim.inject (Code.callClaim E e p)) ⊢
      T.wp E e fun v => (p v).pred T.known :=
  T.known_plain_of_eq (Code.eval_callPost_callClaim T.known E e p)

variable {T} in
/-- The claim of a family of codes runs with every postcondition that the meanings of the codes
at what is known give. -/
theorem Theory.known_wp_wand {E : NSet Name} {e : Expr} {p : Val → Code L}
    {Φ : Val → IProp I B GF} :
    T.known (Claim.inject (Code.callClaim E e p)) ∗ (∀ v, (p v).pred T.known -∗ Φ v) ⊢
      T.wp E e Φ :=
  (sep_mono_left (Theory.known_wp E e p)).trans pwp_wand

section Intro
variable {G : Know} {E : NSet Name} {e : Expr} {p : Val → Code L}

/-- A plain weakest precondition at `G` of the claim of a family of codes is valid at `G`. -/
theorem Theory.valid_of_plain :
    T.wpAt G E e (fun v => (p v).pred G) ⊢ T.valid G (Claim.inject (Code.callClaim E e p)) := by
  rw [T.valid_call, ← funext (Code.eval_callPost_callClaim G E e p)]
  exact Claims.valid_of_plain (A := callsClaims L G) (c := Code.callClaim E e p)

/-- Validity by a pure step of the program into the weakest precondition relative to `G`. -/
theorem Theory.valid_of_pure_step [Inhabited State] {e' : Expr} (hstep : e -ᵖ-> e') :
    pwp L.bound (L.dec G) (callsRelative L J G) ⊥ E e' (fun v => (p v).pred G) ⊢
      T.valid G (Claim.inject (Code.callClaim E e p)) := by
  rw [T.valid_call, ← funext (Code.eval_callPost_callClaim G E e p)]
  exact Claims.valid_of_pure_step (A := callsClaims L G) (c := Code.callClaim E e p) hstep

/-- Introduction: the claim of a family of codes whose plain weakest precondition holds at every
generated knowledge is known. -/
theorem Theory.known_of_plain {P : IProp I B GF}
    (h : ∀ G, T.Generated G → P ⊢ T.wpAt G E e fun v => (p v).pred G) :
    P ⊢ T.known (Claim.inject (Code.callClaim E e p)) :=
  T.known_inject_intro (callsValidity L J) fun G hG =>
    (h G hG).trans <| funext (Code.eval_callPost_callClaim G E e p) ▸
      Claims.valid_of_plain (A := callsClaims L G) (c := Code.callClaim E e p)

theorem Theory.known_intro_pure_step [Inhabited State] {P : IProp I B GF} {e' : Expr}
    (hstep : e -ᵖ-> e')
    (h : ∀ G, T.Generated G →
      P ⊢ pwp L.bound (L.dec G) (callsRelative L J G) ⊥ E e' fun v => (p v).pred G) :
    P ⊢ T.known (Claim.inject (Code.callClaim E e p)) :=
  T.known_inject_intro (callsValidity L J) fun G hG =>
    (h G hG).trans <| funext (Code.eval_callPost_callClaim G E e p) ▸
      Claims.valid_of_pure_step (A := callsClaims L G) (c := Code.callClaim E e p) hstep

/-- Introduction with the recursive hypothesis, by a pure step: at every generated knowledge `G`
that `P` gives the claim at, the reduct runs relative to `G`. -/
theorem Theory.known_cofix_pure_step [Inhabited State] {P : IProp I B GF} {e' : Expr}
    (hstep : e -ᵖ-> e')
    (h : ∀ G, T.Generated G → (P ⊢ G (Claim.inject (Code.callClaim E e p))) →
      P ⊢ pwp L.bound (L.dec G) (callsRelative L J G) ⊥ E e' fun v => (p v).pred G) :
    P ⊢ T.known (Claim.inject (Code.callClaim E e p)) :=
  T.known_inject_cofix (callsValidity L J) fun G hG hP =>
    (h G hG hP).trans <| funext (Code.eval_callPost_callClaim G E e p) ▸
      Claims.valid_of_pure_step (A := callsClaims L G) (c := Code.callClaim E e p) hstep

/-- Introduction from another bound and decoder: a weakest precondition under `β₀` at `d` gives
the known claim if the masked updates under the bound of the level at the decoder at every
generated knowledge include those under `β₀` at `d`, at a smaller mask and a stronger
postcondition. -/
theorem Theory.known_of_fupdLe {β₀ : Bound I} {E₀ : NSet Name}
    {d : Label I B GF (Form S A) → IProp I B GF} {Φ : Val → IProp I B GF}
    (hw : ∀ G, T.Generated G → FUpdLe β₀ d L.bound (L.dec G)) (hE : E₀ ⊆ E)
    (hpost : ∀ G, T.Generated G → ∀ v, Φ v ⊢ (p v).pred G) :
    pwp β₀ d J ⊥ E₀ e Φ ⊢ T.known (Claim.inject (Code.callClaim E e p)) :=
  T.known_inject_intro (callsValidity L J) fun G hG =>
    pwp_unfold.1.trans <|
      (callsClaims L G).valid_of_fupdLe (c := Code.callClaim E e p) (hw G hG)
        CallSpec.le_union_right CallSpec.le_union_right hE fun v =>
          (hpost G hG v).trans (BiEntails.of_eq (Code.eval_callPost_callClaim G E e p v)).2

end Intro

/-! ### Consequence -/

include J in
/-- Consequence: a known claim of `p` and a resource `R` give the known claim of `q` about the
same expression at a larger mask, if at every generated knowledge `R` and the meanings of `p` give
those of `q` after a masked update at the mask of the claim of `p`. -/
theorem Theory.known_consequence {E E' : NSet Name} {e : Expr} {p q : Val → Code L}
    {R : IProp I B GF} (hE : E ⊆ E')
    (h : ∀ G, T.Generated G → ∀ v,
      R ∗ (p v).pred G ⊢ fupd L.bound (L.dec G) E E ((q v).pred G)) :
    R ∗ T.known (Claim.inject (Code.callClaim E e p)) ⊢
      T.known (Claim.inject (Code.callClaim E' e q)) := by
  refine T.known_inject_intro (callsValidity L J) fun G hG =>
    (sep_mono_right (hG.known_inject_le_valid (callsValidity L J) _)).trans ?_
  have hpost : ∀ v, R ∗ L.eval G (callPost (Code.callClaim E e p) v) ⊢
      fupd L.bound (L.dec G) E E (L.eval G (callPost (Code.callClaim E' e q) v)) := fun v => by
    rw [Code.eval_callPost_callClaim, Code.eval_callPost_callClaim]
    exact h G hG v
  exact Claims.valid_consequence (A := callsClaims L G) (c := Code.callClaim E e p)
    (c' := Code.callClaim E' e q) rfl hE hpost

/-- A known claim of a family of codes runs under every bound `β'` at every decoder `d'` whose
masked updates include those under the bound of the level at the decoder at what is known,
against every call specification that contains `J`, at all hypotheses, with no licence. -/
theorem Theory.known_gwp_fupdLe {β' : Bound I}
    {d' : Label I B GF (Form S A) → IProp I B GF}
    {J' : CallSpec (IProp I B GF) Expr Val}
    {X Y : Conf (IProp I B GF) Expr Val → IProp I B GF} {E : NSet Name} {e : Expr}
    {p : Val → Code L} {E' : NSet Name} {Φ : Val → IProp I B GF}
    (hw : FUpdLe L.bound (L.dec T.known) β' d') (hJ : J ≤ J') (hE : E ⊆ E') :
    T.known (Claim.inject (Code.callClaim E e p)) ∗ (∀ v, (p v).pred T.known -∗ Φ v) ⊢
      gwp β' d' J' X Y E' e Φ :=
  (sep_mono_left (Theory.known_wp E e p)).trans <|
    (pwp_wand_fupdLe (g := Y) hw hJ hE).trans gwp_of_pwp

theorem Theory.mixed_elim {c : Cl} {a : Local (calls.{max u v} Expr Val)} {Q : IProp I B GF}
    (h : Q ⊢ T.known c) :
    (T.known c -∗ T.known (Claim.inject a)) ⊢ (Q -∗ T.plain a) :=
  (wand_mono_left h).trans (wand_mono_right (T.known_plain a))

end Installed

/-! ## The relative licence at a knowledge -/

section Run
variable {L} [FragmentIn (calls.{max u v} Expr Val) A] {G : Know}
  {J' : CallSpec (IProp I B GF) Expr Val}
  {X Y : Conf (IProp I B GF) Expr Val → IProp I B GF} {E : NSet Name} {e : Expr}
  {p : Val → Code L} {E' : NSet Name}

/-- Running the claim of a family of codes, against a call specification `J'` that contains the
licence of `G`, at all hypotheses. -/
theorem gwp_run {Φ : Val → IProp I B GF} (hJ : callsLicence L G ≤ J') (hE : E ⊆ E')
    (hv : toVal e = none) :
    G (Claim.inject (Code.callClaim E e p)) ∗ (∀ v, (p v).pred G -∗ Φ v) ⊢
      gwp L.bound (L.dec G) J' X Y E' e Φ :=
  (sep_mono_right (forall_mono fun v => wand_mono_left
    (BiEntails.of_eq (Code.eval_callPost_callClaim G E e p v)).1)).trans
    ((callsClaims L G).gwp_run (c := Code.callClaim E e p) hJ hE hv)

theorem gwp_run_post (hJ : callsLicence L G ≤ J') (hE : E ⊆ E') (hv : toVal e = none) :
    G (Claim.inject (Code.callClaim E e p)) ⊢
      gwp L.bound (L.dec G) J' X Y E' e fun v => (p v).pred G := by
  rw [← funext (Code.eval_callPost_callClaim G E e p)]
  exact (callsClaims L G).gwp_run_post hJ hE hv

/-- Relative to `G`, a claim of `G` about an expression that is not a value gives its own weakest
precondition by running itself: the reason for the guard of validity. -/
theorem pwp_of_callClaim {J : CallSpec (IProp I B GF) Expr Val} (hv : toVal e = none) :
    G (Claim.inject (Code.callClaim E e p)) ⊢
      pwp L.bound (L.dec G) (callsRelative L J G) ⊥ E e fun v => (p v).pred G :=
  gwp_run_post CallSpec.le_union_left subset_refl hv

theorem pwp_of_callClaim_wand {J : CallSpec (IProp I B GF) Expr Val}
    {Φ : Val → IProp I B GF} (hE : E ⊆ E') (hv : toVal e = none) :
    G (Claim.inject (Code.callClaim E e p)) ∗ (∀ v, (p v).pred G -∗ Φ v) ⊢
      pwp L.bound (L.dec G) (callsRelative L J G) Y E' e Φ :=
  gwp_run CallSpec.le_union_left hE hv

end Run

end Calls

end Formula
end NoStepIndex

end
