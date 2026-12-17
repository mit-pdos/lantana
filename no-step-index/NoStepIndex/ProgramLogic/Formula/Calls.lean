module

public import NoStepIndex.Model.Formula.Single
public import NoStepIndex.Model.Formula.Code
public import NoStepIndex.Model.Formula.Masks
public import NoStepIndex.ProgramLogic.Combined.AtRank
public import NoStepIndex.ProgramLogic.Knowledge.Positions

/-! # The weakest precondition as a library of claims

The claims about programs are one fragment of the asks (`calls`): an operation is a mask code and
an expression, a position is a value, and the children are the postcondition. Its call claims
(`callClaim`) and those of families of codes (`Code.callClaim`), with the meanings of the codes as
postconditions, are the form in which the rules for clients are stated. At a knowledge `G` the call
claims are a family of claims of `ProgramLogic/Knowledge/Claims.lean` (`callsClaims`) whose decoder
and postconditions are read at the whole of `G`, with the licence of `G` (`callsLicence`,
`callsRelative`); the validity of the calls (`callsValidity`) is the validity of that family, with
`G` at the injected claims as its knowledge, and it preserves fitting
(`callsValidity_preservesFits`). Where it is installed (`Calls`), a theory has a weakest
precondition at a knowledge and at what is known (`Theory.wpAt`, `Theory.wp`); the call part of
what is known is consistent for the family frozen at it, so a known call runs as a plain weakest
precondition against the ambient call specification alone (`Theory.known_plain`,
`Theory.known_wp`), and no second knowledge is constructed. Introduction, consequence and the run
of a known claim over an extension follow; at a candidate knowledge a claim runs against a call
specification that contains its licence (`gwp_run`). The theory of the calls alone is the theory of
one validity (`callsTheory`). See `docs/two-foundations.md` §5.

## Main statements

`Theory.valid_call`, `Theory.callsClaims_consistent`, `Theory.known_plain`,
`callsValidity_preservesFits`, `Theory.known_cofix_pure_step`, `Theory.known_wp` -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Formula
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep

/-! ## The fragment of the calls -/

universe u v l m

/-- The operation of a call claim: a mask code and an expression. -/
structure CallOp (M : Type m) (Expr : Type l) : Type (max m l) where
  /-- The mask code. -/
  mask : M
  /-- The expression. -/
  expr : Expr

/-- The fragment of the calls: an operation is a mask code and an expression, a position is a
value, and the child at a value is the postcondition there. -/
abbrev calls (M : Type m) (Expr Val : Type l) : Fragment.{max m l} :=
  ⟨CallOp M Expr, fun _ _ => ULift.{m} Val⟩

/-- The ask signature whose one slot holds the calls. -/
abbrev callsOnly (M : Type m) (Expr Val : Type l) : Signature.{max m l} :=
  Signature.single (calls M Expr Val)

/-! ## Call claims -/

section CallClaims
variable {M : Type m} {Expr Val : Type l} {X Y : Type (max m l)}

/-- The call claim about `e` at the mask code `E` with the postcondition `Q`. -/
abbrev callClaim (E : M) (e : Expr) (Q : Val → Y) : Args (calls M Expr Val) X Y :=
  ⟨⟨E, e⟩, fun v => Q v.down⟩

/-- The mask code of a call claim. -/
abbrev callMask (a : Args (calls M Expr Val) X Y) : M :=
  a.op.mask

/-- The expression of a call claim. -/
abbrev callExpr (a : Args (calls M Expr Val) X Y) : Expr :=
  a.op.expr

/-- The postcondition of a call claim at the value `v`. -/
abbrev callPost (a : Args (calls M Expr Val) X Y) (v : Val) : Y :=
  a.kids ⟨v⟩

end CallClaims

section Calls
variable {I : Type u} [Rank I] {M : Type (max u v)} {Expr Val : Type l}
  {S A : Signature.{max u v l}}
  {B : Type (max v l)} [UCMRA B] {GF : Type (max u v l) → Type (max u v l)}
  [∀ X, UCMRA (GF X)] {r : I}

open Formula.Notation

/-! ## Codes -/

namespace Code
variable {L : Level S A B GF r}

/-- The call claim about `e` at the mask code `E` whose postcondition is the family of codes
`p`: the claim keeps the formulas, the codes their meanings. -/
abbrev callClaim (E : M) (e : Expr) (p : Val → Code L) : Local (calls M Expr Val) :=
  Formula.callClaim E e fun v => (p v).form

/-- The postcondition of the claim of a family of codes reads, at every knowledge, as the
meanings of the codes. -/
theorem eval_callPost_callClaim (G : Know) (E : M) (e : Expr) (p : Val → Code L) (v : Val) :
    L.eval G (callPost (callClaim E e p) v) = (p v).pred G :=
  (p v).read G

variable [FragmentIn (calls M Expr Val) A]

/-- The ask of the call claim `a`, whose meaning is the knowledge at its claim. -/
abbrev call (a : Local (calls M Expr Val)) : Code L :=
  ofClaim (Claim.inject a)

end Code

/-! ## The family frozen at a knowledge, and the validity -/

variable {State Obs : Type _} [Language Expr State Obs Val] [ProgramG (IProp I B GF) State Val]
variable (L : Level S A B GF r) (masks : MaskMap r M)

/-- The call claims frozen at the knowledge `G`: the decoder at `G`, the mask read by `masks`, the
expression, and the postcondition read at `G`. The family over the call claims that it takes as
its knowledge selects which claims run. -/
abbrev callsClaims (G : Know) : Claims (IProp I B GF) (IName I) (Label I B GF (Form S A)) Expr
    Val (Local (calls M Expr Val)) where
  dec _ := L.dec G
  mask a := masks.read (callMask a)
  expr a := callExpr a
  post _ a v := L.eval G (callPost a v)

section Licence
variable [FragmentIn (calls M Expr Val) A]

/-- The licence of the knowledge `G`: a run of a call claim, whose token is `G` at its claim. -/
abbrev callsLicence (G : Know) : CallSpec (IProp I B GF) (IName I) Expr Val :=
  (callsClaims L masks G).licence fun a => G (Claim.inject a)

/-- The call specification relative to `G`: the licence of `G` joined with `J`. -/
abbrev callsRelative (J : CallSpec (IProp I B GF) (IName I) Expr Val) (G : Know) :
    CallSpec (IProp I B GF) (IName I) Expr Val :=
  callsLicence L masks G ∪ J

end Licence

variable [InvIn GF (Form S A)]

/-- The validity of the calls against the ambient call specification `J`: a call claim is valid
at `G` with the injection `ι` when it is valid in the family frozen at `G`, whose knowledge is
`G` at the injected claims. -/
def callsValidity (J : CallSpec (IProp I B GF) (IName I) Expr Val) :
    Validity L (calls M Expr Val) where
  valid ι G a := (callsClaims L masks G).valid L.domain J (fun b => G (ι b)) a

/-- The calls, a fragment of the ask signature, are installed in the theory `T`, with the mask
map `masks`, against the ambient call specification `J`: the validity at their slot is
`callsValidity L masks J`. The theory determines the mask map, the call specification and the
types of the calls, so the rules find them from the installation. -/
class Calls {L : Level S A B GF r} (T : Theory L) {M : outParam (Type (max u v))}
    {Expr Val : outParam (Type l)} {State Obs : outParam (Type _)} [Language Expr State Obs Val]
    [ProgramG (IProp I B GF) State Val] (masks : outParam (MaskMap r M))
    (J : outParam (CallSpec (IProp I B GF) (IName I) Expr Val)) [FragmentIn (calls M Expr Val) A] :
    Prop where
  /-- The validity of the calls is installed in the theory. -/
  installed : ValidityIn T (callsValidity L masks J)

attribute [instance] Calls.installed

/-! ## Preserving fitting -/

section PreservesFits

/-- At a knowledge that fits at `Rank.succ r`, the call claims frozen at it are at the rank
`Rank.succ r`, when the program parameters fit at a rank `s ≤ Rank.succ r`. -/
theorem callsClaims_atRank {s : I} [ProgramRank I B GF State Val s]
    [hs : RankLe s (Rank.succ r)] {G : Know} (hG : FitsAll (Rank.succ r) G) :
    (callsClaims (Expr := Expr) (Val := Val) L masks G).AtRank (Rank.succ r) where
  fits_wsat _ _ := haveI := L.stratified hG; fits_wsat
  mask_subset _ := masks.subset _
  fits_post _ _ _ _ := L.fits_eval hG _
  fits_stateInterp σ := (ProgramRank.fits_stateInterp σ).mono hs.le
  fits_forkPost v := (ProgramRank.fits_forkPost v).mono hs.le

/-- The validity of the calls preserves fitting at `Rank.succ r`, for every injection, against a
call specification that preserves fitting there. -/
theorem callsValidity_preservesFits {s : I} [ProgramRank I B GF State Val s]
    [RankLe s (Rank.succ r)] (J : CallSpec (IProp I B GF) (IName I) Expr Val)
    [J.PreservesFits (Rank.succ r)] (ι : Local (calls M Expr Val) → Cl) :
    (callsValidity L masks J).PreservesFits ι := fun _ hG a =>
  (callsClaims_atRank L masks hG).fits_valid (fun b => hG (ι b)) a

end PreservesFits

/-! ## The weakest precondition at a knowledge -/

section Wp
variable {L} (T : Theory L) {masks} {J : CallSpec (IProp I B GF) (IName I) Expr Val}

/-- The weakest precondition of `T` at the knowledge `G`: over the domain of the level, at the
decoder at `G`, against the call specification `J` of the installed calls, at the mask that their
mask map reads from the mask code `E`. -/
abbrev Theory.wpAt [FragmentIn (calls M Expr Val) A] [Calls T masks J] (G : Know) (E : M)
    (e : Expr) (Φ : Val → IProp I B GF) : IProp I B GF :=
  pwp L.domain (L.dec G) J ⊥ (masks.read E) e Φ

/-- The weakest precondition of `T` at what is known. -/
abbrev Theory.wp [FragmentIn (calls M Expr Val) A] [Calls T masks J] (E : M) (e : Expr)
    (Φ : Val → IProp I B GF) : IProp I B GF :=
  T.wpAt T.known E e Φ

/-- The plain weakest precondition of a call claim at the knowledge `G`, with its postcondition
read at `G`. -/
abbrev Theory.plainAt [FragmentIn (calls M Expr Val) A] [Calls T masks J] (G : Know)
    (a : Local (calls M Expr Val)) : IProp I B GF :=
  T.wpAt G (callMask a) (callExpr a) fun v => L.eval G (callPost a v)

/-- The plain weakest precondition of a call claim at what is known. -/
abbrev Theory.plain [FragmentIn (calls M Expr Val) A] [Calls T masks J]
    (a : Local (calls M Expr Val)) : IProp I B GF :=
  T.plainAt T.known a

variable [FragmentIn (calls M Expr Val) A] [Calls T masks J]

/-- At a mask code that reads as the domain, the weakest precondition of `T` is the weakest
precondition over the domain at the full mask, to which adequacy applies. -/
theorem Theory.wp_eq_pwp_domain {E : M} (hE : masks.read E = L.domain) (e : Expr)
    (Φ : Val → IProp I B GF) : T.wp E e Φ = pwp L.domain (L.dec T.known) J ⊥ L.domain e Φ := by
  rw [Theory.wp, Theory.wpAt, hE]

/-- The plain weakest precondition at `G` of the claim of a family of codes has the meanings of
the codes at `G` as its postcondition. -/
theorem Theory.plainAt_callClaim (G : Know) (E : M) (e : Expr) (p : Val → Code L) :
    T.plainAt G (Code.callClaim E e p) = T.wpAt G E e fun v => (p v).pred G := by
  rw [Theory.plainAt, ← funext (Code.eval_callPost_callClaim G E e p)]

theorem Theory.plain_callClaim (E : M) (e : Expr) (p : Val → Code L) :
    T.plain (Code.callClaim E e p) = T.wp E e fun v => (p v).pred T.known :=
  T.plainAt_callClaim T.known E e p

end Wp

/-! ## The rules of installed calls -/

section Installed
variable {L} (T : Theory L) {masks} {J : CallSpec (IProp I B GF) (IName I) Expr Val}
  [FragmentIn (calls M Expr Val) A] [Calls T masks J]

/-- The dispatch law of the calls: at the claim of a local call claim, the validity of the theory
is the validity in the family frozen at `G`, whose knowledge is `G` at the claims of the local call
claims. -/
theorem Theory.valid_call (G : Know) (a : Local (calls M Expr Val)) :
    T.valid G (Claim.inject a) =
      (callsClaims L masks G).valid L.domain J (fun b => G (Claim.inject b)) a :=
  T.valid_inject (callsValidity L masks J) G a

/-- The call part of what is known is consistent for the family frozen at what is known. -/
theorem Theory.callsClaims_consistent :
    (callsClaims L masks T.known).Consistent L.domain J fun a => T.known (Claim.inject a) :=
  T.known_inject_elim (callsValidity L masks J)

/-- A known call claim runs: it gives its plain weakest precondition at what is known, against
`J` alone. -/
theorem Theory.known_plain (a : Local (calls M Expr Val)) :
    T.known (Claim.inject a) ⊢ T.plain a :=
  (T.callsClaims_consistent).plain a

theorem Theory.known_plain_of_eq {a : Local (calls M Expr Val)} {Φ : Val → IProp I B GF}
    (h : ∀ v, L.eval T.known (callPost a v) = Φ v) :
    T.known (Claim.inject a) ⊢ T.wp (callMask a) (callExpr a) Φ := by
  obtain rfl : (fun v => L.eval T.known (callPost a v)) = Φ := funext h
  exact T.known_plain a

variable {T} in
/-- The claim of a family of codes runs with the postcondition that the codes mean at what is
known. -/
theorem Theory.known_wp (E : M) (e : Expr) (p : Val → Code L) :
    T.known (Claim.inject (Code.callClaim E e p)) ⊢
      T.wp E e fun v => (p v).pred T.known :=
  T.known_plain_of_eq (Code.eval_callPost_callClaim T.known E e p)

variable {T} in
/-- The claim of a family of codes runs with every postcondition that the meanings of the codes
at what is known give. -/
theorem Theory.known_wp_wand {E : M} {e : Expr} {p : Val → Code L} {Φ : Val → IProp I B GF} :
    T.known (Claim.inject (Code.callClaim E e p)) ∗ (∀ v, (p v).pred T.known -∗ Φ v) ⊢
      T.wp E e Φ :=
  (sep_mono_left (Theory.known_wp E e p)).trans pwp_wand

section Intro
variable {G : Know} {E : M} {e : Expr} {p : Val → Code L}

/-- A plain weakest precondition at `G` of the claim of a family of codes is valid at `G`. -/
theorem Theory.valid_of_plain :
    T.wpAt G E e (fun v => (p v).pred G) ⊢ T.valid G (Claim.inject (Code.callClaim E e p)) := by
  rw [T.valid_call, ← funext (Code.eval_callPost_callClaim G E e p)]
  exact Claims.valid_of_plain (A := callsClaims L masks G) (c := Code.callClaim E e p)

/-- Validity by a pure step of the program into the weakest precondition relative to `G`. -/
theorem Theory.valid_of_pure_step [Inhabited State] {e' : Expr} (hstep : e -ᵖ-> e') :
    pwp L.domain (L.dec G) (callsRelative L masks J G) ⊥ (masks.read E) e'
        (fun v => (p v).pred G) ⊢
      T.valid G (Claim.inject (Code.callClaim E e p)) := by
  rw [T.valid_call, ← funext (Code.eval_callPost_callClaim G E e p)]
  exact Claims.valid_of_pure_step (A := callsClaims L masks G) (c := Code.callClaim E e p) hstep

/-- Introduction: the claim of a family of codes whose plain weakest precondition holds at every
generated knowledge is known. -/
theorem Theory.known_of_plain {P : IProp I B GF}
    (h : ∀ G, T.Generated G → P ⊢ T.wpAt G E e fun v => (p v).pred G) :
    P ⊢ T.known (Claim.inject (Code.callClaim E e p)) :=
  T.known_inject_intro (callsValidity L masks J) fun G hG =>
    (h G hG).trans <| funext (Code.eval_callPost_callClaim G E e p) ▸
      Claims.valid_of_plain (A := callsClaims L masks G) (c := Code.callClaim E e p)

theorem Theory.known_intro_pure_step [Inhabited State] {P : IProp I B GF} {e' : Expr}
    (hstep : e -ᵖ-> e')
    (h : ∀ G, T.Generated G →
      P ⊢ pwp L.domain (L.dec G) (callsRelative L masks J G) ⊥ (masks.read E) e'
        fun v => (p v).pred G) :
    P ⊢ T.known (Claim.inject (Code.callClaim E e p)) :=
  T.known_inject_intro (callsValidity L masks J) fun G hG =>
    (h G hG).trans <| funext (Code.eval_callPost_callClaim G E e p) ▸
      Claims.valid_of_pure_step (A := callsClaims L masks G) (c := Code.callClaim E e p) hstep

/-- Introduction with the recursive hypothesis, by a pure step: at every generated knowledge `G`
that `P` gives the claim at, the reduct runs relative to `G`. -/
theorem Theory.known_cofix_pure_step [Inhabited State] {P : IProp I B GF} {e' : Expr}
    (hstep : e -ᵖ-> e')
    (h : ∀ G, T.Generated G → (P ⊢ G (Claim.inject (Code.callClaim E e p))) →
      P ⊢ pwp L.domain (L.dec G) (callsRelative L masks J G) ⊥ (masks.read E) e'
        fun v => (p v).pred G) :
    P ⊢ T.known (Claim.inject (Code.callClaim E e p)) :=
  T.known_inject_cofix (callsValidity L masks J) fun G hG hP =>
    (h G hG hP).trans <| funext (Code.eval_callPost_callClaim G E e p) ▸
      Claims.valid_of_pure_step (A := callsClaims L masks G) (c := Code.callClaim E e p) hstep

/-- Introduction over a smaller domain and decoder: a weakest precondition over `(S₀, d)` gives
the known claim if the domain and decoder at every generated knowledge extend `(S₀, d)`, at a
smaller mask and a stronger postcondition. -/
theorem Theory.known_of_fupdLe {S₀ E₀ : NSet (IName I)}
    {d : Label I B GF (Form S A) → IProp I B GF} {Φ : Val → IProp I B GF}
    (hw : ∀ G, T.Generated G → FUpdLe S₀ d L.domain (L.dec G))
    (hE : NSet.Subset E₀ (masks.read E))
    (hpost : ∀ G, T.Generated G → ∀ v, Φ v ⊢ (p v).pred G) :
    pwp S₀ d J ⊥ E₀ e Φ ⊢ T.known (Claim.inject (Code.callClaim E e p)) :=
  T.known_inject_intro (callsValidity L masks J) fun G hG =>
    pwp_unfold.1.trans <|
      (callsClaims L masks G).valid_of_fupdLe (c := Code.callClaim E e p) (hw G hG)
        CallSpec.le_union_right CallSpec.le_union_right hE fun v =>
          (hpost G hG v).trans (BiEntails.of_eq (Code.eval_callPost_callClaim G E e p v)).2

end Intro

/-! ### Consequence -/

include J in
/-- Consequence: a known claim of `p` and a resource `R` give the known claim of `q` about the
same expression at a larger mask, if at every generated knowledge `R` and the meanings of `p` give
those of `q` after a masked update at the mask of the claim of `p`. -/
theorem Theory.known_consequence {E E' : M} {e : Expr} {p q : Val → Code L} {R : IProp I B GF}
    (hE : NSet.Subset (masks.read E) (masks.read E'))
    (h : ∀ G, T.Generated G → ∀ v,
      R ∗ (p v).pred G ⊢ fupd L.domain (L.dec G) (masks.read E) (masks.read E) ((q v).pred G)) :
    R ∗ T.known (Claim.inject (Code.callClaim E e p)) ⊢
      T.known (Claim.inject (Code.callClaim E' e q)) := by
  refine T.known_inject_intro (callsValidity L masks J) fun G hG =>
    (sep_mono_right (hG.known_inject_le_valid (callsValidity L masks J) _)).trans ?_
  have hpost : ∀ v, R ∗ L.eval G (callPost (Code.callClaim E e p) v) ⊢
      fupd L.domain (L.dec G) (masks.read E) (masks.read E)
        (L.eval G (callPost (Code.callClaim E' e q) v)) := fun v => by
    rw [Code.eval_callPost_callClaim, Code.eval_callPost_callClaim]
    exact h G hG v
  exact Claims.valid_consequence (A := callsClaims L masks G) (c := Code.callClaim E e p)
    (c' := Code.callClaim E' e q) rfl hE hpost

/-- A known claim of a family of codes runs over every extension of the domain and decoder at what
is known, against every call specification that contains `J`, at all hypotheses, with no licence. -/
theorem Theory.known_gwp_fupdLe {S' : NSet (IName I)}
    {d' : Label I B GF (Form S A) → IProp I B GF}
    {J' : CallSpec (IProp I B GF) (IName I) Expr Val}
    {X Y : NSet (IName I) × Expr × (Val → IProp I B GF) → IProp I B GF} {E : M} {e : Expr}
    {p : Val → Code L} {E' : NSet (IName I)} {Φ : Val → IProp I B GF}
    (hw : FUpdLe L.domain (L.dec T.known) S' d') (hJ : J ≤ J')
    (hE : NSet.Subset (masks.read E) E') :
    T.known (Claim.inject (Code.callClaim E e p)) ∗ (∀ v, (p v).pred T.known -∗ Φ v) ⊢
      gwp S' d' J' X Y E' e Φ :=
  (sep_mono_left (Theory.known_wp E e p)).trans <|
    (pwp_wand_fupdLe (g := Y) hw hJ hE).trans gwp_of_pwp

theorem Theory.mixed_elim {c : Cl} {a : Local (calls M Expr Val)} {Q : IProp I B GF}
    (h : Q ⊢ T.known c) :
    (T.known c -∗ T.known (Claim.inject a)) ⊢ (Q -∗ T.plain a) :=
  (wand_mono_left h).trans (wand_mono_right (T.known_plain a))

end Installed

/-! ## The relative licence at a knowledge -/

section Run
variable {L} {masks} [FragmentIn (calls M Expr Val) A] {G : Know}
  {J' : CallSpec (IProp I B GF) (IName I) Expr Val}
  {X Y : NSet (IName I) × Expr × (Val → IProp I B GF) → IProp I B GF} {E : M} {e : Expr}
  {p : Val → Code L} {E' : NSet (IName I)}

/-- Running the claim of a family of codes, against a call specification `J'` that contains the
licence of `G`, at all hypotheses. -/
theorem gwp_run {Φ : Val → IProp I B GF} (hJ : callsLicence L masks G ≤ J')
    (hE : NSet.Subset (masks.read E) E') (hv : toVal e = none) :
    G (Claim.inject (Code.callClaim E e p)) ∗ (∀ v, (p v).pred G -∗ Φ v) ⊢
      gwp L.domain (L.dec G) J' X Y E' e Φ :=
  (sep_mono_right (forall_mono fun v => wand_mono_left
    (BiEntails.of_eq (Code.eval_callPost_callClaim G E e p v)).1)).trans
    ((callsClaims L masks G).gwp_run (c := Code.callClaim E e p) hJ hE hv)

theorem gwp_run_post (hJ : callsLicence L masks G ≤ J') (hE : NSet.Subset (masks.read E) E')
    (hv : toVal e = none) :
    G (Claim.inject (Code.callClaim E e p)) ⊢
      gwp L.domain (L.dec G) J' X Y E' e fun v => (p v).pred G := by
  rw [← funext (Code.eval_callPost_callClaim G E e p)]
  exact (callsClaims L masks G).gwp_run_post hJ hE hv

/-- Relative to `G`, a claim of `G` about an expression that is not a value gives its own weakest
precondition by running itself: the reason for the guard of validity. -/
theorem pwp_of_callClaim {J : CallSpec (IProp I B GF) (IName I) Expr Val} (hv : toVal e = none) :
    G (Claim.inject (Code.callClaim E e p)) ⊢
      pwp L.domain (L.dec G) (callsRelative L masks J G) ⊥ (masks.read E) e fun v => (p v).pred G :=
  gwp_run_post CallSpec.le_union_left (NSet.Subset.refl _) hv

theorem pwp_of_callClaim_wand {J : CallSpec (IProp I B GF) (IName I) Expr Val}
    {Φ : Val → IProp I B GF} (hE : NSet.Subset (masks.read E) E') (hv : toVal e = none) :
    G (Claim.inject (Code.callClaim E e p)) ∗ (∀ v, (p v).pred G -∗ Φ v) ⊢
      pwp L.domain (L.dec G) (callsRelative L masks J G) Y E' e Φ :=
  gwp_run CallSpec.le_union_left hE hv

end Run

end Calls

/-! ## The theory of the calls alone -/

section CallsOnly
variable {I : Type u} [Rank I] {M : Type (max u v)} {Expr Val : Type l}
  {S : Signature.{max u v l}}
  {B : Type (max v l)} [UCMRA B] {GF : Type (max u v l) → Type (max u v l)}
  [∀ X, UCMRA (GF X)] {r : I} [InvIn GF (Form S (callsOnly M Expr Val))]
  {State Obs : Type _} [Language Expr State Obs Val] [ProgramG (IProp I B GF) State Val]
  (L : Level S (callsOnly M Expr Val) B GF r) (masks : MaskMap r M)
  (J : CallSpec (IProp I B GF) (IName I) Expr Val)

/-- The theory whose one validity is that of the calls against `J`. -/
abbrev callsTheory : Theory L :=
  Theory.single (callsValidity L masks J)

instance callsTheory_calls : Calls (callsTheory L masks J) masks J :=
  ⟨inferInstance⟩

instance callsTheory_preservesFits {s : I} [ProgramRank I B GF State Val s]
    [RankLe s (Rank.succ r)] [J.PreservesFits (Rank.succ r)] :
    (callsTheory L masks J).PreservesFits :=
  Theory.single_preservesFits (callsValidity_preservesFits L masks J _)

end CallsOnly

end Formula
end NoStepIndex

end
