import NoStepIndex.Model.Formula.Theory
import NoStepIndex.Model.Formula.Code
import NoStepIndex.Model.Formula.Masks
import NoStepIndex.ProgramLogic.Combined.AtRank
import NoStepIndex.ProgramLogic.Knowledge.Positions

/-! # The weakest precondition as a library of claims

The claims about code are one fragment of the asks (`calls`): an operation is a mask code and an
expression, a position is a value, and the children are the postcondition. At a knowledge `G` the
call claims are a family of claims of `ProgramLogic/Knowledge/Claims.lean` (`callsClaims`) whose
decoder and postconditions are read at the whole of `G`; the judgment of the calls
(`callsValidity`) is the validity of that family, with `G` at the injected claims as its
knowledge. Where the judgment is installed (`Calls`), the call part of what is known is
consistent for the family frozen at it, so a known call runs as a plain weakest precondition
against the ambient call specification alone (`Theory.known_plain`, `Theory.known_wp`); no second
knowledge is constructed. The rules for clients are stated at the claims of families of codes
(`Code.callClaim`), with the meanings of the codes as postconditions. See
`docs/two-foundations.md` §5.

## Main statements

`Theory.valid_call`, `Theory.callsClaims_consistent`, `Theory.known_plain`,
`callsValidity_preservesFits`, `Theory.known_cofix_pure_step`, `Theory.known_wp` -/

noncomputable section

namespace NoStepIndex
namespace Formula
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep

/-! ## The fragment of the calls -/

universe u v l x y

/-- The operation of a call claim: a mask code and an expression. -/
structure CallOp (M : Type x) (Expr : Type y) : Type (max x y) where
  /-- The mask code. -/
  mask : M
  /-- The expression. -/
  expr : Expr

/-- The fragment of the calls: an operation is a mask code and an expression, a position is a
value, and the child at a value is the postcondition there. -/
abbrev calls (M : Type x) (Expr Val : Type y) : Fragment.{max x y} :=
  ⟨CallOp M Expr, fun _ _ => ULift.{x} Val⟩

/-- The ask signature whose one slot holds the calls. -/
abbrev callsOnly (M : Type x) (Expr Val : Type y) : Signature.{max x y} :=
  ⟨Unit, fun _ => calls M Expr Val⟩

/-! ## Call claims -/

section CallClaims
variable {M : Type x} {Expr Val : Type y} {X Y : Type (max x y)}

/-- The calls are the fragment at the one slot of `callsOnly`. -/
instance fragmentIn_callsOnly : FragmentIn (calls M Expr Val) (callsOnly M Expr Val) :=
  ⟨(), rfl⟩

/-- The call claim about `e` at the mask code `E` with the postcondition `Q`. -/
abbrev callClaim (E : M) (e : Expr) (Q : Val → Y) : Args (calls M Expr Val) X Y :=
  ⟨⟨E, e⟩, fun w => Q w.down⟩

/-- The mask code of a call claim. -/
abbrev callMask (a : Args (calls M Expr Val) X Y) : M :=
  a.op.mask

/-- The expression of a call claim. -/
abbrev callExpr (a : Args (calls M Expr Val) X Y) : Expr :=
  a.op.expr

/-- The postcondition of a call claim at the value `w`. -/
abbrev callPost (a : Args (calls M Expr Val) X Y) (w : Val) : Y :=
  a.kids ⟨w⟩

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
  Formula.callClaim E e fun w => (p w).form

/-- The postcondition of the claim of a family of codes reads, at every knowledge, as the
meanings of the codes. -/
theorem eval_callPost_callClaim (G : Know) (E : M) (e : Expr) (p : Val → Code L) (w : Val) :
    L.eval G (callPost (callClaim E e p) w) = (p w).pred G :=
  (p w).read G

variable [FragmentIn (calls M Expr Val) A]

/-- A call leaf: the ask of the call claim `a`, whose meaning is the knowledge at its key. -/
abbrev call (a : Local (calls M Expr Val)) : Code L :=
  ofClaim (Claim.inject a)

end Code

/-! ## The family frozen at a knowledge, and the judgment -/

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
  post _ a w := L.eval G (callPost a w)

section Licence
variable [FragmentIn (calls M Expr Val) A]

/-- The licence of the knowledge `G`: a run of a call claim, whose token is `G` at its key. -/
abbrev callsLicence (G : Know) : CallSpec (IProp I B GF) (IName I) Expr Val :=
  (callsClaims L masks G).licence fun a => G (Claim.inject a)

/-- The call specification relative to `G`: the licence of `G` joined with `J`. -/
abbrev callsRelative (J : CallSpec (IProp I B GF) (IName I) Expr Val) (G : Know) :
    CallSpec (IProp I B GF) (IName I) Expr Val :=
  callsLicence L masks G ∪ J

end Licence

variable [InvIn GF (Form S A)]

/-- The judgment of the calls against the ambient call specification `J`: a call claim is valid
at `G` with the injection `ι` when it is valid in the family frozen at `G`, whose knowledge is
`G` at the injected claims. -/
def callsValidity (J : CallSpec (IProp I B GF) (IName I) Expr Val) :
    Validity L (calls M Expr Val) where
  valid ι G a := (callsClaims L masks G).valid L.domain J (fun z => G (ι z)) a

/-- The calls, a fragment of the claim signature, are installed in the theory `T`, with the mask
map `masks`, against the ambient call specification `J`: the judgment at their slot is
`callsValidity L masks J`. The theory determines the mask map, the call specification and the
types of the calls, so the rules find them from the installation. -/
class Calls {L : Level S A B GF r} (T : Theory L) {M : outParam (Type (max u v))}
    {Expr Val : outParam (Type l)} {State Obs : outParam (Type _)} [Language Expr State Obs Val]
    [ProgramG (IProp I B GF) State Val] (masks : outParam (MaskMap r M))
    (J : outParam (CallSpec (IProp I B GF) (IName I) Expr Val)) [FragmentIn (calls M Expr Val) A] :
    Prop where
  /-- The judgment of the calls is installed in the theory. -/
  installed : ValidityIn T (callsValidity L masks J)

attribute [instance] Calls.installed

/-! ## Support -/

section Support

/-- At a knowledge that fits at `Rank.succ r`, the call claims frozen at it are at the level
`Rank.succ r`, when the program parameters fit at a rank `s ≤ Rank.succ r`. -/
theorem callsClaims_atRank {s : I} [ProgramRank I B GF State Val s]
    [hs : RankLe s (Rank.succ r)] {G : Know} (hG : FitsAll (Rank.succ r) G) :
    (callsClaims (Expr := Expr) (Val := Val) L masks G).AtRank (Rank.succ r) where
  fits_wsat _ _ := haveI := L.stratified hG; fits_wsat
  mask_subset _ := masks.subset _
  fits_post _ _ _ _ := L.fits_eval hG _
  fits_stateInterp σ := (ProgramRank.fits_stateInterp σ).mono hs.le
  fits_forkPost w := (ProgramRank.fits_forkPost w).mono hs.le

/-- The judgment of the calls preserves fitting at `Rank.succ r`, for every injection, against a
call specification that preserves fitting there. -/
theorem callsValidity_preservesFits {s : I} [ProgramRank I B GF State Val s]
    [RankLe s (Rank.succ r)] (J : CallSpec (IProp I B GF) (IName I) Expr Val)
    [J.PreservesFits (Rank.succ r)] (ι : Local (calls M Expr Val) → Cl) :
    (callsValidity L masks J).PreservesFits ι := fun _ hG a =>
  (callsClaims_atRank L masks hG).fits_valid (fun z => hG (ι z)) a

end Support

/-! ## The weakest precondition at a knowledge -/

section Wp
variable {L} (T : Theory L) {masks} {J : CallSpec (IProp I B GF) (IName I) Expr Val}

/-- The weakest precondition of `T` at the knowledge `G`: over the domain of the level, at the
decoder at `G`, against the call specification `J` of the installed calls, at the mask that their
mask map reads from the code `E`. -/
abbrev Theory.wpAt [FragmentIn (calls M Expr Val) A] [Calls T masks J] (G : Know) (E : M)
    (e : Expr) (Q : Val → IProp I B GF) : IProp I B GF :=
  pwp L.domain (L.dec G) J ⊥ (masks.read E) e Q

/-- The weakest precondition of `T` at what is known. -/
abbrev Theory.wp [FragmentIn (calls M Expr Val) A] [Calls T masks J] (E : M) (e : Expr)
    (Q : Val → IProp I B GF) : IProp I B GF :=
  T.wpAt T.known E e Q

/-- The plain weakest precondition of a call claim at the knowledge `G`, with its postcondition
read at `G`. -/
abbrev Theory.plainAt [FragmentIn (calls M Expr Val) A] [Calls T masks J] (G : Know)
    (a : Local (calls M Expr Val)) : IProp I B GF :=
  T.wpAt G (callMask a) (callExpr a) fun w => L.eval G (callPost a w)

/-- The plain weakest precondition of a call claim at what is known. -/
abbrev Theory.plain [FragmentIn (calls M Expr Val) A] [Calls T masks J]
    (a : Local (calls M Expr Val)) : IProp I B GF :=
  T.plainAt T.known a

variable [FragmentIn (calls M Expr Val) A] [Calls T masks J]

/-- At a mask code that reads as the domain, the weakest precondition of `T` is the weakest
precondition over the domain at the full mask, to which adequacy applies. -/
theorem Theory.wp_eq_pwp_domain {E : M} (hE : masks.read E = L.domain) (e : Expr)
    (Q : Val → IProp I B GF) : T.wp E e Q = pwp L.domain (L.dec T.known) J ⊥ L.domain e Q := by
  rw [Theory.wp, Theory.wpAt, hE]

/-- The plain weakest precondition at `G` of the claim of a family of codes has the meanings of
the codes at `G` as its postcondition. -/
theorem Theory.plainAt_callClaim (G : Know) (E : M) (e : Expr) (p : Val → Code L) :
    T.plainAt G (Code.callClaim E e p) = T.wpAt G E e fun w => (p w).pred G := by
  rw [Theory.plainAt, ← funext (Code.eval_callPost_callClaim G E e p)]

theorem Theory.plain_callClaim (E : M) (e : Expr) (p : Val → Code L) :
    T.plain (Code.callClaim E e p) = T.wp E e fun w => (p w).pred T.known :=
  T.plainAt_callClaim T.known E e p

end Wp

/-! ## The rules of installed calls -/

section Installed
variable {L} (T : Theory L) {masks} {J : CallSpec (IProp I B GF) (IName I) Expr Val}
  [FragmentIn (calls M Expr Val) A] [Calls T masks J]

/-- The dispatch law of the calls: at the key of a call claim, the validity of the theory is the
validity in the family frozen at `G`, whose knowledge is `G` at the keys of the call claims. -/
theorem Theory.valid_call (G : Know) (a : Local (calls M Expr Val)) :
    T.valid G (Claim.inject a) =
      (callsClaims L masks G).valid L.domain J (fun z => G (Claim.inject z)) a :=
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

theorem Theory.known_plain_of_eq {a : Local (calls M Expr Val)} {Q : Val → IProp I B GF}
    (h : ∀ w, L.eval T.known (callPost a w) = Q w) :
    T.known (Claim.inject a) ⊢ T.wp (callMask a) (callExpr a) Q := by
  obtain rfl : (fun w => L.eval T.known (callPost a w)) = Q := funext h
  exact T.known_plain a

variable {T} in
/-- The claim of a family of codes runs with the postcondition that the codes mean at what is
known. -/
theorem Theory.known_wp (E : M) (e : Expr) (p : Val → Code L) :
    T.known (Claim.inject (Code.callClaim E e p)) ⊢
      T.wp E e fun w => (p w).pred T.known :=
  T.known_plain_of_eq (Code.eval_callPost_callClaim T.known E e p)

variable {T} in
/-- The claim of a family of codes runs with every postcondition that the meanings of the codes
at what is known give. -/
theorem Theory.known_wp_wand {E : M} {e : Expr} {p : Val → Code L} {Φ : Val → IProp I B GF} :
    T.known (Claim.inject (Code.callClaim E e p)) ∗ (∀ w, (p w).pred T.known -∗ Φ w) ⊢
      T.wp E e Φ :=
  (sep_mono_left (Theory.known_wp E e p)).trans pwp_wand

section Intro
variable {G : Know} {E : M} {e : Expr} {p : Val → Code L}

/-- A plain weakest precondition at `G` of the claim of a family of codes is valid at `G`. -/
theorem Theory.valid_of_plain :
    T.wpAt G E e (fun w => (p w).pred G) ⊢ T.valid G (Claim.inject (Code.callClaim E e p)) := by
  rw [T.valid_call, ← funext (Code.eval_callPost_callClaim G E e p)]
  exact Claims.valid_of_plain (A := callsClaims L masks G) (c := Code.callClaim E e p)

/-- Validity by a pure step of the program into the judgment relative to `G`. -/
theorem Theory.valid_of_pure_step [Inhabited State] {e' : Expr} (hstep : e -ᵖ-> e') :
    pwp L.domain (L.dec G) (callsRelative L masks J G) ⊥ (masks.read E) e'
        (fun w => (p w).pred G) ⊢
      T.valid G (Claim.inject (Code.callClaim E e p)) := by
  rw [T.valid_call, ← funext (Code.eval_callPost_callClaim G E e p)]
  exact Claims.valid_of_pure_step (A := callsClaims L masks G) (c := Code.callClaim E e p) hstep

/-- Introduction: the claim of a family of codes whose plain weakest precondition holds at every
global knowledge is known. -/
theorem Theory.known_of_plain {P : IProp I B GF}
    (h : ∀ G, T.Generated G → P ⊢ T.wpAt G E e fun w => (p w).pred G) :
    P ⊢ T.known (Claim.inject (Code.callClaim E e p)) :=
  T.known_inject_intro (callsValidity L masks J) fun G hG =>
    (h G hG).trans <| funext (Code.eval_callPost_callClaim G E e p) ▸
      Claims.valid_of_plain (A := callsClaims L masks G) (c := Code.callClaim E e p)

theorem Theory.known_intro_pure_step [Inhabited State] {P : IProp I B GF} {e' : Expr}
    (hstep : e -ᵖ-> e')
    (h : ∀ G, T.Generated G →
      P ⊢ pwp L.domain (L.dec G) (callsRelative L masks J G) ⊥ (masks.read E) e'
        fun w => (p w).pred G) :
    P ⊢ T.known (Claim.inject (Code.callClaim E e p)) :=
  T.known_inject_intro (callsValidity L masks J) fun G hG =>
    (h G hG).trans <| funext (Code.eval_callPost_callClaim G E e p) ▸
      Claims.valid_of_pure_step (A := callsClaims L masks G) (c := Code.callClaim E e p) hstep

/-- Introduction with the recursive hypothesis, by a pure step: at every global knowledge `G`
that `P` gives the claim at, the reduct runs relative to `G`. -/
theorem Theory.known_cofix_pure_step [Inhabited State] {P : IProp I B GF} {e' : Expr}
    (hstep : e -ᵖ-> e')
    (h : ∀ G, T.Generated G → (P ⊢ G (Claim.inject (Code.callClaim E e p))) →
      P ⊢ pwp L.domain (L.dec G) (callsRelative L masks J G) ⊥ (masks.read E) e'
        fun w => (p w).pred G) :
    P ⊢ T.known (Claim.inject (Code.callClaim E e p)) :=
  T.known_inject_cofix (callsValidity L masks J) fun G hG hP =>
    (h G hG hP).trans <| funext (Code.eval_callPost_callClaim G E e p) ▸
      Claims.valid_of_pure_step (A := callsClaims L masks G) (c := Code.callClaim E e p) hstep

/-- Introduction from a smaller world: a weakest precondition over `(S₀, d)` gives the known
claim if every global world extends `(S₀, d)`, at a smaller mask and a stronger postcondition. -/
theorem Theory.known_of_fupdLe {S₀ E₀ : NSet (IName I)}
    {d : Label I B GF (Form S A) → IProp I B GF} {Φ : Val → IProp I B GF}
    (hw : ∀ G, T.Generated G → FUpdLe S₀ d L.domain (L.dec G))
    (hE : NSet.Subset E₀ (masks.read E))
    (hq : ∀ G, T.Generated G → ∀ w, Φ w ⊢ (p w).pred G) :
    pwp S₀ d J ⊥ E₀ e Φ ⊢ T.known (Claim.inject (Code.callClaim E e p)) :=
  T.known_inject_intro (callsValidity L masks J) fun G hG =>
    pwp_unfold.1.trans <|
      (callsClaims L masks G).valid_of_fupdLe (c := Code.callClaim E e p) (hw G hG)
        CallSpec.le_union_right CallSpec.le_union_right hE fun w =>
          (hq G hG w).trans (BiEntails.of_eq (Code.eval_callPost_callClaim G E e p w)).2

end Intro

/-! ### Consequence -/

include J in
/-- Consequence: a known claim of `p` and a resource `F` give the known claim of `q` about the
same expression at a larger mask, if at every global knowledge `F` and the meanings of `p` give
those of `q` after a masked update at the mask of the claim of `p`. -/
theorem Theory.known_consequence {E E' : M} {e : Expr} {p q : Val → Code L} {F : IProp I B GF}
    (hE : NSet.Subset (masks.read E) (masks.read E'))
    (h : ∀ G, T.Generated G → ∀ w,
      F ∗ (p w).pred G ⊢ fupd L.domain (L.dec G) (masks.read E) (masks.read E) ((q w).pred G)) :
    F ∗ T.known (Claim.inject (Code.callClaim E e p)) ⊢
      T.known (Claim.inject (Code.callClaim E' e q)) := by
  refine T.known_inject_intro (callsValidity L masks J) fun G hG =>
    (sep_mono_right (hG.known_inject_le_valid (callsValidity L masks J) _)).trans ?_
  have hq : ∀ w, F ∗ L.eval G (callPost (Code.callClaim E e p) w) ⊢
      fupd L.domain (L.dec G) (masks.read E) (masks.read E)
        (L.eval G (callPost (Code.callClaim E' e q) w)) := fun w => by
    rw [Code.eval_callPost_callClaim, Code.eval_callPost_callClaim]
    exact h G hG w
  exact Claims.valid_consequence (A := callsClaims L masks G) (c := Code.callClaim E e p)
    (c' := Code.callClaim E' e q) rfl hE hq

/-- A known claim of a family of codes runs in every extension of the world at what is known,
against every call specification that contains `J`, at all hypotheses, with no licence. -/
theorem Theory.known_gwp_fupdLe {S' : NSet (IName I)}
    {d' : Label I B GF (Form S A) → IProp I B GF}
    {J' : CallSpec (IProp I B GF) (IName I) Expr Val}
    {r g : NSet (IName I) × Expr × (Val → IProp I B GF) → IProp I B GF} {E : M} {e : Expr}
    {p : Val → Code L} {E' : NSet (IName I)} {Φ : Val → IProp I B GF}
    (hw : FUpdLe L.domain (L.dec T.known) S' d') (hJ : J ≤ J')
    (hE : NSet.Subset (masks.read E) E') :
    T.known (Claim.inject (Code.callClaim E e p)) ∗ (∀ w, (p w).pred T.known -∗ Φ w) ⊢
      gwp S' d' J' r g E' e Φ :=
  (sep_mono_left (Theory.known_wp E e p)).trans <|
    (pwp_wand_fupdLe (g := g) hw hJ hE).trans gwp_of_pwp

theorem Theory.mixed_elim {k : Cl} {a : Local (calls M Expr Val)} {D : IProp I B GF}
    (h : D ⊢ T.known k) :
    (T.known k -∗ T.known (Claim.inject a)) ⊢ (D -∗ T.plain a) :=
  (wand_mono_left h).trans (wand_mono_right (T.known_plain a))

end Installed

/-! ## The relative licence at a knowledge -/

section Run
variable {L} {masks} [FragmentIn (calls M Expr Val) A] {G : Know}
  {J' : CallSpec (IProp I B GF) (IName I) Expr Val}
  {r g : NSet (IName I) × Expr × (Val → IProp I B GF) → IProp I B GF} {E : M} {e : Expr}
  {p : Val → Code L} {E' : NSet (IName I)}

/-- Running the claim of a family of codes, against a call specification `J'` that contains the
licence of `G`, at all hypotheses. -/
theorem gwp_run {Φ : Val → IProp I B GF} (hJ : callsLicence L masks G ≤ J')
    (hE : NSet.Subset (masks.read E) E') (hv : toVal e = none) :
    G (Claim.inject (Code.callClaim E e p)) ∗ (∀ w, (p w).pred G -∗ Φ w) ⊢
      gwp L.domain (L.dec G) J' r g E' e Φ :=
  (sep_mono_right (forall_mono fun w => wand_mono_left
    (BiEntails.of_eq (Code.eval_callPost_callClaim G E e p w)).1)).trans
    ((callsClaims L masks G).gwp_run (c := Code.callClaim E e p) hJ hE hv)

theorem gwp_run_post (hJ : callsLicence L masks G ≤ J') (hE : NSet.Subset (masks.read E) E')
    (hv : toVal e = none) :
    G (Claim.inject (Code.callClaim E e p)) ⊢
      gwp L.domain (L.dec G) J' r g E' e fun w => (p w).pred G := by
  rw [← funext (Code.eval_callPost_callClaim G E e p)]
  exact (callsClaims L masks G).gwp_run_post hJ hE hv

/-- Relative to `G`, a claim of `G` about an expression that is not a value gives its own
judgment by running itself: the reason for the guard of validity. -/
theorem pwp_of_callClaim {J : CallSpec (IProp I B GF) (IName I) Expr Val} (hv : toVal e = none) :
    G (Claim.inject (Code.callClaim E e p)) ⊢
      pwp L.domain (L.dec G) (callsRelative L masks J G) ⊥ (masks.read E) e fun w => (p w).pred G :=
  gwp_run_post CallSpec.le_union_left (NSet.Subset.refl _) hv

theorem pwp_of_callClaim_wand {J : CallSpec (IProp I B GF) (IName I) Expr Val}
    {Φ : Val → IProp I B GF} (hE : NSet.Subset (masks.read E) E') (hv : toVal e = none) :
    G (Claim.inject (Code.callClaim E e p)) ∗ (∀ w, (p w).pred G -∗ Φ w) ⊢
      pwp L.domain (L.dec G) (callsRelative L masks J G) g E' e Φ :=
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

/-- The theory whose one judgment is that of the calls against `J`. -/
def callsTheory : Theory L :=
  ⟨fun _ => callsValidity L masks J⟩

instance calls_callsTheory : Calls (callsTheory L masks J) masks J := ⟨⟨rfl⟩⟩

instance callsTheory_preservesFits {s : I} [ProgramRank I B GF State Val s]
    [RankLe s (Rank.succ r)] [J.PreservesFits (Rank.succ r)] :
    (callsTheory L masks J).PreservesFits :=
  ⟨fun _ => callsValidity_preservesFits L masks J _⟩

end CallsOnly

end Formula
end NoStepIndex

end
