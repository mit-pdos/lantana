import NoStepIndex.Model.Formula.Theory
import NoStepIndex.Model.Formula.Code
import NoStepIndex.ProgramLogic.Combined.AtLevel
import NoStepIndex.ProgramLogic.Knowledge.Positions

/-! # The weakest precondition as a library of claims

The claims about code are one fragment of the asks (`calls`): an operation is a mask code and an
expression, a position is a value, and the children are the postcondition. At a knowledge `G` the
call claims are a family of claims of `ProgramLogic/Knowledge/Claims.lean` (`callsClaims`) whose
decoder and postconditions are read at the whole of `G`; the judgment of the calls
(`callsJudgment`) is the validity of that family, with `G` at the injected claims as its
knowledge. Where the judgment is installed (`Calls`), the call part of what is known is
consistent for the family frozen at it, so a known call runs as a plain weakest precondition
against the ambient call specification alone (`Theory.run`, `Encoded.execute`); no second
knowledge is constructed. The rules for clients are stated at the claims of families of codes
(`Encoded.claim`), with the meanings of the codes as postconditions. See
`docs/two-foundations.md` §5.

## Main statements

`Theory.valid_call`, `Theory.callsClaims_consistent`, `Theory.run`, `callsJudgment_supported`,
`Theory.known_fix_pure_step`, `Encoded.execute` -/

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

theorem callMask_callClaim (E : M) (e : Expr) (Q : Val → Y) :
    callMask (callClaim (X := X) E e Q) = E :=
  rfl

theorem callExpr_callClaim (E : M) (e : Expr) (Q : Val → Y) :
    callExpr (callClaim (X := X) E e Q) = e :=
  rfl

theorem callPost_callClaim (E : M) (e : Expr) (Q : Val → Y) (w : Val) :
    callPost (callClaim (X := X) E e Q) w = Q w :=
  rfl

theorem callClaim_eta (a : Args (calls M Expr Val) X Y) :
    callClaim (callMask a) (callExpr a) (callPost a) = a :=
  rfl

end CallClaims

section Calls
variable {I : Type u} [Rank I] {M : Type (max u v)} {Expr Val : Type l}
  {S A : Signature.{max u v l}}
  {B : Type (max v l)} [UCMRA B] {GF : Type (max u v l) → Type (max u v l)}
  [∀ X, UCMRA (GF X)] {r : I}

open Formula.Notation

/-! ## Codes -/

namespace Encoded
variable {L : Level S A B GF r}

/-- The call claim about `e` at the mask code `E` whose postcondition is the family of codes
`p`: the claim keeps the formulas, the codes their meanings. -/
abbrev claim (E : M) (e : Expr) (p : Val → Encoded L) : Local (calls M Expr Val) :=
  callClaim E e fun w => (p w).form

/-- The postcondition of the claim of a family of codes reads, at every knowledge, as the
meanings of the codes. -/
theorem eval_callPost_claim (G : Know) (E : M) (e : Expr) (p : Val → Encoded L) (w : Val) :
    L.eval G (callPost (claim E e p) w) = (p w).pred G :=
  (p w).read G

variable [FragmentIn (calls M Expr Val) A]

/-- A call leaf: the ask of the call claim `a`, whose meaning is the knowledge at its key. -/
def call (a : Local (calls M Expr Val)) : Encoded L :=
  askKey (Claim.inject a)

@[simp] theorem call_pred (a : Local (calls M Expr Val)) (G : Know) :
    (call (L := L) a).pred G = G (Claim.inject a) :=
  rfl

end Encoded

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
abbrev callsRunSpec (G : Know) : CallSpec (IProp I B GF) (IName I) Expr Val :=
  (callsClaims L masks G).runSpec fun a => G (Claim.inject a)

/-- The call specification relative to `G`: the licence of `G` joined with `J`. -/
abbrev callsIface (J : CallSpec (IProp I B GF) (IName I) Expr Val) (G : Know) :
    CallSpec (IProp I B GF) (IName I) Expr Val :=
  callsRunSpec L masks G ∪ J

end Licence

variable [InvIn GF (Form S A)]

/-- The judgment of the calls against the ambient call specification `J`: a call claim is valid
at `G` with the injection `ι` when it is valid in the family frozen at `G`, whose knowledge is
`G` at the injected claims. -/
def callsJudgment (J : CallSpec (IProp I B GF) (IName I) Expr Val) :
    Judgment L (calls M Expr Val) where
  valid ι G a := (callsClaims L masks G).valid L.domain J (fun z => G (ι z)) a

theorem callsJudgment_valid (J : CallSpec (IProp I B GF) (IName I) Expr Val)
    (ι : Local (calls M Expr Val) → Key) (G : Know) (a : Local (calls M Expr Val)) :
    (callsJudgment L masks J).valid ι G a =
      (callsClaims L masks G).valid L.domain J (fun z => G (ι z)) a :=
  rfl

/-- The calls are installed in the theory `T`, with the mask map `masks`, against the ambient
call specification `J`: `calls` is in the claim signature, with `callsJudgment L masks J`. -/
class Calls {L : Level S A B GF r} (T : Theory L) (masks : MaskMap r M)
    (J : CallSpec (IProp I B GF) (IName I) Expr Val) extends FragmentIn (calls M Expr Val) A where
  /-- The judgment of the calls is installed in the theory. -/
  installed : JudgmentIn T (callsJudgment L masks J)

attribute [instance] Calls.installed

/-! ## Support -/

section Support

/-- At a knowledge that fits at `Rank.succ r`, the call claims frozen at it are at the level
`Rank.succ r`, when the program parameters fit at a rank `s ≤ Rank.succ r`. -/
theorem callsClaims_atLevel {s : I} [ProgramRank I B GF State Val s]
    [hs : RankLe s (Rank.succ r)] {G : Know} (hG : FitsAll (Rank.succ r) G) :
    (callsClaims (Expr := Expr) (Val := Val) L masks G).AtLevel (Rank.succ r) where
  wsat _ _ := haveI := L.stratified hG; fits_wsat
  mask _ := masks.subset _
  post _ _ _ _ := L.fits_eval hG _
  state σ := (ProgramRank.fits_stateInterp σ).mono hs.le
  fork w := (ProgramRank.fits_forkPost w).mono hs.le

/-- The judgment of the calls preserves fitting at `Rank.succ r`, for every injection, against a
call specification that preserves fitting there. -/
theorem callsJudgment_supported {s : I} [ProgramRank I B GF State Val s]
    [RankLe s (Rank.succ r)] (J : CallSpec (IProp I B GF) (IName I) Expr Val)
    [J.FitsAt (Rank.succ r)] (ι : Local (calls M Expr Val) → Key) :
    (callsJudgment L masks J).Supported ι := fun _ hG a =>
  (callsClaims_atLevel L masks hG).fits_valid (fun z => hG (ι z)) a

end Support

/-! ## The weakest precondition at what is known -/

section Wp
variable {L} (T : Theory L) (J : CallSpec (IProp I B GF) (IName I) Expr Val)

/-- The weakest precondition at what is known in `T`, against `J`, over the domain of the level,
at the mask read from the code `E`. -/
abbrev Theory.wp (E : M) (e : Expr) (Q : Val → IProp I B GF) : IProp I B GF :=
  pwp L.domain (L.dec T.known) J ⊥ (masks.read E) e Q

/-- The plain weakest precondition of a call claim at what is known, with its postcondition read
at what is known. -/
abbrev Theory.plainWp (a : Local (calls M Expr Val)) : IProp I B GF :=
  T.wp masks J (callMask a) (callExpr a) fun w => L.eval T.known (callPost a w)

theorem Theory.wp_eq {E : M} {e : Expr} {Q : Val → IProp I B GF} :
    T.wp masks J E e Q = pwp L.domain (L.dec T.known) J ⊥ (masks.read E) e Q :=
  rfl

theorem Theory.plainWp_eq {a : Local (calls M Expr Val)} :
    T.plainWp masks J a =
      T.wp masks J (callMask a) (callExpr a) (fun w => L.eval T.known (callPost a w)) :=
  rfl

end Wp

/-! ## The rules of installed calls -/

section Installed
variable {L} (T : Theory L) (J : CallSpec (IProp I B GF) (IName I) Expr Val) [Calls T masks J]

/-- The dispatch law of the calls: at the key of a call claim, the validity of the theory is the
validity in the family frozen at `G`, whose knowledge is `G` at the keys of the call claims. -/
theorem Theory.valid_call (G : Know) (a : Local (calls M Expr Val)) :
    T.valid G (Claim.inject a) =
      (callsClaims L masks G).valid L.domain J (fun z => G (Claim.inject z)) a :=
  T.valid_inject (callsJudgment L masks J) G a

/-- The call part of what is known is consistent for the family frozen at what is known. -/
theorem Theory.callsClaims_consistent :
    (callsClaims L masks T.known).Consistent L.domain J fun a => T.known (Claim.inject a) :=
  fun a => T.valid_call masks J T.known a ▸ T.known_consistent (Claim.inject a)

/-- A known call claim runs: it gives its plain weakest precondition at what is known, against
`J` alone. -/
theorem Theory.run (a : Local (calls M Expr Val)) :
    T.known (Claim.inject a) ⊢ T.plainWp masks J a :=
  (T.callsClaims_consistent masks J).pwp a

theorem Theory.run_of_eq {a : Local (calls M Expr Val)} {Q : Val → IProp I B GF}
    (h : ∀ w, L.eval T.known (callPost a w) = Q w) :
    T.known (Claim.inject a) ⊢ T.wp masks J (callMask a) (callExpr a) Q := by
  obtain rfl : (fun w => L.eval T.known (callPost a w)) = Q := funext h
  exact T.run masks J a

variable {T masks J} in
/-- The claim of a family of codes runs with the postcondition that the codes mean at what is
known. -/
theorem Encoded.execute (E : M) (e : Expr) (p : Val → Encoded L) :
    T.known (Claim.inject (Encoded.claim E e p)) ⊢
      T.wp masks J E e fun w => (p w).pred T.known :=
  T.run_of_eq masks J (Encoded.eval_callPost_claim T.known E e p)

section Intro
variable {G : Know} {E : M} {e : Expr} {p : Val → Encoded L}

/-- A plain weakest precondition at `G` of the claim of a family of codes is valid at `G`. -/
theorem Theory.valid_of_plain :
    pwp L.domain (L.dec G) J ⊥ (masks.read E) e (fun w => (p w).pred G) ⊢
      T.valid G (Claim.inject (Encoded.claim E e p)) := by
  rw [T.valid_call masks J, ← funext (Encoded.eval_callPost_claim G E e p)]
  exact Claims.valid_of_plain (A := callsClaims L masks G) (c := Encoded.claim E e p)

/-- Validity by a pure step of the program into the judgment relative to `G`. -/
theorem Theory.valid_of_pure_step [Inhabited State] {e' : Expr} (hstep : e -ᵖ-> e') :
    pwp L.domain (L.dec G) (callsIface L masks J G) ⊥ (masks.read E) e'
        (fun w => (p w).pred G) ⊢
      T.valid G (Claim.inject (Encoded.claim E e p)) := by
  rw [T.valid_call masks J, ← funext (Encoded.eval_callPost_claim G E e p)]
  exact Claims.valid_of_pure_step (A := callsClaims L masks G) (c := Encoded.claim E e p) hstep

/-- Introduction: the claim of a family of codes whose plain weakest precondition holds at every
global knowledge is known. -/
theorem Theory.known_of_plain {P : IProp I B GF}
    (h : ∀ G, T.Global G →
      P ⊢ pwp L.domain (L.dec G) J ⊥ (masks.read E) e fun w => (p w).pred G) :
    P ⊢ T.known (Claim.inject (Encoded.claim E e p)) :=
  T.known_intro fun G hG => (h G hG).trans (T.valid_of_plain masks J)

theorem Theory.known_intro_pure_step [Inhabited State] {P : IProp I B GF} {e' : Expr}
    (hstep : e -ᵖ-> e')
    (h : ∀ G, T.Global G →
      P ⊢ pwp L.domain (L.dec G) (callsIface L masks J G) ⊥ (masks.read E) e'
        fun w => (p w).pred G) :
    P ⊢ T.known (Claim.inject (Encoded.claim E e p)) :=
  T.known_intro fun G hG => (h G hG).trans (T.valid_of_pure_step masks J hstep)

/-- Introduction with the recursive hypothesis, by a pure step: at every global knowledge `G`
that `P` gives the claim at, the reduct runs relative to `G`. -/
theorem Theory.known_fix_pure_step [Inhabited State] {P : IProp I B GF} {e' : Expr}
    (hstep : e -ᵖ-> e')
    (h : ∀ G, T.Global G → (P ⊢ G (Claim.inject (Encoded.claim E e p))) →
      P ⊢ pwp L.domain (L.dec G) (callsIface L masks J G) ⊥ (masks.read E) e'
        fun w => (p w).pred G) :
    P ⊢ T.known (Claim.inject (Encoded.claim E e p)) :=
  T.known_fix fun G hG hP => (h G hG hP).trans (T.valid_of_pure_step masks J hstep)

/-- Introduction from a smaller world: a weakest precondition over `(S₀, d)` gives the known
claim if every global world extends `(S₀, d)`, at a smaller mask and a stronger postcondition. -/
theorem Theory.known_of_subWorld {S₀ E₀ : NSet (IName I)}
    {d : Label I B GF (Form S A) → IProp I B GF} {Φ : Val → IProp I B GF}
    (hw : ∀ G, T.Global G → SubWorld S₀ d L.domain (L.dec G))
    (hE : NSet.Subset E₀ (masks.read E))
    (hq : ∀ G, T.Global G → ∀ w, Φ w ⊢ (p w).pred G) :
    pwp S₀ d J ⊥ E₀ e Φ ⊢ T.known (Claim.inject (Encoded.claim E e p)) :=
  T.known_intro fun G hG => by
    rw [T.valid_call masks J]
    exact pwp_unfold.1.trans <|
      (callsClaims L masks G).valid_of_subWorld (c := Encoded.claim E e p) (hw G hG)
      CallSpec.le_union_right CallSpec.le_union_right hE fun w =>
        (hq G hG w).trans (BiEntails.of_eq (Encoded.eval_callPost_claim G E e p w)).2

end Intro

/-! ### Consequence -/

/-- Consequence: a known claim of `p` and a resource `F` give the known claim of `q` about the
same expression at a larger mask, if at every global knowledge `F` and the meanings of `p` give
those of `q` after a masked update at the old mask. -/
theorem Theory.known_consequence {E E' : M} {e : Expr} {p q : Val → Encoded L} {F : IProp I B GF}
    (hE : NSet.Subset (masks.read E) (masks.read E'))
    (h : ∀ G, T.Global G → ∀ w,
      F ∗ (p w).pred G ⊢ fupd L.domain (L.dec G) (masks.read E) (masks.read E) ((q w).pred G)) :
    F ∗ T.known (Claim.inject (Encoded.claim E e p)) ⊢
      T.known (Claim.inject (Encoded.claim E' e q)) := by
  refine T.known_intro fun G hG => (sep_mono_right (hG.known_le_valid _)).trans ?_
  have hq : ∀ w, F ∗ L.eval G (callPost (Encoded.claim E e p) w) ⊢
      fupd L.domain (L.dec G) (masks.read E) (masks.read E)
        (L.eval G (callPost (Encoded.claim E' e q) w)) := fun w => by
    rw [Encoded.eval_callPost_claim, Encoded.eval_callPost_claim]
    exact h G hG w
  rw [T.valid_call masks J, T.valid_call masks J]
  unfold Claims.valid
  iintro ⟨HF, H⟩
  iapply wpStep_weaken
    (W := fun a => pwp L.domain (L.dec G) (callsIface L masks J G) ⊥ a.1 a.2.1 a.2.2)
    (W' := fun a => pwp L.domain (L.dec G) (callsIface L masks J G) ⊥ a.1 a.2.1 a.2.2)
    (Ψ := fun w => L.eval G (callPost (Encoded.claim E e p) w))
    (Φ := fun w => L.eval G (callPost (Encoded.claim E' e q) w)) hE (fun _ => gwp_weaken hE)
    fun _ => .rfl
  isplitl [H]
  · iexact H
  · iintro %w Hw
    iapply hq w
    isplitl [HF]
    · iexact HF
    · iexact Hw

/-- A known claim of a family of codes runs in every extension of the world at what is known,
against every call specification that contains `J`, at all hypotheses, with no licence. -/
theorem Theory.known_gwp_weaken {S' : NSet (IName I)}
    {d' : Label I B GF (Form S A) → IProp I B GF}
    {J' : CallSpec (IProp I B GF) (IName I) Expr Val}
    {r g : NSet (IName I) × Expr × (Val → IProp I B GF) → IProp I B GF} {E : M} {e : Expr}
    {p : Val → Encoded L} {E' : NSet (IName I)} {Φ : Val → IProp I B GF}
    (hw : SubWorld L.domain (L.dec T.known) S' d') (hJ : J ≤ J')
    (hE : NSet.Subset (masks.read E) E') :
    T.known (Claim.inject (Encoded.claim E e p)) ∗ (∀ w, (p w).pred T.known -∗ Φ w) ⊢
      gwp S' d' J' r g E' e Φ :=
  (sep_mono_left (Encoded.execute E e p)).trans <|
    (pwp_weaken_wand (X := g) hw hJ hE).trans gwp_of_pwp

theorem Theory.mixed_elim {k : Key} {a : Local (calls M Expr Val)} {D : IProp I B GF}
    (h : D ⊢ T.known k) :
    (T.known k -∗ T.known (Claim.inject a)) ⊢ (D -∗ T.plainWp masks J a) :=
  (wand_mono_left h).trans (wand_mono_right (T.run masks J a))

end Installed

/-! ## The relative licence at a knowledge -/

section Run
variable {L} [FragmentIn (calls M Expr Val) A] {G : Know}
  {J' : CallSpec (IProp I B GF) (IName I) Expr Val}
  {r g : NSet (IName I) × Expr × (Val → IProp I B GF) → IProp I B GF} {E : M} {e : Expr}
  {p : Val → Encoded L} {E' : NSet (IName I)}

/-- Running the claim of a family of codes, against a call specification `J'` that contains the
licence of `G`, at all hypotheses. -/
theorem gwp_run {Φ : Val → IProp I B GF} (hJ : callsRunSpec L masks G ≤ J')
    (hE : NSet.Subset (masks.read E) E') (hv : toVal e = none) :
    G (Claim.inject (Encoded.claim E e p)) ∗ (∀ w, (p w).pred G -∗ Φ w) ⊢
      gwp L.domain (L.dec G) J' r g E' e Φ :=
  (sep_mono_right (forall_mono fun w => wand_mono_left
    (BiEntails.of_eq (Encoded.eval_callPost_claim G E e p w)).1)).trans
    ((callsClaims L masks G).gwp_run (c := Encoded.claim E e p) hJ hE hv)

theorem gwp_run_post (hJ : callsRunSpec L masks G ≤ J') (hE : NSet.Subset (masks.read E) E')
    (hv : toVal e = none) :
    G (Claim.inject (Encoded.claim E e p)) ⊢
      gwp L.domain (L.dec G) J' r g E' e fun w => (p w).pred G := by
  rw [← funext (Encoded.eval_callPost_claim G E e p)]
  exact (callsClaims L masks G).gwp_run_post hJ hE hv

/-- Relative to `G`, a claim of `G` about an expression that is not a value gives its own
judgment by running itself: the reason for the guard of validity. -/
theorem pwp_of_claim (J : CallSpec (IProp I B GF) (IName I) Expr Val) (hv : toVal e = none) :
    G (Claim.inject (Encoded.claim E e p)) ⊢
      pwp L.domain (L.dec G) (callsIface L masks J G) ⊥ (masks.read E) e fun w => (p w).pred G :=
  gwp_run_post masks CallSpec.le_union_left (NSet.Subset.refl _) hv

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
  ⟨fun _ => callsJudgment L masks J⟩

instance calls_callsTheory : Calls (callsTheory L masks J) masks J :=
  { fragmentIn_callsOnly with installed := ⟨rfl⟩ }

instance callsTheory_supported {s : I} [ProgramRank I B GF State Val s]
    [RankLe s (Rank.succ r)] [J.FitsAt (Rank.succ r)] : (callsTheory L masks J).Supported :=
  ⟨fun _ => callsJudgment_supported L masks J _⟩

end CallsOnly

/-! ## Mixed positions -/

section Mixed
variable {I : Type u} [Rank I] {S A : Signature.{max u v}} {B : Type v} [UCMRA B]
  {GF : Type (max u v) → Type (max u v)} [∀ X, UCMRA (GF X)] {r : I} {L : Level S A B GF r}
  (T : Theory L)

open Formula.Notation

/-- Introduction in a mixed position: `F ⊢ K k -∗ K k'` if at every global knowledge `G`, `F`
with `G k` gives the validity of `k'` at `G`. -/
theorem Theory.mixed_intro {k k' : Key} {F : IProp I B GF}
    (h : ∀ G, T.Global G → F ∗ G k ⊢ T.valid G k') : F ⊢ T.known k -∗ T.known k' :=
  wand_intro <| T.known_intro fun G hG => (sep_mono_right (hG.known_le k)).trans (h G hG)

end Mixed

end Formula
end NoStepIndex

end
