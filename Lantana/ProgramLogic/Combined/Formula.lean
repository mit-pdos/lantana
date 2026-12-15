/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ProgramLogic.Combined.WorldClaims
public import Lantana.ProgramLogic.Knowledge.Along
public import Lantana.BaseLogic.Ranks.ClosedWorld
public import NoStepIndex.ProgramLogic.Formula.Logic
public import NoStepIndex.ProgramLogic.Formula.Binders

/-! # Formulas for the live judgment

The names of a world may be the formulas of the package's generic syntax (`Formula.Form`,
`no-step-index/NoStepIndex/ProgramLogic/Formula/`), read by a level of the package
(`Formula.Level`, `Level.eval`). `WorldSig.formulas GS Expr Val S` is the world of the cameras
`GS` whose names are the formulas of the signature `S`, with Lantana's masks as mask codes
(`Formula.MaskCode`), the expressions that are not values (`Formula.Redex`), and as the argument
of a postcondition formula a thread with an optional value (`Formula.Moment`): `(i, none)` is
the precondition at the thread `i`, `(i, some v)` the postcondition at `v`.

* **The level and its claims.** A level `L` of the rank `r` whose other names fit at
  `Rank.succ r` (`Formula.RestFits`; `Formula.ground` reads them as `False`) gives the claims of
  the world at `Rank.succ r` (`Formula.worldClaims`): a claim is a claim of the package
  (`Formula.claims`), and the body of a name its reading `L.interp`. A live claim from codes of
  its pre- and postconditions is `Formula.liveClaim`.
* **Codes.** At a knowledge that fits, the decoder reads the label of the formula of a code as
  the meaning of the code (`Formula.dec_code_of_fits`); at what is known it is stored there
  (`Formula.stored_code`). Quantifiers over the data in `Type` are `Formula.existsSmall` and
  `Formula.forallSmall`.
* **What is known** (`Formula.known`) fits (`Formula.fits_known`), is made by coinduction, also
  along a key (`Formula.known_coind`, `Formula.known_coind_key`), and runs
  (`Formula.known_lwp_run`, `Formula.known_lwp`). A family keyed by its own type whose data are
  those of live claims is the family of the level read along them (`Formula.along_liveClaim`).
-/

@[expose] public noncomputable section

namespace Lantana

open Iris Iris.BI Iris.ProofMode NoStepIndex
open NoStepIndex.Formula (Form Claim Signature Encoded Connectives FragmentIn Ty TyOps)
open Iris.ProgramLogic (ToVal toVal Language EvContext)

universe u

namespace Formula

/-- The expressions of the claims of formulas: those that are not values. -/
abbrev Redex (Expr Val : Type) [ToVal Expr Val] : Type := {e : Expr // toVal e = none}

/-- The argument of the postcondition formula of a claim: a thread, with `none` for the
precondition and `some v` for the postcondition at the value `v`. -/
abbrev Moment (Val : Type) : Type := ThreadId × Option Val

/-- The mask codes of the claims of formulas: Lantana's masks, in the universe of the ranks. -/
abbrev MaskCode : Type (u + 1) := ULift.{u + 1} CoPset

/-- The formulas of the signature `S` over a carrier. -/
abbrev Fm (Expr Val : Type) [ToVal Expr Val] (S : Signature.{u + 1}) :
    Type (u + 1) → Type (u + 1) :=
  Form MaskCode.{u} (Redex Expr Val) (Moment Val) S

end Formula

/-- The world of the cameras `GS` whose names are the formulas of the signature `S`. -/
abbrev WorldSig.formulas (GS : GSig.{u + 1}) (Expr Val : Type) [ToVal Expr Val]
    (S : Signature.{u + 1}) : WorldSig.{u} :=
  WorldSig.withLabels GS (Formula.Fm Expr Val S)

namespace Formula

variable {GS : GSig.{u + 1}} {Expr Val : Type} {S : Signature.{u + 1}}

/-- The levels of formulas at the rank `r` of the world of formulas. -/
abbrev LevelAt (GS : GSig.{u + 1}) (Expr Val : Type) [ToVal Expr Val] (S : Signature.{u + 1})
    (r : (WorldSig.formulas GS Expr Val S).I) : Type (u + 1) :=
  NoStepIndex.Formula.Level.{u + 1, u + 1, 0} MaskCode.{u} (Redex Expr Val) (Moment Val) S
    (GRes (WorldSig.formulas GS Expr Val S).G) (WorldSig.formulas GS Expr Val S).F r

/-- The algebras of the fragment `F` at the rank `r` of the world of formulas. -/
abbrev AlgebraAt (GS : GSig.{u + 1}) (Expr Val : Type) [ToVal Expr Val] (S : Signature.{u + 1})
    (r : (WorldSig.formulas GS Expr Val S).I) (F : NoStepIndex.Formula.Fragment.{u + 1}) :
    Type (u + 1) :=
  NoStepIndex.Formula.Algebra.{u + 1, u + 1, 0} MaskCode.{u} (Redex Expr Val) (Moment Val) S
    (GRes (WorldSig.formulas GS Expr Val S).G) (WorldSig.formulas GS Expr Val S).F r F

/-- The claims of the levels of formulas at the rank `r`. -/
abbrev ClaimAt (GS : GSig.{u + 1}) (Expr Val : Type) [ToVal Expr Val] (S : Signature.{u + 1})
    (r : (WorldSig.formulas GS Expr Val S).I) : Type (u + 1) :=
  Claim MaskCode.{u} (Redex Expr Val) (Moment Val) S
    (Carrier (GRes (WorldSig.formulas GS Expr Val S).G) (WorldSig.formulas GS Expr Val S).F r)

/-- The binder codes of the formulas: the package's, with no added type constructor. -/
abbrev El : Type (u + 1) → Ty TyOps.none.{u} → Type (u + 1) := Ty.El

/-- The signature of the connectives alone, over the binder codes `El`. -/
abbrev logicSig : Signature.{u + 1} := ⟨PUnit, fun _ => NoStepIndex.Formula.logic El.{u}⟩

instance fragmentIn_logicSig : FragmentIn (NoStepIndex.Formula.logic El.{u}) logicSig.{u} :=
  ⟨⟨⟩, rfl⟩

set_option hygiene false in
/-- The world of formulas, in this file. -/
local notation "FW" => WorldSig.formulas GS Expr Val S

set_option hygiene false in
/-- The claims of the rank `r`, in this file. -/
local notation "Cl" => ClaimAt GS Expr Val S r

/-! ## The level and its claims -/

section Level

variable [ToVal Expr Val] {r : (FW).I}

/-- The level of formulas at the rank `r` from the algebras `H`: the names of the other ranks
read as `False`; the package's meaning of the mask codes, which Lantana does not read, is every
name below `Rank.succ r`. -/
def ground (H : (i : S.Slot) → AlgebraAt GS Expr Val S r (S.part i)) :
    LevelAt GS Expr Val S r where
  algebra := H
  mask _ := below (Rank.succ r)
  mask_subset _ := NSet.Subset.refl _
  rest _ _ := iprop(False)
  fits_rest _ _ := fits_false _

/-- The names of the other ranks fit at the successor of the rank of the level, the bound that
the claims of the level ask of every name. -/
class RestFits (L : LevelAt GS Expr Val S r) : Prop where
  fits_rest : ∀ s p, Fits (Rank.succ r) (L.rest s p)

instance restFits_ground (H : (i : S.Slot) → AlgebraAt GS Expr Val S r (S.part i)) :
    RestFits (ground H) :=
  ⟨fun _ _ => fits_false _⟩

/-- The level of the connectives at the rank `r`. -/
abbrev logicLevel (GS : GSig.{u + 1}) (Expr Val : Type) [ToVal Expr Val]
    (r : (WorldSig.formulas GS Expr Val logicSig).I) : LevelAt GS Expr Val logicSig r :=
  ground fun _ => NoStepIndex.Formula.logicAlgebra El

instance connectives_logicLevel {r : (WorldSig.formulas GS Expr Val logicSig).I} :
    Connectives (logicLevel GS Expr Val r) El :=
  { fragmentIn_logicSig with installed := ⟨rfl⟩ }

variable (L : LevelAt GS Expr Val S r)

/-- The claims of the level `L` at the decoders `dec` of the knowledges: the mask, the
expression, and at the thread `i` the reading of the postcondition formula at `(i, none)` as the
precondition and at `(i, some v)` as the postcondition at `v`. -/
abbrev claims (dec : (Cl → IProp FW) → DecGS (IProp FW) (FW).Labels) :
    lwp.Claims Expr Val (IProp FW) (FW).Labels Cl where
  dec := dec
  mask c := c.mask.down
  expr c := c.expr.val
  expr_not_value c := c.expr.property
  pre G c i := L.eval G (c.post (i, none))
  post G c i v := L.eval G (c.post (i, some v))

/-- At a knowledge that fits at `Rank.succ r`, the reading of every name by the level fits
there. -/
theorem fits_interp [RestFits L] {G : Cl → IProp FW} (hG : FitsAll (Rank.succ r) G) (s : (FW).I)
    (p : Form MaskCode.{u} (Redex Expr Val) (Moment Val) S (Carrier (GRes (FW).G) (FW).F s)) :
    Fits (Rank.succ r) (L.interp G s p) := by
  by_cases h : s = r
  · subst h
    rw [L.interp_self]
    exact L.fits_eval hG p
  · rw [L.interp_of_ne G h]
    exact RestFits.fits_rest s p

/-- The claims of the world of formulas at the level `L`, at the rank `Rank.succ r`: the body of
a name is its reading by `L`. -/
def worldClaims [RestFits L] : lwp.WorldClaims Expr Val FW Cl (Rank.succ r) where
  body := L.interp
  claims := claims L
  fits_body _ hG s p := fits_interp L hG s p

/-- The live claim at the mask `E` about `e` whose precondition at the thread `i` is the code
`P i` and whose postcondition at `i` and `v` is the code `Q i v`. -/
def liveClaim (E : CoPset) (e : Redex Expr Val) (P : ThreadId → Encoded L)
    (Q : ThreadId → Val → Encoded L) : Cl :=
  ⟨⟨E⟩, e, fun | (i, none) => (P i).form | (i, some v) => (Q i v).form⟩

section LiveClaim

variable {L} {dec : (Cl → IProp FW) → DecGS (IProp FW) (FW).Labels} {E : CoPset}
  {e : Redex Expr Val} {P : ThreadId → Encoded L} {Q : ThreadId → Val → Encoded L}
  {G : Cl → IProp FW} {i : ThreadId} {v : Val}

theorem pre_liveClaim : (claims L dec).pre G (liveClaim L E e P Q) i = (P i).pred G :=
  (P i).read G

theorem post_liveClaim : (claims L dec).post G (liveClaim L E e P Q) i v = (Q i v).pred G :=
  (Q i v).read G

/-- A family `A'` over `C'` whose decoder, masks, expressions and pre- and postconditions at
`G ∘ key` are those of the live claims `key c` at `G` is the family of the level read along
`key` (by reflexivity when the codes are those of `A'`). -/
theorem along_liveClaim [RestFits L] {C' : Type _}
    (A' : lwp.Claims Expr Val (IProp FW) (FW).Labels C') (E : C' → CoPset)
    (e : C' → Redex Expr Val) (P : C' → ThreadId → Encoded L)
    (Q : C' → ThreadId → Val → Encoded L) (G : Cl → IProp FW)
    (hdec : A'.dec (fun c => G (liveClaim L (E c) (e c) (P c) (Q c))) =
      (worldClaims L).dec G := by rfl)
    (hmask : ∀ c, A'.mask c = E c := by intros; rfl)
    (hexpr : ∀ c, A'.expr c = (e c).val := by intros; rfl)
    (hpre : ∀ c i, A'.pre (fun c => G (liveClaim L (E c) (e c) (P c) (Q c))) c i =
      (P c i).pred G := by intros; rfl)
    (hpost : ∀ c i v, A'.post (fun c => G (liveClaim L (E c) (e c) (P c) (Q c))) c i v =
      (Q c i v).pred G := by intros; rfl) :
    A'.Along (worldClaims L).family (fun c => liveClaim L (E c) (e c) (P c) (Q c)) G where
  dec_eq := hdec
  mask_eq := hmask
  expr_eq := hexpr
  pre_eq c i := (hpre c i).trans ((P c i).read G).symm
  post_eq c i v := (hpost c i v).trans ((Q c i v).read G).symm

end LiveClaim

/-! ## Codes -/

/-- **The decoder reads a code.** At a knowledge that fits at `Rank.succ r`, the decoder of the
world reads the label of the formula of a code as the meaning of the code. -/
theorem dec_code_of_fits [RestFits L] {G : Cl → IProp FW} (hG : FitsAll (Rank.succ r) G)
    (p : Encoded L) : ((worldClaims L).dec G).dec ((FW).label r p.form) = p.pred G :=
  ((worldClaims L).dec_label G r p.form).trans <|
    (floor_of_fits ((worldClaims L).fits_body G hG r p.form)).trans <|
      (L.interp_self G p.form).trans (p.read G)

section Binders

variable {L} {T : TyOps.{u}} [Connectives L (Ty.El (T := T))]

theorem exists_uLift {V : Type} (Φ : V → IProp FW) :
    iprop(∃ x : ULift.{u + 1} (ULift.{u} V), Φ x.down.down) = iprop(∃ x : V, Φ x) :=
  Pred.ext fun _ => by
    rw [Pred.exists_holds, Pred.exists_holds]
    exact ⟨fun ⟨x, h⟩ => ⟨x.down.down, h⟩, fun ⟨x, h⟩ => ⟨⟨⟨x⟩⟩, h⟩⟩

theorem forall_uLift {V : Type} (Φ : V → IProp FW) :
    iprop(∀ x : ULift.{u + 1} (ULift.{u} V), Φ x.down.down) = iprop(∀ x : V, Φ x) :=
  Pred.ext fun _ => by
    rw [Pred.forall_holds, Pred.forall_holds]
    exact ⟨fun ⟨hw, h⟩ => ⟨hw, fun x => h ⟨⟨x⟩⟩⟩, fun ⟨hw, h⟩ => ⟨hw, fun x => h x.down.down⟩⟩

/-- The existential quantifier over a type `V` of data in `Type`, whose meaning is
`∃ x : V, …`: the binder code of `ULift V`, the liftings hidden. -/
def existsSmall {V : Type} (p : V → Encoded L) : Encoded L :=
  (Encoded.«exists» (L := L) (El := Ty.El (T := T)) (Ty.data (ULift.{u} V))
    fun x => p x.down.down).stated
    (fun G => iprop(∃ x : V, (p x).pred G)) (funext fun G => exists_uLift fun x => (p x).pred G)

/-- The universal quantifier over a type `V` of data in `Type`, whose meaning is
`∀ x : V, …`: the binder code of `ULift V`, the liftings hidden. -/
def forallSmall {V : Type} (p : V → Encoded L) : Encoded L :=
  (Encoded.«forall» (L := L) (El := Ty.El (T := T)) (Ty.data (ULift.{u} V))
    fun x => p x.down.down).stated
    (fun G => iprop(∀ x : V, (p x).pred G)) (funext fun G => forall_uLift fun x => (p x).pred G)

@[simp] theorem existsSmall_pred {V : Type} (p : V → Encoded L) (G : Cl → IProp FW) :
    (existsSmall p).pred G = iprop(∃ x : V, (p x).pred G) :=
  rfl

@[simp] theorem forallSmall_pred {V : Type} (p : V → Encoded L) (G : Cl → IProp FW) :
    (forallSmall p).pred G = iprop(∀ x : V, (p x).pred G) :=
  rfl

end Binders

end Level

/-! ## What is known -/

section Known

variable {State Event Ectx : Type} [Λ : Language Expr State Event Val] [EvContext Expr Ectx]
  {Idx : Type} [ModelGS Idx FW] [Fairness.Assumptions Idx Expr State]
variable [Crash Expr State Event Val] [LantanaGS Expr State Event Val FW]
  [TemporalInterpDec Expr State Event (IProp FW) (FW).Labels]
variable {r : (FW).I} (L : LevelAt GS Expr Val S r) [RestFits L] {s : Stuckness}
  {J J' : lwp.Iface Expr Val FW} {G : Cl → IProp FW}

/-- What is known at the level `L`. -/
abbrev known (s : Stuckness) (J : lwp.Iface Expr Val FW) : Cl → IProp FW :=
  (worldClaims L).known s J

/-- The invariant state of the world at what is known at the level `L`. -/
abbrev invGS (s : Stuckness) (J : lwp.Iface Expr Val FW) : InvGS FW :=
  (worldClaims L).invGS s J

/-- **What is known fits** at the successor of the rank of the level. -/
theorem fits_known : FitsAll (Rank.succ r) (known L s J) :=
  lwp.WorldClaims.fits_known

/-- At what is known, the decoder reads the label of the formula of a code as its meaning. -/
theorem dec_code_known (p : Encoded L) :
    ((worldClaims L).dec (known L s J)).dec ((FW).label r p.form) = p.pred (known L s J) :=
  dec_code_of_fits L (fits_known L) p

/-- At a global knowledge, the decoder reads the label of the formula of a code as its
meaning. -/
theorem dec_code_of_global (hG : (worldClaims L).Global s J G) (p : Encoded L) :
    ((worldClaims L).dec G).dec ((FW).label r p.form) = p.pred G :=
  dec_code_of_fits L hG.fits p

/-- **A code is stored under its formula**: at what is known, the meaning of a code is stored
under the label of its formula. -/
instance stored_code (p : Encoded L) :
    Stored (D := (worldClaims L).dec (known L s J)) (p.pred (known L s J))
      ((FW).label r p.form) :=
  Stored.mk (D := (worldClaims L).dec (known L s J)) (dec_code_known L p)

/-- **Coinduction.** A family `X` that fits at `Rank.succ r` is known if each of its claims is
valid at every global knowledge that contains `X`. -/
theorem known_coind {X : Cl → IProp FW} (hX : FitsAll (Rank.succ r) X)
    (h : ∀ G, (worldClaims L).Global s J G → (∀ c, X c ⊢ G c) →
      ∀ c, X c ⊢ (worldClaims L).family.valid s J G c) (c : Cl) :
    X c ⊢ known L s J c :=
  lwp.WorldClaims.known_coind hX h c

/-- **Coinduction along a key.** A family `X` over `C'` that fits at `Rank.succ r` is known at
the claims `key c` if each `key c` is valid from `X c` at every global knowledge that holds the
claims `key c` from `X c`. The family known is `∃ c, ⌜d = key c⌝ ∗ X c` at the claim `d`. -/
theorem known_coind_key {C' : Type _} (key : C' → Cl) {X : C' → IProp FW}
    (hX : ∀ c, Fits (Rank.succ r) (X c))
    (h : ∀ G, (worldClaims L).Global s J G → (∀ c, X c ⊢ G (key c)) →
      ∀ c, X c ⊢ (worldClaims L).family.valid s J G (key c)) (c : C') :
    X c ⊢ known L s J (key c) := by
  have hin : ∀ c, X c ⊢ iprop(∃ c', ⌜key c = key c'⌝ ∗ X c') := fun c => by
    iintro Hx
    iexists c
    iframe
    ipureintro
    rfl
  refine (hin c).trans (known_coind L (X := fun d => iprop(∃ c, ⌜d = key c⌝ ∗ X c))
    (fun _ => Fits.exists fun c => (fits_pure _ _).sep (hX c)) (fun G hG hXG d => ?_) (key c))
  iintro ⟨%c, %hd, Hx⟩
  subst hd
  iapply h G hG (fun c => (hin c).trans (hXG (key c))) c $$ Hx

variable {i : ThreadId} {E : CoPset} {Φ : Val → IProp FW} {g h : lwp.Hyp Expr Val FW}

/-- **Running a known claim** at the invariant state at what is known, at the judgment
`lWP⟨X, X⟩` where clients are proved, `X = lwpI s J' g h`, against an interface that contains
the ambient one, at a mask that contains the mask of the claim. -/
theorem known_lwp_run [J.Sub J'] {c : Cl} (hE : c.mask.down ⊆ E) :
    letI := invGS L s J
    known L s J c ∗ L.eval (known L s J) (c.post (i, none)) ⊢
      (∀ v, L.eval (known L s J) (c.post (i, some v)) -∗ Φ v) -∗
        lWP⟨lwpI s J' g h, lwpI s J' g h⟩ c.expr.val @ s; i; E {{ Φ }} :=
  lwp.WorldClaims.known_lwp_run hE

/-- **Running a known live claim**: from its precondition code, at a mask that contains its
mask, its expression returns values that satisfy its postcondition code. -/
theorem known_lwp_run_liveClaim [J.Sub J'] {E₀ : CoPset} {e : Redex Expr Val}
    {P : ThreadId → Encoded L} {Q : ThreadId → Val → Encoded L} (hE : E₀ ⊆ E) :
    letI := invGS L s J
    known L s J (liveClaim L E₀ e P Q) ∗ (P i).pred (known L s J) ⊢
      (∀ v, (Q i v).pred (known L s J) -∗ Φ v) -∗
        lWP⟨lwpI s J' g h, lwpI s J' g h⟩ e.val @ s; i; E {{ Φ }} := by
  have hpre : L.eval (known L s J) ((liveClaim L E₀ e P Q).post (i, none)) =
      (P i).pred (known L s J) := (P i).read _
  have hpost : ∀ v, L.eval (known L s J) ((liveClaim L E₀ e P Q).post (i, some v)) =
      (Q i v).pred (known L s J) := fun v => (Q i v).read _
  have H := known_lwp_run L (s := s) (J := J) (J' := J') (c := liveClaim L E₀ e P Q) (i := i)
    (Φ := Φ) (g := g) (h := h) hE
  simp only [hpre, hpost] at H
  exact H

/-- **Use.** At the invariant state at what is known against the empty interface, a known
claim runs from its precondition to its postcondition. -/
theorem known_lwp (c : Cl) (i : ThreadId) :
    letI := invGS L s ∅
    known L s ∅ c ∗ L.eval (known L s ∅) (c.post (i, none)) ⊢
      lWP c.expr.val @ s; i; c.mask.down {{ v, L.eval (known L s ∅) (c.post (i, some v)) }} :=
  letI := invGS L s ∅
  (lwp.WorldClaims.known_lwp c i).trans (BIBase.BiEntails.of_eq lwpI_empty).1

end Known

end Formula

end Lantana
