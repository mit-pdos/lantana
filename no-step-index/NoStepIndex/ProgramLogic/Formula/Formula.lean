import NoStepIndex.ProgramLogic.Formula.Syntax
import NoStepIndex.ProgramLogic.Combined.AtLevel
import NoStepIndex.ProgramLogic.Knowledge.Replacement
import NoStepIndex.Model.InvTower.WorldOrder

/-! # The claims of a level

The claims of a level `L` of the rank `r` (`ProgramLogic/Formula/Syntax.lean`) are a family of
claims (`Level.claims`): the decoder at a knowledge `G` is the decoder of `L.interp G`, a mask is
read by `L.mask`, a postcondition by `L.eval G`. What is known (`Level.known`) and the global
knowledges (`Level.Global`) are those of these claims over the names below `Rank.succ r`, against
an ambient call specification `J`. The claims are at the level `Rank.succ r` (`Level.atLevel`), so
against a `J` that preserves fitting there every global knowledge fits at `Rank.succ r`, what is
known in particular (`Level.fits_global`, `Level.fits_known`): this is where the two foundations
meet in the language. The rules of claims hold at a level as they are (`Level.run`,
`Level.withdraw`, `Level.deposit`), and a level at a higher rank that reads the names below
`Rank.succ r` at a knowledge of `L` extends the world of `L` there (`Level.subWorld`), which
`ProgramLogic/Formula/Import.lean` uses. See `docs/two-foundations.md` §5.

## Main statements

`Level.atLevel`, `Level.fits_known`, `Level.run`, `Level.withdraw`, `Level.deposit`,
`Level.subWorld`
-/

noncomputable section

namespace NoStepIndex
namespace Formula
open Iris Iris.BI ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language

universe u v l

variable {I : Type u} [Rank I]
variable {Mask : Type u} {Expr Val : Type l} {S : Signature.{max u v l}}
  {B : Type (max v l)} [UCMRA B] {GF : Type (max u v l) → Type (max u v l)}
  [∀ X, UCMRA (GF X)]
variable {r : I} (L : Level Mask Expr Val S B GF r)

open Formula.Notation

/-! ## The claims of a level -/

variable [InvIn GF (Form Mask Expr Val S)]

/-- The domain of a level: the names below `Rank.succ r`. -/
abbrev Level.domain (_ : Level Mask Expr Val S B GF r) : NSet (IName I) :=
  below (Rank.succ r)

/-- The claims of a level: the decoder at `G` is the decoder of `L.interp G`, a mask is read by
`L.mask`, a postcondition by `L.eval G`. -/
abbrev Level.claims : Claims (IProp I B GF) (IName I) (Label I B GF (Form Mask Expr Val S))
    Expr Val Cl where
  dec G := dec (L.interp G)
  mask c := L.mask c.mask
  expr c := c.expr
  post G c v := L.eval G (c.post v)

variable {State Obs : Type _} [Language Expr State Obs Val] [ProgramG (IProp I B GF) State Val]

variable (J : CallSpec (IProp I B GF) (IName I) Expr Val)

/-- A global knowledge of a level against the ambient call specification `J`: one that the
validity of its claims generates, over its domain. -/
abbrev Level.Global (G : Know) : Prop := L.claims.Global L.domain J G

/-- What is known at a level against the ambient call specification `J`, the operations that its
claims call without implementing them. -/
def Level.known : Know := L.claims.known L.domain J

/-- The weakest precondition at what is known against `J`: over the domain of the level, at the
decoder of what is known, at the mask read from the code `E`. -/
abbrev Level.wp (E : Mask) (e : Expr) (Q : Val → IProp I B GF) : IProp I B GF :=
  pwp L.domain (L.claims.dec (L.known J)) J ⊥ (L.mask E) e Q

/-- **The plain weakest precondition at what is known** of a claim of the level: the weakest
precondition at what is known of its expression, at its mask, with its postcondition read at
what is known. -/
abbrev Level.plainWp (c : Cl) : IProp I B GF :=
  L.wp J c.mask c.expr (fun v => L.eval (L.known J) (c.post v))

variable {J}

theorem Level.wp_eq {E : Mask} {e : Expr} {Q : Val → IProp I B GF} :
    L.wp J E e Q = pwp L.domain (L.claims.dec (L.known J)) J ⊥ (L.mask E) e Q := rfl

theorem Level.plainWp_eq {c : Cl} :
    L.plainWp J c = L.wp J c.mask c.expr (fun v => L.eval (L.known J) (c.post v)) := rfl

/-- What is known is a global knowledge. -/
theorem Level.global_known : L.Global J (L.known J) := Claims.global_known

/-- **A known claim runs**: it gives its plain weakest precondition at what is known. This is
`Claims.known_pwp` at the claims of the level. -/
theorem Level.run (c : Cl) : L.known J c ⊢ L.plainWp J c :=
  Claims.known_pwp (A := L.claims) (S := L.domain) (c := c)

/-- A known claim runs with every postcondition that its own reads as at what is known. -/
theorem Level.run_of_eq {c : Cl} {Q : Val → IProp I B GF}
    (h : ∀ v, L.eval (L.known J) (c.post v) = Q v) : L.known J c ⊢ L.wp J c.mask c.expr Q := by
  obtain rfl : (fun v => L.eval (L.known J) (c.post v)) = Q := funext h
  exact L.run c

section Replacement
variable {s : Polarity Cl} {P : PredK}

/-- **Withdraw** at a level: a predicate of the knowledge that moves along `s`, at what is known,
gives itself at the plain weakest preconditions at what is known, given a bridge at every
negative claim (`Claims.withdraw`). The meaning of a code is such a predicate. -/
theorem Level.withdraw (hP : Moves s P)
    (bridge : ∀ c, s.neg c → L.plainWp J c ⊢ L.known J c) : P (L.known J) ⊢ P (L.plainWp J) :=
  Claims.withdraw (A := L.claims) (S := L.domain) hP bridge

/-- **Deposit** at a level: a predicate of the knowledge that moves along `s`, at the plain
weakest preconditions at what is known, gives itself at what is known, given a bridge at every
positive claim (`Claims.deposit`). -/
theorem Level.deposit (hP : Moves s P)
    (bridge : ∀ c, s.pos c → L.plainWp J c ⊢ L.known J c) : P (L.plainWp J) ⊢ P (L.known J) :=
  Claims.deposit (A := L.claims) (S := L.domain) hP bridge

/-- **A predicate with no negative claim is withdrawn with no bridge** (`Claims.positive`). -/
theorem Level.positive (hP : Moves s P) (h : ∀ c, ¬ s.neg c) :
    P (L.known J) ⊢ P (L.plainWp J) :=
  Claims.positive (A := L.claims) (S := L.domain) hP h

/-- **A predicate with no positive claim is deposited with no bridge** (`Claims.negative`). -/
theorem Level.negative (hP : Moves s P) (h : ∀ c, ¬ s.pos c) :
    P (L.plainWp J) ⊢ P (L.known J) :=
  Claims.negative (A := L.claims) (S := L.domain) hP h

end Replacement

/-- **The claims are at the level `Rank.succ r`** when the program parameters fit at a rank `s`
below it: at a knowledge that fits, world satisfaction fits (`fits_wsat`, at the stratified
decoder, `Level.stratified`) and so do the postconditions (`Level.fits_eval`); the masks lie
below `Rank.succ r`. -/
theorem Level.atLevel {s : I} [ProgramRank I B GF State Val s] [hs : RankLe s (Rank.succ r)] :
    L.claims.AtLevel (Rank.succ r) where
  wsat _ hG := haveI := L.stratified hG; fits_wsat
  mask c := L.mask_subset c.mask
  post _ hG _ _ := L.fits_eval hG _
  state σ := (ProgramRank.fits_stateInterp σ).mono hs.le
  fork v := (ProgramRank.fits_forkPost v).mono hs.le

/-- **Every global knowledge fits at `Rank.succ r`** (`Claims.AtLevel.fits_global`), against an
ambient specification that preserves fitting there. -/
theorem Level.fits_global {s : I} [ProgramRank I B GF State Val s] [RankLe s (Rank.succ r)]
    [J.FitsAt (Rank.succ r)] {G : Know} (h : L.Global J G) : FitsAll (Rank.succ r) G :=
  L.atLevel.fits_global h

/-- **What is known fits at `Rank.succ r`.** -/
theorem Level.fits_known {s : I} [ProgramRank I B GF State Val s] [RankLe s (Rank.succ r)]
    [J.FitsAt (Rank.succ r)] : FitsAll (Rank.succ r) (L.known J) :=
  L.fits_global L.global_known

/-- **The decoder at what is known is stratified**, an instance (`Level.stratified` at
`Level.fits_known`): rank inference on `L.wp` and on a masked update of the level finds it. -/
instance Level.stratified_known {s : I} [ProgramRank I B GF State Val s]
    [RankLe s (Rank.succ r)] [J.FitsAt (Rank.succ r)] : Stratified (L.interp (L.known J)) :=
  L.stratified L.fits_known

/-- **A level above extends the world of a level below.** A level `L'` at a higher rank `r'`,
over the same signature, whose names below `Rank.succ r` are read as the decoder of `L` at the
knowledge `K`, extends the world of `L` at `K` (`SubWorld`), at every knowledge `G` of `L'`: its
domain is larger and its decoder agrees below `Rank.succ r`. -/
theorem Level.subWorld {r' : I} (L' : Level Mask Expr Val S B GF r') (hr : r < r') {K : Know}
    (hrest : ∀ s, s < Rank.succ r → ∀ u, L'.rest s u ⊣⊢ L.interp K s u)
    (G : Claim Mask Expr Val S (Carrier B GF r') → IProp I B GF) :
    SubWorld L.domain (L.claims.dec K) L'.domain (L'.claims.dec G) := by
  refine subWorld_below_dec (Rank.succ_le_succ_iff.2 (Std.le_of_lt hr)) ?_
  intro s hs u
  have hne : s ≠ r' := Std.ne_of_lt (Std.lt_of_le_of_lt (Rank.lt_succ_iff.1 hs) hr)
  rw [L'.interp_of_ne G hne]
  exact (hrest s hs u).symm

end Formula
end NoStepIndex

end
