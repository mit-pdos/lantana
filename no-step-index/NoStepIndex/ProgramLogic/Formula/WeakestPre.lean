module

public import NoStepIndex.Model.Formula.Syntax
public import NoStepIndex.ProgramLogic.Knowledge.AtRank

/-! # The weakest preconditions of a level

The weakest preconditions of a level `L` of the formula layer at a knowledge `G`, under the bound
of the level at the decoder at `G` (`Level.gwpAt`, `Level.twpAt`): the words in which the libraries
of claims about programs state their rules. Such a library freezes its claims at `G` as a family of
claims whose pre- and postconditions are formulas read at `G` (`Level.claimsAt`); at a knowledge
that fits at `Rank.succ r` that family is at the rank `Rank.succ r` (`Level.claimsAt_atRank`), so
that its validity and what it knows fit there. See `docs/two-foundations.md` §5. -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Formula
open Iris Iris.BI
open Iris.ProgramLogic Iris.ProgramLogic.Language
open Ordinals (Ordinal)

variable {Expr Val : Type} {S A : Signature.{1}} {B : Type} [UCMRA B] {GF : Type 1 → Type 1}
  [∀ X, UCMRA (GF X)] {r : Ordinal.{0}}
variable {State Obs : Type _} [Language Expr State Obs Val] [ProgramG B GF State Val]
variable (L : Level S A B GF r)

/-! ## The weakest preconditions at a knowledge -/

section WeakestPre
variable [InvIn GF (Form S A)]

/-- The weakest precondition of a level at the knowledge `G`, with the coinduction hypotheses `X`,
usable at once, and `Y`, usable after a step. -/
abbrev Level.gwpAt (G : L.Know) (J : CallSpec B GF Expr Val)
    (X Y : Conf B GF Expr Val → iProp B GF) (E : NSet Name) (e : Expr) (Φ : Val → iProp B GF) :
    iProp B GF :=
  gwp L.bound (L.dec G) J X Y E e Φ

/-- The total weakest precondition of a level at the knowledge `G`. -/
abbrev Level.twpAt (G : L.Know) (E : NSet Name) (e : Expr) (Φ : Val → iProp B GF) :
    iProp B GF :=
  twp L.bound (L.dec G) E e Φ

end WeakestPre

/-! ## The families of claims at a knowledge -/

variable (Val) in
/-- A position of a claim about a program: its precondition, or its postcondition at a value. In
`Type 1`, the universe of the propositions, so that the fragments of these claims are in the
signatures of the program logic. -/
inductive CallPos : Type 1 where
  /-- The precondition. -/
  | pre
  /-- The postcondition at the value `v`. -/
  | post (v : Val)

/-- The family of claims over `C` frozen at the knowledge `G` of the level: the formulas `pre` and
`post` read at `G`. The knowledge that the family takes only selects which claims run. Reducible,
so that the proof mode sees its fields. -/
abbrev Level.claimsAt {C : Type _} (G : L.Know) (mask : C → NSet Name) (expr : C → Expr)
    (pre : C → L.Fm) (post : C → Val → L.Fm) : Claims B GF (Form S A) Expr Val C where
  dec _ := L.dec G
  mask := mask
  expr := expr
  pre _ c := L.eval G (pre c)
  post _ c v := L.eval G (post c v)

theorem Level.claimsAt_atRank {C : Type _} {s : Ordinal.{0}} [ProgramRank B GF State Val s]
    [hs : RankLe s (Rank.succ r)] {G : L.Know} (hG : FitsAll (Rank.succ r) G)
    {mask : C → NSet Name} {expr : C → Expr} {pre : C → L.Fm} {post : C → Val → L.Fm} :
    (L.claimsAt G mask expr pre post).AtRank (Rank.succ r) where
  toProgramRank := ProgramRank.mono ‹_› hs.le
  decBelow _ _ := haveI := L.stratified hG; (inferInstance : DecBelow (L.dec G) (Rank.succ r))
  fits_pre _ _ _ := L.fits_eval hG _
  fits_post _ _ _ _ := L.fits_eval hG _

end Formula
end NoStepIndex

end
