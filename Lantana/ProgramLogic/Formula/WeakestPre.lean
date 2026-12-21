/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ProgramLogic.Formula.ModelUpdate
public import Lantana.ProgramLogic.Knowledge.AtRank

/-! # The weakest preconditions of a level

The weakest precondition of a level `L` of the formula layer at a knowledge `G`, under the bound
of the level at the decoder at `G` (`Level.glwpAt`): the word in which the libraries of claims
about programs state their rules. Such a library freezes its claims at `G` as a family of claims
whose pre- and postconditions are formulas read at `G`, at the thread that runs the claim
(`Level.lclaimsAt`); at a knowledge that fits at `Rank.succ r` that family is at the rank
`Rank.succ r` (`Level.lclaimsAt_atRank`), so that its validity and what it knows fit there. See
`docs/two-foundations.md` §5.

## Main statements
`Level.glwpAt`, `Level.lclaimsAt`, `Level.lclaimsAt_atRank` -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Formula
open Iris Iris.BI Lantana
open Iris.ProgramLogic (Language EvContext)
open Lantana.Model
open Ordinals (Ordinal)

variable {Expr State Event Val : Type} {S A : Signature.{3}} {B : Type 2} [UCMRA B]
  {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)] {r : Ordinal.{2}}
variable [Language Expr State Event Val] [LProgramG B GF Expr State Event Val]
variable (L : Level S A B GF r)

/-! ## The weakest precondition at a knowledge -/

section WeakestPre
variable [InvIn GF (Form S A)] {Idx : Type} [ModelIn Idx B] {Ectx : Type} [EvContext Expr Ectx]
  [TraceIn Expr State Event B] [Crash Expr State Event Val] [Fairness.Assumptions Idx Expr State]

/-- The weakest precondition of a level at the knowledge `G`, of the thread `i`, with the
coinduction hypotheses `X`, usable at once, and `Y`, usable after a step. -/
abbrev Level.glwpAt (G : L.Know) (J : LCallSpec B GF Expr Val)
    (X Y : LConf B GF Expr Val → iProp B GF) (i : ThreadId) (E : NSet Name) (e : Expr)
    (Φ : Val → iProp B GF) : iProp B GF :=
  glwp L.bound (L.dec G) J X Y i E e Φ

end WeakestPre

/-! ## The families of claims at a knowledge -/

/-- The family of claims over `C` frozen at the knowledge `G` of the level: the formulas `pre` and
`post` at the running thread, read at `G`. The knowledge that the family takes only selects which
claims run. Reducible, so that the proof mode sees its fields. -/
abbrev Level.lclaimsAt {C : Type _} (G : L.Know) (mask : C → NSet Name) (expr : C → Expr)
    (pre : C → ThreadId → L.Fm) (post : C → ThreadId → Val → L.Fm) :
    LClaims B GF (Form S A) Expr Val C where
  dec _ := L.dec G
  mask := mask
  expr := expr
  pre _ c i := L.eval G (pre c i)
  post _ c i v := L.eval G (post c i v)

theorem Level.lclaimsAt_atRank {C : Type _} {s : Ordinal.{2}}
    [LProgramRank B GF Expr State Event Val s] [hs : RankLe s (Rank.succ r)] {G : L.Know}
    (hG : FitsAll (Rank.succ r) G) {mask : C → NSet Name} {expr : C → Expr}
    {pre : C → ThreadId → L.Fm} {post : C → ThreadId → Val → L.Fm} :
    (L.lclaimsAt G mask expr pre post).AtRank (Rank.succ r) where
  toLProgramRank := LProgramRank.mono ‹_› hs.le
  decBelow _ _ := haveI := L.stratified hG; (inferInstance : DecBelow (L.dec G) (Rank.succ r))
  fits_pre _ _ _ _ := L.fits_eval hG _
  fits_post _ _ _ _ _ := L.fits_eval hG _

end Formula
end NoStepIndex

namespace Lantana
namespace Formula

variable (Val : Type) in
/-- A position of a claim about a program run by a thread: its precondition at the thread `i`, or
its postcondition at `i` and the value `v`. In `Type 3`, the universe of the propositions, so
that the fragments of these claims are in the signatures of the program logic. -/
inductive LCallPos : Type 3 where
  /-- The precondition at the thread `i`. -/
  | pre (i : ThreadId)
  /-- The postcondition at the thread `i` and the value `v`. -/
  | post (i : ThreadId) (v : Val)

end Formula
end Lantana

end
