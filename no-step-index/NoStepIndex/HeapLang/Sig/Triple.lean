module

public import NoStepIndex.HeapLang.Sig.Printing
public import NoStepIndex.Model.Formula.ProofMode

/-! # The triple of a signature

Iris-Lean's Texan triple, read at a signature `S` (`HeapLang/Sig/Notation.lean`):
`{{ P }} e @ E {{ v, RET w; Q }}` is the specification of `e` that is usable at every knowledge
`G`, against every call specification `J`, at all hypotheses `r g` of coinduction:
```
∀ {G : S.Know} {J} {r g}, ⊢ ∀ Φ, P -∗ (∀ v, Q -∗ Φ w) -∗ S.gwpAt G J r g E e Φ
```
so it holds inside a claim (at every `G`), inside a program run against operations implemented
later (every `J`), and inside a loop (every `r g`). The form `{{ P }} e @ G; E {{ v, RET w; Q }}`
names the knowledge, for a specification whose precondition or postcondition reads a code at it
(`P G` under `[p.Reads P]`); it quantifies over `J r g` alone. The total triple
`[{ P }] e @ E [{ v, RET w; Q }]` is `∀ {G}, ⊢ ∀ Φ, P -∗ (∀ v, Q -∗ Φ w) -∗ S.twpAt G E e Φ`. Unlike
Iris's, the continuation has no later: this logic has no step index.

A triple is applied as Iris-Lean applies one: `wp_apply spec` (or `iapply spec`), whose
`G J r g` are those of the goal and whose `Φ` is the goal's postcondition. Its proof starts with
`wp_start` (`Sig.triple_intro`), which fixes the call specification to `∅` and the hypotheses to
`⊥`, those a proof that runs no claim and no loop needs, and names the knowledge `G`; then
Iris-Lean's `iintro %Φ HP HΦ`. Its goal is then `WP e @ G; E {{ v, Φ v }}`. A specification that
runs a known claim or a loop keeps `J`, `r` and `g`: it is proved without `wp_start`.

A triple at the full mask with the precondition `emp` and a pure postcondition is adequate
(`Sig.triple_adequacy`).

## Main statements
`Sig.triple_intro`, the tactic `wp_start`, `Sig.triple_adequacy` -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Sig
open Iris Iris.BI Iris.ProofMode
open Iris.ProgramLogic Iris.ProgramLogic.Language
open Iris.HeapLang (Exp Val State)
open Formula

variable {S : Sig} {G : S.Know} {J : CallSpec S.Base S.GF Exp Val}
  {r g : Conf S.Base S.GF Exp Val → S.iProp} {E : NSet Name} {e : Exp} {P : S.iProp}
  {K : (Val → S.iProp) → S.iProp}

/-- A triple's statement at `G J r g` from its statement against no call specification and at no
hypothesis of coinduction. -/
theorem triple_intro (h : ⊢ ∀ Φ, P -∗ K Φ -∗ S.gwpAt G ∅ noHyp noHyp E e Φ) :
    ⊢ ∀ Φ, P -∗ K Φ -∗ S.gwpAt G J r g E e Φ := by
  iintro %Φ HP HK
  iapply gwp_of_empty
  iapply gwp_of_pwp_bot
  iapply h $$ HP HK

/-- Adequacy of a triple at the full mask with the precondition `emp` and a pure postcondition:
from every state, no thread gets stuck and a value returned by the main thread satisfies `φ`. -/
theorem triple_adequacy {φ : Val → Prop} (h : {{ emp }} e {{ v, RET v; ⌜φ v⌝ }}) (σ : State) :
    Adequate e σ φ :=
  wp_adequacy ((@h S.known ∅ noHyp noHyp).trans <| by
    iintro H
    iapply H $$ []
    · itrivial
    · iintro %v %hv
      ipureintro; exact hv) σ

public meta section
open Lean Elab Tactic Meta

/-- `wp_start`: open a triple. It introduces the knowledge `G` and the call specification `J` and
the hypotheses `r g` the triple quantifies over, and proves the triple at `J r g` from its proof
at `∅` and `⊥` (`Sig.triple_intro`). The knowledge is named `G` (or the next unused name), `J r g`
are cleared. A total triple is introduced at its knowledge. -/
elab "wp_start" : tactic => do
  let goal ← getMainGoal
  let (fvs, goal) ← goal.intros
  let goal ← goal.withContext (n := MetaM) do
    let tgt ← instantiateMVars (← goal.getType)
    unless tgt.isAppOfArity ``BI.BIBase.EmpValid 3 do
      throwError "wp_start: the goal is not the statement of a triple{indentExpr tgt}"
    let mut g := goal
    let mut tgt := tgt
    unless (tgt.find? (·.isAppOf ``Sig.twpAt)).isSome do
      let [g'] ← goal.apply (← mkConstWithFreshMVarLevels ``triple_intro)
        | throwError "wp_start: the goal is not the statement of a triple{indentExpr tgt}"
      g := g'
      tgt ← instantiateMVars (← g'.getType)
    for fv in fvs.reverse do
      let ty ← instantiateMVars (← fv.getType)
      if ty.isAppOfArity ``Sig.Know 1 then
        let n := (← getLCtx).getUnusedName `G
        g ← g.rename fv n
      else if !(tgt.containsFVar fv) then
        g ← (g.clear fv) <|> pure g
    pure g
  replaceMainGoal [goal]

open PrettyPrinter Delaborator SubExpr

/-- A binder of the postcondition of a triple. -/
abbrev TripleBinder := TSyntax [`Lean.binderIdent, `Lean.Parser.Term.bracketedBinder]

/-- The body `∀ xs, Q -∗ Φ w` of the continuation of a triple at the postcondition `Φ`: its
binders, `Q` and `w`. -/
partial def delabTripleCont (Φ : Expr) (xs : Array TripleBinder) :
    DelabM (Array TripleBinder × Term × Term) := do
  let k ← getExpr
  if k.isAppOfArity ``BI.BIBase.forall 4 && (k.getArg! 3).isLambda then
    withNaryArg 3 <| withBindingBodyUnusedName fun x => do
      delabTripleCont Φ (xs.push ⟨(← `(binderIdent| $(⟨x⟩):ident)).raw⟩)
  else
    guard (k.isAppOfArity ``BI.BIBase.wand 4)
    let w := k.getArg! 3
    guard (w.isApp && w.appFn! == Φ)
    let Q ← unpackIprop (← withNaryArg 2 delab)
    let w ← withNaryArg 3 (withAppArg delab)
    return (xs, Q, w)

/-- The statement `⊢ ∀ Φ, P -∗ (∀ xs, Q -∗ Φ w) -∗ W` of a triple: Iris-Lean's triple
`{{ P }} e @ E {{ xs, RET w; Q }}`, the total one when `W` is `S.twpAt`. The variables `bound`
are those the triple quantifies over: `G J r g` (or `J r g`, the knowledge then printed) of a
triple, `G` (or none) of a total one. -/
def delabTripleBody (bound : Array Expr) : Delab := do
  let e ← getExpr
  guard (e.isAppOfArity ``BI.BIBase.EmpValid 3)
  let A := e.getArg! 2
  guard (A.isAppOfArity ``BI.BIBase.forall 4 && (A.getArg! 3).isLambda)
  withNaryArg 2 <| withNaryArg 3 <| withBindingBodyUnusedName fun _ => do
    let B ← getExpr
    guard (B.isAppOfArity ``BI.BIBase.wand 4)
    let C := B.getArg! 3
    guard (C.isAppOfArity ``BI.BIBase.wand 4)
    let W := C.getArg! 3
    let total := W.isAppOfArity ``Sig.twpAt 5
    guard (total || W.isAppOfArity ``Sig.gwpAt 8)
    let Φ := W.appArg!
    guard Φ.isFVar
    -- the index of the mask in `W`, and the arguments the triple quantifies over
    let n := if total then 2 else 5
    let named := bound.size + 2 == n
    guard (named || bound.size + 1 == n)
    guard (W.getAppArgs.extract (if named then 2 else 1) n == bound)
    let G? ← if named then some <$> withNaryArg 3 (withNaryArg 3 (withNaryArg 1 delab))
      else pure none
    let P ← unpackIprop (← withNaryArg 2 delab)
    let (xs, Q, w) ← withNaryArg 3 <| withNaryArg 2 (delabTripleCont Φ #[])
    let (E, ex) ← withNaryArg 3 <| withNaryArg 3 do
      return (← withNaryArg n delab, ← withNaryArg (n + 1) delab)
    let x ← match G?, isFullMask (W.getArg! n) with
      | some G, _ => `(Iris.wpExpr| $ex:term @ $G ; $E)
      | none, true => `(Iris.wpExpr| $ex:term)
      | none, false => `(Iris.wpExpr| $ex:term @ $E)
    match total, xs.isEmpty with
    | false, true => `({{ $P }} $x:wpExpr {{ RET $w; $Q }})
    | false, false => `({{ $P }} $x:wpExpr {{ $xs* , RET $w; $Q }})
    | true, true => `([{ $P }] $x:wpExpr [{ RET $w; $Q }])
    | true, false => `([{ $P }] $x:wpExpr [{ $xs* , RET $w; $Q }])

/-- The leading implicit binders `{G} {J} {r g}` (`{J} {r g}`, `{G}`) of a triple, entered, and
the triple printed. -/
partial def delabTripleBinders (fvs : Array Expr) : Delab := do
  let e ← getExpr
  if e.isForall then
    guard (e.bindingInfo! == .implicit && fvs.size < 4)
    withBindingBody' e.bindingName! pure fun fv => delabTripleBinders (fvs.push fv)
  else delabTripleBody fvs

/-- A triple, `∀ {G} {J} {r g}, ⊢ ∀ Φ, P -∗ (∀ xs, Q -∗ Φ w) -∗ S.gwpAt G J r g E e Φ`, and its
forms naming the knowledge and the total ones: `{{ P }} e @ E {{ xs, RET w; Q }}`. -/
@[scoped delab forallE]
def delabTriple : Delab := whenPPOption getPPNotation do
  let e ← getExpr
  guard (e.bindingInfo! == .implicit)
  delabTripleBinders #[]

/-- The total triple naming its knowledge, `⊢ ∀ Φ, P -∗ (∀ xs, Q -∗ Φ w) -∗ S.twpAt G E e Φ`:
`[{ P }] e @ G; E [{ xs, RET w; Q }]`. -/
@[scoped delab app.Iris.BI.BIBase.EmpValid]
def delabTotalTriple : Delab := whenPPOption getPPNotation (delabTripleBody #[])

end

end Sig
end NoStepIndex

end
