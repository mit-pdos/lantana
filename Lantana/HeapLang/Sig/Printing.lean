/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Sig.Triple

/-! # The printing of HeapLang's signature

Delaborators that print the terms of a signature `S : Sig` in the notation of
`Lantana/HeapLang/Sig/Notation.lean`, whatever spelling the rules and the tactics leave: the words
of `S`, the level's and the theory's words at the level and the theory of `S`, and the model's
constants under the bound and at the decoder of `S`. They are scoped with the notation, so a file
that opens it (`open scoped Lantana.Sig`) prints in it.

A term prints as a word of `S` only if it is that word. A word applied to `S` is the word; any
other spelling is compared, as a whole, with the word applied to `S`, at reducible and instance
transparency and with no metavariable assigned (`isTerm`), so that the language, the core, the
resources, the ghost constructor, the extensions, the rank, the algebras, the validities, the
calls of a judgment and its program parameters all take part. The signatures tried are those the
term mentions and those of the context. Where nothing matches, the term prints as Lean prints it.
A part that the notation leaves out is checked before it is left out: the mask `⊤` by its instance,
the knowledge `S.known`, the hypotheses `⊥` (`noHyp`).

| printed | terms |
|---|---|
| `S.iProp`, `S.Code`, `S.Know`, `S.Claim` | `iProp S.Base S.GF`, `Code S.level`, … |
| `S.level`, `S.theory`, `S.bound`, `S.known`, `S.Base`, `S.GF` | `Sig.levelOf …`, … |

## Main statements
`isTerm`, `sigOfLevel?`, `sigOfTheory?`, `sigOfDec?`, `isKnown` -/

@[expose] public section

namespace Lantana
namespace Sig
open Iris Iris.BI NoStepIndex NoStepIndex.Formula Lantana.HeapLang

public meta section
open Lean Meta PrettyPrinter Delaborator SubExpr

/-! ## Applications -/

/-- The names of the parameters of the constant `c`, as its type binds them, without their macro
scopes. -/
def paramNames (c : Lean.Name) : MetaM (Array Lean.Name) := do
  let mut ty := (← getConstInfo c).type
  let mut r := #[]
  while ty.isForall do
    r := r.push ty.bindingName!.eraseMacroScopes
    ty := ty.bindingBody!
  return r

/-- The position of the parameter `x` of the constant `c`. -/
def paramIdx? (c x : Lean.Name) : MetaM (Option Nat) :=
  return (← paramNames c).findIdx? (· == x)

/-- The arguments of `e`, when it is the constant `c` applied up to its parameter `last` and to no
more. -/
def appUpTo? (c last : Lean.Name) (e : Expr) : MetaM (Option (Array Expr)) := do
  unless e.isAppOf c do return none
  let some n ← paramIdx? c last | return none
  return if e.getAppNumArgs == n + 1 then some e.getAppArgs else none

/-- The argument of the parameter `x` in the arguments `args` of an application of `c`. -/
def argOf? (c x : Lean.Name) (args : Array Expr) : MetaM (Option Expr) := do
  let some n ← paramIdx? c x | return none
  return args[n]?

/-- Run `d` at the argument of the parameter `x` of the application of `c` being printed. -/
def withParam {α : Type} (c x : Lean.Name) (d : DelabM α) : DelabM α := do
  let some n ← paramIdx? c x | failure
  withNaryArg n d

/-- Run `d` at the subterm at the path of argument positions. -/
def withPath {α : Type} (d : DelabM α) : List Nat → DelabM α
  | [] => d
  | n :: ns => withNaryArg n (withPath d ns)

/-! ## The words of a signature -/

/-- Whether `e` is the term that `w` builds: definitionally equal, unfolding reducible definitions
and instances only, with no metavariable of `e` assigned. -/
def isTerm (e : Expr) (w : MetaM Expr) : MetaM Bool :=
  withNewMCtxDepth <| withTransparency .instances do
    try isDefEq e (← w) catch _ => return false

/-- Whether the first parameter of the constant `c` is a signature: `c` is a field or a word of
`Sig`. -/
def isSigConst (c : Lean.Name) : MetaM Bool := do
  let ty := (← getConstInfo c).type
  return ty.isForall && ty.bindingDomain!.isConstOf ``Sig

/-- The signatures that `e` mentions as the first argument of a field or a word of `Sig`, added to
`acc`. -/
partial def sigsIn (e : Expr) (acc : Array Expr) : MetaM (Array Expr) := do
  match e with
  | .app .. =>
    let acc ← e.getAppArgs.foldlM (fun acc a => sigsIn a acc) acc
    let acc ← sigsIn e.getAppFn acc
    let .const c _ := e.getAppFn | return acc
    unless ← isSigConst c do return acc
    let S := e.getArg! 0
    return if S.hasLooseBVars || acc.contains S then acc else acc.push S
  | .lam _ t b _ | .forallE _ t b _ => sigsIn b (← sigsIn t acc)
  | .letE _ t v b _ => sigsIn b (← sigsIn v (← sigsIn t acc))
  | .mdata _ b | .proj _ _ b => sigsIn b acc
  | _ => return acc

/-- The signatures to try for `e`: those it mentions, then those of the context. -/
def sigCandidates (e : Expr) : MetaM (Array Expr) := do
  let mut r ← sigsIn (← instantiateMVars e) #[]
  for S in ← sigsOfContext do
    unless r.contains S do r := r.push S
  return r

/-- The signature `S` of which `e` is the word `w S` (`w` a word of one argument), if any: the
word as written, or a term that is the word at one of the signatures tried. -/
def sigOfWord? (w : Lean.Name) (e : Expr) : MetaM (Option Expr) := do
  if e.isAppOfArity w 1 then return some e.appArg!
  for S in ← sigCandidates e do
    if ← isTerm e (return mkApp (mkConst w) S) then return some S
  return none

/-- The signature of a level: `S.level`, or a level that is `S.level` (`Sig.levelOf …`). -/
def sigOfLevel? (L : Expr) : MetaM (Option Expr) :=
  sigOfWord? ``Sig.level L

/-- The signature of a theory: `S.theory`, or a theory that is `S.theory` (`Sig.theoryOf …`). -/
def sigOfTheory? (T : Expr) : MetaM (Option Expr) :=
  sigOfWord? ``Sig.theory T

/-- Whether the knowledge `G` is what is known at the signature `S`. -/
def isKnown (S G : Expr) : MetaM Bool := do
  if G.isAppOfArity ``Sig.known 1 && G.appArg! == S then return true
  isTerm G (return mkApp (mkConst ``Sig.known) S)

/-- The signature and the knowledge of a decoder, `S.level.dec G` or `dec (S.level.interp G)`, with
the path to the knowledge. -/
def sigOfDec? (d : Expr) : MetaM (Option (Expr × Expr × List Nat)) := do
  if let some args ← appUpTo? ``Formula.Level.dec `G d then
    let (some L, some G, some n) := (← argOf? ``Formula.Level.dec `L args, ← argOf? ``Formula.Level.dec `G args,
      ← paramIdx? ``Formula.Level.dec `G) | return none
    let some S ← sigOfLevel? L | return none
    return some (S, G, [n])
  let some args ← appUpTo? ``NoStepIndex.dec `D d | return none
  let (some D, some m) := (← argOf? ``NoStepIndex.dec `D args, ← paramIdx? ``NoStepIndex.dec `D)
    | return none
  let some args ← appUpTo? ``Formula.Level.interp `G D | return none
  let (some L, some G, some n) := (← argOf? ``Formula.Level.interp `L args,
    ← argOf? ``Formula.Level.interp `G args, ← paramIdx? ``Formula.Level.interp `G) | return none
  let some S ← sigOfLevel? L | return none
  return some (S, G, [m, n])

/-- The word `w` of the printed signature `S`: `S.w`, or `Sig.w S` when `S` is not a name. -/
def mkSigWord (S : Term) (w : Lean.Name) : DelabM Term :=
  match S with
  | `($S:ident) => return mkIdent (S.getId ++ w)
  | _ => return Syntax.mkApp (mkIdent (`Sig ++ w)) #[S]

/-- A term found inside the term being printed (a signature), printed at its place. -/
def delabTerm (S : Expr) : DelabM Term :=
  withTheReader SubExpr (fun s => { s with expr := S }) delab

/-- The word `w` of the signature `S` found for the term being printed. -/
def delabSigWord (S : Expr) (w : Lean.Name) : DelabM Term := do
  mkSigWord (← delabTerm S) w

/-! ## The types and the parts of a signature -/

/-- The level of a signature, `Sig.levelOf …` when it is `S.level`: `S.level`. -/
@[scoped delab app.Lantana.Sig.levelOf]
def delabLevelOf : Delab := Code.whenNotation do
  let e ← getExpr
  guard (← appUpTo? ``levelOf `algs e).isSome
  let some S ← sigOfLevel? e | failure
  delabSigWord S `level

/-- The theory of a signature, `Sig.theoryOf …` when it is `S.theory`: `S.theory`. -/
@[scoped delab app.Lantana.Sig.theoryOf]
def delabTheoryOf : Delab := Code.whenNotation do
  let e ← getExpr
  guard (← appUpTo? ``theoryOf `vals e).isSome
  let some S ← sigOfTheory? e | failure
  delabSigWord S `theory

/-- The nodes of a signature, `Sig.nodesOf …` when they are `S.nodes`: `S.nodes`. -/
@[scoped delab app.Lantana.Sig.nodesOf]
def delabNodesOf : Delab := Code.whenNotation do
  let e ← getExpr
  guard (← appUpTo? ``nodesOf `N e).isSome
  let some S ← sigOfWord? ``Sig.nodes e | failure
  delabSigWord S `nodes

/-- The asks of a signature, `Sig.asksOf …` when they are `S.asks`: `S.asks`. -/
@[scoped delab app.Lantana.Sig.asksOf]
def delabAsksOf : Delab := Code.whenNotation do
  let e ← getExpr
  guard (← appUpTo? ``asksOf `Q e).isSome
  let some S ← sigOfWord? ``Sig.asks e | failure
  delabSigWord S `asks

/-- The base of a signature, `Sig.BaseOf …` when it is `S.Base`: `S.Base`. -/
@[scoped delab app.Lantana.Sig.BaseOf]
def delabBaseOf : Delab := Code.whenNotation do
  let e ← getExpr
  guard (← appUpTo? ``BaseOf `Res e).isSome
  let some S ← sigOfWord? ``Sig.Base e | failure
  delabSigWord S `Base

/-- The ghost constructor of a signature, `Sig.GFOf …` when it is `S.GF`, and at a carrier:
`S.GF`, `S.GF X`. -/
@[scoped delab app.Lantana.Sig.GFOf]
def delabGFOf : Delab := Code.whenNotation do
  let e ← getExpr
  if (← appUpTo? ``GFOf `F e).isSome then
    let some S ← sigOfWord? ``Sig.GF e | failure
    return ← delabSigWord S `GF
  guard (e.isAppOf ``GFOf && (← appUpTo? ``GFOf `F e.appFn!).isSome)
  let some S ← sigOfWord? ``Sig.GF e.appFn! | failure
  let F ← withAppFn (delabSigWord S `GF)
  return Syntax.mkApp F #[← withAppArg delab]

/-- The propositions of a signature, `iProp B GF` or `IProp I B GF` when it is `S.iProp`:
`S.iProp`. -/
def delabIPropWord (arity : Nat) : Delab := Code.whenNotation do
  let e ← getExpr
  guard (e.getAppNumArgs == arity)
  let some S ← sigOfWord? ``Sig.iProp e | failure
  delabSigWord S `iProp

/-- `Lantana.iProp B GF` (four arguments) when it is `S.iProp`: `S.iProp`. -/
@[scoped delab app.Lantana.iProp]
def delabLantanaIProp : Delab := delabIPropWord 4

/-- `NoStepIndex.IProp I B GF` (six arguments) when it is `S.iProp`: `S.iProp`. -/
@[scoped delab app.NoStepIndex.IProp]
def delabIProp : Delab := delabIPropWord 6

/-- A word of the level of a signature, the constant `c` applied up to its level `x`: the word `w`
of the signature. -/
def delabLevelWord (c x w : Lean.Name) : Delab := Code.whenNotation do
  let e ← getExpr
  let some args ← appUpTo? c x e | failure
  let some L ← argOf? c x args | failure
  let some S ← sigOfLevel? L | failure
  delabSigWord S w

/-- The codes of the level of a signature, `Code S.level`: `S.Code`. -/
@[scoped delab app.NoStepIndex.Formula.Code]
def delabCode : Delab := delabLevelWord ``Formula.Code `L `Code

/-- The knowledges of the level of a signature, `S.level.Know`: `S.Know`. -/
@[scoped delab app.NoStepIndex.Formula.Level.Know]
def delabKnow : Delab := delabLevelWord ``Formula.Level.Know `L `Know

/-- The claims of the level of a signature, `S.level.Claim`: `S.Claim`. -/
@[scoped delab app.NoStepIndex.Formula.Level.Claim]
def delabClaimType : Delab := delabLevelWord ``Formula.Level.Claim `x `Claim

/-- The bound of the level of a signature, `S.level.bound`: `S.bound`. -/
@[scoped delab app.NoStepIndex.Formula.Level.bound]
def delabLevelBound : Delab := delabLevelWord ``Formula.Level.bound `x `bound

/-- The bound of a signature unfolded, `.rank (Rank.succ S.rank)` when it is `S.bound`:
`S.bound`. -/
@[scoped delab app.NoStepIndex.Bound.rank]
def delabBoundRank : Delab := Code.whenNotation do
  let e ← getExpr
  guard (← appUpTo? ``Bound.rank `b e).isSome
  for S in ← sigCandidates e do
    if ← isTerm e (return mkApp (mkConst ``Sig.bound) S) then
      return ← delabSigWord S `bound
  failure

/-- What is known at the theory of a signature, `Theory.known T` when `T` is `S.theory`:
`S.known`. -/
@[scoped delab app.NoStepIndex.Formula.Theory.known]
def delabTheoryKnown : Delab := Code.whenNotation do
  let e ← getExpr
  let some args ← appUpTo? ``Theory.known `T e | failure
  let some T ← argOf? ``Theory.known `T args | failure
  let some S ← sigOfTheory? T | failure
  delabSigWord S `known

end

end Sig
end Lantana

end
