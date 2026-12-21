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
| the updates and the model updates, with wands | `S.fupdAt`, `fupd S.bound (S.level.dec G)` |
| `LWP e @ G ; i ; E {{ Φ }}`, `LWP[r, g] …` | `S.lwpAt`, `S.level.glwpAt`, `glwp S.bound …` |
| `inv N p` | `S.inv`, `Code.handle p (nclose N)`, `Code.inv p (nclose N)` |
| `known(c)`, `known[G](…)`, the stored updates | `Theory.known S.theory`, `Claim.inject …` |
| `P ⊨ₜ[s][G] T` | `S.guarAt`, `S.level.guarAt`, `guarAt …` |
| `alwaysI s N p`, `Obl.inv N k p q`, … | `S.level.alwaysI …`, `Code.ofHasCode (S.alwaysI …)` |
| `code(∃ (x : τ) (y : σ), p)` | `Code.existsData fun x => Code.existsData fun y => p` |

The binders of codes over data keep their types: an unused binder over `Nat`, `Layer` or `Fuel`
reads back at another type without them.

## Main statements
`sigOfLevel?`, `sigOfTheory?`, `sigOfDec?`, `isKnown`, the delaborators of the updates, of the
judgment, of `inv`, of the claims, of the guarantee and of the temporal formulas -/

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
    let (some L, some G, some n) := (← argOf? ``Formula.Level.dec `L args,
      ← argOf? ``Formula.Level.dec `G args, ← paramIdx? ``Formula.Level.dec `G) | return none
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

/-! ## The parts that the notation leaves out -/

/-- The knowledge `G` at the path `path` printed, or `none` when it is what is known at `S`. -/
def delabKnowAt? (S G : Expr) (path : List Nat) : DelabM (Option Term) := do
  if ← isKnown S G then return none
  return some (← withPath delab path)

/-! ## Updates -/

/-- The masked update (`model` false) or the model update (`model` true) from its parts, at what
is known when `G?` is `none`. -/
def mkUpdate (model : Bool) (G? : Option Term) (sameMask : Bool) (E₁ E₂ P : Term) :
    DelabM Term := do
  let P ← unpackIprop P
  match model, G?, sameMask with
  | false, none, true => `(iprop(|={$E₁}=> $P))
  | false, none, false => `(iprop(|={$E₁,$E₂}=> $P))
  | false, some G, true => `(iprop(|={$E₁}=>[$G] $P))
  | false, some G, false => `(iprop(|={$E₁,$E₂}=>[$G] $P))
  | true, none, true => `(iprop(|={$E₁}=>m $P))
  | true, none, false => `(iprop(|={$E₁,$E₂}=>m $P))
  | true, some G, true => `(iprop(|={$E₁}=>m[$G] $P))
  | true, some G, false => `(iprop(|={$E₁,$E₂}=>m[$G] $P))

/-- An update whose masks and proposition are the arguments `k`, `k + 1`, `k + 2` of the term
being printed, at the knowledge `G?`. -/
def delabUpdateArgs (model : Bool) (G? : Option Term) (k : Nat) : Delab := do
  let a := (← getExpr).getAppArgs
  mkUpdate model G? (a[k]! == a[k + 1]!) (← withNaryArg k delab) (← withNaryArg (k + 1) delab)
    (← withNaryArg (k + 2) delab)

/-- An update at the signature `S` and the knowledge `G`, at the path `path`, whose masks and
proposition are the arguments `k`, `k + 1`, `k + 2`, when the term being printed is the word
`w S G E₁ E₂ P` (`Sig.fupdAt` or `Sig.mupdAt`). -/
def delabUpdateWord (model : Bool) (w : Lean.Name) (S G : Expr) (path : List Nat) (k : Nat) :
    Delab := do
  let e ← getExpr
  let a := e.getAppArgs
  guard (← isTerm e (return mkAppN (mkConst w) #[S, G, a[k]!, a[k + 1]!, a[k + 2]!]))
  delabUpdateArgs model (← delabKnowAt? S G path) k

/-- The word `S.fupd E₁ E₂ P`: `|={E₁,E₂}=> P`. -/
@[scoped delab app.Lantana.Sig.fupd]
def delabSigFupd : Delab := Code.whenNotation do
  guard ((← getExpr).getAppNumArgs == 4)
  delabUpdateArgs false none 1

/-- The word `S.mupd E₁ E₂ P`: `|={E₁,E₂}=>m P`. -/
@[scoped delab app.Lantana.Sig.mupd]
def delabSigMupd : Delab := Code.whenNotation do
  guard ((← getExpr).getAppNumArgs == 4)
  delabUpdateArgs true none 1

/-- The word `S.fupdAt G E₁ E₂ P`: `|={E₁,E₂}=>[G] P`, `|={E₁,E₂}=> P` at what is known. -/
@[scoped delab app.Lantana.Sig.fupdAt]
def delabSigFupdAt : Delab := Code.whenNotation do
  let e ← getExpr
  guard (e.getAppNumArgs == 5)
  delabUpdateArgs false (← delabKnowAt? (e.getArg! 0) (e.getArg! 1) [1]) 2

/-- The word `S.mupdAt G E₁ E₂ P`: `|={E₁,E₂}=>m[G] P`, `|={E₁,E₂}=>m P` at what is known. -/
@[scoped delab app.Lantana.Sig.mupdAt]
def delabSigMupdAt : Delab := Code.whenNotation do
  let e ← getExpr
  guard (e.getAppNumArgs == 5)
  delabUpdateArgs true (← delabKnowAt? (e.getArg! 0) (e.getArg! 1) [1]) 2

/-- The level's update `c` (`Level.fupdAt` or `Level.mupdAt`) at the level of a signature, when it
is the word `w` of the signature. -/
def delabLevelUpdate (model : Bool) (c w : Lean.Name) : Delab := Code.whenNotation do
  let e ← getExpr
  let some a ← appUpTo? c `P e | failure
  let (some l, some g) := (← paramIdx? c `L, ← paramIdx? c `G) | failure
  let some S ← sigOfLevel? a[l]! | failure
  delabUpdateWord model w S a[g]! [g] (g + 1)

/-- `L.fupdAt G E₁ E₂ P` at the level of a signature: as the word `S.fupdAt`. -/
@[scoped delab app.NoStepIndex.Formula.Level.fupdAt]
def delabLevelFupdAt : Delab := delabLevelUpdate false ``Formula.Level.fupdAt ``Sig.fupdAt

/-- `L.mupdAt G E₁ E₂ P` at the level of a signature: as the word `S.mupdAt`. -/
@[scoped delab app.NoStepIndex.Formula.Level.mupdAt]
def delabLevelMupdAt : Delab := delabLevelUpdate true ``Formula.Level.mupdAt ``Sig.mupdAt

/-- The model's update `c` (`fupd` or `mupd`) under a bound and at a decoder, when it is the word
`w` of a signature. -/
def delabModelUpdate (model : Bool) (c w : Lean.Name) : Delab := Code.whenNotation do
  let e ← getExpr
  let some a ← appUpTo? c `P e | failure
  let some d ← paramIdx? c `d | failure
  let some (S, G, path) ← sigOfDec? a[d]! | failure
  delabUpdateWord model w S G (d :: path) (d + 1)

/-- `fupd β d E₁ E₂ P` under the bound and at a decoder of a signature: as the word `S.fupdAt`. -/
@[scoped delab app.NoStepIndex.fupd]
def delabFupd : Delab := delabModelUpdate false ``NoStepIndex.fupd ``Sig.fupdAt

/-- `mupd β d E₁ E₂ P` under the bound and at a decoder of a signature: as the word `S.mupdAt`. -/
@[scoped delab app.Lantana.mupd]
def delabMupd : Delab := delabModelUpdate true ``Lantana.mupd ``Sig.mupdAt

/-- The wand to an update at a knowledge or to a model update, `P -∗ |={E₁,E₂}=>[G] Q`:
`P ={E₁,E₂}=∗[G] Q`, as Iris-Lean prints the wand to the update at what is known. -/
@[scoped delab app.Iris.BI.BIBase.wand]
def delabWandUpdate : Delab := Code.whenNotation do
  guard ((← getExpr).getAppNumArgs == 4)
  let Q ← withNaryArg 3 delab
  let P ← unpackIprop (← withNaryArg 2 delab)
  match Q with
  | `(iprop(|={$E₁,$E₂}=>[$G] $Q)) => `(iprop($P ={$E₁,$E₂}=∗[$G] $Q))
  | `(iprop(|={$E}=>[$G] $Q)) => `(iprop($P ={$E}=∗[$G] $Q))
  | `(iprop(|={$E₁,$E₂}=>m $Q)) => `(iprop($P ={$E₁,$E₂}=∗m $Q))
  | `(iprop(|={$E}=>m $Q)) => `(iprop($P ={$E}=∗m $Q))
  | `(iprop(|={$E₁,$E₂}=>m[$G] $Q)) => `(iprop($P ={$E₁,$E₂}=∗m[$G] $Q))
  | `(iprop(|={$E}=>m[$G] $Q)) => `(iprop($P ={$E}=∗m[$G] $Q))
  | _ => failure

/-! ## The judgment -/

/-- The inner postcondition of Iris-Lean's syntax from a printed function `fun v => Q`. -/
def postInner (Φ : Term) : DelabM (TSyntax `wpPostcondInner) := do
  match Φ with
  | `(fun $v:ident => $Q) => `(wpPostcondInner| $v:ident, $(← unpackIprop Q))
  | `(fun ($v:ident : $_) => $Q) => `(wpPostcondInner| $v:ident, $(← unpackIprop Q))
  | _ => `(wpPostcondInner| $Φ:term)

/-- The judgment from its parts: at what is known when `G?` is `none`, where the mask is left out
when `full`; with the hypotheses `rg?` when they are not `⊥ ⊥`. -/
def mkLwp (rg? : Option (Term × Term)) (G? : Option Term) (i E : Term) (full : Bool)
    (e Φ : Term) : DelabM Term := do
  let x ← match G? with
    | some G => `(lwpExpr| $e @ $G ; $i ; $E)
    | none => if full then `(lwpExpr| $e @ $i) else `(lwpExpr| $e @ $i ; $E)
  let post ← `(wpPostcond| {{ $(← postInner Φ) }})
  match rg? with
  | some (r, g) => `(LWP[$r, $g] $x:lwpExpr $post:wpPostcond)
  | none => `(LWP $x:lwpExpr $post:wpPostcond)

/-- The judgment whose thread, mask, expression and postcondition are the arguments `k` to
`k + 3` of the term being printed, at the knowledge `G?` and with the hypotheses `rg?`. -/
def delabLwpArgs (rg? : Option (Term × Term)) (G? : Option Term) (k : Nat) : Delab := do
  let full ← if G?.isSome then pure false else isFullMask ((← getExpr).getArg! (k + 1))
  mkLwp rg? G? (← withNaryArg k delab) (← withNaryArg (k + 1) delab) full
    (← withNaryArg (k + 2) delab) (← withNaryArg (k + 3) delab)

/-- The judgment at the signature `S`, whose thread, mask, expression and postcondition are the
arguments `k` to `k + 3` of the term being printed, in the first form of `LWP` that it is: the one
at what is known, the one at the knowledge `G` (at the path `path`), or, when the hypotheses are
the arguments `r?` and `r? + 1`, the one with them. -/
def delabLwpAt (S G : Expr) (path : List Nat) (r? : Option Nat) (k : Nat) : Delab := do
  let e ← getExpr
  let a := e.getAppArgs
  let (i, E, x, Φ) := (a[k]!, a[k + 1]!, a[k + 2]!, a[k + 3]!)
  if ← isTerm e (return mkAppN (mkConst ``Sig.lwp) #[S, i, E, x, Φ]) then
    return ← delabLwpArgs none none k
  if ← isTerm e (return mkAppN (mkConst ``Sig.lwpAt) #[S, G, i, E, x, Φ]) then
    return ← delabLwpArgs none (some (← withPath delab path)) k
  let some r := r? | failure
  guard (← isTerm e (return mkAppN (mkConst ``Sig.glwpAt) #[S, G, a[r]!, a[r + 1]!, i, E, x, Φ]))
  delabLwpArgs (some (← withNaryArg r delab, ← withNaryArg (r + 1) delab))
    (← delabKnowAt? S G path) k

/-- The word `S.lwp i E e Φ`: `LWP e @ i ; E {{ Φ }}`. -/
@[scoped delab app.Lantana.Sig.lwp]
def delabSigLwp : Delab := Code.whenNotation do
  guard ((← getExpr).getAppNumArgs == 5)
  delabLwpArgs none none 1

/-- The word `S.lwpAt G i E e Φ`: `LWP e @ G ; i ; E {{ Φ }}`. -/
@[scoped delab app.Lantana.Sig.lwpAt]
def delabSigLwpAt : Delab := Code.whenNotation do
  let e ← getExpr
  guard (e.getAppNumArgs == 6)
  delabLwpAt (e.getArg! 0) (e.getArg! 1) [1] none 2

/-- The word `S.glwpAt G r g i E e Φ`: `LWP[r, g] e @ G ; i ; E {{ Φ }}`. -/
@[scoped delab app.Lantana.Sig.glwpAt]
def delabSigGlwpAt : Delab := Code.whenNotation do
  let e ← getExpr
  guard (e.getAppNumArgs == 8)
  delabLwpAt (e.getArg! 0) (e.getArg! 1) [1] (some 2) 4

/-- The level's judgment `L.glwpAt G J X Y i E e Φ` at the level of a signature, when it is a word
of the signature. -/
@[scoped delab app.NoStepIndex.Formula.Level.glwpAt]
def delabLevelGlwpAt : Delab := Code.whenNotation do
  let c := ``Formula.Level.glwpAt
  let some a ← appUpTo? c `Φ (← getExpr) | failure
  let (some l, some g, some x, some i) :=
    (← paramIdx? c `L, ← paramIdx? c `G, ← paramIdx? c `X, ← paramIdx? c `i) | failure
  let some S ← sigOfLevel? a[l]! | failure
  delabLwpAt S a[g]! [g] (some x) i

/-- The model's judgment `glwp β d J r g i E e Φ` under the bound and at a decoder of a signature,
when it is a word of the signature. -/
@[scoped delab app.Lantana.glwp]
def delabGlwp : Delab := Code.whenNotation do
  let c := ``Lantana.glwp
  let some a ← appUpTo? c `Φ (← getExpr) | failure
  let (some d, some r, some i) := (← paramIdx? c `d, ← paramIdx? c `r, ← paramIdx? c `i)
    | failure
  let some (S, G, path) ← sigOfDec? a[d]! | failure
  delabLwpAt S G (d :: path) (some r) i

/-! ## Invariants -/

/-- The argument of an invariant or of a temporal formula, a code `p`, printed as `P` with
`code(P)` the code. -/
def delabCodeArg : Delab := do
  Code.unpackCode (← delab)

/-- The word `S.inv N p`: `inv N p`. -/
@[scoped delab app.Lantana.Sig.inv]
def delabSigInv : Delab := Code.whenNotation do
  guard ((← getExpr).getAppNumArgs == 3)
  `(inv $(← withNaryArg 1 delab) $(← withNaryArg 2 delabCodeArg))

/-- The namespace `N` of a set of names `↑N`. -/
def namespaceOf? (E : Expr) : Option Expr :=
  if E.isAppOfArity ``NoStepIndex.nclose 1 then some E.appArg! else none

/-- The handle of the invariant of a code at a signature, `Code.handle p ↑N`, when it is the word
`S.inv N p`: `inv N p`. -/
@[scoped delab app.NoStepIndex.Formula.Code.handle]
def delabHandle : Delab := Code.whenNotation do
  let c := ``Formula.Code.handle
  let e ← getExpr
  let some a ← appUpTo? c `N e | failure
  let (some l, some p, some n) := (← paramIdx? c `L, ← paramIdx? c `p, ← paramIdx? c `N)
    | failure
  let some N := namespaceOf? a[n]! | failure
  let some S ← sigOfLevel? a[l]! | failure
  guard (← isTerm e (return mkAppN (mkConst ``Sig.inv) #[S, N, a[p]!]))
  `(inv $(← withNaryArg n (withNaryArg 0 delab)) $(← withNaryArg p delabCodeArg))

/-- The code of the invariant of a code at a signature, `Code.inv p ↑N`, when it is the code that
`inv N p` elaborates to at the codes of the signature: `inv N p`. -/
@[scoped delab app.NoStepIndex.Formula.Code.inv]
def delabCodeInv : Delab := Code.whenNotation do
  let c := ``Formula.Code.inv
  let e ← getExpr
  let some a ← appUpTo? c `N e | failure
  let (some l, some p, some n) := (← paramIdx? c `L, ← paramIdx? c `p, ← paramIdx? c `N)
    | failure
  guard (namespaceOf? a[n]!).isSome
  guard (← sigOfLevel? a[l]!).isSome
  guard (← isTerm e (mkAppM c #[a[p]!, a[n]!]))
  `(inv $(← withNaryArg n (withNaryArg 0 delab)) $(← withNaryArg p delabCodeArg))

/-! ## Claims -/

/-- The postcondition of a triple claim, `fun v => q` with `q` a code: `v, q`, with `q` printed in
the form of `code(…)`. -/
def delabClaimPost : DelabM (TSyntax `wpPostcondInner) := do
  if (← getExpr).isLambda then
    withBindingBodyUnusedName fun v => do
      `(wpPostcondInner| $(⟨v⟩):ident, $(← unpackIprop (← delabCodeArg)))
  else `(wpPostcondInner| $(← delab):term)

/-- The triple claims of `S.knownTriple G E e p q` or `S.knownTripleCode E e p q`, whose mask is
the argument `k`: `l{{ p }} e @ i ; E l{{ v, q }}`, the thread `i` the binder of `p` and of `q`. -/
def delabTripleClaim (k : Nat) : Delab := do
  let a := (← getExpr).getAppArgs
  let (E, p, q) := (a[k]!, a[k + 2]!, a[k + 3]!)
  guard (p.isLambda && q.isLambda)
  let n ← getUnusedName p.bindingName! (mkApp p.bindingBody! q.bindingBody!)
  let i := mkIdent n
  let pre ← withNaryArg (k + 2) (withBindingBody n delabCodeArg)
  let post ← withNaryArg (k + 3) (withBindingBody n delabClaimPost)
  let ex ← withNaryArg (k + 1) delab
  let x ← if ← isFullMask E then `(lwpExpr| $ex @ $i)
    else `(lwpExpr| $ex @ $i ; $(← withNaryArg k delab))
  `(l{{ $(← unpackIprop pre) }} $x:lwpExpr l{{ $post:wpPostcondInner }})

/-- A claim of a signature in the notation of `known(…)`: the stored update
`S.storedUpdateClaim E₁ E₂ p`, or a claim that is one, as `|={E₁,E₂}=> p`; any other claim as
itself. -/
def delabClaim : Delab := do
  let c ← getExpr
  let upd (k : Nat) : DelabM Term := do
    let E₁ ← withNaryArg k delab
    let p ← unpackIprop (← withNaryArg (k + 2) delabCodeArg)
    if c.getArg! k == c.getArg! (k + 1) then `(|={$E₁}=> $p)
    else `(|={$E₁,$(← withNaryArg (k + 1) delab)}=> $p)
  if c.isAppOfArity ``Sig.storedUpdateClaim 4 then
    return ← upd 1
  let w := ``Formula.Code.storedUpdateClaim
  if c.isAppOfArity ``Claim.inject 6 then
    let u := c.getArg! 5
    let k? ← paramIdx? w `E₁
    if let (some a, some k) := (← appUpTo? w `p u, k?) then
      for S in ← sigCandidates c do
        let word := mkAppN (mkConst ``Sig.storedUpdateClaim) #[S, a[k]!, a[k + 1]!, a[k + 2]!]
        if ← isTerm c (return word) then
          return ← withNaryArg 5 (upd k)
  delab

/-- What is known of a claim at a signature, `S.known c`: `known(c)`. -/
@[scoped delab app.Lantana.Sig.known]
def delabKnown : Delab := Code.whenNotation do
  guard ((← getExpr).getAppNumArgs == 2)
  `(known($(← withNaryArg 1 delabClaim)))

/-- What a theory knows of a claim, `Theory.known T c` with `T` the theory of a signature:
`known(c)`. -/
@[scoped delab app.NoStepIndex.Formula.Theory.known]
def delabTheoryKnownClaim : Delab := Code.whenNotation do
  let c := ``Formula.Theory.known
  let e ← getExpr
  let some t ← paramIdx? c `T | failure
  guard (e.isAppOf c && e.getAppNumArgs == t + 2)
  let some S ← sigOfTheory? (e.getArg! t) | failure
  guard (← isTerm e (return mkApp2 (mkConst ``Sig.known) S (e.getArg! (t + 1))))
  `(known($(← withNaryArg (t + 1) delabClaim)))

/-- The code of a claim at a signature, `Code.ofClaim c`: `known(c)`. -/
@[scoped delab app.NoStepIndex.Formula.Code.ofClaim]
def delabOfClaim : Delab := Code.whenNotation do
  let c := ``Formula.Code.ofClaim
  let e ← getExpr
  let some a ← appUpTo? c `c e | failure
  let (some l, some k) := (← paramIdx? c `L, ← paramIdx? c `c) | failure
  guard (← sigOfLevel? a[l]!).isSome
  guard (← isTerm e (mkAppM c #[a[k]!]))
  `(known($(← withNaryArg k delabClaim)))

/-- What a knowledge `G : S.Know`, a variable, holds of a claim: `known[G](c)`. -/
@[scoped delab app]
def delabKnowAt : Delab := Code.whenNotation do
  let e ← getExpr
  guard (e.getAppNumArgs == 1 && e.getAppFn.isFVar)
  let ty ← instantiateMVars (← inferType e.getAppFn)
  guard (ty.isAppOf ``Sig.Know || ty.isAppOf ``Formula.Level.Know)
  guard (← sigOfWord? ``Sig.Know ty).isSome
  `(known[$(← withAppFn delab)]($(← withAppArg delabClaim)))

/-- What is known of the triple claims of an expression, `S.knownTriple G E e p q`:
`known(l{{ p }} e @ i ; E l{{ v, q }})`, `known[G](…)` at a knowledge `G`. -/
@[scoped delab app.Lantana.Sig.knownTriple]
def delabKnownTriple : Delab := Code.whenNotation do
  let e ← getExpr
  guard (e.getAppNumArgs == 6)
  let t ← delabTripleClaim 2
  match ← delabKnowAt? (e.getArg! 0) (e.getArg! 1) [1] with
  | none => `(known($t))
  | some G => `(known[$G]($t))

/-- The code of the triple claims of an expression, `S.knownTripleCode E e p q`:
`known(l{{ p }} e @ i ; E l{{ v, q }})`. -/
@[scoped delab app.Lantana.Sig.knownTripleCode]
def delabKnownTripleCode : Delab := Code.whenNotation do
  guard ((← getExpr).getAppNumArgs == 5)
  `(known($(← delabTripleClaim 1)))

/-! ## The guarantee -/

/-- The guarantee from its parts, at what is known when `G?` is `none`. -/
def mkGuar (G? : Option Term) (s P T : Term) : DelabM Term := do
  let P ← unpackIprop P
  match G? with
  | none => `($P ⊨ₜ[$s] $T)
  | some G => `($P ⊨ₜ[$s][$G] $T)

/-- The guarantee whose level, proposition and trace property are the arguments `k` to `k + 2` of
the term being printed, at the knowledge `G?`. -/
def delabGuarArgs (G? : Option Term) (k : Nat) : Delab := do
  mkGuar G? (← withNaryArg k delab) (← withNaryArg (k + 1) delab) (← withNaryArg (k + 2) delab)

/-- The guarantee at the signature `S` whose level, proposition and trace property are the
arguments `k` to `k + 2`, at what is known or at the knowledge `G` (at the path `path`), when it is
the word `S.guar` or `S.guarAt`. -/
def delabGuarAt (S G : Expr) (path : List Nat) (k : Nat) : Delab := do
  let e ← getExpr
  let a := e.getAppArgs
  if ← isTerm e (return mkAppN (mkConst ``Sig.guar) #[S, a[k]!, a[k + 1]!, a[k + 2]!]) then
    return ← delabGuarArgs none k
  guard (← isTerm e (return mkAppN (mkConst ``Sig.guarAt) #[S, G, a[k]!, a[k + 1]!, a[k + 2]!]))
  delabGuarArgs (some (← withPath delab path)) k

/-- The word `S.guar s P T`: `P ⊨ₜ[s] T`. -/
@[scoped delab app.Lantana.Sig.guar]
def delabSigGuar : Delab := Code.whenNotation do
  guard ((← getExpr).getAppNumArgs == 4)
  delabGuarArgs none 1

/-- The word `S.guarAt G s P T`: `P ⊨ₜ[s][G] T`, `P ⊨ₜ[s] T` at what is known. -/
@[scoped delab app.Lantana.Sig.guarAt]
def delabSigGuarAt : Delab := Code.whenNotation do
  let e ← getExpr
  guard (e.getAppNumArgs == 5)
  delabGuarArgs (← delabKnowAt? (e.getArg! 0) (e.getArg! 1) [1]) 2

/-- The level's guarantee `L.guarAt G s P T` at the level of a signature, when it is a word of the
signature. -/
@[scoped delab app.NoStepIndex.Formula.Level.guarAt]
def delabLevelGuarAt : Delab := Code.whenNotation do
  let c := ``Formula.Level.guarAt
  let some a ← appUpTo? c `T (← getExpr) | failure
  let (some l, some g) := (← paramIdx? c `L, ← paramIdx? c `G) | failure
  let some S ← sigOfLevel? a[l]! | failure
  delabGuarAt S a[g]! [g] (g + 1)

/-- The model's guarantee `guarAt β d s P T` under the bound and at a decoder of a signature, when
it is a word of the signature. -/
@[scoped delab app.Lantana.guarAt]
def delabGuar : Delab := Code.whenNotation do
  let c := ``Lantana.guarAt
  let e ← getExpr
  let some d ← paramIdx? c `d | failure
  guard (e.isAppOf c && e.getAppNumArgs == d + 4)
  let some (S, G, path) ← sigOfDec? (e.getArg! d) | failure
  delabGuarAt S G (d :: path) (d + 1)

/-! ## Temporal formulas -/

/-- The temporal formula `w` of a signature (`Sig.alwaysI`, …) in its form, its arguments printed
by `get` from their names, the codes in the form of `code(…)`. -/
def mkTemporal (w : Lean.Name) (get : Lean.Name → Delab → Delab) : Delab := do
  let t (x : Lean.Name) := get x delab
  let p (x : Lean.Name) := get x delabCodeArg
  if w == ``Sig.alwaysI then `(alwaysI $(← t `s) $(← t `N) $(← p `p))
  else if w == ``Sig.alwaysIAs then `(alwaysIAs $(← t `s) $(← t `N) $(← p `p) $(← t `T))
  else if w == ``Sig.untilI then
    `(untilI $(← t `s) $(← t `N) $(← t `k) $(← t `q) $(← p `p) $(← p `p'))
  else if w == ``Sig.untilIPers then
    `(untilIPers $(← t `s) $(← t `N) $(← t `k) $(← p `p) $(← p `p'))
  else if w == ``Sig.finallyI then
    `(finallyI $(← t `s) $(← t `N) $(← t `k) $(← t `q) $(← p `p'))
  else if w == ``Sig.oblInv then `(Obl.inv $(← t `N) $(← t `k) $(← p `p) $(← p `p'))
  else failure

/-- The temporal word `w` of a signature: its form. -/
def delabTemporalWord (w : Lean.Name) : Delab := Code.whenNotation do
  guard ((← getExpr).isAppOfArity w (← paramNames w).size)
  mkTemporal w (withParam w)

/-- `S.alwaysI s N p`: `alwaysI s N p`. -/
@[scoped delab app.Lantana.Sig.alwaysI]
def delabSigAlwaysI : Delab := delabTemporalWord ``Sig.alwaysI

/-- `S.alwaysIAs s N p T`: `alwaysIAs s N p T`. -/
@[scoped delab app.Lantana.Sig.alwaysIAs]
def delabSigAlwaysIAs : Delab := delabTemporalWord ``Sig.alwaysIAs

/-- `S.untilI s N k q p p'`: `untilI s N k q p p'`. -/
@[scoped delab app.Lantana.Sig.untilI]
def delabSigUntilI : Delab := delabTemporalWord ``Sig.untilI

/-- `S.untilIPers s N k p p'`: `untilIPers s N k p p'`. -/
@[scoped delab app.Lantana.Sig.untilIPers]
def delabSigUntilIPers : Delab := delabTemporalWord ``Sig.untilIPers

/-- `S.finallyI s N k q p'`: `finallyI s N k q p'`. -/
@[scoped delab app.Lantana.Sig.finallyI]
def delabSigFinallyI : Delab := delabTemporalWord ``Sig.finallyI

/-- `S.oblInv N k p p'`: `Obl.inv N k p p'`. -/
@[scoped delab app.Lantana.Sig.oblInv]
def delabSigOblInv : Delab := delabTemporalWord ``Sig.oblInv

/-- The level's temporal formula `c` at the level of a signature, when it is the word `w` of the
signature: its form. -/
def delabLevelTemporal (c w : Lean.Name) : Delab := Code.whenNotation do
  let e ← getExpr
  let xs := (← paramNames w).extract 1
  let some a ← appUpTo? c xs.back! e | failure
  let some L ← argOf? c `L a | failure
  let some S ← sigOfLevel? L | failure
  let args ← xs.mapM fun x => do
    let some v ← argOf? c x a | failure
    return v
  guard (← isTerm e (return mkAppN (mkConst w) (#[S] ++ args)))
  mkTemporal w (withParam c)

/-- `L.alwaysI s N p` at the level of a signature: `alwaysI s N p`. -/
@[scoped delab app.NoStepIndex.Formula.Level.alwaysI]
def delabLevelAlwaysI : Delab := delabLevelTemporal ``Formula.Level.alwaysI ``Sig.alwaysI

/-- `L.alwaysIAs s N p T` at the level of a signature: `alwaysIAs s N p T`. -/
@[scoped delab app.NoStepIndex.Formula.Level.alwaysIAs]
def delabLevelAlwaysIAs : Delab := delabLevelTemporal ``Formula.Level.alwaysIAs ``Sig.alwaysIAs

/-- `L.untilI s N k q p p'` at the level of a signature: `untilI s N k q p p'`. -/
@[scoped delab app.NoStepIndex.Formula.Level.untilI]
def delabLevelUntilI : Delab := delabLevelTemporal ``Formula.Level.untilI ``Sig.untilI

/-- `L.untilIPers s N k p p'` at the level of a signature: `untilIPers s N k p p'`. -/
@[scoped delab app.NoStepIndex.Formula.Level.untilIPers]
def delabLevelUntilIPers : Delab :=
  delabLevelTemporal ``Formula.Level.untilIPers ``Sig.untilIPers

/-- `L.finallyI s N k q p'` at the level of a signature: `finallyI s N k q p'`. -/
@[scoped delab app.NoStepIndex.Formula.Level.finallyI]
def delabLevelFinallyI : Delab := delabLevelTemporal ``Formula.Level.finallyI ``Sig.finallyI

/-- `L.oblInv N k p p'` at the level of a signature: `Obl.inv N k p p'`. -/
@[scoped delab app.NoStepIndex.Formula.Level.oblInv]
def delabLevelOblInv : Delab := delabLevelTemporal ``Formula.Level.oblInv ``Sig.oblInv

/-- Whether instance search finds a rank of the proposition `P` in the bound of the level `L`:
then `code(…)` takes the native code of `P` (`Formula.Code.elabPropLeaf`). -/
def rankInBound (L P : Expr) : MetaM Bool := withNewMCtxDepth do
  let (us, a) ← Code.levelType L
  let s ← mkFreshExprMVar a[0]!
  let hasRank := mkAppN (.const ``HasRank us) #[a[0]!, a[1]!, a[4]!, a[5]!, a[6]!, a[7]!, P, s]
  let .some _ ← trySynthInstance hasRank | return false
  let bound := mkAppN (.const ``Formula.Level.bound us) (a.push L)
  let rankIn := mkAppN (.const ``RankIn [us[0]!]) #[a[0]!, a[1]!, ← instantiateMVars s, bound]
  return (← trySynthInstance rankIn) matches .some _

/-- The code of the proposition `P` at the level `L` by its instance of `HasCode`, the one
instance search finds. -/
def ofHasCode (L P : Expr) : MetaM Expr := do
  let (us, a) ← Code.levelType L
  let h ← synthInstance (mkAppN (.const ``HasCode us) (a ++ #[L, P]))
  return mkAppN (.const ``Code.ofHasCode us) (a ++ #[L, P, h])

/-- The code of a temporal formula at the codes of a signature, `Code.ofHasCode P h`, when it is
the code that its form elaborates to there (`Formula.Code.elabPropLeaf`): no rank of `P` in the
bound, and `h` the instance found: the form. -/
@[scoped delab app.NoStepIndex.Formula.Code.ofHasCode]
def delabOfHasCode : Delab := Code.whenNotation do
  let c := ``Formula.Code.ofHasCode
  let e ← getExpr
  let some a ← appUpTo? c `h e | failure
  let (some l, some p) := (← paramIdx? c `L, ← paramIdx? c `P) | failure
  let (L, P) := (a[l]!, a[p]!)
  guard (← sigOfLevel? L).isSome
  guard !(← rankInBound L P)
  guard (← isTerm e (ofHasCode L P))
  let t ← withNaryArg p delab
  let forms := #[``alwaysIForm, ``alwaysIAsForm, ``untilIForm, ``untilIPersForm, ``finallyIForm,
    ``oblInvForm]
  guard (forms.contains t.raw.getKind)
  return t

/-! ## Binders of codes over data -/

/-- The quantifiers over data `c` (`Code.existsData` or `Code.forallData`) from the one being
printed down: their variables with their types, and the body in the form of `code(…)`. -/
partial def delabDataBinders (c : Lean.Name) : DelabM (Array (Ident × Term) × Term) := do
  let some a ← appUpTo? c `p (← getExpr) | failure
  let some k ← paramIdx? c `p | failure
  guard a[k]!.isLambda
  withNaryArg k do
    let τ ← withBindingDomain delab
    withBindingBodyUnusedName fun x => do
      let x : Ident := ⟨x⟩
      if let some a ← appUpTo? c `p (← getExpr) then
        if a[k]!.isLambda then
          let (bs, p) ← delabDataBinders c
          return (#[(x, τ)] ++ bs, p)
      return (#[(x, τ)], ← unpackIprop (← delabCodeArg))

/-- `Code.existsData fun x => p`: `code(∃ x : τ, p)`, the type always shown, nested ones in one
binder list. -/
@[scoped delab app.NoStepIndex.Formula.Code.existsData]
def delabExistsData : Delab := Code.whenNotation do
  let (bs, p) ← delabDataBinders ``Formula.Code.existsData
  if h : bs.size = 1 then
    let (x, τ) := bs[0]
    `(code(∃ $x:ident : $τ, $p))
  else
    let bs ← bs.mapM fun (x, τ) => `(bracketedExplicitBinders| ($x:ident : $τ))
    `(code(∃ $bs:bracketedExplicitBinders*, $p))

/-- `Code.forallData fun x => p`: `code(∀ x : τ, p)`, the type always shown, nested ones in one
binder list. -/
@[scoped delab app.NoStepIndex.Formula.Code.forallData]
def delabForallData : Delab := Code.whenNotation do
  let (bs, p) ← delabDataBinders ``Formula.Code.forallData
  if h : bs.size = 1 then
    let (x, τ) := bs[0]
    `(code(∀ $x:ident : $τ, $p))
  else
    let bs ← bs.mapM fun (x, τ) => `(bracketedBinder| ($x:ident : $τ))
    `(code(∀ $bs*, $p))

end

end Sig
end Lantana

end
