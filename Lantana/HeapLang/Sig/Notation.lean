/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Sig.Claims
public import Lantana.HeapLang.Sig.Invariants
public import Lantana.HeapLang.Sig.Temporal

/-! # The notation of HeapLang's signature

The forms a user writes for the words of a signature `S : Sig`: the updates, the judgment of a
thread, the triple, the claims a user knows, the invariants and the temporal formulas. A form is
at the signature that unification gives it or, if none, at the one `S : Sig` of the context
(`sig%`). The notation is scoped in `Lantana.HeapLang.Sig`: a user's file opens it once, with
`open scoped Lantana.HeapLang.Sig`. The rule and the tactic of the triple are in
`Lantana/HeapLang/Sig/Triple.lean`.

The expression of a judgment carries its thread: `e @ i` at the mask `⊤`, `e @ i ; E`, and
`e @ G ; i ; E` at the knowledge `G`, with the mask written even when it is `⊤`.

| written | means |
|---|---|
| `\|={E₁,E₂}=> P`, `\|={E₁,E₂}=>[G] P` | `S.fupd E₁ E₂ P`, `S.fupdAt G E₁ E₂ P` |
| `\|={E₁,E₂}=>m P`, `\|={E₁,E₂}=>m[G] P` | `S.mupd E₁ E₂ P`, `S.mupdAt G E₁ E₂ P` |
| `P ={E₁,E₂}=∗ Q`, `P ={E₁,E₂}=∗m[G] Q`, … | `P -∗ S.fupd E₁ E₂ Q`, …; a statement at the top |
| `LWP e @ i ; E {{ v, Q }}` | `S.lwp i E e fun v => Q` |
| `LWP e @ G ; i ; E {{ v, Q }}` | `S.lwpAt G i E e fun v => Q` |
| `LWP[r, g] e @ G ; i ; E {{ v, Q }}` | `S.glwpAt G r g i E e fun v => Q` |
| `l{{ P }} e @ i ; E l{{ x, RET w; Q }}` | the triple, at every `G`, `C` and `r g` |
| `known(l{{ p }} e @ i ; E l{{ v, q }})` | `S.knownTriple S.known E e (fun i => p) …` |
| `known(\|={E₁,E₂}=> p)`, `known(c)` | `S.known (S.storedUpdateClaim E₁ E₂ p)`, `S.known c` |
| `known[G](…)` | the same at `G`: `S.knownTriple G …`, `G c` |
| `inv N p` | `S.inv N p` |
| `alwaysI s N p`, `alwaysIAs s N p T` | `S.alwaysI s N p`, `S.alwaysIAs s N p T` |
| `untilI s N k q p p'` | `S.untilI s N k q p p'` |
| `untilIPers s N k p p'`, `finallyI s N k q p'` | `S.untilIPers s N k p p'`, `S.finallyI …` |
| `Obl.inv N k p p'` | `S.oblInv N k p p'` |
| `P ⊨ₜ[s] T`, `P ⊨ₜ[s][G] T` | `S.guar s P T`, `S.guarAt G s P T` |

A single mask `E` stands for `E, E`. Where a word takes a code, the form reads its argument as
`code(…)`. In a code, `known(…)`, `inv N p` and the temporal forms are codes: the code of the
claim, `Code.inv p ↑N`, and the code of the formula (`HasCode`); `↑P` at an expected code is the
code of the proposition `P`.

| omitted | is |
|---|---|
| the mask | `⊤` |
| the knowledge of `LWP`, of an update and of a guarantee | `S.known` |
| the knowledge of a triple stated at the top | every `G` (`∀ {G}`) |
| the knowledge of a triple in a proposition | not omitted: the form is refused |
| the hypotheses of coinduction of `LWP` | `⊥ ⊥` |

`known(…)` is the code of the claim in a code and the proposition at `S.known` elsewhere;
`known[G](…)` is the proposition at `G`, never a code. In `known(l{{ p }} e @ i ; E l{{ v, q }})`
the thread `i` is a binder, the claim being for every thread, and the knowledge is outside the
claim. There is no call claim, `known(LWP …)`: a claim is a triple, whose precondition pays the
first step.

The triple `l{{ P }} e @ i ; E l{{ x, RET w; Q }}` is the statement
```
∀ {G : S.Know} {r g : LConf S.Base S.GF Exp Val → S.iProp} (C : List ECtxItem),
  ⊢ ∀ Φ, threadExpr i C e ∗ P -∗ (∀ x, threadExpr i C (ofVal w) ∗ Q -∗ Φ w) -∗
    S.glwpAt G r g i E e Φ
```
with the token of the thread absorbed at every context `C`; at `e @ G ; i ; E` it is at the
named `G`, and in a proposition, at a named `G` only, it is
`□ ∀ (C : List ECtxItem) Φ, … -∗ S.lwpAt G i E e Φ`.

## Main statements
`sig%`, `lwpExpr`, `parseLwpArgs`, `elabWord`, the forms above -/

@[expose] public section

namespace Lantana
namespace HeapLang.Sig
open Iris Iris.BI NoStepIndex NoStepIndex.Formula Lantana.HeapLang

/-! ## The signature of a form -/

/-- `sig%`: the signature of a form, assigned by unification, or the one of the context. -/
scoped syntax (name := sigHole) "sig%" : term

/-- `sig_default% m`, run when elaboration ends: the hole `m` is the signature of the context if
nothing assigned it. -/
scoped syntax (name := sigDefault) "sig_default% " ident : term

public meta section
open Lean Elab Term Meta

/-- The variables of the context whose type is `Sig`, up to reducible definitions. -/
def sigsOfContext : MetaM (Array Expr) := do
  let mut r := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if (← whnfR (← instantiateMVars d.type)).isConstOf ``Sig then r := r.push d.toExpr
  return r

/-- The signature of the context, if unification did not assign the hole. -/
@[term_elab sigDefault]
def elabSigDefault : TermElab := fun stx _ => do
  let m : MVarId := ⟨stx[1].getId⟩
  let S ← instantiateMVars (mkMVar m)
  if S.getAppFn.isMVar then
    tryPostpone
    let sigs ← sigsOfContext
    if h : sigs.size = 1 then
      unless ← isDefEq S sigs[0] do
        throwError "the signature of this form is not the one of the context, {sigs[0]}"
    else if sigs.isEmpty then
      throwError "the signature of this form is not determined: write its type, \
        `⊢@\{S.iProp} …` or `(… : S.iProp)`, or a knowledge `G : S.Know`"
    else
      throwError "the signature of this form is not determined, and the context has several: \
        {sigs}; write its type, `⊢@\{S.iProp} …` or `(… : S.iProp)`"
  return Lean.mkConst ``Unit.unit

/-- A signature hole: a natural metavariable of type `Sig`, with the postponed check
`sig_default%`. -/
@[term_elab sigHole]
def elabSigHole : TermElab := fun stx _ => do
  let S ← mkFreshExprMVar (Lean.mkConst ``Sig)
  let check ← mkFreshExprMVar (Lean.mkConst ``Unit) .syntheticOpaque
  let ref ← withRef stx `(sig_default% $(mkIdent S.mvarId!.name))
  registerSyntheticMVar ref check.mvarId! (.postponed (← saveContext))
  return S

/-! ## Codes -/

/-- The level `L` of an expected type `Code L`, up to reducible definitions (`S.Code`). -/
def codeLevel? (ty : Expr) : MetaM (Option Expr) := do
  let ty ← whnfR (← instantiateMVars ty)
  if ty.isAppOf ``Formula.Code then return some ty.appArg! else return none

/-- Whether the expected type is a type of codes; an unknown one waits first, when it can. -/
def codeExpected (ety? : Option Expr) : TermElabM Bool := do
  tryPostponeIfNoneOrMVar ety?
  match ety? with
  | some ety => return (← codeLevel? ety).isSome
  | none => return false

/-- `P` elaborated as a proposition of the level `L`, then its code as a leaf of `code(…)` takes
it (`Formula.Code.elabPropLeaf`). -/
def elabPropCode (P : Syntax) (L : Expr) (ety : Expr) : TermElabM Expr := do
  let e ← withSynthesize (postpone := .partial) <|
    elabTermEnsuringType (← `(iprop($(⟨P⟩)))) (← Formula.Code.propTypeOf L)
  ensureHasType ety (← Formula.Code.elabPropLeaf L e P)

/-- The coercion `↑P` at an expected code: `P` as a proposition of the level of the code, then
its code. At any other expected type, Lean's coercion. -/
@[scoped term_elab coeNotation]
def elabCoeCode : TermElab := fun stx ety? => do
  tryPostponeIfNoneOrMVar ety?
  let some ety := ety? | throwUnsupportedSyntax
  let some L ← codeLevel? ety | throwUnsupportedSyntax
  elabPropCode stx[1] L ety

/-- A proposition written by `mk` at a signature: at an expected code, the code that a leaf of
`code(…)` takes for it, at the signature of the code; elsewhere the proposition at `sig%`. -/
def elabWord (stx : Syntax) (ety? : Option Expr) (mk : Term → TermElabM Term) :
    TermElabM Expr := do
  if ← codeExpected ety? then
    let ety := ety?.get!
    let some L ← codeLevel? ety | throwUnsupportedSyntax
    let S ← mkFreshExprMVar (Lean.mkConst ``Sig)
    unless ← isDefEq ety (mkApp (Lean.mkConst ``Sig.Code) S) do
      throwError "the form is a formula of a signature, and the expected type is a type of codes \
        of no signature:{indentExpr ety}"
    let P ← withSynthesize (postpone := .partial) <|
      elabTermEnsuringType (← mk (← exprToSyntax S)) (mkApp (Lean.mkConst ``Sig.iProp) S)
    return ← ensureHasType ety (← Formula.Code.elabPropLeaf L P stx)
  elabTermEnsuringType (← mk (← `(sig%))) ety?

end

/-! ## Updates -/

/-- The masked update from `E₁` to `E₂` at the knowledge `G`. -/
scoped syntax "|={" term "," term "}=>[" term "] " term : term
/-- The masked update at the mask `E` at the knowledge `G`. -/
scoped syntax "|={" term "}=>[" term "] " term : term
/-- The wand to the masked update from `E₁` to `E₂` at the knowledge `G`. -/
scoped syntax:25 term:26 " ={" term "," term "}=∗[" term "] " term:25 : term
/-- The wand to the masked update at the mask `E` at the knowledge `G`. -/
scoped syntax:25 term:26 " ={" term "}=∗[" term "] " term:25 : term

/-- The model update from `E₁` to `E₂` at what is known. -/
scoped syntax "|={" term "," term "}=>m " term : term
/-- The model update at the mask `E` at what is known. -/
scoped syntax "|={" term "}=>m " term : term
/-- The wand to the model update from `E₁` to `E₂` at what is known. -/
scoped syntax:25 term:26 " ={" term "," term "}=∗m " term:25 : term
/-- The wand to the model update at the mask `E` at what is known. -/
scoped syntax:25 term:26 " ={" term "}=∗m " term:25 : term
/-- The model update from `E₁` to `E₂` at the knowledge `G`. -/
scoped syntax "|={" term "," term "}=>m[" term "] " term : term
/-- The model update at the mask `E` at the knowledge `G`. -/
scoped syntax "|={" term "}=>m[" term "] " term : term
/-- The wand to the model update from `E₁` to `E₂` at the knowledge `G`. -/
scoped syntax:25 term:26 " ={" term "," term "}=∗m[" term "] " term:25 : term
/-- The wand to the model update at the mask `E` at the knowledge `G`. -/
scoped syntax:25 term:26 " ={" term "}=∗m[" term "] " term:25 : term

scoped macro_rules
  | `(iprop(|={$E₁,$E₂}=> $P)) => ``(Sig.fupd sig% $E₁ $E₂ iprop($P))
  | `(iprop(|={$E}=> $P)) => ``(iprop(|={$E,$E}=> $P))
  | `(iprop($P ={$E₁,$E₂}=∗ $Q)) => ``(iprop($P -∗ |={$E₁,$E₂}=> $Q))
  | `(iprop($P ={$E}=∗ $Q)) => ``(iprop($P ={$E,$E}=∗ $Q))
  | `(|={$E₁,$E₂}=> $P) => ``(iprop(|={$E₁,$E₂}=> $P))
  | `(|={$E}=> $P) => ``(iprop(|={$E}=> $P))

scoped macro_rules
  | `(iprop(|={$E₁,$E₂}=>[$G] $P)) => ``(Sig.fupdAt sig% $G $E₁ $E₂ iprop($P))
  | `(iprop(|={$E}=>[$G] $P)) => ``(iprop(|={$E,$E}=>[$G] $P))
  | `(iprop($P ={$E₁,$E₂}=∗[$G] $Q)) => ``(iprop($P -∗ |={$E₁,$E₂}=>[$G] $Q))
  | `(iprop($P ={$E}=∗[$G] $Q)) => ``(iprop($P ={$E,$E}=∗[$G] $Q))
  | `(|={$E₁,$E₂}=>[$G] $P) => ``(iprop(|={$E₁,$E₂}=>[$G] $P))
  | `(|={$E}=>[$G] $P) => ``(iprop(|={$E}=>[$G] $P))
  | `($P ={$E₁,$E₂}=∗[$G] $Q) => ``(⊢ $P ={$E₁,$E₂}=∗[$G] $Q)
  | `($P ={$E}=∗[$G] $Q) => ``(⊢ $P ={$E}=∗[$G] $Q)

scoped macro_rules
  | `(iprop(|={$E₁,$E₂}=>m $P)) => ``(Sig.mupd sig% $E₁ $E₂ iprop($P))
  | `(iprop(|={$E}=>m $P)) => ``(iprop(|={$E,$E}=>m $P))
  | `(iprop($P ={$E₁,$E₂}=∗m $Q)) => ``(iprop($P -∗ |={$E₁,$E₂}=>m $Q))
  | `(iprop($P ={$E}=∗m $Q)) => ``(iprop($P ={$E,$E}=∗m $Q))
  | `(|={$E₁,$E₂}=>m $P) => ``(iprop(|={$E₁,$E₂}=>m $P))
  | `(|={$E}=>m $P) => ``(iprop(|={$E}=>m $P))
  | `($P ={$E₁,$E₂}=∗m $Q) => ``(⊢ $P ={$E₁,$E₂}=∗m $Q)
  | `($P ={$E}=∗m $Q) => ``(⊢ $P ={$E}=∗m $Q)

scoped macro_rules
  | `(iprop(|={$E₁,$E₂}=>m[$G] $P)) => ``(Sig.mupdAt sig% $G $E₁ $E₂ iprop($P))
  | `(iprop(|={$E}=>m[$G] $P)) => ``(iprop(|={$E,$E}=>m[$G] $P))
  | `(iprop($P ={$E₁,$E₂}=∗m[$G] $Q)) => ``(iprop($P -∗ |={$E₁,$E₂}=>m[$G] $Q))
  | `(iprop($P ={$E}=∗m[$G] $Q)) => ``(iprop($P ={$E,$E}=∗m[$G] $Q))
  | `(|={$E₁,$E₂}=>m[$G] $P) => ``(iprop(|={$E₁,$E₂}=>m[$G] $P))
  | `(|={$E}=>m[$G] $P) => ``(iprop(|={$E}=>m[$G] $P))
  | `($P ={$E₁,$E₂}=∗m[$G] $Q) => ``(⊢ $P ={$E₁,$E₂}=∗m[$G] $Q)
  | `($P ={$E}=∗m[$G] $Q) => ``(⊢ $P ={$E}=∗m[$G] $Q)

/-! ## The judgment -/

/-- The expression of a judgment with its thread: `e @ i` at the mask `⊤`, `e @ i ; E`, and
`e @ G ; i ; E` at the knowledge `G`, where the mask is written even when it is `⊤`. -/
syntax lwpExpr := term:max " @ " term:max (" ; " term:max (" ; " term:max)?)?

/-- The judgment of the thread `i` at what is known (`LWP e @ i ; E {{ v, Q }}`) or at the
knowledge `G` (`LWP e @ G ; i ; E {{ v, Q }}`), at the hypotheses `⊥ ⊥`. -/
scoped syntax "LWP " lwpExpr ppSpace wpPostcond : term

/-- The judgment with the hypotheses of coinduction `r`, usable at once, and `g`, usable after a
step: `LWP[r, g] e @ G ; i ; E {{ v, Q }}`. -/
scoped syntax "LWP[" term ", " term "] " lwpExpr ppSpace wpPostcond : term

open Lean in
/-- The expression, the knowledge (if written), the thread and the mask (`⊤` if not written) of
an expression form. -/
meta def parseLwpArgs : TSyntax ``lwpExpr → MacroM (Term × Option Term × Term × Term)
  | `(lwpExpr| $e @ $G ; $i ; $E) => return (e, some G, i, E)
  | `(lwpExpr| $e @ $i ; $E) => return (e, none, i, E)
  | `(lwpExpr| $e @ $i) => return (e, none, i, ← ``(⊤))
  | _ => Macro.throwUnsupported

open Lean in
/-- The postcondition of a judgment: `{{ v, Q }}` or `{{ Φ }}`; Lantana's judgment is partial. -/
meta def parseLwpPost (post : TSyntax `wpPostcond) : MacroM Term := do
  let (Φ, total) ← Iris.parseWpPostcond post
  if total then Macro.throwError "Lantana's judgment is partial: its postcondition is `{{ … }}`"
  return Φ

scoped macro_rules
  | `(LWP $x:lwpExpr $post:wpPostcond) => do
    let (e, G?, i, E) ← parseLwpArgs x
    let Φ ← parseLwpPost post
    match G? with
    | none => ``(Sig.lwp sig% $i $E $e $Φ)
    | some G => ``(Sig.lwpAt sig% $G $i $E $e $Φ)
  | `(LWP[$r, $g] $x:lwpExpr $post:wpPostcond) => do
    let (e, G?, i, E) ← parseLwpArgs x
    let Φ ← parseLwpPost post
    let G ← match G? with | some G => pure G | none => ``(Sig.known _)
    ``(Sig.glwpAt sig% $G $r $g $i $E $e $Φ)

/-! ## Triples -/

/-- The precondition of a triple or of a triple claim. -/
syntax lPre := "l{{ " term:min " }" noWs "}"

/-- The triple of the thread `i`: `l{{ P }} e @ i ; E l{{ x, RET w; Q }}`, a statement at every
knowledge, context of the token and hypotheses of coinduction; `e @ G ; i ; E` names the
knowledge, and in a proposition the knowledge is named. -/
scoped syntax (name := tripleForm)
  lPre ppSpace lwpExpr ppSpace "l{{ " Iris.texanPostcondInner " }" noWs "}" : term

/-- A triple claim, inside `known(…)`: `l{{ p }} e @ i ; E l{{ v, q }}`, the thread `i` a binder,
`p` and `q` read as codes, with no `RET`. -/
scoped syntax (name := tripleClaimForm)
  lPre ppSpace lwpExpr ppSpace "l{{ " wpPostcondInner " }" noWs "}" : term

open Lean in
/-- The binders of the postcondition of a triple, as Iris-Lean takes them. -/
meta def tripleBinders
    (xs : Array (TSyntax [`Lean.binderIdent, `Lean.Parser.Term.bracketedBinder])) :
    MacroM <| TSyntaxArray [`ident, `Lean.Parser.Term.hole, `Lean.Parser.Term.bracketedBinder] :=
  xs.mapM fun
    | `(binderIdent| _) => `(hole| _)
    | `(binderIdent| $i:ident) => `(ident| $i)
    | `(bracketedBinder| $x) => `(bracketedBinder| $x)

open Lean in
/-- The continuation of a triple of the thread `i` at the context `C`:
`∀ xs, threadExpr i C (ofVal w) ∗ Q -∗ Φ w`. -/
meta def tripleCont (Φ C i : Term)
    (xs : Option (Array (TSyntax [`Lean.binderIdent, `Lean.Parser.Term.bracketedBinder])))
    (w Q : Term) : MacroM Term := do
  let body ← `(iprop(threadExpr $i $C (Iris.ProgramLogic.ToVal.ofVal $w) ∗ $Q -∗ $Φ $w))
  match xs with
  | some xs => `(iprop(∀ $(← tripleBinders xs)*, $body))
  | none => return body

scoped macro_rules
  | `(l{{ $P }} $x:lwpExpr l{{ $[$[$xs]* ,]? RET $w ; $Q }}) => do
    let (e, G?, i, E) ← parseLwpArgs x
    let Φ : Lean.Ident := ⟨(← `(Φ)).raw⟩
    let C : Lean.Ident := ⟨(← `(C)).raw⟩
    let k ← tripleCont Φ C i xs w Q
    match G? with
    | none =>
      `(∀ {G : Sig.Know sig%} {r g : LConf (Sig.Base _) (Sig.GF _) Exp Val → Sig.iProp _}
          ($C : List ECtxItem),
        ⊢ ∀ $Φ:ident, threadExpr $i $C $e ∗ $P -∗ $k -∗ Sig.glwpAt _ G r g $i $E $e $Φ)
    | some G =>
      `(∀ {r g : LConf (Sig.Base _) (Sig.GF _) Exp Val → Sig.iProp _} ($C : List ECtxItem),
        ⊢ ∀ $Φ:ident, threadExpr $i $C $e ∗ $P -∗ $k -∗ Sig.glwpAt sig% $G r g $i $E $e $Φ)
  | `(iprop(l{{ $P }} $x:lwpExpr l{{ $[$[$xs]* ,]? RET $w ; $Q }})) => do
    let (e, G?, i, E) ← parseLwpArgs x
    let some G := G? | Lean.Macro.throwError "a triple in a proposition names its knowledge: \
      `l{{ P }} e @ G ; i ; E l{{ v, RET w; Q }}`"
    let Φ : Lean.Ident := ⟨(← `(Φ)).raw⟩
    let C : Lean.Ident := ⟨(← `(C)).raw⟩
    let k ← tripleCont Φ C i xs w Q
    `(iprop(□ ∀ ($C : List ECtxItem) $Φ:ident,
      threadExpr $i $C $e ∗ $P -∗ $k -∗ Sig.lwpAt sig% $G $i $E $e $Φ))

scoped macro_rules
  | `(l{{ $_ }} $_:lwpExpr l{{ $_:wpPostcondInner }}) =>
    Lean.Macro.throwError "a triple claim is written in `known(…)` or `known[G](…)`; a triple has \
      `RET`: `l{{ P }} e @ i ; E l{{ v, RET v; Q }}`"

/-! ## Claims -/

/-- `known(c)`, `known(l{{ p }} e @ i ; E l{{ v, q }})`, `known(|={E₁,E₂}=> p)`: what is known
of a claim; in a code, the code of the claim. -/
scoped syntax "known(" term ")" : term
/-- What the knowledge `G` holds of a claim, written as in `known(…)`; a proposition. -/
scoped syntax "known[" term "](" term ")" : term

/-- What is known of a claim `c`, or its code. -/
scoped syntax (name := knownClaim) "known_claim% " term:max : term
/-- What the knowledge `G` holds of a claim `c`. -/
scoped syntax (name := knownAtClaim) "known_at% " term:max ppSpace term:max : term
/-- What is known of the triple claims of `e` at every context, or their code. -/
scoped syntax (name := knownTripleClaim)
  "known_triple% " term:max ppSpace term:max ppSpace term:max ppSpace term:max : term
/-- What the knowledge `G` holds of the triple claims of `e` at every context. -/
scoped syntax (name := knownAtTripleClaim) "known_triple_at% " term:max ppSpace term:max ppSpace
  term:max ppSpace term:max ppSpace term:max : term

open Lean in
/-- The triple claim `l{{ p }} e @ i ; E l{{ v, q }}`, if `t` is one: its mask, its expression and
its families of codes `fun i => code(p)` and `fun i v => code(q)`. -/
meta def parseTripleClaim? (t : Term) : MacroM (Option (Term × Term × Term × Term)) := do
  let (p, x, post) ← match t with
    | `(l{{ $p }} $x:lwpExpr l{{ $post:wpPostcondInner }}) => pure (p, x, post)
    | _ => return none
  let (e, G?, i, E) ← parseLwpArgs x
  if G?.isSome then
    Macro.throwError "a claim has no knowledge, which is outside it: `known[G](l{{ p }} e @ i ; E \
      l{{ v, q }})`"
  let `($i:ident) := i | Macro.throwErrorAt i "the thread of a claim is a binder, an identifier: \
    the claim is for every thread"
  -- The binder is the user's name with no position: a claim need not mention its thread.
  let i := mkIdent i.getId
  let p ← ``(fun $i:ident => code($p))
  let q ← match post with
    | `(wpPostcondInner| $v:ident, $q) => ``(fun $i:ident $v:ident => code($q))
    | `(wpPostcondInner| $q:term) => ``(fun $i:ident => $q)
    | _ => Macro.throwUnsupported
  return some (E, e, p, q)

open Lean in
/-- The claim that `known(t)` names, when it is not a triple claim: a stored update or the claim
`t` itself. -/
meta def parseClaim (t : Term) : MacroM Term := do
  if t.raw.isOfKind ``tripleForm then
    Macro.throwError "a triple claim has no `RET`: `known(l{{ p }} e @ i ; E l{{ v, q }})`"
  match t with
  | `(LWP $_:lwpExpr $_:wpPostcond) | `(LWP[$_, $_] $_:lwpExpr $_:wpPostcond) =>
    Macro.throwError "there is no call claim: a claim is a triple, whose precondition pays the \
      first step, `known(l{{ p }} e @ i ; E l{{ v, q }})`"
  | `(|={$E₁,$E₂}=> $p) => ``(Sig.storedUpdateClaim sig% $E₁ $E₂ code($p))
  | `(|={$E}=> $p) => ``(Sig.storedUpdateClaim sig% $E $E code($p))
  | _ => return t

scoped macro_rules
  | `(known($t)) => do
    match ← parseTripleClaim? t with
    | some (E, e, p, q) => ``(known_triple% $E $e $p $q)
    | none => ``(known_claim% $(← parseClaim t))
  | `(known[$G]($t)) => do
    match ← parseTripleClaim? t with
    | some (E, e, p, q) => ``(known_triple_at% $G $E $e $p $q)
    | none => ``(known_at% $G $(← parseClaim t))

public meta section
open Lean Elab Term Meta

/-- The refusal of `known[G](…)` at an expected code. -/
def refuseKnownAtCode (ety? : Option Expr) : TermElabM Unit := do
  if ← codeExpected ety? then
    throwError "`known[G](…)` is what the knowledge `G` holds, a proposition and not a code; in a \
      code, write `known(…)`"

/-- `known_claim% c`: at an expected code, the code of the claim `c` (`Code.ofClaim c`); at any
other expected type, what is known of it, `S.known c`. -/
@[term_elab knownClaim]
def elabKnownClaim : TermElab := fun stx ety? => do
  let c : Term := ⟨stx[1]⟩
  if ← codeExpected ety? then
    elabTermEnsuringType (← ``(Formula.Code.ofClaim $c)) ety?
  else
    elabTermEnsuringType (← ``(Sig.known sig% $c)) ety?

/-- `known_at% G c`: what the knowledge `G` holds of the claim `c`, `G c`. -/
@[term_elab knownAtClaim]
def elabKnownAtClaim : TermElab := fun stx ety? => do
  refuseKnownAtCode ety?
  elabTermEnsuringType (← ``(($(⟨stx[1]⟩) : Sig.Know sig%) $(⟨stx[2]⟩))) ety?

/-- `known_triple% E e p q`: at an expected code, `S.knownTripleCode E e p q`; at any other
expected type, `S.knownTriple S.known E e p q`. -/
@[term_elab knownTripleClaim]
def elabKnownTripleClaim : TermElab := fun stx ety? => do
  let (E, e, p, q) : Term × Term × Term × Term := (⟨stx[1]⟩, ⟨stx[2]⟩, ⟨stx[3]⟩, ⟨stx[4]⟩)
  if ← codeExpected ety? then
    elabTermEnsuringType (← ``(Sig.knownTripleCode sig% $E $e $p $q)) ety?
  else
    elabTermEnsuringType (← ``(Sig.knownTriple sig% (Sig.known _) $E $e $p $q)) ety?

/-- `known_triple_at% G E e p q`: `S.knownTriple G E e p q`. -/
@[term_elab knownAtTripleClaim]
def elabKnownAtTripleClaim : TermElab := fun stx ety? => do
  refuseKnownAtCode ety?
  let (G, E, e, p, q) : Term × Term × Term × Term × Term :=
    (⟨stx[1]⟩, ⟨stx[2]⟩, ⟨stx[3]⟩, ⟨stx[4]⟩, ⟨stx[5]⟩)
  elabTermEnsuringType (← ``(Sig.knownTriple sig% $G $E $e $p $q)) ety?

end

/-! ## Invariants and temporal formulas -/

/-- `inv N p`: the invariant in the namespace `N` of the code written `p`, `S.inv N code(p)`; in a
code, the code of the invariant, `Code.inv code(p) ↑N`. -/
scoped syntax:lead (name := invForm) "inv " term:max ppSpace term:max : term

/-- `alwaysI s N p`: the always of the code written `p` at the level `s` in the namespace `N`,
`S.alwaysI s N code(p)`; in a code, its code. -/
scoped syntax:lead (name := alwaysIForm)
  "alwaysI " term:max ppSpace term:max ppSpace term:max : term

/-- `alwaysIAs s N p T`: the always of the code written `p` registered with the trace property
`T`, `S.alwaysIAs s N code(p) T`; in a code, its code. -/
scoped syntax:lead (name := alwaysIAsForm)
  "alwaysIAs " term:max ppSpace term:max ppSpace term:max ppSpace term:max : term

/-- `untilI s N k q p p'`: the until on the obligation `k` with the share `q`,
`S.untilI s N k q code(p) code(p')`; in a code, its code. -/
scoped syntax:lead (name := untilIForm) "untilI " term:max ppSpace term:max ppSpace term:max
  ppSpace term:max ppSpace term:max ppSpace term:max : term

/-- `untilIPers s N k p p'`: the persistent part of an until,
`S.untilIPers s N k code(p) code(p')`; in a code, its code. -/
scoped syntax:lead (name := untilIPersForm) "untilIPers " term:max ppSpace term:max ppSpace
  term:max ppSpace term:max ppSpace term:max : term

/-- `finallyI s N k q p'`: the finally on the obligation `k`, `S.finallyI s N k q code(p')`; in a
code, its code. -/
scoped syntax:lead (name := finallyIForm) "finallyI " term:max ppSpace term:max ppSpace term:max
  ppSpace term:max ppSpace term:max : term

/-- `Obl.inv N k p p'`: the invariant over the state of the obligation `k`,
`S.oblInv N k code(p) code(p')`; in a code, its code. -/
scoped syntax:lead (name := oblInvForm) "Obl.inv " term:max ppSpace term:max ppSpace term:max
  ppSpace term:max : term

/-- `P ⊨ₜ[s] T`: the guarantee of the level `s` at what is known, `S.guar s P T`. -/
scoped syntax:25 term:26 " ⊨ₜ[" term "]" ws term:26 : term
/-- `P ⊨ₜ[s][G] T`: the guarantee of the level `s` at the knowledge `G`, `S.guarAt G s P T`. -/
scoped syntax:25 term:26 " ⊨ₜ[" term "]" noWs "[" term "] " term:26 : term

scoped macro_rules
  | `($P ⊨ₜ[$s] $T) => ``(Sig.guar sig% $s iprop($P) $T)
  | `($P ⊨ₜ[$s][$G] $T) => ``(Sig.guarAt sig% $G $s iprop($P) $T)

public meta section
open Lean Elab Term Meta

/-- `inv N p`: at an expected code, the code of the invariant, `Code.inv code(p) ↑N`, which means
the invariant; at any other expected type, the invariant `S.inv N code(p)`. -/
@[term_elab invForm]
def elabInv : TermElab := fun stx ety? => do
  let (N, p) : Term × Term := (⟨stx[1]⟩, ⟨stx[2]⟩)
  if ← codeExpected ety? then
    elabTermEnsuringType (← ``(Formula.Code.inv code($p) (NoStepIndex.nclose $N))) ety?
  else
    elabTermEnsuringType (← ``(Sig.inv sig% $N code($p))) ety?

/-- `alwaysI s N p`, by `elabWord`. -/
@[term_elab alwaysIForm]
def elabAlwaysI : TermElab := fun stx ety? =>
  elabWord stx ety? fun S =>
    ``(Sig.alwaysI $S $(⟨stx[1]⟩) $(⟨stx[2]⟩) code($(⟨stx[3]⟩)))

/-- `alwaysIAs s N p T`, by `elabWord`. -/
@[term_elab alwaysIAsForm]
def elabAlwaysIAs : TermElab := fun stx ety? =>
  elabWord stx ety? fun S =>
    ``(Sig.alwaysIAs $S $(⟨stx[1]⟩) $(⟨stx[2]⟩) code($(⟨stx[3]⟩)) $(⟨stx[4]⟩))

/-- `untilI s N k q p p'`, by `elabWord`. -/
@[term_elab untilIForm]
def elabUntilI : TermElab := fun stx ety? =>
  elabWord stx ety? fun S =>
    ``(Sig.untilI $S $(⟨stx[1]⟩) $(⟨stx[2]⟩) $(⟨stx[3]⟩) $(⟨stx[4]⟩) code($(⟨stx[5]⟩))
      code($(⟨stx[6]⟩)))

/-- `untilIPers s N k p p'`, by `elabWord`. -/
@[term_elab untilIPersForm]
def elabUntilIPers : TermElab := fun stx ety? =>
  elabWord stx ety? fun S =>
    ``(Sig.untilIPers $S $(⟨stx[1]⟩) $(⟨stx[2]⟩) $(⟨stx[3]⟩) code($(⟨stx[4]⟩))
      code($(⟨stx[5]⟩)))

/-- `finallyI s N k q p'`, by `elabWord`. -/
@[term_elab finallyIForm]
def elabFinallyI : TermElab := fun stx ety? =>
  elabWord stx ety? fun S =>
    ``(Sig.finallyI $S $(⟨stx[1]⟩) $(⟨stx[2]⟩) $(⟨stx[3]⟩) $(⟨stx[4]⟩) code($(⟨stx[5]⟩)))

/-- `Obl.inv N k p p'`, by `elabWord`. -/
@[term_elab oblInvForm]
def elabOblInv : TermElab := fun stx ety? =>
  elabWord stx ety? fun S =>
    ``(Sig.oblInv $S $(⟨stx[1]⟩) $(⟨stx[2]⟩) code($(⟨stx[3]⟩)) code($(⟨stx[4]⟩)))

end

end HeapLang.Sig
end Lantana

end
