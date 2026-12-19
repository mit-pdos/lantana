module

public import NoStepIndex.HeapLang.Sig.Claims
public import NoStepIndex.Model.Formula.Notation

/-! # The notation of a signature

Iris-Lean's syntax for the masked update, the weakest precondition, the invariant and the triple,
at a signature `S` (found by unification, or the one `S : Sig` of the context), with a knowledge
`G` (by default `S.known`) and hypotheses `r g` of coinduction (by default `⊥`); the mask is `⊤`
when it is not written. Scoped: `open scoped Sig`.

| written | means |
|---|---|
| `\|={E₁,E₂}=> P`, `\|={E₁,E₂}=>[G] P`, `P ={E}=∗[G] Q` | `S.fupd …`, `S.fupdAt G …`, the wand |
| `WP e @ E {{ v, Q }}`, `WP e @ G ; E {{ v, Q }}` | `S.wp E e …`, `S.wpAt G E e …` |
| `WP e @ E [{ v, Q }]`, `WP e @ G ; E [{ v, Q }]` | `S.twp E e …`, `S.twpAt G E e …` |
| `WP[r, g] e @ G ; E {{ … }}` | `S.gwpAt G r g E e …` |
| `WP[plain] e @ G ; E {{ … }}` | `S.theory.wpAt G E e …`: against no call, it runs no claim |
| `inv N P` | `S.inv N code(P)`; in a code, the code of the invariant |
| `known(c)`, `known[G](c)` | `S.known c`, `G c`; in a code, `Code.ofClaim c` |
| `known({{ p }} e @ E {{ v, q }})`, `known(WP e @ E {{ v, q }})` | `S.tripleClaim`, `S.callClaim` |
| `known([{ p }] e [{ v, q }] at n)`, `known(WP e [{ v, q }] at n)` | the total claims |
| `known(\|={E₁,E₂}=> p)` | `S.storedUpdateClaim E₁ E₂ p` |
| `{{ P }} e {{ v, RET w; Q }}`, `[{ P }] e [{ … }]` | the triples, `HeapLang/Sig/Triple.lean` |
| in `iprop(…)`, `{{ P }} e @ G ; E {{ v, RET w; Q }}` | `□ ∀ Φ, P -∗ (∀ v, Q -∗ Φ w) -∗ …` |

In a claim the pre- and postconditions are codes, read as `code(…)`, and there is no `RET`. The
plain weakest precondition is what an invariant opened around an atomic expression leaves; a triple
does not apply there, since a call does not run across the change of mask. The coercion `↑P` at an
expected code elaborates `P` at the level of that code, so that it needs no ascription. -/

@[expose] public section

namespace NoStepIndex
namespace Sig
open Iris Iris.BI
open Iris.HeapLang (Exp Val)
open Formula

public meta section
open Lean Elab Term Meta

/-! ## The signature of a form -/

/-- `sig%`: the signature of a form, assigned by unification, or the one of the context. -/
syntax (name := sigHole) "sig%" : term

/-- `sig_default% m`, run when elaboration ends: the hole `m` is the signature of the context if
nothing assigned it. -/
syntax (name := sigDefault) "sig_default% " ident : term

/-- The variables of the context whose type is `Sig`. -/
def sigsOfContext : MetaM (Array Expr) := do
  let mut r := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if (← instantiateMVars d.type).isConstOf ``Sig then r := r.push d.toExpr
  return r

/-- The signature of the context, if unification did not assign the hole. -/
@[term_elab sigDefault]
def elabSigDefault : TermElab := fun stx _ => do
  let m : MVarId := ⟨stx[1].getId⟩
  let unit := Lean.mkConst ``Unit.unit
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
  return unit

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

end

/-! ## Syntax -/

/-- The masked update from `E₁` to `E₂` at the knowledge `G`. -/
scoped syntax "|={" term "," term "}=>[" term "] " term : term
/-- The masked update at the mask `E` at the knowledge `G`. -/
scoped syntax "|={" term "}=>[" term "] " term : term
/-- The wand to the masked update from `E₁` to `E₂` at the knowledge `G`. -/
scoped syntax:25 term:26 " ={" term "," term "}=∗[" term "] " term:25 : term
/-- The wand to the masked update at the mask `E` at the knowledge `G`. -/
scoped syntax:25 term:26 " ={" term "}=∗[" term "] " term:25 : term

/-- The weakest precondition with the hypotheses `r`, usable at once, and `g`, usable after a step,
of coinduction. -/
scoped syntax "WP[" term ", " term "] " Iris.wpExpr ppSpace wpPostcond : term

/-- The invariant in the namespace `N` of the code written `p`, read as `code(p)`. -/
scoped syntax:lead "inv " term:max ppSpace term:max : term

/-- What is known of a claim: `known(c)`, `known({{ p }} e @ E {{ v, q }})`,
`known(WP e @ E {{ v, q }})`, `known(WP e @ E [{ v, q }] at n)`, `known(|={E₁,E₂}=> p)`. In a
code, the code of the claim. -/
scoped syntax "known(" term ")" : term
/-- What the knowledge `G` holds of a claim: `G c`, with the claim written as in `known(…)`. -/
scoped syntax "known[" term "](" term ")" : term
/-- A total call claim of the measure `n`, inside `known(…)`: `n` is a term, `at μ a` with no
parentheses. -/
scoped syntax "WP " Iris.wpExpr ppSpace wpPostcond " at " term : term
/-- A triple claim, inside `known(…)`: `{{ p }} e @ E {{ v, q }}`, `p` and `q` read as codes, with
no `RET`. -/
scoped syntax texanPrecond ppSpace Iris.wpExpr ppSpace wpPostcond : term
/-- A total triple claim of the measure `n`, inside `known(…)`: `[{ p }] e @ E [{ v, q }] at n`. -/
scoped syntax totalTexanPrecond ppSpace Iris.wpExpr ppSpace wpPostcond " at " term : term

/-- The plain weakest precondition, at the knowledge `G` (`S.known` if it is not written), against
no call and at no hypothesis of coinduction: it runs no claim. -/
scoped syntax "WP[" &"plain" "] " Iris.wpExpr ppSpace wpPostcond : term

/-! ## Updates -/

scoped macro_rules
  | `(iprop(|={$E₁,$E₂}=> $P)) => ``(Sig.fupd sig% $E₁ $E₂ iprop($P))
  | `(iprop(|={$E}=> $P)) => ``(Sig.fupd sig% $E $E iprop($P))
  | `(iprop($P ={$E₁,$E₂}=∗ $Q)) => ``(BIBase.wand iprop($P) (Sig.fupd sig% $E₁ $E₂ iprop($Q)))
  | `(iprop($P ={$E}=∗ $Q)) => ``(BIBase.wand iprop($P) (Sig.fupd sig% $E $E iprop($Q)))
  | `(|={$E₁,$E₂}=> $P) => ``(iprop(|={$E₁,$E₂}=> $P))
  | `(|={$E}=> $P) => ``(iprop(|={$E}=> $P))

scoped macro_rules
  | `(iprop(|={$E₁,$E₂}=>[$G] $P)) => ``(Sig.fupdAt sig% $G $E₁ $E₂ iprop($P))
  | `(iprop(|={$E}=>[$G] $P)) => ``(Sig.fupdAt sig% $G $E $E iprop($P))
  | `(iprop($P ={$E₁,$E₂}=∗[$G] $Q)) =>
    ``(BIBase.wand iprop($P) (Sig.fupdAt sig% $G $E₁ $E₂ iprop($Q)))
  | `(iprop($P ={$E}=∗[$G] $Q)) => ``(BIBase.wand iprop($P) (Sig.fupdAt sig% $G $E $E iprop($Q)))
  | `(|={$E₁,$E₂}=>[$G] $P) => ``(iprop(|={$E₁,$E₂}=>[$G] $P))
  | `(|={$E}=>[$G] $P) => ``(iprop(|={$E}=>[$G] $P))
  | `($P ={$E₁,$E₂}=∗[$G] $Q) => ``(⊢ $P ={$E₁,$E₂}=∗[$G] $Q)
  | `($P ={$E}=∗[$G] $Q) => ``(⊢ $P ={$E}=∗[$G] $Q)

/-! ## Weakest preconditions -/

open Lean in
/-- The expression, the knowledge (if written) and the mask (`⊤` if not written) of Iris-Lean's
`wpExpr`. -/
meta def parseWpArgs : TSyntax ``Iris.wpExpr → MacroM (Term × Option Term × Term)
  | `(Iris.wpExpr| $e @ $G ; $E) => return (e, some G, E)
  | `(Iris.wpExpr| $e @ $E) => return (e, none, E)
  | `(Iris.wpExpr| $e:term) => return (e, none, ← ``(⊤))
  | _ => Macro.throwError "a weakest precondition of a signature is not stuck: no `?`"

scoped macro_rules
  | `(WP $x:wpExpr $post:wpPostcond) => do
    let (e, G?, E) ← parseWpArgs x
    let (Φ, total) ← Iris.parseWpPostcond post
    match G?, total with
    | none, false => ``(Sig.wp sig% $E $e $Φ)
    | some G, false => ``(Sig.wpAt sig% $G $E $e $Φ)
    | none, true => ``(Sig.twp sig% $E $e $Φ)
    | some G, true => ``(Sig.twpAt sig% $G $E $e $Φ)
  | `(WP[$r, $g] $x:wpExpr $post:wpPostcond) => do
    let (e, G?, E) ← parseWpArgs x
    let (Φ, total) ← Iris.parseWpPostcond post
    if total then
      Lean.Macro.throwError "a total weakest precondition has no hypothesis of coinduction"
    let G ← match G? with | some G => pure G | none => ``(Sig.known _)
    ``(Sig.gwpAt sig% $G $r $g $E $e $Φ)
  | `(WP[plain] $x:wpExpr $post:wpPostcond) => do
    let (e, G?, E) ← parseWpArgs x
    let (Φ, total) ← Iris.parseWpPostcond post
    if total then
      Lean.Macro.throwError "the plain weakest precondition is partial: `{{ … }}`"
    match G? with
    | none => ``(Formula.Theory.wp (Sig.theory sig%) $E $e $Φ)
    | some G => ``(Formula.Theory.wpAt (Sig.theory sig%) $G $E $e $Φ)

/-! ## Triples -/

open Lean in
/-- The binders of the postcondition of a Texan triple, as Iris-Lean takes them. -/
meta def tripleBinders
    (xs : Array (TSyntax [`Lean.binderIdent, `Lean.Parser.Term.bracketedBinder])) :
    MacroM <| TSyntaxArray [`ident, `Lean.Parser.Term.hole, `Lean.Parser.Term.bracketedBinder] :=
  xs.mapM fun
    | `(binderIdent| _) => `(hole| _)
    | `(binderIdent| $i:ident) => `(ident| $i)
    | `(bracketedBinder| $x) => `(bracketedBinder| $x)

open Lean in
/-- The continuation of a Texan triple: `∀ xs, Q -∗ Φ w`. -/
meta def tripleCont (Φ : Term)
    (xs : Option (Array (TSyntax [`Lean.binderIdent, `Lean.Parser.Term.bracketedBinder])))
    (pat Q : Term) : MacroM Term :=
  match xs with
  | some xs => do `(iprop(∀ $(← tripleBinders xs)*, $Q -∗ $Φ $pat))
  | none => `(iprop($Q -∗ $Φ $pat))

scoped macro_rules
  | `({{ $P }} $x:wpExpr {{ $[$[$xs]* ,]? RET $pat ; $Q }}) => do
    let (e, G?, E) ← parseWpArgs x
    let Φ : Lean.Ident := ⟨(← `(Φ)).raw⟩
    let k ← tripleCont Φ xs pat Q
    match G? with
    | none =>
      `(∀ {G : Sig.Know sig%} {r g}, ⊢ ∀ $Φ:ident, $P -∗ $k -∗ Sig.gwpAt _ G r g $E $e $Φ)
    | some G => `(∀ {r g}, ⊢ ∀ $Φ:ident, $P -∗ $k -∗ Sig.gwpAt sig% $G r g $E $e $Φ)
  | `([{ $P }] $x:wpExpr [{ $[$[$xs]* ,]? RET $pat ; $Q }]) => do
    let (e, G?, E) ← parseWpArgs x
    let Φ : Lean.Ident := ⟨(← `(Φ)).raw⟩
    let k ← tripleCont Φ xs pat Q
    match G? with
    | none => `(∀ {G : Sig.Know sig%}, ⊢ ∀ $Φ:ident, $P -∗ $k -∗ Sig.twpAt _ G $E $e $Φ)
    | some G => `(⊢ ∀ $Φ:ident, $P -∗ $k -∗ Sig.twpAt sig% $G $E $e $Φ)

/-! ## Triples in a proposition -/

scoped macro_rules
  | `(iprop({{ $P }} $x:wpExpr {{ $[$[$xs]* ,]? RET $pat ; $Q }})) => do
    let (e, G?, E) ← parseWpArgs x
    let some G := G? | Lean.Macro.throwError "a triple in a proposition names its knowledge: \
      `{{ P }} e @ G ; E {{ v, RET w; Q }}`"
    let Φ : Lean.Ident := ⟨(← `(Φ)).raw⟩
    let k ← tripleCont Φ xs pat Q
    `(iprop(□ ∀ $Φ:ident, $P -∗ $k -∗ Sig.wpAt sig% $G $E $e $Φ))
  | `(iprop([{ $P }] $x:wpExpr [{ $[$[$xs]* ,]? RET $pat ; $Q }])) => do
    let (e, G?, E) ← parseWpArgs x
    let some G := G? | Lean.Macro.throwError "a triple in a proposition names its knowledge: \
      `[{ P }] e @ G ; E [{ v, RET w; Q }]`"
    let Φ : Lean.Ident := ⟨(← `(Φ)).raw⟩
    let k ← tripleCont Φ xs pat Q
    `(iprop(□ ∀ $Φ:ident, $P -∗ $k -∗ Sig.twpAt sig% $G $E $e $Φ))

/-! ## Invariants -/

/-- The invariant `inv N p`, or its code. -/
syntax (name := invOrCode) "inv_or_code% " term:max ppSpace term:max : term

scoped macro_rules
  | `(inv $N $p) => ``(inv_or_code% $N $p)

/-! ## Claims -/

open Lean in
/-- The postcondition of a claim, a family of codes: `fun v => code(q)`. -/
meta def parseClaimPost : TSyntax `wpPostcond → MacroM (Term × Bool)
  | `(wpPostcond| {{ $v:ident, $q }}) => return (← ``(fun $v => code($q)), false)
  | `(wpPostcond| {{ $p:term }}) => return (p, false)
  | `(wpPostcond| [{ $v:ident, $q }]) => return (← ``(fun $v => code($q)), true)
  | `(wpPostcond| [{ $p:term }]) => return (p, true)
  | _ => Macro.throwUnsupported

open Lean in
/-- The claim that `known(t)` names: a triple claim, a total triple claim, a call claim, a total
call claim, a stored update, or the claim `t` itself. -/
meta def parseClaim (t : Term) : MacroM Term := do
  match t with
  | `({{ $p }} $x:wpExpr $post:wpPostcond) => do
    let (e, G?, E) ← parseWpArgs x
    if G?.isSome then Macro.throwError "a claim has no knowledge: `known[G](…)`"
    let (q, total) ← parseClaimPost post
    if total then Macro.throwError "a total triple claim is written `[{ p }] e [{ v, q }] at n`"
    ``(Sig.tripleClaim sig% $E $e code($p) $q)
  | `([{ $p }] $x:wpExpr $post:wpPostcond at $n) => do
    let (e, G?, E) ← parseWpArgs x
    if G?.isSome then Macro.throwError "a claim has no knowledge: `known[G](…)`"
    let (q, total) ← parseClaimPost post
    unless total do Macro.throwError "a total triple claim is written `[{ p }] e [{ v, q }] at n`"
    ``(Sig.totalTripleClaim sig% $E $e $n code($p) $q)
  | `(WP $x:wpExpr $post:wpPostcond at $n) => do
    let (e, G?, E) ← parseWpArgs x
    if G?.isSome then Macro.throwError "a claim has no knowledge: `known[G](…)`"
    let (p, total) ← parseClaimPost post
    unless total do Macro.throwError "a claim with a measure is total: `[{ … }]`"
    ``(Sig.totalCallClaim sig% $E $e $n $p)
  | `(WP $x:wpExpr $post:wpPostcond) => do
    let (e, G?, E) ← parseWpArgs x
    if G?.isSome then Macro.throwError "a claim has no knowledge: `known[G](…)`"
    let (p, total) ← parseClaimPost post
    if total then Macro.throwError "a total call claim has a measure: `… [{ … }] at n`"
    ``(Sig.callClaim sig% $E $e $p)
  | `(|={$E₁,$E₂}=> $p) => ``(Sig.storedUpdateClaim sig% $E₁ $E₂ code($p))
  | `(|={$E}=> $p) => ``(Sig.storedUpdateClaim sig% $E $E code($p))
  | _ => return t

/-- What is known of a claim, or its code. -/
syntax (name := knownClaim) "known_claim% " term:max : term
/-- What a knowledge holds of a claim. -/
syntax (name := knownAtClaim) "known_at% " term:max term:max : term

scoped macro_rules
  | `({{ $_ }} $_:wpExpr $_:wpPostcond) =>
    Lean.Macro.throwError "a triple claim is written in `known(…)` or `known[G](…)`; a triple has \
      `RET`: `{{ P }} e {{ v, RET v; Q }}`"
  | `([{ $_ }] $_:wpExpr $_:wpPostcond at $_) =>
    Lean.Macro.throwError "a total triple claim is written in `known(…)` or `known[G](…)`"

scoped macro_rules
  | `(known($t)) => do ``(known_claim% $(← parseClaim t))
  | `(known[$G]($t)) => do ``(known_at% $G $(← parseClaim t))

public meta section
open Lean Elab Term Meta

/-- `known_claim% c`: at an expected code, the code of the claim `c` (`Code.ofClaim c`); at any
other expected type, what is known of it, `S.known c`. -/
@[term_elab knownClaim]
def elabKnownClaim : TermElab := fun stx ety? => do
  tryPostponeIfNoneOrMVar ety?
  let c : Term := ⟨stx[1]⟩
  let isCode ← match ety? with
    | some ety => pure (← codeLevel? ety).isSome
    | none => pure false
  if isCode then
    elabTermEnsuringType (← `(Formula.Code.ofClaim $c)) ety?
  else
    elabTermEnsuringType (← `(Sig.known sig% $c)) ety?

/-- `inv_or_code% N p`: at an expected code, the code of the invariant, `Code.inv code(p) ↑N`,
which means the invariant; at any other expected type, the invariant `S.inv N code(p)`. -/
@[term_elab invOrCode]
def elabInvOrCode : TermElab := fun stx ety? => do
  tryPostponeIfNoneOrMVar ety?
  let N : Term := ⟨stx[1]⟩
  let p : Term := ⟨stx[2]⟩
  let isCode ← match ety? with
    | some ety => pure (← codeLevel? ety).isSome
    | none => pure false
  if isCode then
    elabTermEnsuringType (← `(Formula.Code.inv code($p) (NoStepIndex.nclose $N))) ety?
  else
    elabTermEnsuringType (← `(Sig.inv sig% $N code($p))) ety?

/-- `known_at% G c`: what the knowledge `G` holds of the claim `c`, `G c`. -/
@[term_elab knownAtClaim]
def elabKnownAtClaim : TermElab := fun stx ety? => do
  let G : Term := ⟨stx[1]⟩
  let c : Term := ⟨stx[2]⟩
  elabTermEnsuringType (← `(($G : Sig.Know sig%) $c)) ety?

end

end Sig
end NoStepIndex

end
