module

public import NoStepIndex.HeapLang.Sig.Claims
public import NoStepIndex.Model.Formula.Notation

/-! # The notation of a signature

Iris-Lean's syntax for the masked update, the weakest precondition, the invariant and the Texan
triple, read at a signature `S : Sig`, with a place for what this logic has and Iris has not: a
knowledge `G` (`S.known`, what is known, by default) and the hypotheses `r g` of coinduction (`⊥`
by default). The notation is scoped: `open scoped Sig` (or `open Sig`) gives it.

| written | means |
|---|---|
| `\|={E₁,E₂}=> P`, `\|={E}=> P` | `S.fupd E₁ E₂ P`, `S.fupd E E P` |
| `\|={E₁,E₂}=>[G] P`, `\|={E}=>[G] P` | `S.fupdAt G E₁ E₂ P`, `S.fupdAt G E E P` |
| `P ={E₁,E₂}=∗ Q`, `P ={E}=∗ Q`, and with `[G]` | the wands to them |
| `WP e @ E {{ v, Q }}`, `WP e {{ v, Q }}` | `S.wp E e (fun v => Q)`, at `⊤` |
| `WP e @ G ; E {{ v, Q }}` | `S.wpAt G E e (fun v => Q)` |
| `WP[r, g] e @ G ; E {{ … }}` | `S.gwpAt G r g E e …` (`S.known` if `G` is not written) |
| `WP[plain] e @ G ; E {{ … }}`, `WP[plain] e {{ … }}` | `S.theory.wpAt G E e …`, `S.theory.wp …` |
| `WP e @ E [{ v, Q }]`, `WP e @ G ; E [{ v, Q }]` | `S.twp E e …`, `S.twpAt G E e …` |
| `inv N P` | `S.inv N code(P)`; in a code, the code of that handle |
| `known(c)`, `known[G](c)` | `S.known c`, `G c`, for a claim `c`; in a code, `Code.ofClaim c` |
| `known({{ p }} e @ E {{ v, q }})` | `S.known (S.tripleClaim E e p fun v => q)` |
| `known([{ p }] e @ E [{ v, q }] at n)` | `S.known (S.totalTripleClaim E e n p fun v => q)` |
| `known(WP e @ E {{ v, q }})` | `S.known (S.callClaim E e fun v => q)` |
| `known(WP e @ E [{ v, q }] at n)` | `S.known (S.totalCallClaim E e n fun v => q)` |
| `known(\|={E₁,E₂}=> p)` | `S.known (S.storedUpdateClaim E₁ E₂ p)` |
| `{{ P }} e @ E {{ v, RET w; Q }}` | the triple, `HeapLang/Sig/Triple.lean` |
| in a proposition, `{{ P }} e @ G ; E {{ v, RET w; Q }}` | `□ ∀ Φ, P -∗ (∀ v, Q -∗ Φ w) -∗ …` |
| in a proposition, `[{ P }] e @ G ; E [{ v, RET w; Q }]` | the same, total |

The mask is `⊤` when it is not written; the knowledge is written `@ G ; E`, Iris-Lean's spelling,
the one its formatter prints and its whitespace linter accepts. The weakest precondition at `G`
is against the calls at `G`, which no form writes (`HeapLang/Sig/Basic.lean`). In a claim, the
precondition `p` and the postcondition `q` are codes, read as `code(p)` and `code(q)`
(`Model/Formula/Notation.lean`); a claim has no `RET`, a triple has one, and the claim with no
precondition is written as the weakest precondition it gives, `WP e {{ v, q }}`.

In a code (`S.Code` expected), `known(c)` is the code of the claim, `Code.ofClaim c`, which means
`G c` at the knowledge `G`, and `inv N p` the code of the invariant, `Code.inv p ↑N`, which means
the invariant `inv N p`: the notation is the one way to write the invariant and its code, the
namespace first.

## The plain weakest precondition

The plain weakest precondition, `WP[plain] e @ G ; E {{ Φ }}`, is against no call: the weakest
precondition of the theory of the signature (`S.theory.wpAt G`), which runs no claim. It is the
goal inside an invariant opened around an atomic expression (`iinv`, `imod` of an invariant's
masked update), and the rules and tactics of the heap apply to it as to every weakest
precondition. A triple does not apply there: its conclusion is a weakest precondition against the
calls at its knowledge, and a call does not run across the change of mask of an opened invariant
(`gwp_atomic`, `ProgramLogic/WeakestPre/WeakestPre.lean`), since the run of a claim is a step of
its program, which is not atomic.

## A triple in a proposition

Inside a proposition (`iprop(…)`, so in a precondition, a postcondition, a hypothesis of the proof
mode), a triple is Iris-Lean's persistent proposition: `{{ P }} e @ G ; E {{ v, RET w; Q }}` is
`□ ∀ Φ, P -∗ (∀ v, Q -∗ Φ w) -∗ WP e @ G ; E {{ Φ }}`, and `[{ P }] e @ G ; E [{ v, RET w; Q }]`
the same at the total weakest precondition, with no later in the continuation. It is at the
knowledge `G` that it names: a proposition does not quantify over the knowledge, and a triple that
names none is refused there. Its weakest precondition is at the hypotheses `⊥` of coinduction
(`S.wpAt G`), so it is proved as Iris proves one, `iintro !> %Φ HP HΦ`, and `wp_apply` applies it
at a goal at every hypotheses, inside a loop and after a bind (`HeapLang/Tactics.lean`, the rule
applied at `⊥`). It is the specification of a function that a specification takes, as Iris
writes it (`Tests/Interface/Iterate.lean`). A code does not take it: a weakest precondition is not
stored, a claim is, and a triple claim that `G` holds gives the triple at `G`
(`Sig.known_wp_triple`).

## The signature

The signature of a form is not written: it is found by unification, from the type the form is
expected to have (`S.iProp`), from a knowledge `G : S.Know`, from a postcondition or a body of
type `S.iProp`. When nothing gives it, as in a closed statement `⊢ WP e {{ v, ⌜φ v⌝ }}`, it is
the signature of the context, if there is one variable `S : Sig` there; otherwise the form is an
error that says so, and the statement writes its type, `⊢@{S.iProp} WP e {{ … }}`.

## A proposition where a code is expected

Where a code is expected, a proposition is accepted: `inv N P` reads `P` as a code, `code(P)`
(`Model/Formula/Notation.lean`), whose connectives are those of codes and whose leaves are codes
or propositions of the signature with their native codes (`↑P`, `Code.ofProp`), as in
`inv N (l ↦ v ∗ R)` for a code `R`. The coercion `↑P` at an expected code elaborates `P` as a
proposition of the level of that code, so that `↑(body l)` and `↑iprop(…)` need no ascription
(Lean's coercion elaborates `P` with no expected type, and an implicit signature of `P` is then
not found).

## Main statements
The syntax, and the elaborators `Sig.elabSigHole`, `Sig.elabCoeCode`, `Sig.elabInvOrCode`,
`Sig.elabKnownClaim`. -/

@[expose] public section

namespace NoStepIndex
namespace Sig
open Iris Iris.BI
open Iris.HeapLang (Exp Val)
open Formula

public meta section
open Lean Elab Term Meta

/-! ## The signature of a form -/

/-- The signature of a form of the notation: a metavariable that unification assigns, and that
is the signature of the context when nothing assigns it. -/
syntax (name := sigHole) "sig%" : term

/-- The check of a signature hole `sig%`, run when the elaboration of the term ends: the hole
named by the identifier is the signature of the context if nothing assigned it. -/
syntax (name := sigDefault) "sig_default% " ident : term

/-- The variables of the context whose type is `Sig`. -/
def sigsOfContext : MetaM (Array Expr) := do
  let mut r := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if (← instantiateMVars d.type).isConstOf ``Sig then r := r.push d.toExpr
  return r

/-- The end of the elaboration of a signature hole: the signature of the context, if unification
did not assign the hole. -/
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

/-- A signature hole: a natural metavariable of type `Sig`, with a postponed check
(`sig_default%`) that gives it the signature of the context if unification does not assign
it. -/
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

/-- The proposition `P` elaborated as a proposition of the level `L`, then its code `↑P` at `L`
as a leaf of `code(…)` takes it (`Formula.Code.elabPropLeaf`): its native code when it has a rank
in the bound, otherwise its code when it has one, as a library's handle. -/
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

/-- What is known of a claim: `known(c)` for a claim `c`, `known(WP e @ E {{ v, q }})` for a call
claim, `known(WP e @ E [{ v, q }] at n)` for a total call claim of the measure `n`,
`known(|={E₁,E₂}=> p)` for a stored update. In a code, the code of the claim. -/
scoped syntax "known(" term ")" : term
/-- What the knowledge `G` holds of a claim: `G c`, with the claim written as in `known(…)`. -/
scoped syntax "known[" term "](" term ")" : term
/-- A total call claim of the measure `n`, inside `known(…)`: `n` is a term, `at μ a` with no
parentheses. -/
scoped syntax "WP " Iris.wpExpr ppSpace wpPostcond " at " term : term
/-- A triple claim, inside `known(…)`: `{{ p }} e @ E {{ v, q }}`, the precondition `p` and the
postcondition `q` read as codes. A triple has `RET`, a triple claim has none. -/
scoped syntax texanPrecond ppSpace Iris.wpExpr ppSpace wpPostcond : term
/-- A total triple claim of the measure `n`, inside `known(…)`: `[{ p }] e @ E [{ v, q }] at n`. -/
scoped syntax totalTexanPrecond ppSpace Iris.wpExpr ppSpace wpPostcond " at " term : term

/-- The plain weakest precondition, against no call and with no hypothesis of coinduction, at the
knowledge `G` (`S.known` if it is not written): it runs no claim. -/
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
