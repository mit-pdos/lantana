module

public import NoStepIndex.Model.Formula.Meaning

/-! # Codes written as propositions

`code(P)` is the code written as the proposition `P` that it means, in the manner of Iris-Lean's
`iprop(P)` (`Iris/BI/Notation.lean`): each connective and binder of a proposition that a code has
is the constructor of codes of `Model/Formula/Connectives.lean` and `Model/Formula/Binders.lean`,
and a leaf is a code if it is one (a variable, an abbreviation of a code, the code of a claim or of
an invariant), and otherwise a proposition with a rank in the bound of the level, whose native code
`↑P` (`Code.ofProp`) it is, or a proposition with a code (`HasCode`, as a library's handle), whose
code `↑P` (`Code.ofHasCode`) it is. The notation is sugar: a code written with the constructors is
the same term.

| written | the code |
|---|---|
| `P ∗ Q`, `P -∗ Q`, `P ∨ Q`, `□ P` | `Code.sep`, `Code.wand`, `Code.or`, `Code.box` |
| `⌜φ⌝`, `True`, `False` | `Code.pure φ`, `Code.pure True`, `Code.pure False` |
| `∃ x : α, P`, `∀ x : α, P`, for a type `α` or none | `Code.existsData`, `Code.forallData` |
| `∃ x : t, P`, `∀ x : t, P`, for a type code `t` | `Code.exists t`, `Code.forall t` |
| `[∗list] x ∈ xs, P` | `Code.bigSepL (fun x => P) xs` |
| `if c then P else Q`, `if h : c then P else Q` | the conditional of the two codes |
| `fun x => P`, `(P)` | the family of codes, the code |
| a code `p` | `p` |
| a proposition `P` with a rank in the bound | `↑P` (`Code.ofProp`) |
| a proposition `P` with no rank in the bound and a code | `↑P` (`Code.ofHasCode`) |

The binders are explicit, several nested (`∃ x y, P`); a type of data is written with no universe.
A proposition has, and a code has not, the connectives `∧`, `→`, `↔`, `∗-∗`, `¬`, the modalities
`<pers>`, `<affine>`, `<absorb>`, `▷`, the big operators other than `[∗list] x ∈ xs`, and `-∗?`:
a form with one of them is read as a proposition, which is a leaf, and is refused, with the
connective named, when it is not a proposition (when a code is in it). A proposition with no rank,
or with a rank outside the bound, is its code when it has one (`HasCode`): the handle of an
invariant, whose code is that of `inv N p`, and a library's handle, which declares its code;
otherwise it is refused, with its rank, the bound and the three ways in which a leaf is a code
named (`code_rank%`).

The codes print in the same form, with Iris-Lean's precedences: `code(A ∗ B ∗ C)` for
`Code.sep A (Code.sep B C)`, and the native code or the code of a proposition `P` as `P` inside
`code(…)`, `↑P` alone. A native code whose proposition would read as a form of codes prints as a
leaf, `iprop(A ∗ B)`, or with its arrow, `↑(if c then P else Q)`, so that what is printed reads
back as the same code.

## Main statements
The syntax `code(…)`; the elaborators `Code.elabLeaf` (with `Code.elabPropLeaf`),
`Code.elabProp`, `Code.elabExists`, `Code.elabForall`, `Code.elabRank`; the delaborators
`Code.delabSep`, `Code.delabExistsData`, `Code.delabIte`, and the function `Code.unpackCode`, with
which a notation that reads its argument as a code prints it. -/

@[expose] public section

namespace NoStepIndex
namespace Formula
open Iris Iris.BI

/-- `code(P)`: the code written as the proposition `P`. -/
syntax:max (name := codeNotation) "code(" term ")" : term

namespace Code

/-- A leaf of `code(…)`: a code, or a proposition with a rank, taken as its native code. -/
syntax (name := codeLeaf) "code_leaf% " term:max : term

/-- A form of `code(…)` that only a proposition has, named by the string: the native code of the
proposition. -/
syntax (name := codeProp) "code_prop% " str ppSpace term:max : term

/-- An existential binder of `code(…)`: over a type (data) or a type code. -/
syntax (name := codeExists) "code_exists% " term:max (" : " term)? ", " term : term

/-- A universal binder of `code(…)`: over a type (data) or a type code. -/
syntax (name := codeForall) "code_forall% " term:max (" : " term)? ", " term : term

/-- The check of the rank of the native code of a proposition, run when the proposition is known:
the metavariables of its rank and of the membership of the rank in the bound. -/
syntax (name := codeRank) "code_rank% " ident ppSpace ident : term

end Code

/-! ## The forms -/

open Lean in
/-- The variable of a binder: its identifier, or `_`. -/
meta def Code.binderVar (b : Syntax) : Term :=
  let b := if b.getKind == ``Lean.binderIdent then b[0] else b
  if b.isIdent then ⟨b⟩ else ⟨mkHole b⟩

open Lean in
/-- The variables and their types of a list of explicit binders, `x y : α` or `(x : α) (y : β)`,
each variable an identifier or `_`. -/
meta def Code.explicitBinderList (bs : Syntax) : MacroM (Array (Term × Option Term)) := do
  let bs := bs[0]
  if bs.getKind == ``Lean.unbracketedExplicitBinders then
    let type? : Option Term := if bs[1].isNone then none else some ⟨bs[1][1]⟩
    return bs[0].getArgs.map fun b => (binderVar b, type?)
  else
    let mut r := #[]
    for g in bs.getArgs do
      for b in g[1].getArgs do
        r := r.push (binderVar b, some ⟨g[3]⟩)
    return r

open Lean in
/-- The variables and their types of the binders of a universal quantifier, `∀ x y : α, …` or
`∀ (x : α) (y : β), …`; only explicit binders. -/
meta def Code.forallBinderList (bs : Array Syntax) (type? : Option Term) :
    MacroM (Array (Term × Option Term)) := do
  let mut r := #[]
  for b in bs do
    if b.getKind == ``Lean.Parser.Term.explicitBinder then
      let t? : Option Term := if b[2].isNone then none else some ⟨b[2][1]⟩
      for x in b[1].getArgs do
        r := r.push (binderVar x, t?)
    else if b.isIdent || b.getKind == ``Lean.binderIdent || b.getKind == ``Lean.Parser.Term.hole
    then
      r := r.push (binderVar b, type?)
    else
      Macro.throwErrorAt b "a code quantifies with explicit binders"
  return r

open Lean in
/-- Nest the binders `xs`, innermost last, around the body `p`, with the binder form `mk`. -/
meta def Code.nestBinders (mk : Term → Option Term → Term → MacroM Term)
    (xs : Array (Term × Option Term)) (p : Term) : MacroM Term :=
  xs.foldrM (fun (x, t?) acc => mk x t? acc) p

-- A leaf: a code, or a proposition taken as its native code. The rules below take precedence.
macro_rules
  | `(code($t)) => `(code_leaf% $t)

-- The connectives and binders that a code has.
macro_rules
  | `(code(($P))) => ``((code($P)))
  | `(code($P ∗ $Q)) => ``(Formula.Code.sep code($P) code($Q))
  | `(code($P -∗ $Q)) => ``(Formula.Code.wand code($P) code($Q))
  | `(code($P ∨ $Q)) => ``(Formula.Code.or code($P) code($Q))
  | `(code(□ $P)) => ``(Formula.Code.box code($P))
  | `(code(⌜$φ⌝)) => ``(Formula.Code.pure $φ)
  | `(code(True)) => ``(Formula.Code.pure True)
  | `(code(False)) => ``(Formula.Code.pure False)
  | `(code([∗list] $x:ident ∈ $xs, $P)) => ``(Formula.Code.bigSepL (fun $x => code($P)) $xs)
  | `(code(if $c then $P else $Q)) => ``(if $c then code($P) else code($Q))
  | `(code(if $h:ident : $c then $P else $Q)) => ``(if $h:ident : $c then code($P) else code($Q))
  | `(code(fun $xs* => $P)) => ``(fun $xs* => code($P))
  | `(code(fun $xs* : $τ => $P)) => ``(fun $xs* : $τ => code($P))

macro_rules
  | `(code(∃ $xs:explicitBinders, $P)) => do
    Code.nestBinders (fun x t? acc => match t? with
        | some t => `(code_exists% $x : $t, $acc)
        | none => `(code_exists% $x, $acc))
      (← Code.explicitBinderList xs) (← `(code($P)))

macro_rules
  | `(code($stx:term)) => do
    unless stx.raw.getKind == ``Lean.Parser.Term.forall do Lean.Macro.throwUnsupported
    let type? : Option Lean.Term :=
      if stx.raw[2].isNone then none else some ⟨stx.raw[2][0][1]⟩
    let P : Lean.Term := ⟨stx.raw[4]⟩
    Code.nestBinders (fun x t? acc => match t? with
        | some t => `(code_forall% $x : $t, $acc)
        | none => `(code_forall% $x, $acc))
      (← Code.forallBinderList stx.raw[1].getArgs type?) (← `(code($P)))

-- The forms that a proposition has and a code has not: the native code of the proposition.
macro_rules
  | `(code($P ∧ $Q)) => `(code_prop% "`∧`" ($P ∧ $Q))
  | `(code($P → $Q)) => `(code_prop% "`→`" ($P → $Q))
  | `(code($P ↔ $Q)) => `(code_prop% "`↔`" ($P ↔ $Q))
  | `(code($P ∗-∗ $Q)) => `(code_prop% "`∗-∗`" ($P ∗-∗ $Q))
  | `(code($P -∗? $Q)) => `(code_prop% "`-∗?`" ($P -∗? $Q))
  | `(code(¬$P)) => `(code_prop% "`¬`" (¬$P))
  | `(code(<pers> $P)) => `(code_prop% "`<pers>`" (<pers> $P))
  | `(code(<affine> $P)) => `(code_prop% "`<affine>`" (<affine> $P))
  | `(code(<absorb> $P)) => `(code_prop% "`<absorb>`" (<absorb> $P))
  | `(code(▷ $P)) => `(code_prop% "`▷`" (▷ $P))
  | `(code([∗list] $k:ident ↦ $x:ident ∈ $xs, $P)) =>
    `(code_prop% "`[∗list] k ↦ x ∈ xs`" ([∗list] $k:ident ↦ $x:ident ∈ $xs, $P))
  | `(code([∧list] $x:ident ∈ $xs, $P)) => `(code_prop% "`[∧list]`" ([∧list] $x:ident ∈ $xs, $P))
  | `(code([∨list] $x:ident ∈ $xs, $P)) => `(code_prop% "`[∨list]`" ([∨list] $x:ident ∈ $xs, $P))
  | `(code([∗map] $x:ident ∈ $m, $P)) => `(code_prop% "`[∗map]`" ([∗map] $x:ident ∈ $m, $P))
  | `(code([∗set] $x:ident ∈ $s, $P)) => `(code_prop% "`[∗set]`" ([∗set] $x:ident ∈ $s, $P))

/-! ## The elaborators -/

public meta section
open Lean Elab Term Meta

namespace Code

/-- The level `L` of a type of codes `Code L`, up to reducible definitions (`S.Code`). -/
def levelOf? (ty : Expr) : MetaM (Option Expr) := do
  let ty ← whnfR (← instantiateMVars ty)
  if ty.isAppOfArity ``Code 10 then return some ty.appArg! else return none

/-- The type of the level `L`, `Level S A B GF r`, with its universes and arguments. -/
def levelType (L : Expr) : MetaM (List Lean.Level × Array Expr) := do
  let ty ← whnf (← inferType L)
  let .const ``Formula.Level us := ty.getAppFn | throwError "code(…): not a level:{indentExpr L}"
  return (us, ty.getAppArgs)

/-- The type of the propositions of the level `L`, `IProp I B GF`. -/
def propTypeOf (L : Expr) : MetaM Expr := do
  let (us, a) ← levelType L
  return mkAppN (.const ``IProp us) #[a[0]!, a[1]!, a[4]!, a[5]!, a[6]!, a[7]!]

/-- The native code `↑P` (`Code.ofProp`) at the level `L` of the proposition `P`, with the rank of
`P` and its membership in the bound found by `code_rank%`, once `P` is known, with an error that
names what is not found. -/
def mkNative (L P : Expr) (ref : Syntax) : TermElabM Expr := do
  let (us, a) ← levelType L
  let s ← mkFreshExprMVar a[0]!
  let hasRank := mkAppN (.const ``HasRank us) #[a[0]!, a[1]!, a[4]!, a[5]!, a[6]!, a[7]!, P, s]
  let bound := mkAppN (.const ``Formula.Level.bound us) (a.push L)
  let rankIn := mkAppN (.const ``RankIn [us[0]!]) #[a[0]!, a[1]!, s, bound]
  let h ← mkFreshExprMVar hasRank .synthetic
  let hs ← mkFreshExprMVar rankIn .synthetic
  let check ← mkFreshExprMVar (mkConst ``Unit) .syntheticOpaque
  let stx ← withRef ref `(code_rank% $(mkIdent h.mvarId!.name) $(mkIdent hs.mvarId!.name))
  registerSyntheticMVar stx check.mvarId! (.postponed (← saveContext))
  return mkAppN (.const ``Code.ofProp us) (a ++ #[L, P, s, h, hs])

/-- Whether the proposition `P`, with no metavariable, has a rank in the bound of the level `L`:
whether instance search finds its rank `s` (`HasRank P s`) and `RankIn s L.bound`. -/
def rankInBound (L P : Expr) : TermElabM Bool := do
  let (us, a) ← levelType L
  let saved ← saveState
  let s ← mkFreshExprMVar a[0]!
  let hasRank := mkAppN (.const ``HasRank us) #[a[0]!, a[1]!, a[4]!, a[5]!, a[6]!, a[7]!, P, s]
  let found ← match ← trySynthInstance hasRank with
    | .some _ =>
      let bound := mkAppN (.const ``Formula.Level.bound us) (a.push L)
      let rankIn := mkAppN (.const ``RankIn [us[0]!]) #[a[0]!, a[1]!, ← instantiateMVars s, bound]
      pure ((← trySynthInstance rankIn) matches .some _)
    | _ => pure false
  saved.restore
  return found

/-- The code `↑P` (`Code.ofHasCode`) at the level `L` of the proposition `P`, when instance
search finds its code (`HasCode L P`). -/
def ofHasCode? (L P : Expr) : TermElabM (Option Expr) := do
  let (us, a) ← levelType L
  let .some h ← trySynthInstance (mkAppN (.const ``HasCode us) (a ++ #[L, P])) | return none
  return some (mkAppN (.const ``Code.ofHasCode us) (a ++ #[L, P, h]))

/-- The code of a leaf `P` of `code(…)`, a proposition of the level `L`: its native code `↑P`
(`Code.ofProp`) when it has a rank in the bound; otherwise its code `↑P` (`Code.ofHasCode`) when
it has one (`HasCode L P`, a library's handle); otherwise the native code, whose check reports
the refusal. A proposition not yet known, for which instance search finds neither, waits for what
is not known, when it can; then it is taken as its native code, whose check decides. -/
def elabPropLeaf (L P : Expr) (ref : Syntax) : TermElabM Expr := do
  let P ← instantiateMVars P
  if ← rankInBound L P then return ← mkNative L P ref
  if let some p ← ofHasCode? L P then return p
  if P.hasExprMVar then tryPostpone
  mkNative L P ref

/-- The level of the codes that a form of `code(…)` is expected to be, or an error. -/
def expectedLevel (ety? : Option Expr) : TermElabM Expr := do
  let ety? ← ety?.mapM instantiateMVars
  let some ety := ety?.filter (!·.isMVar) |
    throwError "code(…): the type of the code is not known; write it, `(code(…) : S.Code)`"
  let some L ← levelOf? ety |
    throwError "code(…) is a code, and the expected type is not a type of codes:{indentExpr ety}"
  return L

/-- `code_leaf% t`: the leaf `t` of `code(…)`, elaborated at the expected code. A code is itself;
a proposition of the level is its native code, or its code if it has no rank in the bound and has
a code (`elabPropLeaf`); any other term is refused. A leaf that is not elaborated at the expected
code (a polymorphic proposition, as `emp`) is elaborated as a proposition of the level. -/
@[term_elab codeLeaf]
def elabLeaf : TermElab := fun stx ety? => do
  tryPostponeIfNoneOrMVar ety?
  let t : Term := ⟨stx[1]⟩
  let L ← expectedLevel ety?
  let ety := ety?.get!
  let saved ← saveState
  -- A proposition is given the type of the level's propositions before the problems it left
  -- are solved: an argument coerced to a code, as a handle given to a handle, waits for the
  -- signature that the type gives.
  let e? ← try
      some <$> (withoutErrToSorry <| withSynthesize (postpone := .partial) do
        let e ← elabTerm (← `(iprop($t))) ety
        let ty ← instantiateMVars (← inferType e)
        if (← levelOf? ty).isNone then discard <| isDefEq ty (← propTypeOf L)
        return e)
    catch _ => saved.restore; pure none
  match e? with
  | some e =>
    let ty ← instantiateMVars (← inferType e)
    if (← levelOf? ty).isSome then return ← ensureHasType ety e
    if ← isDefEq ty (← propTypeOf L) then return ← elabPropLeaf L e stx
    throwError "a leaf of a code is a code or a proposition of its level, and{indentExpr e}\n\
      has the type{indentExpr ty}"
  | none =>
    let P ← withSynthesize (postpone := .partial) <|
      elabTermEnsuringType (← `(iprop($t))) (← propTypeOf L)
    elabPropLeaf L P stx

/-- `code_prop% c t`: a form `t` of `code(…)` that only a proposition has, its connective `c`: the
proposition taken as a leaf (`elabPropLeaf`), its native code or its code, refused with the
connective named when `t` is not a proposition of the level. -/
@[term_elab codeProp]
def elabProp : TermElab := fun stx ety? => do
  tryPostponeIfNoneOrMVar ety?
  let c := (stx[1].isStrLit?).getD ""
  let t : Term := ⟨stx[2]⟩
  let L ← expectedLevel ety?
  let P ← try
      withoutErrToSorry <| withSynthesize (postpone := .partial) <|
        elabTermEnsuringType (← `(iprop($t))) (← propTypeOf L)
    catch ex =>
      throwError "a code has no {c}, and the form is not a proposition of the level of the \
        codes:{indentD ex.toMessageData}"
  elabPropLeaf L P stx

/-- Whether the annotation `τ` of a binder of `code(…)` is a type code (`Code.exists t`), not a
type of data (`Code.existsData`). -/
def isTypeCode (τ : Term) : TermElabM Bool := do
  let saved ← saveState
  try
    discard <| withoutErrToSorry <| elabType τ
    saved.restore
    return false
  catch _ =>
    saved.restore
    return true

/-- A binder of `code(…)`: the quantifier over data `data` when the annotation is a type or is not
written, the quantifier over a type code `typeCode` when it is a type code. -/
def elabBinder (data typeCode : Lean.Name) : TermElab := fun stx ety? => do
  let x : Term := ⟨stx[1]⟩
  let p : Term := ⟨stx[4]⟩
  let dataC := mkCIdentFrom stx data
  let typeCodeC := mkCIdentFrom stx typeCode
  if stx[2].isNone then
    return ← elabTermEnsuringType (← `($dataC fun $x => $p)) ety?
  let τ : Term := ⟨stx[2][1]⟩
  if ← isTypeCode τ then
    elabTermEnsuringType (← `($typeCodeC $τ fun $x => $p)) ety?
  else
    elabTermEnsuringType (← `($dataC fun ($x : $τ) => $p)) ety?

/-- `code_exists% x : τ, p`: the existential binder of `code(…)`. -/
@[term_elab codeExists]
def elabExists : TermElab := elabBinder ``Code.existsData ``Code.exists

/-- `code_forall% x : τ, p`: the universal binder of `code(…)`. -/
@[term_elab codeForall]
def elabForall : TermElab := elabBinder ``Code.forallData ``Code.forall

/-- The refusal of the leaf `P` of the level `L`, which is not a code for the reason `why`: the
three ways in which a leaf is a code, or, when `P` has a code that the leaf did not take because
the proposition was not known when it was read, how to give it. -/
def refusal (L P : Expr) (why : MessageData) : TermElabM MessageData := do
  if (← ofHasCode? L P).isSome then
    return m!"the proposition{indentExpr P}\n{why} and has a code (an instance of `HasCode`), \
      which a leaf takes when the proposition is known where it is read: give its arguments, or \
      its type `(P : S.iProp)`"
  return m!"the proposition{indentExpr P}\n{why} and no code (no instance of `HasCode`), so it is \
    not a code: a leaf of a code is a code, a proposition with a rank in the bound of the codes, \
    or a proposition with a code, as a library's handle"

/-- `code_rank% h hs`: the rank of a proposition taken as its native code (`h : HasRank P s`) and
its membership in the bound of the level (`hs : RankIn s β`), found by instance search when `P` is
known, or an error that names the proposition, its rank and the bound. -/
@[term_elab codeRank]
def elabRank : TermElab := fun stx _ => do
  let h ← instantiateMVars (.mvar ⟨stx[1].getId⟩)
  let hs ← instantiateMVars (.mvar ⟨stx[2].getId⟩)
  let hTy ← instantiateMVars (← inferType h)
  let hsTy ← instantiateMVars (← inferType hs)
  let P := hTy.getArg! 6
  if P.hasExprMVar then tryPostpone
  try
    if h.hasExprMVar then
      match ← trySynthInstance hTy with
      | .some v => discard <| isDefEq h v
      | .undef => throwError "the rank of the proposition{indentExpr P}\nis not determined"
      | .none => throwError (← refusal (hsTy.getArg! 3).appArg! P m!"has no rank (no instance \
          of `HasRank`)")
    if (← instantiateMVars hs).hasExprMVar then
      let hsTy ← instantiateMVars hsTy
      match ← trySynthInstance hsTy with
      | .some v => discard <| isDefEq hs v
      | _ => throwError (← refusal (hsTy.getArg! 3).appArg! P m!"has the rank\
          {indentExpr (hsTy.getArg! 2)}\nwhich is not in the bound{indentExpr (hsTy.getArg! 3)}\n\
          of the codes,")
  catch ex =>
    -- The metavariables are `sorry` when the error is reported, as the elaborator's own are.
    for m in [hTy.getArg! 7, h, hs] do
      let m ← instantiateMVars m
      if m.hasExprMVar then discard <| isDefEq m (← mkSorry (← inferType m) true)
    unless (← readThe Term.Context).errToSorry do throw ex
    logException ex
  return mkConst ``Unit.unit

end Code

end

/-! ## Printing -/

public meta section
open Lean PrettyPrinter Delaborator SubExpr

namespace Code

/-- Whether the syntax is a form of `code(…)` (a connective, a binder, a conditional, a family). -/
def isCodeForm (P : Term) : Bool :=
  match P with
  | `($_ ∗ $_) | `($_ -∗ $_) | `($_ ∨ $_) | `(□ $_) | `(⌜$_⌝) | `(True) | `(False)
  | `([∗list] $_:ident ∈ $_, $_) | `(if $_ then $_ else $_) | `(if $_:ident : $_ then $_ else $_)
  | `(fun $_* => $_) => true
  | _ =>
    let isExists (k : SyntaxNodeKind) := k == `Lean.«term∃_,_» || k == `Iris.BI.«term∃_,_»
    let k := P.raw.getKind
    k == ``Lean.Parser.Term.forall || isExists k ||
      (k == choiceKind && P.raw.getArgs.any (isExists ·.getKind))

/-- The form of `code(…)` of a delaborated code, as an argument of a form or of a notation that
reads its argument as a code: `x` for `code(x)`; `P` for the native code `↑P` of a proposition,
except where `P` would read as a form of codes: then `iprop(P)`, a leaf, or `↑P` if `P` is not
printed in `iprop(…)`; any other code as it is. -/
def unpackCode (stx : Term) : DelabM Term := do
  match stx with
  | `(code($x)) => return x
  | `(↑$X) =>
    let P ← unpackIprop X
    unless isCodeForm P do return P
    match X with
    | `(iprop($_)) => return X
    | _ => return stx
  | _ => return stx

/-- The delaborator of a code at the argument `i`, unpacked from `code(…)`. -/
def delabArg (i : Nat) : DelabM Term := do
  unpackCode (← withNaryArg i delab)

/-- Run the delaborator `d` when notation is printed and arguments are not all explicit. -/
def whenNotation (d : Delab) : Delab :=
  whenPPOption getPPNotation do
    guard !(← getPPOption getPPExplicit)
    d

/-- `Code.sep p q`: `code(p ∗ q)`. -/
@[delab app.NoStepIndex.Formula.Code.sep]
def delabSep : Delab := whenNotation do
  guard ((← getExpr).getAppNumArgs == 15)
  `(code($(← delabArg 13) ∗ $(← delabArg 14)))

/-- `Code.wand p q`: `code(p -∗ q)`. -/
@[delab app.NoStepIndex.Formula.Code.wand]
def delabWand : Delab := whenNotation do
  guard ((← getExpr).getAppNumArgs == 15)
  `(code($(← delabArg 13) -∗ $(← delabArg 14)))

/-- `Code.or p q`: `code(p ∨ q)`. -/
@[delab app.NoStepIndex.Formula.Code.or]
def delabOr : Delab := whenNotation do
  guard ((← getExpr).getAppNumArgs == 15)
  `(code($(← delabArg 13) ∨ $(← delabArg 14)))

/-- `Code.box p`: `code(□ p)`. -/
@[delab app.NoStepIndex.Formula.Code.box]
def delabBox : Delab := whenNotation do
  guard ((← getExpr).getAppNumArgs == 14)
  `(code(□ $(← delabArg 13)))

/-- `Code.pure φ`: `code(⌜φ⌝)`, and `code(True)`, `code(False)`. -/
@[delab app.NoStepIndex.Formula.Code.pure]
def delabPure : Delab := whenNotation do
  let e ← getExpr
  guard (e.getAppNumArgs == 14)
  let φ := e.getArg! 13
  if φ.isConstOf ``True then `(code($(mkIdent `True)))
  else if φ.isConstOf ``False then `(code($(mkIdent `False)))
  else `(code(⌜$(← withNaryArg 13 delab)⌝))

/-- A quantifier over data: `code(∃ x, p)`, `code(∀ x, p)`, nested ones of the same kind in one
binder list. -/
def delabDataBinder (isExists : Bool) : Delab := whenNotation do
  let e ← getExpr
  guard (e.getAppNumArgs == 14 && (e.getArg! 13).isLambda)
  withNaryArg 13 <| withBindingBodyUnusedName fun x => do
    let x : Ident := ⟨x⟩
    let p ← unpackCode (← delab)
    if isExists then
      match p with
      | `(∃ $y:ident $[$ys:ident]*, $q) => `(code(∃ $x:ident $y:ident $[$ys:ident]*, $q))
      | _ => `(code(∃ $x:ident, $p))
    else
      match p with
      | `(∀ $y:ident $[$ys:ident]*, $q) => `(code(∀ $x:ident $y:ident $[$ys:ident]*, $q))
      | _ => `(code(∀ $x:ident, $p))

/-- `Code.existsData fun x => p`: `code(∃ x, p)`. -/
@[delab app.NoStepIndex.Formula.Code.existsData]
def delabExistsData : Delab := delabDataBinder true

/-- `Code.forallData fun x => p`: `code(∀ x, p)`. -/
@[delab app.NoStepIndex.Formula.Code.forallData]
def delabForallData : Delab := delabDataBinder false

/-- A quantifier over a type code `t`: `code(∃ x : t, p)`, `code(∀ x : t, p)`. -/
def delabTypeCodeBinder (isExists : Bool) : Delab := whenNotation do
  let e ← getExpr
  guard (e.getAppNumArgs == 15 && (e.getArg! 14).isLambda)
  let t ← withNaryArg 13 delab
  withNaryArg 14 <| withBindingBodyUnusedName fun x => do
    let x : Ident := ⟨x⟩
    let p ← unpackCode (← delab)
    if isExists then `(code(∃ $x:ident : $t, $p)) else `(code(∀ $x:ident : $t, $p))

/-- `Code.exists t fun x => p`: `code(∃ x : t, p)`. -/
@[delab app.NoStepIndex.Formula.Code.exists]
def delabExists : Delab := delabTypeCodeBinder true

/-- `Code.forall t fun x => p`: `code(∀ x : t, p)`. -/
@[delab app.NoStepIndex.Formula.Code.forall]
def delabForall : Delab := delabTypeCodeBinder false

/-- `Code.bigSepL (fun x => p) xs`: `code([∗list] x ∈ xs, p)`. -/
@[delab app.NoStepIndex.Formula.Code.bigSepL]
def delabBigSepL : Delab := whenNotation do
  let e ← getExpr
  guard (e.getAppNumArgs == 16 && (e.getArg! 14).isLambda)
  let xs ← withNaryArg 15 delab
  withNaryArg 14 <| withBindingBodyUnusedName fun x => do
    `(code([∗list] $(⟨x⟩):ident ∈ $xs, $(← unpackCode (← delab))))

/-- A conditional of two codes: `code(if c then p else q)`. -/
@[delab app.ite]
def delabIte : Delab := whenNotation do
  let e ← getExpr
  guard (e.getAppNumArgs == 5)
  guard (← levelOf? (e.getArg! 0)).isSome
  let c ← withNaryArg 1 delab
  let p ← delabArg 3
  let q ← delabArg 4
  `(code(if $c then $p else $q))

end Code

end

end Formula
end NoStepIndex

end
