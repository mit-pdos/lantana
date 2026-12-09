/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.

Adapted from Iris-Lean's `Iris.BI.WeakestPre`, whose header reads:
  Copyright (c) The Iris-Lean Contributors
  Released under Apache 2.0 license as described in the file LICENSE.
Modified by the Lantana-Lean Contributors; the module documentation describes the changes.
-/
module

public import Iris.BI
public import Iris.BI.WeakestPre
public import Lantana.Init

/-! # Notations for the liveness weakest precondition

After Iris-Lean's `WP` notations (`Iris.BI.WeakestPre`): `lWP⟨r, g⟩ e @ s; i; E {{ Φ }}` is
`Lwp.lwp r g s i E e Φ` for thread `i` with coinduction hypotheses `r` and `g`, and
`lWP e @ s; i; E {{ Φ }}` is `Lwp.lwp Lwp.noHyp Lwp.noHyp s i E e Φ`; without `s`, `NotStuck`
(`?{{ Φ }}` for `MaybeStuck`); without `E`, `⊤`. Texan triples
`l{{{ P }}} e @ i; E l{{{ x y, RET v; Q }}}` are
`∀ Φ, P -∗ (∀ x y, Q -∗ Φ v) -∗ lWP e @ i; E {{ Φ }}` (persistent, `□`, inside `iprop`; no `▷`,
unlike Iris's), and `l⟨r, g⟩{{{ P }}} e @ i; E l{{{ x y, RET v; Q }}}` the same at `lWP⟨r, g⟩`;
both are delaborated back. See `docs/program-logic.md`, §2.
-/

@[expose] public section

namespace Lantana

open Iris Lean

/-- The liveness weakest precondition, with a stuckness `A`, a thread id `B` and coinduction
hypotheses `H`, the first usable now and the second after a step. -/
class Lwp (PROP Expr : Type _) (Val : outParam (Type _)) (A B : Type _)
    (H : outParam (Type _)) where
  lwp : H → H → A → B → CoPset → Expr → (Val → PROP) → PROP
  /-- The empty hypothesis. -/
  noHyp : H

/-- The judgment at the empty hypotheses: the plain notation elaborates to its unfolding. -/
def Lwp.plain {PROP Expr Val A B H : Type _} [self : Lwp PROP Expr Val A B H] (s : A) (i : B)
    (E : CoPset) (e : Expr) (Φ : Val → PROP) : PROP :=
  self.lwp self.noHyp self.noHyp s i E e Φ

/-- `e @ s ; i ; E`, `e @ i ; E`, `e @ i`, each optionally followed by `?` (`MaybeStuck`). -/
syntax lwpExpr := term:max " @ " term:max (" ; " term:max)? (" ; " term:max)? (" ?")?

declare_syntax_cat lwpPostcondInner
syntax ident ", " term : lwpPostcondInner
syntax term : lwpPostcondInner

declare_syntax_cat lwpPostcond
syntax "{" noWs "{ " lwpPostcondInner " }" noWs "}" : lwpPostcond

syntax (name := lwp) "lWP " lwpExpr ppSpace lwpPostcond : term
syntax (name := lwpHyp) "lWP⟨" term ", " term "⟩ " lwpExpr ppSpace lwpPostcond : term

syntax lwpTexanPostcondInner :=
  ((ppSpace (binderIdent <|> bracketedBinder))+ ", ")? " RET " term:min "; " term:min

declare_syntax_cat lwpTexanPostcond
syntax "l{{{ " lwpTexanPostcondInner " }}}" : lwpTexanPostcond
declare_syntax_cat lwpTexanPrecond
syntax "l{{{ " term:min " }}}" : lwpTexanPrecond
/-- The precondition of a texan triple at the hypotheses `r` and `g`, written with no space
before `{{{`. -/
syntax "l⟨" term ", " term "⟩{{{ " term:min " }}}" : lwpTexanPrecond

syntax (name := lwpTexanTriple) lwpTexanPrecond ppSpace lwpExpr ppSpace lwpTexanPostcond : term

/-- The expression, stuckness, thread id and mask of an `lwpExpr`. -/
meta def parseLwpExpr : TSyntax ``lwpExpr →
    MacroM (TSyntax `term × TSyntax `term × TSyntax `term × TSyntax `term) := fun
  | `(lwpExpr| $e @ $a $[; $b]? $[; $c]? $[?%$q]?) => do
    let stuck ← if q.isSome then `(Stuckness.MaybeStuck) else `(Stuckness.NotStuck)
    match b, c with
    | some i, some E =>
      if q.isSome then Macro.throwError "lWP: `?` cannot be combined with an explicit stuckness"
      return (e, a, i, E)
    | some E, none => return (e, stuck, a, E)
    | none, none => return (e, stuck, a, ←`(⊤))
    | none, some _ => Macro.throwUnsupported
  | _ => Macro.throwUnsupported

meta def parseLwpPostcondInner (stx : TSyntax `lwpPostcondInner) : MacroM (TSyntax `term) := do
  match stx with
  | `(lwpPostcondInner| $v:ident, $Φ:term) => `(fun $v => iprop($Φ))
  | `(lwpPostcondInner| $Φ:term) => return iprop(Φ)
  | _ => Macro.throwUnsupported

/-- The plain judgment is elaborated as `Lwp.plain` and unfolded, so that both empty hypotheses
are `Lwp.noHyp` of the instance found for `Lwp.lwp` (`Lwp.noHyp` alone does not determine it). -/
@[term_elab lwp]
meta def elabLwp : Elab.Term.TermElab := fun stx ty? => do
  match stx with
  | `(lWP%$tk $expr $postcond) =>
    let (e, s, i, E) ← Elab.liftMacroM <| parseLwpExpr expr
    let `(lwpPostcond| {{ $inner:lwpPostcondInner }}) := postcond |
      Elab.throwUnsupportedSyntax
    let Φ ← Elab.liftMacroM <| parseLwpPostcondInner inner
    let t ← Elab.Term.elabTerm (← `($(BI.wrapIpropSpan tk stx ``Lwp.plain) $s $i $E $e $Φ)) ty?
    let some t ← Meta.unfoldDefinition? (← instantiateMVars t) |
      throwError "lWP: cannot unfold `Lwp.plain`"
    return t.headBeta
  | _ => Elab.throwUnsupportedSyntax

@[macro lwpHyp]
meta def lwpHypMacro : Macro := fun stx => do
  match stx with
  | `(lWP⟨%$tk $r, $g⟩ $expr $postcond) =>
    let (e, s, i, E) ← parseLwpExpr expr
    let `(lwpPostcond| {{ $inner:lwpPostcondInner }}) := postcond | Macro.throwUnsupported
    let Φ ← parseLwpPostcondInner inner
    `($(BI.wrapIpropSpan tk stx ``Lwp.lwp) $r $g $s $i $E $e $Φ)
  | _ => Macro.throwUnsupported

private meta def transformTexanBinders
    (xs : Array (TSyntax [`Lean.binderIdent, `Lean.Parser.Term.bracketedBinder])) :
    MacroM <| TSyntaxArray [`ident, `Lean.Parser.Term.hole, `Lean.Parser.Term.bracketedBinder] :=
  xs.mapM fun
    | `(binderIdent|_) => `(hole|_)
    | `(binderIdent|$i:ident) => `(ident|$i)
    | `(bracketedBinder|$x) => `(bracketedBinder|$x)

meta def parseLwpTexanTriple : Syntax → MacroM Term
  | `($pre:lwpTexanPrecond $lwpExpr l{{{ $[$[$xs]* ,]? RET $pat ; $Q:term }}}) => do
    let k ← match xs with
      | some xs =>
        let xs ← transformTexanBinders xs
        `(iprop(∀ $xs*, $Q:term -∗ Φ $pat))
      | none => `($Q:term -∗ Φ $pat)
    match pre with
    | `(lwpTexanPrecond| l{{{ $P:term }}}) => `(∀ Φ, $P -∗ $k -∗ (lWP $lwpExpr {{ Φ }}))
    | `(lwpTexanPrecond| l⟨$r, $g⟩{{{ $P:term }}}) =>
      `(∀ Φ, $P -∗ $k -∗ (lWP⟨$r, $g⟩ $lwpExpr {{ Φ }}))
    | _ => Macro.throwUnsupported
  | _ => Macro.throwUnsupported

/-- Inside `iprop`, a texan triple is persistent (`□`). -/
@[macro Iris.BI.iprop]
meta def lwpTexanTripleIprop : Macro
  | `(iprop($P)) => do `(iprop(□ $(← parseLwpTexanTriple P)))
  | _ => Macro.throwUnsupported

/-- As a term, a texan triple is a validity statement. -/
@[macro lwpTexanTriple]
meta def lwpTexanTripleTerm : Macro
  | P => do `(⊢ $(← parseLwpTexanTriple P))

meta def unexpandLwpPostcondInner : TSyntax `term →
    PrettyPrinter.UnexpandM (TSyntax `lwpPostcondInner)
  | `(fun $v:ident => iprop($Φ:term)) => `(lwpPostcondInner|$v:ident, $Φ:term)
  | `(iprop($Φ:term)) => `(lwpPostcondInner| $Φ:term)
  | `(fun $v:ident => $Φ:term) => `(lwpPostcondInner|$v:ident, $Φ:term)
  | `($Φ:term) => `(lwpPostcondInner| $Φ:term)

meta def makeLwpExpr (s i E e : TSyntax `term) : PrettyPrinter.UnexpandM (TSyntax ``lwpExpr) := do
  match s, E with
  | `(Stuckness.NotStuck), `(⊤) => `(lwpExpr| $e:term @ $i:term)
  | `(Stuckness.NotStuck), E => `(lwpExpr| $e:term @ $i:term ; $E:term)
  | `(Stuckness.MaybeStuck), `(⊤) => `(lwpExpr| $e:term @ $i:term ?)
  | `(Stuckness.MaybeStuck), E => do
    -- `$E:term ?` would read the `?` as part of the antiquotation.
    let stx ← `(lwpExpr| $e:term @ $i:term ; $E:term)
    return ⟨stx.raw.setArg 5 (mkNullNode #[mkAtom "?"])⟩
  | s, E => `(lwpExpr| $e:term @ $s:term ; $i:term ; $E:term)

/-- The syntax is an application of `Lwp.noHyp`. -/
meta def isNoHyp : TSyntax `term → Bool
  | `($f:ident) => f.getId.isSuffixOf ``Lwp.noHyp
  | `($f:ident $_*) => f.getId.isSuffixOf ``Lwp.noHyp
  | _ => false

@[app_unexpander Lwp.lwp]
meta def unexpanderLwp : PrettyPrinter.Unexpander
  | `($_lwp $r $g $s $i $E $e $Φ) => do
    let lwpExpr ← makeLwpExpr s i E e
    let inner ← unexpandLwpPostcondInner Φ
    if isNoHyp r && isNoHyp g then `(lWP $lwpExpr {{ $inner }})
    else `(lWP⟨$r, $g⟩ $lwpExpr {{ $inner }})
  | _ => throw ()

/-- `Lwp.noHyp` without its type arguments. -/
@[app_unexpander Lwp.noHyp]
meta def unexpanderNoHyp : PrettyPrinter.Unexpander
  | `($f $_ $_ $_ $_ $args*) => if args.isEmpty then pure f else `($f $args*)
  | _ => throw ()

section Delab

open PrettyPrinter.Delaborator SubExpr

/-- `e` is `∀ x y, Q -∗ Φ v` where `Φ` is the loose variable `k`, free in neither `Q` nor `v`. -/
meta partial def isLwpTexanPost (k : Nat) (e : Expr) : Bool :=
  if e.isAppOfArity ``BI.BIBase.wand 4 then
    match e.appArg! with
    | .app (.bvar j) v => j == k && !(e.getArg! 2).hasLooseBVar k && !v.hasLooseBVar k
    | _ => false
  else if e.isAppOfArity ``BI.BIBase.forall 4 then
    match e.appArg! with
    | .lam _ _ b _ => isLwpTexanPost (k + 1) b
    | _ => false
  else false

/-- `e` is `∀ Φ, P -∗ (∀ x y, Q -∗ Φ v) -∗ lWP⟨r, g⟩ e @ s; i; E {{ Φ }}`. -/
meta def isLwpTexanTriple (e : Expr) : Bool :=
  e.isAppOfArity ``BI.BIBase.forall 4 &&
    match e.appArg! with
    | .lam _ _ b _ =>
      b.isAppOfArity ``BI.BIBase.wand 4 && !(b.getArg! 2).hasLooseBVar 0 &&
        (b.getArg! 3).isAppOfArity ``BI.BIBase.wand 4 &&
        isLwpTexanPost 0 ((b.getArg! 3).getArg! 2) &&
        let w := (b.getArg! 3).getArg! 3
        w.isAppOfArity ``Lwp.lwp 14 && w.getArg! 13 == .bvar 0 &&
          (List.range 13).all fun j => !(w.getArg! j).hasLooseBVar 0
    | _ => false

/-- The binders, the postcondition and the value of `∀ x y, Q -∗ Φ v`. -/
meta partial def delabLwpTexanPost : DelabM (Array Ident × Term × Term) := do
  if (← getExpr).isAppOfArity ``BI.BIBase.wand 4 then
    return (#[], ← BI.unpackIprop (← withNaryArg 2 delab), ← withNaryArg 3 <| withAppArg delab)
  withNaryArg 3 <| withBindingBodyUnusedName fun x => do
    let (xs, Q, v) ← delabLwpTexanPost
    return (#[⟨x⟩] ++ xs, Q, v)

/-- The texan triple at the current position (checked by `isLwpTexanTriple`), plain if both
hypotheses are `Lwp.noHyp`. -/
meta def delabLwpTexanTriple : DelabM Term := do
  unless isLwpTexanTriple (← getExpr) do failure
  withNaryArg 3 <| withBindingBodyUnusedName fun _ => do
  let P ← BI.unpackIprop (← withNaryArg 2 delab)
  withNaryArg 3 do
  let (xs, Q, v) ← withNaryArg 2 delabLwpTexanPost
  withNaryArg 3 do
  let w ← getExpr
  let args ← (List.range 6).toArray.mapM fun j => withNaryArg (7 + j) delab
  let .ok lwpExpr _ := (makeLwpExpr args[2]! args[3]! args[4]! args[5]!).run .missing |>.run ()
    | failure
  let xs : TSyntaxArray [`Lean.binderIdent, ``Parser.Term.bracketedBinder] ←
    xs.mapM fun x => return ⟨(← `(binderIdent| $x:ident)).raw⟩
  let post ← if xs.isEmpty then `(lwpTexanPostcond| l{{{ RET $v; $Q }}})
    else `(lwpTexanPostcond| l{{{ $xs*, RET $v; $Q }}})
  if (w.getArg! 7).isAppOf ``Lwp.noHyp && (w.getArg! 8).isAppOf ``Lwp.noHyp then
    `(l{{{ $P }}} $lwpExpr:lwpExpr $post:lwpTexanPostcond)
  else
    `(l⟨$(args[0]!), $(args[1]!)⟩{{{ $P }}} $lwpExpr:lwpExpr $post:lwpTexanPostcond)

/-- `⊢ ∀ Φ, P -∗ (∀ x, Q -∗ Φ v) -∗ lWP⟨r, g⟩ …` is the texan triple as a term. -/
@[app_delab BI.BIBase.EmpValid]
meta def delabEmpValidLwpTexanTriple : Delab :=
  whenPPOption getPPNotation <| withOverApp 3 <| withAppArg delabLwpTexanTriple

/-- `□ ∀ Φ, P -∗ (∀ x, Q -∗ Φ v) -∗ lWP⟨r, g⟩ …` is the texan triple inside `iprop`. -/
@[app_delab BI.BIBase.intuitionistically]
meta def delabIntuitionisticallyLwpTexanTriple : Delab :=
  whenPPOption getPPNotation <| withOverApp 3 do `(iprop($(← withAppArg delabLwpTexanTriple)))

end Delab

end Lantana
