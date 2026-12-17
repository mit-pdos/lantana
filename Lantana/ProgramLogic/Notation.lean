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

After Iris-Lean's `WP` notations (`Iris.BI.WeakestPre`): `lWP[J]⟨r, g⟩ e @ s; i; E {{ Φ }}` is
`Lwp.lwp J r g s i E e Φ` for thread `i` against the call specification `J` with coinduction
hypotheses `r` and `g`; `lWP[J] e @ s; i; E {{ Φ }}` is it at the empty hypotheses `Lwp.noHyp`,
and `lWP⟨r, g⟩ e @ s; i; E {{ Φ }}`, `lWP e @ s; i; E {{ Φ }}` are the two at the empty
specification `Lwp.noSpec`. Without `s`, `NotStuck` (`?{{ Φ }}` for `MaybeStuck`); without `E`,
`⊤`. Texan triples `l{{{ P }}} e @ i; E l{{{ x y, RET v; Q }}}` are
`∀ Φ, P -∗ (∀ x y, Q -∗ Φ v) -∗ lWP e @ i; E {{ Φ }}` (persistent, `□`, inside `iprop`; no `▷`,
unlike Iris's); `l⟨r, g⟩{{{ P }}}`, `l⟦J⟧{{{ P }}}` and `l⟦J⟧⟨r, g⟩{{{ P }}}` are the same at
`lWP⟨r, g⟩`, `lWP[J]` and `lWP[J]⟨r, g⟩` (`l[` would be read in `l[i]`). All are delaborated
back. See `docs/program-logic.md`, §2.
-/

@[expose] public section

namespace Lantana

open Iris Lean

/-- The liveness weakest precondition, with a stuckness `A`, a thread id `B`, a call
specification `S` and coinduction hypotheses `H`, the first usable now and the second after a
step. -/
class Lwp (PROP Expr : Type _) (Val : outParam (Type _)) (A B : Type _)
    (H : outParam (Type _)) (S : outParam (Type _)) where
  /-- The judgment at a call specification, the hypotheses usable now and after a step, a
  stuckness, a thread, a mask, an expression and a postcondition. -/
  lwp : S → H → H → A → B → CoPset → Expr → (Val → PROP) → PROP
  /-- The empty hypothesis. -/
  noHyp : H
  /-- The empty call specification. -/
  noSpec : S

/-! The positions of the arguments in an application of `Lwp.lwp`, read by the tactic `lwp_coind`
and the delaborators: the seven parameters of the class and its instance, then `J r g s i E e Φ`. -/

/-- The number of arguments of `Lwp.lwp` in a full application. -/
meta def Lwp.arity : Nat := 16

/-- The position of the instance of `Lwp` among the arguments of `Lwp.lwp`. -/
meta def Lwp.instArg : Nat := 7

/-- The position of the call specification `J`; `r g s i E e` follow it in order. -/
meta def Lwp.specArg : Nat := 8

/-- The position of the hypothesis `r`, usable now. -/
meta def Lwp.nowArg : Nat := 9

/-- The position of the hypothesis `g`, usable after a step. -/
meta def Lwp.laterArg : Nat := 10

/-- The position of the postcondition `Φ`, the last argument. -/
meta def Lwp.postArg : Nat := 15

/-- The judgment at the empty specification and hypotheses: the plain notation elaborates to its
unfolding. -/
def Lwp.plain {PROP Expr Val A B H S : Type _} [self : Lwp PROP Expr Val A B H S] (s : A) (i : B)
    (E : CoPset) (e : Expr) (Φ : Val → PROP) : PROP :=
  self.lwp self.noSpec self.noHyp self.noHyp s i E e Φ

/-- The judgment at the empty specification: `lWP⟨r, g⟩` elaborates to its unfolding. -/
def Lwp.hyp {PROP Expr Val A B H S : Type _} [self : Lwp PROP Expr Val A B H S] (r g : H) (s : A)
    (i : B) (E : CoPset) (e : Expr) (Φ : Val → PROP) : PROP :=
  self.lwp self.noSpec r g s i E e Φ

/-- The judgment at the empty hypotheses: `lWP[J]` elaborates to its unfolding. -/
def Lwp.spec {PROP Expr Val A B H S : Type _} [self : Lwp PROP Expr Val A B H S] (J : S) (s : A)
    (i : B) (E : CoPset) (e : Expr) (Φ : Val → PROP) : PROP :=
  self.lwp J self.noHyp self.noHyp s i E e Φ

/-- `e @ s ; i ; E`, `e @ i ; E`, `e @ i`, each optionally followed by `?` (`MaybeStuck`). -/
syntax lwpExpr := term:max " @ " term:max (" ; " term:max)? (" ; " term:max)? (" ?")?

declare_syntax_cat lwpPostcondInner
syntax ident ", " term : lwpPostcondInner
syntax term : lwpPostcondInner

declare_syntax_cat lwpPostcond
syntax "{" noWs "{ " lwpPostcondInner " }" noWs "}" : lwpPostcond

syntax (name := lwp) "lWP " lwpExpr ppSpace lwpPostcond : term
syntax (name := lwpHyp) "lWP⟨" term ", " term "⟩ " lwpExpr ppSpace lwpPostcond : term
syntax (name := lwpSpec) "lWP[" term "] " lwpExpr ppSpace lwpPostcond : term
syntax (name := lwpSpecHyp)
  "lWP[" term "]" noWs "⟨" term ", " term "⟩ " lwpExpr ppSpace lwpPostcond : term

syntax lwpTexanPostcondInner :=
  ((ppSpace (binderIdent <|> bracketedBinder))+ ", ")? " RET " term:min "; " term:min

declare_syntax_cat lwpTexanPostcond
syntax "l{{{ " lwpTexanPostcondInner " }}}" : lwpTexanPostcond
declare_syntax_cat lwpTexanPrecond
syntax "l{{{ " term:min " }}}" : lwpTexanPrecond
/-- The precondition of a texan triple at the hypotheses `r` and `g`, written with no space
before `{{{`. -/
syntax "l⟨" term ", " term "⟩{{{ " term:min " }}}" : lwpTexanPrecond
/-- The precondition of a texan triple against the call specification `J`. -/
syntax "l⟦" term "⟧{{{ " term:min " }}}" : lwpTexanPrecond
/-- The precondition of a texan triple against `J` at the hypotheses `r` and `g`. -/
syntax "l⟦" term "⟧⟨" term ", " term "⟩{{{ " term:min " }}}" : lwpTexanPrecond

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

/-- The expression, stuckness, thread id, mask and postcondition of a judgment. -/
meta def parseLwpArgs (expr : TSyntax ``lwpExpr) (postcond : TSyntax `lwpPostcond) :
    MacroM (Array Term) := do
  let (e, s, i, E) ← parseLwpExpr expr
  let `(lwpPostcond| {{ $inner:lwpPostcondInner }}) := postcond | Macro.throwUnsupported
  let Φ ← parseLwpPostcondInner inner
  return #[s, i, E, e, Φ]

/-- Elaborates `c args` and unfolds `c`, so that the empty specification and hypotheses are
`Lwp.noSpec` and `Lwp.noHyp` of the instance found for `Lwp.lwp` (alone they do not determine
it). -/
meta def elabLwpUnfolding (tk stx : Syntax) (c : Name) (args : Array Term)
    (ty? : Option Lean.Expr) : Elab.TermElabM Lean.Expr := do
  let t ← Elab.Term.elabTerm (← `($(BI.wrapIpropSpan tk stx c) $args*)) ty?
  let some t ← Meta.unfoldDefinition? (← instantiateMVars t) |
    throwError "lWP: cannot unfold `{c}`"
  return t.headBeta

/-- The plain judgment is elaborated as `Lwp.plain` and unfolded. -/
@[term_elab lwp]
meta def elabLwp : Elab.Term.TermElab := fun stx ty? => do
  match stx with
  | `(lWP%$tk $expr $postcond) =>
    let args ← Elab.liftMacroM <| parseLwpArgs expr postcond
    elabLwpUnfolding tk stx ``Lwp.plain args ty?
  | _ => Elab.throwUnsupportedSyntax

/-- The judgment at the empty specification is elaborated as `Lwp.hyp` and unfolded. -/
@[term_elab lwpHyp]
meta def elabLwpHyp : Elab.Term.TermElab := fun stx ty? => do
  match stx with
  | `(lWP⟨%$tk $r, $g⟩ $expr $postcond) =>
    let args ← Elab.liftMacroM <| parseLwpArgs expr postcond
    elabLwpUnfolding tk stx ``Lwp.hyp (#[r, g] ++ args) ty?
  | _ => Elab.throwUnsupportedSyntax

/-- The judgment at the empty hypotheses is elaborated as `Lwp.spec` and unfolded. -/
@[term_elab lwpSpec]
meta def elabLwpSpec : Elab.Term.TermElab := fun stx ty? => do
  match stx with
  | `(lWP[%$tk $J] $expr $postcond) =>
    let args ← Elab.liftMacroM <| parseLwpArgs expr postcond
    elabLwpUnfolding tk stx ``Lwp.spec (#[J] ++ args) ty?
  | _ => Elab.throwUnsupportedSyntax

@[macro lwpSpecHyp]
meta def lwpSpecHypMacro : Macro := fun stx => do
  match stx with
  | `(lWP[%$tk $J]⟨$r, $g⟩ $expr $postcond) =>
    let args ← parseLwpArgs expr postcond
    `($(BI.wrapIpropSpan tk stx ``Lwp.lwp) $J $r $g $args*)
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
    | `(lwpTexanPrecond| l⟦$J⟧{{{ $P:term }}}) =>
      `(∀ Φ, $P -∗ $k -∗ (lWP[$J] $lwpExpr {{ Φ }}))
    | `(lwpTexanPrecond| l⟦$J⟧⟨$r, $g⟩{{{ $P:term }}}) =>
      `(∀ Φ, $P -∗ $k -∗ (lWP[$J]⟨$r, $g⟩ $lwpExpr {{ Φ }}))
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

/-- The syntax is an application of the constant `c`. -/
meta def isAppOfConst (c : Name) : TSyntax `term → Bool
  | `($f:ident) => f.getId.isSuffixOf c
  | `($f:ident $_*) => f.getId.isSuffixOf c
  | _ => false

/-- The syntax is an application of `Lwp.noHyp`. -/
meta def isNoHyp : TSyntax `term → Bool := isAppOfConst ``Lwp.noHyp

/-- The syntax is an application of `Lwp.noSpec`. -/
meta def isNoSpec : TSyntax `term → Bool := isAppOfConst ``Lwp.noSpec

@[app_unexpander Lwp.lwp]
meta def unexpanderLwp : PrettyPrinter.Unexpander
  | `($_lwp $J $r $g $s $i $E $e $Φ) => do
    let lwpExpr ← makeLwpExpr s i E e
    let inner ← unexpandLwpPostcondInner Φ
    match isNoSpec J, isNoHyp r && isNoHyp g with
    | true, true => `(lWP $lwpExpr {{ $inner }})
    | true, false => `(lWP⟨$r, $g⟩ $lwpExpr {{ $inner }})
    | false, true => `(lWP[$J] $lwpExpr {{ $inner }})
    | false, false => `(lWP[$J]⟨$r, $g⟩ $lwpExpr {{ $inner }})
  | _ => throw ()

/-- `Lwp.noHyp` without its type arguments. -/
@[app_unexpander Lwp.noHyp]
meta def unexpanderNoHyp : PrettyPrinter.Unexpander
  | `($f $_ $_ $_ $_ $args*) => if args.isEmpty then pure f else `($f $args*)
  | _ => throw ()

/-- `Lwp.noSpec` without its type arguments. -/
@[app_unexpander Lwp.noSpec]
meta def unexpanderNoSpec : PrettyPrinter.Unexpander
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

/-- `e` is `∀ Φ, P -∗ (∀ x y, Q -∗ Φ v) -∗ lWP[J]⟨r, g⟩ e @ s; i; E {{ Φ }}`. -/
meta def isLwpTexanTriple (e : Expr) : Bool :=
  e.isAppOfArity ``BI.BIBase.forall 4 &&
    match e.appArg! with
    | .lam _ _ b _ =>
      b.isAppOfArity ``BI.BIBase.wand 4 && !(b.getArg! 2).hasLooseBVar 0 &&
        (b.getArg! 3).isAppOfArity ``BI.BIBase.wand 4 &&
        isLwpTexanPost 0 ((b.getArg! 3).getArg! 2) &&
        let w := (b.getArg! 3).getArg! 3
        w.isAppOfArity ``Lwp.lwp Lwp.arity && w.getArg! Lwp.postArg == .bvar 0 &&
          (List.range Lwp.postArg).all fun j => !(w.getArg! j).hasLooseBVar 0
    | _ => false

/-- The binders, the postcondition and the value of `∀ x y, Q -∗ Φ v`. -/
meta partial def delabLwpTexanPost : DelabM (Array Ident × Term × Term) := do
  if (← getExpr).isAppOfArity ``BI.BIBase.wand 4 then
    return (#[], ← BI.unpackIprop (← withNaryArg 2 delab), ← withNaryArg 3 <| withAppArg delab)
  withNaryArg 3 <| withBindingBodyUnusedName fun x => do
    let (xs, Q, v) ← delabLwpTexanPost
    return (#[⟨x⟩] ++ xs, Q, v)

/-- The texan triple at the current position (checked by `isLwpTexanTriple`), without the
specification if it is `Lwp.noSpec` and without the hypotheses if both are `Lwp.noHyp`. -/
meta def delabLwpTexanTriple : DelabM Term := do
  unless isLwpTexanTriple (← getExpr) do failure
  withNaryArg 3 <| withBindingBodyUnusedName fun _ => do
  let P ← BI.unpackIprop (← withNaryArg 2 delab)
  withNaryArg 3 do
  let (xs, Q, v) ← withNaryArg 2 delabLwpTexanPost
  withNaryArg 3 do
  let w ← getExpr
  let args ← (List.range (Lwp.postArg - Lwp.specArg)).toArray.mapM fun j =>
    withNaryArg (Lwp.specArg + j) delab
  let .ok lwpExpr _ := (makeLwpExpr args[3]! args[4]! args[5]! args[6]!).run .missing |>.run ()
    | failure
  let xs : TSyntaxArray [`Lean.binderIdent, ``Parser.Term.bracketedBinder] ←
    xs.mapM fun x => return ⟨(← `(binderIdent| $x:ident)).raw⟩
  let post ← if xs.isEmpty then `(lwpTexanPostcond| l{{{ RET $v; $Q }}})
    else `(lwpTexanPostcond| l{{{ $xs*, RET $v; $Q }}})
  let noSpec := (w.getArg! Lwp.specArg).isAppOf ``Lwp.noSpec
  let noHyp := (w.getArg! Lwp.nowArg).isAppOf ``Lwp.noHyp &&
    (w.getArg! Lwp.laterArg).isAppOf ``Lwp.noHyp
  match noSpec, noHyp with
  | true, true => `(l{{{ $P }}} $lwpExpr:lwpExpr $post:lwpTexanPostcond)
  | true, false =>
    `(l⟨$(args[1]!), $(args[2]!)⟩{{{ $P }}} $lwpExpr:lwpExpr $post:lwpTexanPostcond)
  | false, true => `(l⟦$(args[0]!)⟧{{{ $P }}} $lwpExpr:lwpExpr $post:lwpTexanPostcond)
  | false, false =>
    `(l⟦$(args[0]!)⟧⟨$(args[1]!), $(args[2]!)⟩{{{ $P }}} $lwpExpr:lwpExpr
      $post:lwpTexanPostcond)

/-- `⊢ ∀ Φ, P -∗ (∀ x, Q -∗ Φ v) -∗ lWP[J]⟨r, g⟩ …` is the texan triple as a term. -/
@[app_delab BI.BIBase.EmpValid]
meta def delabEmpValidLwpTexanTriple : Delab :=
  whenPPOption getPPNotation <| withOverApp 3 <| withAppArg delabLwpTexanTriple

/-- `□ ∀ Φ, P -∗ (∀ x, Q -∗ Φ v) -∗ lWP[J]⟨r, g⟩ …` is the texan triple inside `iprop`. -/
@[app_delab BI.BIBase.intuitionistically]
meta def delabIntuitionisticallyLwpTexanTriple : Delab :=
  whenPPOption getPPNotation <| withOverApp 3 do `(iprop($(← withAppArg delabLwpTexanTriple)))

end Delab

end Lantana
