module

public import NoStepIndex.HeapLang.Sig.Notation

/-! # The printing of a signature

Delaborators that print a goal at a signature in the notation of `HeapLang/Sig/Notation.lean`, as
it is written, whatever spelling the elaborator, the rules and the tactics leave: the model's and
the program logic's constants (`fupd`, `gwp`, `pwp`, `twp`, the handle of a code, the
propositions `IProp`), the level's and the theory's words at the level and the theory of a
signature (`Level.fupdAt`, `Level.gwpAt`, `Level.twpAt`, `Theory.twp`), and the words of a
signature (`S.fupdAt`, `S.wp`, `S.inv`, …). They are scoped with the notation
(`open scoped Sig`).

A form is printed in the notation when its bound and its decoder are those of one signature `S`:
- the bound is `S.bound` or `Level.bound L`;
- the decoder is `Level.dec L G` or `dec (Level.interp L G)`;
where `L` is `S.level` or its unfolding `Sig.levelOf S.ExtRes …`. A word of the level is printed
at the level `L`, a word of the theory at `S.theory` or its unfolding `Sig.theoryOf S.ExtRes …`.
The knowledge `G` is what is known when it is `S.known`, or `Theory.known T` at the theory of `S`,
and is printed otherwise (`@ G ;`, `=>[G]`). A weakest precondition is the signature's when its
call specification is the calls at its knowledge (`S.callsAt G`, or `callsRelative L ∅ G`): it
prints in the notation, with no call specification. Against no call and at no hypothesis it is the
plain weakest precondition, and prints as `WP[plain] e @ G ; E {{ Φ }}`, as the theory's words
`S.theory.wpAt` and `S.theory.wp` do. Against another call specification it is the level's, and
prints as the level's word, `S.level.gwpAt G J r g E e Φ`. The hypotheses of
coinduction are printed when one is not `⊥` (`noHyp`), the mask when it is not the full mask `⊤`;
the full mask prints `⊤` everywhere under the scope, also where it is unfolded to its definition
`NSet.univ`. A form whose bound or decoder is not a signature's prints as it does without the
scope.

| printed | terms |
|---|---|
| `\|={E₁,E₂}=> P`, `\|={E}=> P` | `fupd S.bound (S.level.dec S.known) E₁ E₂ P`, `S.fupd E₁ E₂ P` |
| `\|={E₁,E₂}=>[G] P` | `fupd S.bound (S.level.dec G) …`, `S.fupdAt G …`, `S.level.fupdAt G …` |
| `WP e @ E {{ v, Q }}` | `pwp S.bound (S.level.dec S.known) (S.callsAt S.known) ⊥ …`, `S.wp …` |
| `WP e @ G ; E {{ v, Q }}` | `pwp S.bound (S.level.dec G) (S.callsAt G) ⊥ …`, `S.wpAt G …` |
| `WP[r, g] e @ … {{ v, Q }}` | `gwp … (S.callsAt G) r g …`, `S.gwpAt G r g …`, `S.level.gwpAt …` |
| `WP[plain] e @ G ; E {{ v, Q }}` | `gwp … ∅ ⊥ ⊥ …`, `pwp … ∅ ⊥ …`, `S.theory.wpAt G …`, … |
| `S.level.gwpAt G J r g E e Φ` | `gwp S.bound (S.level.dec G) J r g …`, `pwp …`, other `J` |
| `WP e @ … [{ v, Q }]` | `twp S.bound (S.level.dec G) …`, `S.twpAt G …`, `S.twp …` |
| | `S.level.twpAt G …`, `S.theory.twp …` |
| `inv N P` (`code(P)` is `p`) | `Code.handle p ↑N`, `S.inv N p`, `Code.inv p ↑N` |
| `known(c)` | `S.known c`, `Theory.known S.theory c`, `Code.ofClaim c` |
| `S.known` | `Theory.known S.theory` |
| `known[G](c)` | `G c`, `G : S.Know` |
| `{{ p }} e @ E {{ v, q }}` in `known(…)` | the claims `S.tripleClaim E e p q`, … |
| `WP e @ E {{ v, q }}`, … in `known(…)` | the claims `S.callClaim E e p`, … |
| `S.iProp` | `IProp Ordinal (Sig.BaseOf S.ExtRes) (Sig.GFOf …)`, `iProp S.Base S.GF` |
| `S.Code`, `S.Know`, `S.Claim`, `S.bound` | `Code S.level`, `S.level.Know`, `S.level.Claim`, … |
| `heapSig (ExtRes := R)` | `heapSig R …`, the arguments at their defaults not printed |

## Main statements
The delaborators `Sig.delabFupd`, `Sig.delabGwp`, `Sig.delabPwp`, `Sig.delabTwp`,
`Sig.delabLevelGwpAt`, `Sig.delabTheoryWpAt`, `Sig.delabHandle`, `Sig.delabKnown`, `Sig.delabCode`,
`Sig.delabHeapSig`. -/

@[expose] public section

namespace NoStepIndex
namespace Sig
open Iris Iris.BI
open Formula

public meta section
open Lean Meta PrettyPrinter Delaborator SubExpr

/-! ## The arguments a signature fixes -/

/-- The signature of a level: `S.level`, or its unfolding `Sig.levelOf S.ExtRes …`. -/
def sigOfLevel? (L : Expr) : Option Expr :=
  if L.isAppOfArity ``Sig.level 1 then some L.appArg!
  else if L.isAppOfArity ``Sig.levelOf 8 then
    let R := L.getArg! 0
    if R.isAppOfArity ``Sig.ExtRes 1 then some R.appArg! else none
  else none

/-- The signature of a bound: `S.bound`, or the bound of a signature's level. -/
def sigOfBound? (β : Expr) : Option Expr :=
  if β.isAppOfArity ``Sig.bound 1 then some β.appArg!
  else if β.isAppOfArity ``Level.bound 10 then sigOfLevel? β.appArg!
  else none

/-- The signature of a decoder and the path to its knowledge (the indices of the arguments):
`Level.dec L G`, `dec (Level.interp L G)`. -/
def sigOfDec? (d : Expr) : Option (Expr × List Nat) :=
  if d.isAppOfArity ``Formula.Level.dec 11 then
    (sigOfLevel? (d.getArg! 9)).map (·, [10])
  else if d.isAppOfArity ``NoStepIndex.dec 8 then
    let D := d.getArg! 7
    if D.isAppOfArity ``Level.interp 11 then (sigOfLevel? (D.getArg! 9)).map (·, [7, 10])
    else none
  else none

/-- The signature of a theory: `S.theory`, or its unfolding `Sig.theoryOf S.ExtRes …`. -/
def sigOfTheory? (T : Expr) : Option Expr :=
  if T.isAppOfArity ``Sig.theory 1 then some T.appArg!
  else if T.isAppOfArity ``Sig.theoryOf 9 then
    let R := T.getArg! 0
    if R.isAppOfArity ``Sig.ExtRes 1 then some R.appArg! else none
  else none

/-- Whether the knowledge `G` is what is known at the signature `S`: `S.known`, or
`Theory.known T` at the theory of `S`. -/
def isKnownOf (S G : Expr) : Bool :=
  (G.isAppOfArity ``Sig.known 1 && G.appArg! == S) ||
    (G.isAppOfArity ``Theory.known 11 && sigOfTheory? (G.getArg! 10) == some S)

/-- Whether a mask is the full one: `⊤`, or its definition `NSet.univ`. -/
def isFullMask (E : Expr) : Bool :=
  E.isAppOfArity ``NSet.univ 1 || E.isAppOf ``Iris.Std.Top.top

/-- Whether a call specification is the empty one, `∅`. -/
def isEmptySpec (J : Expr) : Bool :=
  J.isAppOf ``EmptyCollection.emptyCollection

/-- Whether the call specification `J` is the calls at the knowledge `G` of the signature `S`:
`S.callsAt G`, or its unfolding `callsRelative L ∅ G` at the level of `S`. -/
def isCallsAt (S G J : Expr) : Bool :=
  (J.isAppOfArity ``Sig.callsAt 2 && J.getArg! 0 == S && J.getArg! 1 == G) ||
    (J.isAppOf ``Formula.callsRelative && J.getAppNumArgs ≥ 4 &&
      J.getArg! (J.getAppNumArgs - 1) == G && isEmptySpec (J.getArg! (J.getAppNumArgs - 2)) &&
      sigOfLevel? (J.getArg! (J.getAppNumArgs - 4)) == some S)

/-- Whether a hypothesis of coinduction is the empty one, `⊥` (`noHyp`). -/
def isNoHyp (r : Expr) : Bool :=
  r.isAppOfArity ``noHyp 6

/-- Run the delaborator `d` at the subterm at the path of argument indices. -/
def delabAtWith (d : Delab) : List Nat → Delab
  | [] => d
  | i :: is => withNaryArg i (delabAtWith d is)

/-- Delaborate the subterm at the path of argument indices. -/
def delabAt : List Nat → Delab :=
  delabAtWith delab

/-- The subterm at the path of argument indices. -/
def getAt (e : Expr) : List Nat → Expr
  | [] => e
  | i :: is => getAt (e.getArg! i) is

/-! ## Building the syntax -/

/-- The word `w` of the printed signature `S`: `S.w`, or `Sig.w S` when `S` is not a name. -/
def mkSigWord (S : Term) (w : Lean.Name) : DelabM Term :=
  match S with
  | `($S:ident) => return mkIdent (S.getId ++ w)
  | _ => return Syntax.mkApp (mkIdent (`Sig ++ w)) #[S]

/-- The signature of a theory printed: `S` for `S.theory` and for `Sig.theoryOf S.ExtRes …`. -/
def delabTheorySig : Delab := do
  let T ← getExpr
  if T.isAppOfArity ``Sig.theory 1 then withNaryArg 0 delab
  else withNaryArg 0 (withNaryArg 0 delab)

/-- The signature of a level printed: `S` for `S.level` and for `Sig.levelOf S.ExtRes …`. -/
def delabLevelSig : Delab := do
  let L ← getExpr
  if L.isAppOfArity ``Sig.level 1 then withNaryArg 0 delab
  else withNaryArg 0 (withNaryArg 0 delab)

/-- The inner postcondition of Iris-Lean's syntax from a delaborated function `fun v => Q`. -/
def postInner (Φ : Term) : DelabM (TSyntax `wpPostcondInner) := do
  match Φ with
  | `(fun $v:ident => iprop($Q)) => `(wpPostcondInner| $v:ident, $Q)
  | `(fun $v:ident => $Q) => `(wpPostcondInner| $v:ident, $Q)
  | `(fun ($v:ident : $_) => iprop($Q)) => `(wpPostcondInner| $v:ident, $Q)
  | `(fun ($v:ident : $_) => $Q) => `(wpPostcondInner| $v:ident, $Q)
  | `(iprop($Q)) => `(wpPostcondInner| $Q:term)
  | _ => `(wpPostcondInner| $Φ:term)

/-- The masked update from its parts: at what is known when `G?` is `none`. -/
def mkFupd (G? : Option Term) (sameMask : Bool) (E₁ E₂ P : Term) : DelabM Term := do
  let P ← unpackIprop P
  match G?, sameMask with
  | none, true => `(iprop(|={$E₁}=> $P))
  | none, false => `(iprop(|={$E₁,$E₂}=> $P))
  | some G, true => `(iprop(|={$E₁}=>[$G] $P))
  | some G, false => `(iprop(|={$E₁,$E₂}=>[$G] $P))

/-- The weakest precondition from its parts: the knowledge when it is not what is known, the
hypotheses when one is not `⊥`, the mask when it is not `⊤` or the knowledge is printed. -/
def mkWp (total : Bool) (G? : Option Term) (rg? : Option (Term × Term)) (full : Bool)
    (E e Φ : Term) : DelabM Term := do
  let inner ← postInner Φ
  let x ← match G? with
    | some G => `(Iris.wpExpr| $e:term @ $G ; $E)
    | none => if full then `(Iris.wpExpr| $e:term) else `(Iris.wpExpr| $e:term @ $E)
  let post ← if total then `(wpPostcond| [{ $inner }]) else `(wpPostcond| {{ $inner }})
  match rg? with
  | some (r, g) => `(WP[$r, $g] $x:wpExpr $post:wpPostcond)
  | none => `(WP $x:wpExpr $post:wpPostcond)

/-- A hypothesis of coinduction printed: `⊥` for `noHyp`. -/
def delabHyp : Delab := do
  if isNoHyp (← getExpr) then `(⊥) else delab

/-- The level's word `S.level.gwpAt G J r g E e Φ` from its parts, a weakest precondition at the
level of the signature `S` against a call specification `J` that is not the calls at `G`. -/
def mkLevelGwpAt (S G J r g E e Φ : Term) : DelabM Term := do
  let w : Term ← match S with
    | `($S:ident) => pure (mkIdent (S.getId ++ `level ++ `gwpAt))
    | _ => `(($S).level.gwpAt)
  return Syntax.mkApp w #[G, J, r, g, E, e, Φ]

/-- The plain weakest precondition from its parts, against no call and at no hypothesis: the
knowledge when it is not what is known, the mask when it is not `⊤` or the knowledge is
printed. -/
def mkPlainWp (G? : Option Term) (full : Bool) (E e Φ : Term) : DelabM Term := do
  let inner ← postInner Φ
  let x ← match G? with
    | some G => `(Iris.wpExpr| $e:term @ $G ; $E)
    | none => if full then `(Iris.wpExpr| $e:term) else `(Iris.wpExpr| $e:term @ $E)
  `(WP[plain] $x:wpExpr {{ $inner }})

/-- The knowledge of a form at the signature `S`, at the path `p` of the decoder at the argument
`i`: `none` when it is what is known. -/
def delabKnow? (S : Expr) (i : Nat) (p : List Nat) : DelabM (Option Term) := do
  let G := getAt ((← getExpr).getArg! i) p
  if isKnownOf S G then return none
  return some (← withNaryArg i (delabAt p))

/-! ## Updates -/

/-- The masked update at a signature: `|={E₁,E₂}=> P` at what is known, `|={E₁,E₂}=>[G] P` at
`G`. -/
@[scoped delab app.NoStepIndex.fupd]
def delabFupd : Delab := whenPPOption getPPNotation do
  let e ← getExpr
  guard (e.getAppNumArgs == 13)
  let some S := sigOfBound? (e.getArg! 8) | failure
  let some (S', p) := sigOfDec? (e.getArg! 9) | failure
  guard (S == S')
  mkFupd (← delabKnow? S 9 p) (e.getArg! 10 == e.getArg! 11)
    (← withNaryArg 10 delab) (← withNaryArg 11 delab) (← withNaryArg 12 delab)

/-- The word `S.fupdAt G E₁ E₂ P`. -/
@[scoped delab app.NoStepIndex.Sig.fupdAt]
def delabFupdAt : Delab := whenPPOption getPPNotation do
  let e ← getExpr
  guard (e.getAppNumArgs == 5)
  let G? ← if isKnownOf (e.getArg! 0) (e.getArg! 1) then pure none
    else some <$> withNaryArg 1 delab
  mkFupd G? (e.getArg! 2 == e.getArg! 3)
    (← withNaryArg 2 delab) (← withNaryArg 3 delab) (← withNaryArg 4 delab)

/-- The level's word `L.fupdAt G E₁ E₂ P` at the level of a signature. -/
@[scoped delab app.NoStepIndex.Formula.Level.fupdAt]
def delabLevelFupdAt : Delab := whenPPOption getPPNotation do
  let e ← getExpr
  guard (e.getAppNumArgs == 15)
  let some S := sigOfLevel? (e.getArg! 9) | failure
  let G? ← if isKnownOf S (e.getArg! 11) then pure none
    else some <$> withNaryArg 11 delab
  mkFupd G? (e.getArg! 12 == e.getArg! 13)
    (← withNaryArg 12 delab) (← withNaryArg 13 delab) (← withNaryArg 14 delab)

/-- The word `S.fupd E₁ E₂ P`. -/
@[scoped delab app.NoStepIndex.Sig.fupd]
def delabSigFupd : Delab := whenPPOption getPPNotation do
  let e ← getExpr
  guard (e.getAppNumArgs == 4)
  mkFupd none (e.getArg! 1 == e.getArg! 2)
    (← withNaryArg 1 delab) (← withNaryArg 2 delab) (← withNaryArg 3 delab)

/-- The wand to a masked update at a knowledge, `P -∗ |={E₁,E₂}=>[G] Q`: `P ={E₁,E₂}=∗[G] Q`, as
Iris-Lean prints the one at what is known. -/
@[scoped delab app.Iris.BI.BIBase.wand]
def delabWandFupdAt : Delab := whenPPOption getPPNotation do
  guard ((← getExpr).getAppNumArgs == 4)
  let P ← unpackIprop (← withNaryArg 2 delab)
  match ← withNaryArg 3 delab with
  | `(iprop(|={$E₁,$E₂}=>[$G] $Q)) => `(iprop($P ={$E₁,$E₂}=∗[$G] $Q))
  | `(iprop(|={$E}=>[$G] $Q)) => `(iprop($P ={$E}=∗[$G] $Q))
  | _ => failure

/-! ## Weakest preconditions -/

/-- A weakest precondition of the model at a signature, its bound at the argument `i`: `gwp` with
hypotheses `r g` at `i + 3`, `i + 4` (`rg`), `pwp` with `g` at `i + 3`, `twp` with none. Against
the calls at its knowledge, the signature's notation; against another call specification, the
level's word. -/
def delabModelWp (total : Bool) (hyps : Nat) : Delab := do
  let e ← getExpr
  let i := 12
  let some S := sigOfBound? (e.getArg! i) | failure
  let some (S', p) := sigOfDec? (e.getArg! (i + 1)) | failure
  guard (S == S')
  let jIdx := i + 2
  let hIdx := if total then jIdx else jIdx + 1
  let eIdx := hIdx + hyps
  let G := getAt (e.getArg! (i + 1)) p
  let noHyps := (List.range hyps).all fun k => isNoHyp (e.getArg! (hIdx + k))
  if !total && isEmptySpec (e.getArg! jIdx) && noHyps then
    return ← mkPlainWp (← delabKnow? S (i + 1) p) (isFullMask (e.getArg! eIdx))
      (← withNaryArg eIdx delab) (← withNaryArg (eIdx + 1) delab) (← withNaryArg (eIdx + 2) delab)
  if !total && !isCallsAt S G (e.getArg! jIdx) then
    -- the level is the argument before the knowledge in the decoder
    let Sstx ← withNaryArg (i + 1) (delabAtWith delabLevelSig (p.dropLast ++ [9]))
    let (r, g) ← if hyps == 2 then
        pure (← withNaryArg hIdx delabHyp, ← withNaryArg (hIdx + 1) delabHyp)
      else pure (← `(⊥), ← withNaryArg hIdx delabHyp)
    return ← mkLevelGwpAt Sstx (← withNaryArg (i + 1) (delabAt p)) (← withNaryArg jIdx delab) r g
      (← withNaryArg eIdx delab) (← withNaryArg (eIdx + 1) delab) (← withNaryArg (eIdx + 2) delab)
  let G? ← delabKnow? S (i + 1) p
  let rg? ← match hyps with
    | 2 =>
      if isNoHyp (e.getArg! hIdx) && isNoHyp (e.getArg! (hIdx + 1)) then pure none
      else pure (some (← withNaryArg hIdx delabHyp, ← withNaryArg (hIdx + 1) delabHyp))
    | 1 =>
      if isNoHyp (e.getArg! hIdx) then pure none
      else pure (some (← `(⊥), ← withNaryArg hIdx delab))
    | _ => pure none
  mkWp total G? rg? (isFullMask (e.getArg! eIdx)) (← withNaryArg eIdx delab)
    (← withNaryArg (eIdx + 1) delab) (← withNaryArg (eIdx + 2) delab)

/-- The weakest precondition `gwp` at a signature. -/
@[scoped delab app.NoStepIndex.gwp]
def delabGwp : Delab := whenPPOption getPPNotation do
  guard ((← getExpr).getAppNumArgs == 20)
  delabModelWp false 2

/-- The weakest precondition `pwp` (the `gwp` at `r = ⊥`) at a signature. -/
@[scoped delab app.NoStepIndex.pwp]
def delabPwp : Delab := whenPPOption getPPNotation do
  guard ((← getExpr).getAppNumArgs == 19)
  delabModelWp false 1

/-- The total weakest precondition `twp` at a signature. -/
@[scoped delab app.NoStepIndex.twp]
def delabTwp : Delab := whenPPOption getPPNotation do
  guard ((← getExpr).getAppNumArgs == 17)
  delabModelWp true 0

/-- A word of the weakest preconditions at the signature `S`, from the indices of its knowledge
(none: what is known), of its hypotheses `r g` (none: `⊥`), and of its mask. -/
def delabWord (S : Expr) (total : Bool) (gIdx rIdx : Option Nat) (eIdx : Nat) : Delab := do
  let e ← getExpr
  let G? ← match gIdx with
    | some i => if isKnownOf S (e.getArg! i) then pure none else some <$> withNaryArg i delab
    | none => pure none
  let rg? ← match rIdx with
    | some i =>
      if isNoHyp (e.getArg! i) && isNoHyp (e.getArg! (i + 1)) then pure none
      else pure (some (← withNaryArg i delabHyp, ← withNaryArg (i + 1) delabHyp))
    | none => pure none
  mkWp total G? rg? (isFullMask (e.getArg! eIdx)) (← withNaryArg eIdx delab)
    (← withNaryArg (eIdx + 1) delab) (← withNaryArg (eIdx + 2) delab)

/-- The word `S.gwpAt G r g E e Φ`. -/
@[scoped delab app.NoStepIndex.Sig.gwpAt]
def delabGwpAt : Delab := whenPPOption getPPNotation do
  let e ← getExpr
  guard (e.getAppNumArgs == 7)
  delabWord (e.getArg! 0) false (some 1) (some 2) 4

/-- The word `S.wpAt G E e Φ`. -/
@[scoped delab app.NoStepIndex.Sig.wpAt]
def delabWpAt : Delab := whenPPOption getPPNotation do
  let e ← getExpr
  guard (e.getAppNumArgs == 5)
  delabWord (e.getArg! 0) false (some 1) none 2

/-- The word `S.wp E e Φ`. -/
@[scoped delab app.NoStepIndex.Sig.wp]
def delabWp : Delab := whenPPOption getPPNotation do
  let e ← getExpr
  guard (e.getAppNumArgs == 4)
  delabWord (e.getArg! 0) false none none 1

/-- The word `S.twpAt G E e Φ`. -/
@[scoped delab app.NoStepIndex.Sig.twpAt]
def delabTwpAt : Delab := whenPPOption getPPNotation do
  let e ← getExpr
  guard (e.getAppNumArgs == 5)
  delabWord (e.getArg! 0) true (some 1) none 2

/-- The word `S.twp E e Φ`. -/
@[scoped delab app.NoStepIndex.Sig.twp]
def delabSigTwp : Delab := whenPPOption getPPNotation do
  let e ← getExpr
  guard (e.getAppNumArgs == 4)
  delabWord (e.getArg! 0) true none none 1

/-- The level's word `L.gwpAt G J r g E e Φ` at the level of a signature: in the notation when `J`
is the calls at `G`, otherwise the level's word, its hypotheses `⊥` printed so. -/
@[scoped delab app.NoStepIndex.Formula.Level.gwpAt]
def delabLevelGwpAt : Delab := whenPPOption getPPNotation do
  let e ← getExpr
  guard (e.getAppNumArgs == 22)
  let some S := sigOfLevel? (e.getArg! 13) | failure
  if isCallsAt S (e.getArg! 15) (e.getArg! 16) then
    delabWord S false (some 15) (some 17) 19
  else if isEmptySpec (e.getArg! 16) && isNoHyp (e.getArg! 17) && isNoHyp (e.getArg! 18) then
    let G? ← if isKnownOf S (e.getArg! 15) then pure none else some <$> withNaryArg 15 delab
    mkPlainWp G? (isFullMask (e.getArg! 19)) (← withNaryArg 19 delab) (← withNaryArg 20 delab)
      (← withNaryArg 21 delab)
  else
    mkLevelGwpAt (← withNaryArg 13 delabLevelSig) (← withNaryArg 15 delab)
      (← withNaryArg 16 delab) (← withNaryArg 17 delabHyp) (← withNaryArg 18 delabHyp)
      (← withNaryArg 19 delab) (← withNaryArg 20 delab) (← withNaryArg 21 delab)

/-- The theory's word `T.wpAt G E e Φ` at the theory of a signature, against no call: the plain
weakest precondition, `WP[plain] e @ G ; E {{ Φ }}`. -/
@[scoped delab app.NoStepIndex.Formula.Theory.wpAt]
def delabTheoryWpAt : Delab := whenPPOption getPPNotation do
  let e ← getExpr
  guard (e.getAppNumArgs == 23)
  let some S := sigOfTheory? (e.getArg! 15) | failure
  guard (isEmptySpec (e.getArg! 16))
  let G? ← if isKnownOf S (e.getArg! 19) then pure none else some <$> withNaryArg 19 delab
  mkPlainWp G? (isFullMask (e.getArg! 20)) (← withNaryArg 20 delab) (← withNaryArg 21 delab)
    (← withNaryArg 22 delab)

/-- The theory's word `T.wp E e Φ` at the theory of a signature, against no call: the plain
weakest precondition at what is known, `WP[plain] e @ E {{ Φ }}`. -/
@[scoped delab app.NoStepIndex.Formula.Theory.wp]
def delabTheoryWp : Delab := whenPPOption getPPNotation do
  let e ← getExpr
  guard (e.getAppNumArgs == 22)
  guard (sigOfTheory? (e.getArg! 15)).isSome
  guard (isEmptySpec (e.getArg! 16))
  mkPlainWp none (isFullMask (e.getArg! 19)) (← withNaryArg 19 delab) (← withNaryArg 20 delab)
    (← withNaryArg 21 delab)

/-- The level's word `L.twpAt G E e Φ` at the level of a signature. -/
@[scoped delab app.NoStepIndex.Formula.Level.twpAt]
def delabLevelTwpAt : Delab := whenPPOption getPPNotation do
  let e ← getExpr
  guard (e.getAppNumArgs == 19)
  let some S := sigOfLevel? (e.getArg! 13) | failure
  delabWord S true (some 15) none 16

/-- The theory's word `T.twp E e Φ` at the theory of a signature. -/
@[scoped delab app.NoStepIndex.Formula.Theory.twp]
def delabTheoryTwp : Delab := whenPPOption getPPNotation do
  let e ← getExpr
  guard (e.getAppNumArgs == 19)
  let some S := sigOfTheory? (e.getArg! 15) | failure
  delabWord S true none none 16

/-- The full mask prints as `⊤`. -/
@[scoped delab app.NoStepIndex.NSet.univ]
def delabUniv : Delab := whenPPOption getPPNotation do
  guard ((← getExpr).getAppNumArgs == 1)
  `(⊤)

/-! ## Invariants -/

/-- The argument of the invariant, a code `p` printed as `P` with `code(P)` the code
(`Code.unpackCode`): `inv N P` reads its argument as a code. -/
def delabInvArg : Delab := do
  Code.unpackCode (← delab)

/-- The invariant `inv N P`, from the code at the argument `pIdx` and the set of names at
`nIdx`: `N` for the namespace `↑N`. -/
def mkInv (pIdx nIdx : Nat) : Delab := do
  let e ← getExpr
  let N := e.getArg! nIdx
  let Nstx ← if N.isAppOfArity ``NoStepIndex.nclose 1 then withNaryArg nIdx (withNaryArg 0 delab)
    else failure
  let p ← withNaryArg pIdx delabInvArg
  `(inv $Nstx $p)

/-- The handle of the invariant of a code at a signature, `Code.handle p ↑N`: `inv N p`. -/
@[scoped delab app.NoStepIndex.Formula.Code.handle]
def delabHandle : Delab := whenPPOption getPPNotation do
  let e ← getExpr
  guard (e.getAppNumArgs == 13)
  guard (sigOfLevel? (e.getArg! 10)).isSome
  mkInv 11 12

/-- The code of the handle of the invariant of a code at a signature, `Code.inv p ↑N`:
`inv N p`. -/
@[scoped delab app.NoStepIndex.Formula.Code.inv]
def delabCodeInv : Delab := whenPPOption getPPNotation do
  let e ← getExpr
  guard (e.getAppNumArgs == 15)
  guard (sigOfLevel? (e.getArg! 10)).isSome
  mkInv 13 14

/-- The word `S.inv N p`: `inv N p`. -/
@[scoped delab app.NoStepIndex.Sig.inv]
def delabSigInv : Delab := whenPPOption getPPNotation do
  guard ((← getExpr).getAppNumArgs == 3)
  let p ← withNaryArg 2 delabInvArg
  `(inv $(← withNaryArg 1 delab) $p)

/-! ## Claims -/

/-- The postcondition of a claim, a family of codes `fun v => q`: `v, q`, with `q` printed in the
form of `code(…)` (`Code.unpackCode`). -/
def delabClaimPost (total : Bool) : DelabM (TSyntax `wpPostcond) := do
  let p ← getExpr
  let inner ← if p.isLambda then
      withBindingBodyUnusedName fun v => do
        let q ← Code.unpackCode (← delab)
        `(wpPostcondInner| $(⟨v⟩):ident, $(← unpackIprop q))
    else `(wpPostcondInner| $(← delab):term)
  if total then `(wpPostcond| [{ $inner }]) else `(wpPostcond| {{ $inner }})

/-- Whether the precondition of a claim is the one of the claims with no precondition, the native
code of `True` (`Code.callClaim`). -/
def isTruePre (p : Expr) : Bool :=
  p.isAppOf ``Code.native && p.getAppNumArgs ≥ 1 &&
    (p.getArg! (p.getAppNumArgs - 1)).isAppOf ``fits_true

/-- The claim of a code: a triple claim as `{{ p }} e @ E {{ v, q }}`, a total triple claim as
`[{ p }] e @ E [{ v, q }] at n`, the ones with no precondition as `WP e @ E {{ v, q }}` and
`WP e @ E [{ v, q }] at n`, a stored update as `|={E₁,E₂}=> p`; any other claim as itself. The
claim is `Claim.inject a` with `a` a claim of the formula tier, or a word of the signature. The
codes are printed in the form of `code(…)` (`Code.unpackCode`). -/
def delabClaim : Delab := do
  let c ← getExpr
  let wpx (E : Expr) (Ei : Nat) (ei : Nat) : DelabM (TSyntax ``Iris.wpExpr) := do
    let estx ← withNaryArg ei delab
    if isFullMask E then `(Iris.wpExpr| $estx:term)
    else `(Iris.wpExpr| $estx:term @ $(← withNaryArg Ei delab))
  let code (i : Nat) : DelabM Term := do Code.unpackCode (← withNaryArg i delab)
  let upd (E₁ E₂ : Expr) (i : Nat) : DelabM Term := do
    let p ← code (i + 2)
    if E₁ == E₂ then `(|={$(← withNaryArg i delab)}=> $p)
    else `(|={$(← withNaryArg i delab),$(← withNaryArg (i + 1) delab)}=> $p)
  -- a triple claim, its mask at `i`, its precondition at `i + 2`, its postcondition at `i + 3`
  let triple (a : Expr) (i : Nat) : DelabM Term := do
    let x ← wpx (a.getArg! i) i (i + 1)
    let post ← withNaryArg (i + 3) (delabClaimPost false)
    if isTruePre (a.getArg! (i + 2)) then `(WP $x:wpExpr $post:wpPostcond)
    else `({{ $(← code (i + 2)) }} $x:wpExpr $post:wpPostcond)
  -- a total triple claim, its mask at `i`, its measure at `i + 2`, its precondition at `i + 3`
  let totalTriple (a : Expr) (i : Nat) : DelabM Term := do
    let x ← wpx (a.getArg! i) i (i + 1)
    let post ← withNaryArg (i + 4) (delabClaimPost true)
    let n ← withNaryArg (i + 2) delab
    if isTruePre (a.getArg! (i + 3)) then `(WP $x:wpExpr $post:wpPostcond at $n)
    else `([{ $(← code (i + 3)) }] $x:wpExpr $post:wpPostcond at $n)
  if c.isAppOfArity ``Sig.tripleClaim 5 then
    return ← triple c 1
  if c.isAppOfArity ``Sig.callClaim 4 then
    let x ← wpx (c.getArg! 1) 1 2
    let post ← withNaryArg 3 (delabClaimPost false)
    return ← `(WP $x:wpExpr $post:wpPostcond)
  if c.isAppOfArity ``Sig.totalTripleClaim 6 then
    return ← totalTriple c 1
  if c.isAppOfArity ``Sig.totalCallClaim 5 then
    let x ← wpx (c.getArg! 1) 1 2
    let post ← withNaryArg 4 (delabClaimPost true)
    return ← `(WP $x:wpExpr $post:wpPostcond at $(← withNaryArg 3 delab))
  if c.isAppOfArity ``Sig.storedUpdateClaim 4 then
    return ← upd (c.getArg! 1) (c.getArg! 2) 1
  if c.isAppOfArity ``Claim.inject 6 then
    let a := c.getArg! 5
    if a.isAppOfArity ``Code.tripleClaim 14 && (sigOfLevel? (a.getArg! 9)).isSome then
      return ← withNaryArg 5 (triple a 10)
    if a.isAppOfArity ``Code.callClaim 13 && (sigOfLevel? (a.getArg! 9)).isSome then
      return ← withNaryArg 5 do
        let x ← wpx (a.getArg! 10) 10 11
        let post ← withNaryArg 12 (delabClaimPost false)
        `(WP $x:wpExpr $post:wpPostcond)
    if a.isAppOfArity ``Code.totalTripleClaim 15 && (sigOfLevel? (a.getArg! 9)).isSome then
      return ← withNaryArg 5 (totalTriple a 10)
    if a.isAppOfArity ``Code.totalCallClaim 14 && (sigOfLevel? (a.getArg! 9)).isSome then
      return ← withNaryArg 5 do
        let x ← wpx (a.getArg! 10) 10 11
        let post ← withNaryArg 13 (delabClaimPost true)
        `(WP $x:wpExpr $post:wpPostcond at $(← withNaryArg 12 delab))
    if a.isAppOfArity ``Code.storedUpdateClaim 11 && (sigOfLevel? (a.getArg! 7)).isSome then
      return ← withNaryArg 5 (upd (a.getArg! 8) (a.getArg! 9) 8)
  delab

/-- What is known of a claim at a signature, `S.known c` or `Theory.known S.theory c`:
`known(c)`. -/
@[scoped delab app.NoStepIndex.Sig.known]
def delabKnown : Delab := whenPPOption getPPNotation do
  guard ((← getExpr).getAppNumArgs == 2)
  `(known($(← withNaryArg 1 delabClaim)))

/-- What is known at the theory of a signature, `Theory.known T`: `S.known`; of a claim,
`Theory.known T c`: `known(c)`. -/
@[scoped delab app.NoStepIndex.Formula.Theory.known]
def delabTheoryKnown : Delab := whenPPOption getPPNotation do
  let e ← getExpr
  guard (sigOfTheory? (e.getArg! 10)).isSome
  match e.getAppNumArgs with
  | 11 => mkSigWord (← withNaryArg 10 delabTheorySig) `known
  | 12 => `(known($(← withNaryArg 11 delabClaim)))
  | _ => failure

/-- The code of a claim at a signature, `Code.ofClaim c`: `known(c)`. -/
@[scoped delab app.NoStepIndex.Formula.Code.ofClaim]
def delabOfClaim : Delab := whenPPOption getPPNotation do
  let e ← getExpr
  guard (e.getAppNumArgs == 11)
  guard (sigOfLevel? (e.getArg! 9)).isSome
  `(known($(← withNaryArg 10 delabClaim)))

/-- What a knowledge `G : S.Know` (or `G : S.level.Know`), a variable, holds of a claim:
`known[G](c)`. -/
@[scoped delab app]
def delabKnowAt : Delab := whenPPOption getPPNotation do
  let e ← getExpr
  guard (e.getAppNumArgs == 1 && e.getAppFn.isFVar)
  let ty ← instantiateMVars (← inferType e.getAppFn)
  guard (ty.isAppOfArity ``Sig.Know 1 ||
    (ty.isAppOfArity ``Level.Know 10 && (sigOfLevel? (ty.getArg! 9)).isSome))
  `(known[$(← withAppFn delab)]($(← withAppArg delabClaim)))

/-! ## The types of a signature -/

/-- A type or a bound of the level of a signature, its level at the argument `9` of ten: the word
`w` of the signature. -/
def delabLevelWord (w : Lean.Name) : Delab := do
  let e ← getExpr
  guard (e.getAppNumArgs == 10)
  guard (sigOfLevel? (e.getArg! 9)).isSome
  mkSigWord (← withNaryArg 9 delabLevelSig) w

/-- The codes of the level of a signature, `Code S.level`: `S.Code`. -/
@[scoped delab app.NoStepIndex.Formula.Code]
def delabCode : Delab := whenPPOption getPPNotation (delabLevelWord `Code)

/-- The knowledges of the level of a signature, `S.level.Know`: `S.Know`. -/
@[scoped delab app.NoStepIndex.Formula.Level.Know]
def delabLevelKnow : Delab := whenPPOption getPPNotation (delabLevelWord `Know)

/-- The claims of the level of a signature, `S.level.Claim`: `S.Claim`. -/
@[scoped delab app.NoStepIndex.Formula.Level.Claim]
def delabLevelClaim : Delab := whenPPOption getPPNotation (delabLevelWord `Claim)

/-- The bound of the level of a signature, `S.level.bound`: `S.bound`. -/
@[scoped delab app.NoStepIndex.Formula.Level.bound]
def delabLevelBound : Delab := whenPPOption getPPNotation (delabLevelWord `bound)

/-- The standard signature, `heapSig R F N A r` with its instances: `heapSig (ExtRes := R) …`, as it
is written, the explicit arguments at their defaults not printed. -/
@[scoped delab app.NoStepIndex.heapSig]
def delabHeapSig : Delab := whenPPOption getPPNotation do
  let e ← getExpr
  let n := e.getAppNumArgs
  let mut ty := (← getConstInfo ``heapSig).type
  let mut named : Array Syntax := #[]
  for i in [0:n] do
    let .forallE x d b bi := ty | failure
    let a := e.getArg! i
    if bi.isExplicit && d.getOptParamDefault? != some a then
      let v ← withNaryArg i delab
      named := named.push (← `(Lean.Parser.Term.namedArgument| ($(mkIdent x) := $v)))
    ty := b.instantiate1 a
  guard !ty.isForall
  return ⟨Syntax.mkApp (← withNaryFn delabConst) (named.map (⟨·⟩))⟩

/-! ## The propositions of a signature -/


/-- The signature of a base and a ghost constructor: `S.Base` and `S.GF`, or their unfoldings
`Sig.BaseOf S.ExtRes` and `Sig.GFOf … S.ExtGF`; the path to `S` in the base. -/
def sigOfBaseGF? (B GF : Expr) : Option (Expr × List Nat) :=
  let S? : Option (Expr × List Nat) :=
    if B.isAppOfArity ``Sig.Base 1 then some (B.appArg!, [0])
    else if B.isAppOfArity ``Sig.BaseOf 1 && B.appArg!.isAppOfArity ``Sig.ExtRes 1 then
      some (B.appArg!.appArg!, [0, 0])
    else none
  match S? with
  | some (S, path) =>
    if (GF.isAppOfArity ``Sig.GF 1 && GF.appArg! == S) ||
        (GF.isAppOfArity ``Sig.GFOf 5 && GF.getArg! 4 == mkApp (mkConst ``Sig.ExtGF) S) then
      some (S, path)
    else none
  | none => none

/-- The propositions of a signature, `IProp Ordinal S.Base S.GF` (or with `Sig.BaseOf S.ExtRes`
and `Sig.GFOf …`): `S.iProp`. -/
@[scoped delab app.NoStepIndex.IProp]
def delabIProp : Delab := whenPPOption getPPNotation do
  let e ← getExpr
  guard (e.getAppNumArgs == 6)
  let some (_, path) := sigOfBaseGF? (e.getArg! 2) (e.getArg! 4) | failure
  mkSigWord (← withNaryArg 2 (delabAt path)) `iProp

/-- The propositions of a signature, `iProp S.Base S.GF`: `S.iProp`. -/
@[scoped delab app.NoStepIndex.iProp]
def delabIProp' : Delab := whenPPOption getPPNotation do
  let e ← getExpr
  guard (e.getAppNumArgs == 4)
  let some (_, path) := sigOfBaseGF? (e.getArg! 0) (e.getArg! 2) | failure
  mkSigWord (← withNaryArg 0 (delabAt path)) `iProp

end

end Sig
end NoStepIndex

end
