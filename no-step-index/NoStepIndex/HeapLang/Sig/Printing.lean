module

public import NoStepIndex.HeapLang.Sig.Notation

/-! # The printing of a signature

Delaborators that print a goal at a signature in the notation of `HeapLang/Sig/Notation.lean`, as
it is written: the model's and the program logic's constants (`fupd`, `gwp`, `pwp`, `twp`, the
handle of a code, the propositions `IProp`), and the words of a signature (`S.fupdAt`, `S.wp`,
`S.inv`, …), whatever spelling the elaborator, the rules and the tactics leave. They are scoped
with the notation (`open scoped Sig`).

A form is printed in the notation when its bound and its decoder are those of one signature `S`:
- the bound is `S.bound` or `Level.bound L`;
- the decoder is `Level.dec L G` or `dec (Level.interp L G)`;
where `L` is `S.level` or its unfolding `Sig.levelOf S.Res …`. The knowledge `G` is what is known
when it is `S.known`, or `Theory.known T` at `T` the theory of `S` (`S.theory`, `Sig.theoryOf
S.Res …`), and is printed otherwise (`@ G;`, `=>[G]`). The call specification is printed when it is
not `∅`, the hypotheses of coinduction when one is not `⊥` (`noHyp`), the mask when it is not `⊤`
(`NSet.univ`, Iris-Lean's `⊤`); the full mask prints `⊤` everywhere under the scope. A form whose
bound or decoder is not a signature's prints as it does without the scope.

| term | printed |
|---|---|
| `fupd S.bound (S.level.dec S.known) E₁ E₂ P`, `S.fupd E₁ E₂ P` | `\|={E₁,E₂}=> P` (`\|={E}=> P`) |
| `fupd S.bound (S.level.dec G) E₁ E₂ P`, `S.fupdAt G E₁ E₂ P` | `\|={E₁,E₂}=>[G] P` |
| `pwp S.bound (S.level.dec S.known) ∅ ⊥ E e Φ`, `gwp … ⊥ ⊥ …`, `S.wp E e Φ` | `WP e @ E {{ Φ }}` |
| `pwp S.bound (S.level.dec G) ∅ ⊥ E e Φ`, `S.wpAt G ∅ E e Φ` | `WP e @ G; E {{ v, Q }}` |
| `pwp … J ⊥ …`, `gwp … J ⊥ ⊥ …` | `WP[J] e @ … {{ v, Q }}` |
| `gwp … J r g …` | `WP[J; r, g] e @ … {{ v, Q }}` |
| `twp S.bound (S.level.dec G) E e Φ`, `S.twp E e Φ`, `S.twpAt G E e Φ` | `WP e @ … [{ v, Q }]` |
| `Code.handle p ↑N`, `S.inv N p`, `Code.inv p ↑N` | `inv N p` (`inv N P` for `p = ↑P`) |
| `S.known c`, `Theory.known S.theory c`, `Code.ofClaim c` | `known(c)` |
| `G c`, `G : S.Know` | `known[G](c)` |
| the claims `S.callClaim E e p`, … in `known(…)` | `WP e @ E {{ v, q }}`, … |
| `IProp Ordinal (HeapBase S.Res) (Sig.GFOf …)`, `iProp S.Base S.GF` | `S.iProp` |

## Main statements
The delaborators `Sig.delabFupd`, `Sig.delabGwp`, `Sig.delabPwp`, `Sig.delabTwp`,
`Sig.delabHandle`, `Sig.delabKnown`. -/

@[expose] public section

namespace NoStepIndex
namespace Sig
open Iris Iris.BI
open Formula

public meta section
open Lean Meta PrettyPrinter Delaborator SubExpr

/-! ## The arguments a signature fixes -/

/-- The signature of a level: `S.level`, or its unfolding `Sig.levelOf S.Res …`. -/
def sigOfLevel? (L : Expr) : Option Expr :=
  if L.isAppOfArity ``Sig.level 1 then some L.appArg!
  else if L.isAppOfArity ``Sig.levelOf 8 then
    let R := L.getArg! 0
    if R.isAppOfArity ``Sig.Res 1 then some R.appArg! else none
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

/-- The signature of a theory: `S.theory`, or its unfolding `Sig.theoryOf S.Res …`. -/
def sigOfTheory? (T : Expr) : Option Expr :=
  if T.isAppOfArity ``Sig.theory 1 then some T.appArg!
  else if T.isAppOfArity ``Sig.theoryOf 9 then
    let R := T.getArg! 0
    if R.isAppOfArity ``Sig.Res 1 then some R.appArg! else none
  else none

/-- Whether the knowledge `G` is what is known at the signature `S`: `S.known`, or
`Theory.known T` at the theory of `S`. -/
def isKnownOf (S G : Expr) : Bool :=
  (G.isAppOfArity ``Sig.known 1 && G.appArg! == S) ||
    (G.isAppOfArity ``Theory.known 11 && sigOfTheory? (G.getArg! 10) == some S)

/-- Whether a mask is the full one: `NSet.univ`, or `⊤`. -/
def isFullMask (E : Expr) : Bool :=
  E.isAppOfArity ``NSet.univ 1 || E.isAppOf ``Iris.Std.Top.top

/-- Whether a call specification is the empty one, `∅`. -/
def isEmptySpec (J : Expr) : Bool :=
  J.isAppOf ``EmptyCollection.emptyCollection

/-- Whether a hypothesis of coinduction is the empty one, `⊥` (`noHyp`). -/
def isNoHyp (r : Expr) : Bool :=
  r.isAppOfArity ``noHyp 6

/-- Delaborate the subterm at the path of argument indices. -/
def delabAt : List Nat → Delab
  | [] => delab
  | i :: is => withNaryArg i (delabAt is)

/-- The subterm at the path of argument indices. -/
def getAt (e : Expr) : List Nat → Expr
  | [] => e
  | i :: is => getAt (e.getArg! i) is

/-! ## Building the syntax -/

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

/-- The weakest precondition from its parts: the knowledge when it is not what is known, the call
specification when it is not `∅` or a hypothesis is printed, the hypotheses when one is not `⊥`,
the mask when it is not `⊤` or the knowledge is printed. -/
def mkWp (total : Bool) (G? J? : Option Term) (rg? : Option (Term × Term)) (full : Bool)
    (E e Φ : Term) : DelabM Term := do
  let inner ← postInner Φ
  let x ← match G? with
    | some G => `(Iris.wpExpr| $e:term @ $G ; $E)
    | none => if full then `(Iris.wpExpr| $e:term) else `(Iris.wpExpr| $e:term @ $E)
  let post ← if total then `(wpPostcond| [{ $inner }]) else `(wpPostcond| {{ $inner }})
  match rg?, J? with
  | some (r, g), some J => `(WP[$J; $r, $g] $x:wpExpr $post:wpPostcond)
  | some (r, g), none => `(WP[∅; $r, $g] $x:wpExpr $post:wpPostcond)
  | none, some J => `(WP[$J] $x:wpExpr $post:wpPostcond)
  | none, none => `(WP $x:wpExpr $post:wpPostcond)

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
hypotheses `r g` at `i + 3`, `i + 4` (`rg`), `pwp` with `g` at `i + 3`, `twp` with none. -/
def delabModelWp (total : Bool) (hyps : Nat) : Delab := do
  let e ← getExpr
  let i := 12
  let some S := sigOfBound? (e.getArg! i) | failure
  let some (S', p) := sigOfDec? (e.getArg! (i + 1)) | failure
  guard (S == S')
  let G? ← delabKnow? S (i + 1) p
  let jIdx := i + 2
  let hIdx := if total then jIdx else jIdx + 1
  let eIdx := hIdx + hyps
  let J? ← if total || isEmptySpec (e.getArg! jIdx) then pure none
    else some <$> withNaryArg jIdx delab
  let rg? ← match hyps with
    | 2 =>
      if isNoHyp (e.getArg! hIdx) && isNoHyp (e.getArg! (hIdx + 1)) then pure none
      else pure (some (← withNaryArg hIdx delab, ← withNaryArg (hIdx + 1) delab))
    | 1 =>
      if isNoHyp (e.getArg! hIdx) then pure none
      else pure (some (← `(⊥), ← withNaryArg hIdx delab))
    | _ => pure none
  mkWp total G? J? rg? (isFullMask (e.getArg! eIdx)) (← withNaryArg eIdx delab)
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

/-- The words of the weakest preconditions: `S.gwpAt G J r g E e Φ`, `S.wpAt G J E e Φ`,
`S.wp E e Φ`, `S.twpAt G E e Φ`, `S.twp E e Φ`; the index of the knowledge (or none), of the
call specification (or none), of the hypotheses `r g` (or none), of the mask. -/
def delabWord (total : Bool) (gIdx jIdx rIdx : Option Nat) (eIdx : Nat) : Delab := do
  let e ← getExpr
  let S := e.getArg! 0
  let G? ← match gIdx with
    | some i => if isKnownOf S (e.getArg! i) then pure none else some <$> withNaryArg i delab
    | none => pure none
  let J? ← match jIdx with
    | some i => if isEmptySpec (e.getArg! i) then pure none else some <$> withNaryArg i delab
    | none => pure none
  let rg? ← match rIdx with
    | some i =>
      if isNoHyp (e.getArg! i) && isNoHyp (e.getArg! (i + 1)) then pure none
      else pure (some (← withNaryArg i delab, ← withNaryArg (i + 1) delab))
    | none => pure none
  mkWp total G? J? rg? (isFullMask (e.getArg! eIdx)) (← withNaryArg eIdx delab)
    (← withNaryArg (eIdx + 1) delab) (← withNaryArg (eIdx + 2) delab)

/-- The word `S.gwpAt G J r g E e Φ`. -/
@[scoped delab app.NoStepIndex.Sig.gwpAt]
def delabGwpAt : Delab := whenPPOption getPPNotation do
  guard ((← getExpr).getAppNumArgs == 8)
  delabWord false (some 1) (some 2) (some 3) 5

/-- The word `S.wpAt G J E e Φ`. -/
@[scoped delab app.NoStepIndex.Sig.wpAt]
def delabWpAt : Delab := whenPPOption getPPNotation do
  guard ((← getExpr).getAppNumArgs == 6)
  delabWord false (some 1) (some 2) none 3

/-- The word `S.wp E e Φ`. -/
@[scoped delab app.NoStepIndex.Sig.wp]
def delabWp : Delab := whenPPOption getPPNotation do
  guard ((← getExpr).getAppNumArgs == 4)
  delabWord false none none none 1

/-- The word `S.twpAt G E e Φ`. -/
@[scoped delab app.NoStepIndex.Sig.twpAt]
def delabTwpAt : Delab := whenPPOption getPPNotation do
  guard ((← getExpr).getAppNumArgs == 5)
  delabWord true (some 1) none none 2

/-- The word `S.twp E e Φ`. -/
@[scoped delab app.NoStepIndex.Sig.twp]
def delabSigTwp : Delab := whenPPOption getPPNotation do
  guard ((← getExpr).getAppNumArgs == 4)
  delabWord true none none none 1

/-- The full mask prints as `⊤`. -/
@[scoped delab app.NoStepIndex.NSet.univ]
def delabUniv : Delab := whenPPOption getPPNotation do
  guard ((← getExpr).getAppNumArgs == 1)
  `(⊤)

/-! ## Invariants -/

/-- A code printed where the notation takes a code or a proposition: `P` for the native code
`↑P`. -/
def delabCodeArg : Delab := do
  let p ← getExpr
  if p.isAppOfArity ``Code.ofProp 14 then withNaryArg 10 delab else delab

/-- The invariant `inv N p`, from the code at the argument `pIdx` and the set of names at
`nIdx`: `N` for the namespace `↑N`. -/
def mkInv (pIdx nIdx : Nat) : Delab := do
  let e ← getExpr
  let N := e.getArg! nIdx
  let Nstx ← if N.isAppOfArity ``NoStepIndex.nclose 1 then withNaryArg nIdx (withNaryArg 0 delab)
    else failure
  let p ← withNaryArg pIdx delabCodeArg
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
  let p ← withNaryArg 2 delabCodeArg
  `(inv $(← withNaryArg 1 delab) $p)

/-! ## Claims -/

/-- The postcondition of a claim, a family of codes `fun v => q`: `v, q`, with `q` printed as a
proposition when it is the native code of one. -/
def delabClaimPost (total : Bool) : DelabM (TSyntax `wpPostcond) := do
  let p ← getExpr
  let inner ← if p.isLambda then
      withBindingBodyUnusedName fun v => do
        let q ← delabCodeArg
        `(wpPostcondInner| $(⟨v⟩):ident, $(← unpackIprop q))
    else `(wpPostcondInner| $(← delab):term)
  if total then `(wpPostcond| [{ $inner }]) else `(wpPostcond| {{ $inner }})

/-- The claim of a code: a call claim as `WP e @ E {{ v, q }}`, a total call claim as
`WP e @ E [{ v, q }] at n`, a stored update as `|={E₁,E₂}=> p`; any other claim as itself. The
claim is `Claim.inject a` with `a` a claim of the formula tier, or a word of the signature. -/
def delabClaim : Delab := do
  let c ← getExpr
  let wpx (E : Expr) (Ei : Nat) (ei : Nat) : DelabM (TSyntax ``Iris.wpExpr) := do
    let estx ← withNaryArg ei delab
    if isFullMask E then `(Iris.wpExpr| $estx:term)
    else `(Iris.wpExpr| $estx:term @ $(← withNaryArg Ei delab))
  let upd (E₁ E₂ : Expr) (i : Nat) : DelabM Term := do
    let p ← withNaryArg (i + 2) delabCodeArg
    if E₁ == E₂ then `(|={$(← withNaryArg i delab)}=> $p)
    else `(|={$(← withNaryArg i delab),$(← withNaryArg (i + 1) delab)}=> $p)
  if c.isAppOfArity ``Sig.callClaim 4 then
    let x ← wpx (c.getArg! 1) 1 2
    let post ← withNaryArg 3 (delabClaimPost false)
    return ← `(WP $x:wpExpr $post:wpPostcond)
  if c.isAppOfArity ``Sig.totalCallClaim 5 then
    let x ← wpx (c.getArg! 1) 1 2
    let post ← withNaryArg 4 (delabClaimPost true)
    return ← `(WP $x:wpExpr $post:wpPostcond at $(← withNaryArg 3 delab))
  if c.isAppOfArity ``Sig.storedUpdateClaim 4 then
    return ← upd (c.getArg! 1) (c.getArg! 2) 1
  if c.isAppOfArity ``Claim.inject 6 then
    let a := c.getArg! 5
    if a.isAppOfArity ``Code.callClaim 13 && (sigOfLevel? (a.getArg! 9)).isSome then
      return ← withNaryArg 5 do
        let x ← wpx (a.getArg! 10) 10 11
        let post ← withNaryArg 12 (delabClaimPost false)
        `(WP $x:wpExpr $post:wpPostcond)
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

/-- What is known of a claim, `Theory.known T c` at the theory of a signature: `known(c)`. -/
@[scoped delab app.NoStepIndex.Formula.Theory.known]
def delabTheoryKnown : Delab := whenPPOption getPPNotation do
  let e ← getExpr
  guard (e.getAppNumArgs == 12)
  guard (sigOfTheory? (e.getArg! 10)).isSome
  `(known($(← withNaryArg 11 delabClaim)))

/-- The code of a claim at a signature, `Code.ofClaim c`: `known(c)`. -/
@[scoped delab app.NoStepIndex.Formula.Code.ofClaim]
def delabOfClaim : Delab := whenPPOption getPPNotation do
  let e ← getExpr
  guard (e.getAppNumArgs == 11)
  guard (sigOfLevel? (e.getArg! 9)).isSome
  `(known($(← withNaryArg 10 delabClaim)))

/-- What a knowledge `G : S.Know`, a variable, holds of a claim: `known[G](c)`. -/
@[scoped delab app]
def delabKnowAt : Delab := whenPPOption getPPNotation do
  let e ← getExpr
  guard (e.getAppNumArgs == 1 && e.getAppFn.isFVar)
  let ty ← instantiateMVars (← inferType e.getAppFn)
  guard (ty.isAppOfArity ``Sig.Know 1)
  `(known[$(← withAppFn delab)]($(← withAppArg delabClaim)))

/-! ## The propositions of a signature -/

/-- `S.iProp`, from the printed signature `S`. -/
def mkSigIProp (S : Term) : DelabM Term :=
  match S with
  | `($S:ident) => return mkIdent (S.getId ++ `iProp)
  | _ => `(Sig.iProp $S)

/-- The signature of a base and a ghost constructor: `S.Base` and `S.GF`, or their unfoldings
`HeapBase S.Res` and `Sig.GFOf … S.ExtGF`; the path to `S` in the base. -/
def sigOfBaseGF? (B GF : Expr) : Option (Expr × List Nat) :=
  let S? : Option (Expr × List Nat) :=
    if B.isAppOfArity ``Sig.Base 1 then some (B.appArg!, [0])
    else if B.isAppOfArity ``HeapBase 2 && (B.getArg! 0).isAppOfArity ``Sig.Res 1 then
      some ((B.getArg! 0).appArg!, [0, 0])
    else none
  match S? with
  | some (S, path) =>
    if (GF.isAppOfArity ``Sig.GF 1 && GF.appArg! == S) ||
        (GF.isAppOfArity ``Sig.GFOf 5 && GF.getArg! 4 == mkApp (mkConst ``Sig.ExtGF) S) then
      some (S, path)
    else none
  | none => none

/-- The propositions of a signature, `IProp Ordinal S.Base S.GF` (or with `HeapBase S.Res` and
`Sig.GFOf …`): `S.iProp`. -/
@[scoped delab app.NoStepIndex.IProp]
def delabIProp : Delab := whenPPOption getPPNotation do
  let e ← getExpr
  guard (e.getAppNumArgs == 6)
  let some (_, path) := sigOfBaseGF? (e.getArg! 2) (e.getArg! 4) | failure
  mkSigIProp (← withNaryArg 2 (delabAt path))

/-- The propositions of a signature, `iProp S.Base S.GF`: `S.iProp`. -/
@[scoped delab app.NoStepIndex.iProp]
def delabIProp' : Delab := whenPPOption getPPNotation do
  let e ← getExpr
  guard (e.getAppNumArgs == 4)
  let some (_, path) := sigOfBaseGF? (e.getArg! 0) (e.getArg! 2) | failure
  mkSigIProp (← withNaryArg 0 (delabAt path))

end

end Sig
end NoStepIndex

end
