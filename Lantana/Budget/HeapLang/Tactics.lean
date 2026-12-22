/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.TacticsHeap
public import Lantana.Budget.Core.Gas
public import Lantana.Budget.HeapLang.Size

/-! # HeapLang: the gas tactics

A step, the fuel of a step rule or the unit of a call taken from the gas `Budget.gas D L d μ` of
the bill `thCarriers i D` of the thread, at a goal of the proof mode whose conclusion is a `glwp`
of HeapLang (or a word of a signature that unfolds to one, `S.lwpAt G i E e Φ`). The gas keeps
the size `μ` above the size of the thread's code (`Exp.size`): a step records the size of the
code after it, plus one; the fuel of a step rule and the unit of a call record the size of the
code as it stands. A bill written as an insertion or a union is paid by one gas for each part,
and `S.erase k` or `S \ K` by the gases of `S`.

* `size_lt_open`: the comparison of two sizes with a part that is not known.
* `gas_step`: one pure step of the redex, paid by the gas; the goal ends at the hypotheses `g g`.
* `gas_pures [h₁, …]`: `gas_step` until no step is left that it takes, deciding comparisons by
  the facts `h₁, …` if given, and stopping where the coinduction hypothesis applies.
* `gas_fuel HF`: `HF : Obl.fuels D 1`, the fuel of a step rule applied by hand.
* `gas_unit HB [: d'] [at L']`: `HB : Budget.unit D L d`, the unit of a call, at a lower depth
  `d'` or layer `L'` if given.
* `gas_choose law $$ spats with %n pat`: `chooseNat()` by one of its laws, as `lwp_choose`.

The steps are those of HeapLang's driver (`evalStep`, `evalPures`) with the gas as the payer
(`findGasHyps`, `runGasStep`), and the choice is that of `lwp_choose` (`applyChoose`).
See `docs/budget.md`, §7.

## Main statements
`tac_gas_step`, `findGasHyps`, `runGasStep`, `gasRunOut?`, the tactics `size_lt_open`,
`gas_step`, `gas_pures`, `gas_fuel`, `gas_unit`, `gas_choose` -/

@[expose] public section

namespace Lantana.HeapLang

open Iris Iris.BI Iris.ProofMode Lantana
open scoped Lantana.Measure

section Rules

open NoStepIndex Lantana.Model
open Ordinals (Ordinal)

variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)] [HeapLangIn B]
  [ThreadMapIn B] [TraceIn Exp State Empty B] {U : Type 3 → Type 3} [InvIn GF U] {Idx : Type}
  [ModelIn Idx B] [FairChoices Idx]
variable {β : Bound Ordinal.{2}} {d : Label Ordinal.{2} B GF U → iProp B GF}
  {J : LCallSpec B GF Exp Val} {r g : LConf B GF Exp Val → iProp B GF} {i : ThreadId}
  {E : NSet Name} {C : List ECtxItem} {Φ : Val → iProp B GF}

/-- One pure step of the redex of `e` that observes no witness, paid by the gas of the bill `D`,
which stays the gas of the smaller size `μ'`. -/
theorem tac_gas_step {e e' : Exp} {φ : Prop} [PureExecCtx φ 1 e e'] (hφ : φ) {D : OblIds}
    {L : Layer} {δ : Depth} {μ' μ : Measure} (h : μ' < μ) :
    threadExpr i C e ⊢ thCarriers i D -∗ Budget.gas D L δ μ -∗
      (thCarriers i D -∗ Budget.gas D L δ μ' -∗ threadExpr i C e' -∗
        mupd β d E E (glwp β d J g g i E e' Φ)) -∗
      glwp β d J r g i E e Φ := by
  iintro HT HD HGas H
  imod Budget.gas_step h $$ HGas with ⟨HGas, HF⟩
  iapply tac_lwp_step hφ $$ HT HD HF
  iintro HD - HT
  iapply H $$ HD HGas HT

end Rules

/-- `size_lt_open`: the comparison of two sizes with a part that is not known, such as the body
of a function that is a variable: the sizes are computed with the unknown part left as it is,
then compared by `omega`. -/
macro "size_lt_open" : tactic =>
  `(tactic| ((try simp only [Exp.size, Val.bodySize, Exp.subst, Exp.substStr, Exp.ofVal,
      ECtxItem.fill, ↓reduceIte]); omega))

public meta section

open Lean Elab Tactic Meta

/-! ## The size of the thread's code -/

/-- The value of a closed natural number term, by the kernel's reduction. -/
def evalNatKernel? (e : Expr) : MetaM (Option Nat) := do
  let e ← instantiateMVars e
  if e.hasExprMVar then return none
  let r ← try ofExceptKernelException (Kernel.whnf (← getEnv) (← getLCtx) e)
    catch _ => return none
  if let some n := r.nat? then return some n
  if let some n := r.rawNatLit? then return some n
  if r.isConstOf ``Nat.zero then return some 0
  return none

/-- The items written at the front of the context `C`, and the rest of `C`. -/
partial def ctxItems (C : Expr) : MetaM (Array Expr × Expr) := do
  let C := (← instantiateMVars C).consumeMData
  match_expr C with
  | List.cons _ a C' => do
    let (items, rest) ← ctxItems C'
    return (#[a] ++ items, rest)
  | HAppend.hAppend _ _ _ _ K C' => do
    let (items, rest) ← ctxItems K
    unless rest.isAppOf ``List.nil do return (#[], C)
    let (items', rest') ← ctxItems C'
    return (items ++ items', rest')
  | _ => return (#[], C)

/-- The code of a thread with the token `threadExpr i C e`: `e` in the items written at the front
of `C`. The rest of `C` is the context of the caller. -/
def localCode (C e : Expr) : MetaM Expr := do
  let (items, _) ← ctxItems C
  return items.foldl (fun acc Ki => mkApp2 (mkConst ``ECtxItem.fill) Ki acc) e

/-- The code `code` with the unit value for its variables that are values or expressions: a
function that the thread is given is called by its specification, so its body does not count. -/
def closeCode (code : Expr) : MetaM Expr := do
  let code ← instantiateMVars code
  let unitVal := mkApp (mkConst ``Val.lit) (mkConst ``BaseLit.unit)
  let mut code := code
  for x in (collectFVars {} code).fvarIds do
    let ty ← whnfR (← x.getType)
    if ty.isConstOf ``Val then
      code := code.replaceFVarId x unitVal
    else if ty.isConstOf ``Exp then
      code := code.replaceFVarId x (mkApp (mkConst ``Exp.val) unitVal)
  return code

/-! ## The gases that pay the bill -/

/-- A gas `Budget.gas K L d μ` of the context. -/
structure GasPart where
  /-- The name of the hypothesis. -/
  name : Name
  /-- The layer `L`. -/
  layer : Expr
  /-- The depth `d`. -/
  depth : Expr
  /-- The size `μ`, which bounds the size of the code. -/
  bound : Expr
  /-- The hypothesis, `Budget.gas K L d μ`. -/
  type : Expr

/-- How gases of the context pay a bill: one gas for the whole of it, the gases of the two parts
of an insertion or a union, or the gases of a bill that has lost the obligation `k` or the
obligations `K`. -/
inductive GasCover where
  /-- One gas of the bill. -/
  | part (p : GasPart)
  /-- The bill `S.insert k`: a gas of `{k}` and the gases of `S`. -/
  | insert (ck cS : GasCover)
  /-- The bill `S ∪ T`: the gases of `S` and those of `T`. -/
  | union (cS cT : GasCover)
  /-- The bill `S.erase k`: the gases of `S`. -/
  | erase (k : Expr) (c : GasCover)
  /-- The bill `S \ K`: the gases of `S`. -/
  | diff (K : Expr) (c : GasCover)

/-- The gases of a cover. -/
def GasCover.parts : GasCover → Array GasPart
  | .part p => #[p]
  | .insert a b | .union a b => a.parts ++ b.parts
  | .erase _ c | .diff _ c => c.parts

/-- What a step takes from the context: the token, the bill and the gases that pay it, with the
context `C` and the expression `e` of the token. -/
structure GasHyps where
  /-- The name of the token `threadExpr i C e`. -/
  token : Name
  /-- The name of the bill `thCarriers i D`. -/
  bill : Name
  /-- The gases that pay the bill. -/
  cover : GasCover
  /-- The context `C` of the token. -/
  ctx : Expr
  /-- The expression `e` of the token. -/
  expr : Expr

/-- The thread ids `i` and `j` are equal by definition: a rule may state the thread of a fair
choice, which is a number only after its instance is unfolded. -/
def eqThread (i j : Expr) : MetaM Bool :=
  withNewMCtxDepth <| isDefEq i j

/-- The gas of the context whose bill is `D`. -/
def findGasPart? {u : Lean.Level} {prop bi e₀ : Expr} (hyps : @Hyps u prop bi e₀) (D : Expr) :
    MetaM (Option GasPart) := do
  let some (name, ty) ← findSpatialHyp hyps fun ty => do
      let some #[D', _, _, _] := lastArgs? ty ``Lantana.Budget.gas 4 | return false
      eqReducible D' D
    | return none
  let args := ty.getAppArgs
  return some { name, layer := args[args.size - 3]!, depth := args[args.size - 2]!,
                bound := args.back!, type := ty }

/-- The gases of the context that pay the bill `D`: one gas of `D`, the gases of the parts of an
insertion or a union, or the gases of `S` for `S.erase k` and `S \ K`. -/
partial def findGasCover? {u : Lean.Level} {prop bi e₀ : Expr} (hyps : @Hyps u prop bi e₀)
    (D : Expr) : MetaM (Option GasCover) := do
  if let some p ← findGasPart? hyps D then return some (.part p)
  let D := (← instantiateMVars D).consumeMData
  let ins (k S : Expr) : MetaM (Option GasCover) := do
    let single ← mkAppOptM ``Singleton.singleton #[none, some (← inferType D), none, some k]
    let some pk ← findGasPart? hyps single | return none
    let some cS ← findGasCover? hyps S | return none
    return some (.insert (.part pk) cS)
  match_expr D with
  | Insert.insert _ _ _ k S => ins k S
  | Std.ExtTreeSet.insert _ _ _ S k => ins k S
  | Union.union _ _ S T =>
    let some cS ← findGasCover? hyps S | return none
    let some cT ← findGasCover? hyps T | return none
    return some (.union cS cT)
  | Std.ExtTreeSet.erase _ _ _ S k =>
    let some c ← findGasCover? hyps S | return none
    return some (.erase k c)
  | SDiff.sdiff _ _ S K =>
    let some c ← findGasCover? hyps S | return none
    return some (.diff K c)
  | _ => return none

/-- The token `threadExpr i C e` of the thread `i` with the expression `e` in the goal `ig`, the
bill `thCarriers i D` and the gases that pay it. -/
def findGasHyps (tac : String) (ig : IrisGoal) (i e : Expr) : MetaM GasHyps := do
  let (token, ctx) ← findToken tac ig.hyps i e eqThread
  let (bill, D) ← findBill tac ig.hyps i eqThread
  let some cover ← findGasCover? ig.hyps D
    | throwError "{tac}: no gas of the bill{indentExpr D}\nof the thread: a hypothesis \
        Budget.gas D _ _ _ for it, one for each part of an insertion or a union, or those of S \
        for S.erase k or S \\ K"
  return { token, bill, cover, ctx, expr := e }

/-- The hypotheses of the thread of the main goal, a `glwp` of HeapLang, and the code of the
thread. -/
def gasHypsOfGoal (tac : String) : TacticM (GasHyps × Expr) := withMainContext do
  let some g ← lwpGoal? (← getMainTarget)
    | throwError "{tac}: the goal is not a glwp of HeapLang in the proof mode"
  let h ← findGasHyps tac g.ig g.i g.e
  return (h, ← localCode h.ctx g.e)

/-! ## Taking from the gases -/

/-- The message of the tactic `tac` whose gas `p` has no unit left for `what` (a step, a call) of
the thread's expression `e`: the code that is left has the size `n`, which is not below `m`. -/
def noGasMsg (tac : String) (p : GasPart) (what : String) (e : Expr) (n m : Nat) :
    MessageData :=
  m!"{tac}: no unit left in {p.name} : {p.type} for {what}{indentExpr e}\nthe code that is left \
    has the size {n}, which is not below {m}: a spec has to pay for it"

/-- A size above the code `code` as a measure, and a proof that it is below the size of the gas
`p`, which is `ℵ` or a natural number (a cast or a numeral). The size is that of `code`, which is
about to lose a node, or with `after`, one more than that of `code`, which is the code after the
step. When the sizes are numbers and the gas does not pay, the message names the gas, `what` it
pays for and the thread's expression `e` (`noGasMsg`). -/
def sizeBelow (tac : String) (code : Expr) (p : GasPart) (what : String) (e : Expr)
    (after : Bool := false) : TacticM (Term × Term) := do
  let size := mkApp (mkConst ``Exp.size) (← closeCode code)
  let bound := (← instantiateMVars p.bound).consumeMData
  let large := bound.isConstOf ``Lantana.Measure.large
  let boundNat? :=
    if bound.isAppOfArity ``Nat.cast 3 then some bound.appArg!
    else if bound.isAppOfArity ``OfNat.ofNat 3 then some (bound.getArg! 1)
    else none
  unless large || boundNat?.isSome do
    throwError "{tac}: the size of the gas is not ℵ or a natural number:{indentExpr bound}"
  let unknown ← `(by first | size_lt_open | fail "the size of the code that is left is not \
    known to be smaller: a spec has to pay for it")
  match ← evalNatKernel? size with
  | some n =>
    let n' := if after then n + 1 else n
    let μ' ← `((($(Syntax.mkNumLit (toString n')) : Nat) : Measure))
    if large then return (μ', ← `(Measure.natCast_lt_large _))
    match ← evalNatKernel? boundNat?.get! with
    | some m =>
      unless n' < m do throwError noGasMsg tac p what e n (if after then m - 1 else m)
      return (μ', ← `(Measure.natCast_lt_natCast (by decide)))
    | none => return (μ', ← `(Measure.natCast_lt_natCast $unknown))
  | none =>
    let sizeStx ← Term.exprToSyntax size
    let μ' ← if after then `((($sizeStx + 1 : Nat) : Measure))
      else `((($sizeStx : Nat) : Measure))
    if large then return (μ', ← `(Measure.natCast_lt_large _))
    return (μ', ← `(Measure.natCast_lt_natCast $unknown))

/-- What a tactic does with the gases of a cover: `take p μ' μ hlt H` is the tactic that takes `H`
from the gas `p`, which stays the gas of the size `μ'` with `hlt : μ' < μ`, for `what` (a step, a
call), and the four rules join what the parts gave. -/
structure CoverRules where
  /-- What the gases pay for, in the message of a gas that does not pay (`noGasMsg`). -/
  what : String
  /-- The tactic that takes from one gas. -/
  take : GasPart → Term → Term → Term → Ident → TacticM (TSyntax `tactic)
  /-- The rule that joins what the two parts of an insertion gave. -/
  insert : Term
  /-- The rule that joins what the two parts of a union gave. -/
  union : Term
  /-- The rule, at the obligation `k`, from what `S` gave to what `S.erase k` needs. -/
  erase : Term → TacticM Term
  /-- The rule, at the obligations `K`, from what `S` gave to what `S \ K` needs. -/
  diff : Term → TacticM Term

/-- Takes from each gas of the cover `c` and joins what they gave as the hypothesis `out`. The
sizes are compared with that of `code`, as in `sizeBelow`, at the thread's expression `e`; a side
condition that is not proved stops the tactic. -/
partial def takeCover (tac : String) (r : CoverRules) (code e : Expr) (after : Bool)
    (c : GasCover) (out : Ident) : TacticM Unit := withMainContext do
  let sub (s : String) : Ident := mkIdent (Name.mkSimple (out.getId.toString ++ "✝" ++ s))
  match c with
  | .part p =>
    let (μ', hlt) ← sizeBelow tac code p r.what e (after := after)
    let μ ← Term.exprToSyntax p.bound
    Term.withoutErrToSorry <| evalTactic (← r.take p μ' μ hlt out)
  | .insert ck cS =>
    takeCover tac r code e after ck (sub "k")
    takeCover tac r code e after cS (sub "s")
    evalTactic (← `(tactic| ihave $out:ident :=
      $(r.insert):term $$ $(sub "k"):ident $(sub "s"):ident))
  | .union cS cT =>
    takeCover tac r code e after cS (sub "s")
    takeCover tac r code e after cT (sub "t")
    evalTactic (← `(tactic| ihave $out:ident :=
      $(r.union):term $$ $(sub "s"):ident $(sub "t"):ident))
  | .erase k c =>
    takeCover tac r code e after c (sub "e")
    let rule ← r.erase (← Term.exprToSyntax k)
    evalTactic (← `(tactic| ihave $out:ident := $rule:term $$ $(sub "e"):ident))
  | .diff K c =>
    takeCover tac r code e after c (sub "d")
    let rule ← r.diff (← Term.exprToSyntax K)
    evalTactic (← `(tactic| ihave $out:ident := $rule:term $$ $(sub "d"):ident))

/-- The fuel of one step from each gas. -/
def fuelRules : TacticM CoverRules := do
  return {
    what := "a step of"
    take := fun p μ' μ hlt H => do
      let HGas := mkIdent p.name
      `(tactic| imod Budget.gas_step (μ' := $μ') (μ := $μ) $hlt $$ $HGas:ident with
          ⟨$HGas:ident, $H:ident⟩)
    insert := ← `(Obl.fuels_singleton_insert _ _ _)
    union := ← `(Obl.fuels_union _ _ _)
    erase := fun k => `(Obl.fuels_erase $k _ _)
    diff := fun K => `(Obl.fuels_diff $K _ _) }

/-- The unit of the depth `d'` in fuel of the layer `L'` from each gas. -/
def unitRules (d' L' : Term) : TacticM CoverRules := do
  let hd ← `(by first | depth_le | fail "gas_unit: the depth of the call is not known to be at \
    or below the depth of the gas: the depth of the function has to list it")
  let hL ← `(by first | layer_le | fail "gas_unit: the layer of the unit is not known to be at \
    or below the layer of the gas")
  return {
    what := "a call in"
    take := fun p μ' μ hlt H => do
      let HGas := mkIdent p.name
      `(tactic| imod Budget.gas_call (μ' := $μ') (μ := $μ) (d' := $d') (L' := $L') $hlt $hL $hd
          $$ $HGas:ident with ⟨$HGas:ident, $H:ident⟩)
    insert := ← `(Budget.unit_insert _ _ _)
    union := ← `(Budget.unit_union _ _ _)
    erase := fun k => `(Budget.unit_erase $k _)
    diff := fun K => `(Budget.unit_diff $K _) }

/-- One pure step to `e'` with the hypotheses `h`, paid by the gases: by `tac_gas_step` from one
gas, else by `tac_lwp_step` from the fuel of one step that each gas gives. -/
def runGasStep (tac : String) (e' : Expr) (h : GasHyps) : TacticM Unit := withMainContext do
  let code ← localCode h.ctx e'
  let (H, HD) := (mkIdent h.token, mkIdent h.bill)
  match h.cover with
  | .part p =>
    let (μ', hlt) ← sizeBelow tac code p "a step of" h.expr (after := true)
    let μ ← Term.exprToSyntax p.bound
    let HGas := mkIdent p.name
    let step ← `(tactic|
      iapply tac_gas_step (μ' := $μ') (μ := $μ) ?hφ $hlt $$ $H:ident $HD:ident $HGas:ident)
    let back ← `(tactic| iintro $HD:ident $HGas:ident $H:ident)
    try Term.withoutErrToSorry <| stepAtMain step back
    catch ex =>
      throwError "{tac}: the step with {H} {HD} {HGas} fails:{indentD ex.toMessageData}"
  | c =>
    let HF := mkIdent (Name.mkSimple "gas✝")
    takeCover tac (← fuelRules) code h.expr true c HF
    let step ← `(tactic| iapply tac_lwp_step ?hφ $$ $H:ident $HD:ident $HF:ident)
    let back ← `(tactic| iintro $HD:ident - $H:ident)
    try Term.withoutErrToSorry <| stepAtMain step back
    catch ex => throwError "{tac}: the step with {H} {HD} fails:{indentD ex.toMessageData}"

/-- At the main goal whose expression has a one-step pure redex, with the token, the bill and its
gases in the context, the message of the tactic `tac` that cannot take the step because a gas
does not pay for it (`sizeBelow`); `none` otherwise. A tactic that fails where the pure steps
before it have stopped for want of gas gives this message. -/
def gasRunOut? (tac : String) : TacticM (Option MessageData) := withMainContext do
  let some g ← lwpGoal? (← getMainTarget) | return none
  if ← isValExp g.e then return none
  let some (_, e', _) ← findPureRedex? g.e | return none
  let some h ← try pure (some (← findGasHyps tac g.ig g.i g.e)) catch _ => pure none
    | return none
  let code ← localCode h.ctx e'
  for p in h.cover.parts do
    try discard <| sizeBelow tac code p "a step of" g.e (after := true)
    catch ex => return some ex.toMessageData
  return none

/-! ## The tactics -/

/-- `gas_step`: one pure step, observing no witness, of the redex of the goal, a `glwp` of
HeapLang at the hypotheses `r g`, paid by the gas `Budget.gas D L d μ` of the bill
`thCarriers i D` of the token `threadExpr i C e`, by one gas for each part of an insertion or a
union, or by the gases of `S` for `S.erase k` or `S \ K`. The size of the thread's code after
the step, plus one, has to be below `μ`, and becomes the size of the gas; the bill, the gas and
the token at the reduct `e'` come back under their names, and the goal is at the hypotheses
`g g` and at `e'`, computed by `lwp_expr_simp` if it has something to compute. The pure
condition is tried with `trivial` and `decide`, else left as a goal. When a gas does not pay for
the step, the message names the gas and the expression (`noGasMsg`). -/
syntax (name := gasStep) "gas_step" : tactic

elab_rules : tactic
  | `(tactic| gas_step) => evalStep findGasHyps runGasStep "gas_step"

/-- `gas_pures`: `gas_step` repeated, with `lwp_expr_simp` between steps, until the expression
is a value, has no one-step pure redex, has one whose pure condition `trivial` and `decide` do
not prove, or, after the first step, has one that `gas_step` fails to take, as when the code
after it is not smaller than the size of the gas; it fails if no step is taken. A call of a
`rec` value is a pure redex, a recursive call included, which the gas pays for only if the body
of the function is smaller than the size left; under `lwp_cofix` the steps stop after one that
reaches the goal of the coinduction hypothesis (`atCofixHyp`). `gas_pures [h₁, …, hₙ]` decides
the comparisons that it meets where no redex is left by the facts `h₁, …, hₙ`, as
`lwp_pures [h₁, …, hₙ]` does. -/
syntax (name := gasPures) "gas_pures" (ppSpace colGt "[" term,* "]")? : tactic

elab_rules : tactic
  | `(tactic| gas_pures $[[$facts,*]]?) => do
    evalPures findGasHyps runGasStep "gas_pures"
      (← elabFacts ((facts.map (·.getElems)).getD #[])) atCofixHyp

/-- `gas_fuel HF`: the gases of the thread of the goal give `HF : Obl.fuels D 1`, the fuel of one
step, for a step rule that is applied by hand. The size of the thread's code has to be below
the size of each gas, and becomes its size. -/
syntax (name := gasFuel) "gas_fuel " colGt ident : tactic

elab_rules : tactic
  | `(tactic| gas_fuel $HF:ident) => withMainContext do
    let (h, code) ← gasHypsOfGoal "gas_fuel"
    takeCover "gas_fuel" (← fuelRules) code h.expr false h.cover HF

/-- `gas_unit HB`: the gas of the thread of the goal gives `HB : Budget.unit D L d`, the unit of
one call. `gas_unit HB : d'` gives the unit of the depth `d'`, which is at or below the depth
of the gas, and `gas_unit HB : d' at L'` (or `gas_unit HB at L'`) gives it in fuel of the layer
`L'`, which is at or below the layer of the gas. With several gases, the depth and the layer
have to be at or below those of each gas, and are given unless the gases agree on them. The size
of the thread's code has to be below the size of each gas, and becomes its size. -/
syntax (name := gasUnit) "gas_unit " colGt ident (" : " term)? (" at " term)? : tactic

elab_rules : tactic
  | `(tactic| gas_unit $HB:ident $[: $d'?]? $[at $L'?]?) => withMainContext do
    let (h, code) ← gasHypsOfGoal "gas_unit"
    match h.cover, d'?, L'? with
    | .part p, none, none =>
      let (μ', hlt) ← sizeBelow "gas_unit" code p "a call in" h.expr
      let μ ← Term.exprToSyntax p.bound
      let HGas := mkIdent p.name
      evalTactic (← `(tactic|
        imod Budget.gas_take (μ' := $μ') (μ := $μ) $hlt $$ $HGas:ident with
          ⟨$HGas:ident, $HB:ident⟩))
    | c, _, _ =>
      let some first := c.parts[0]? | throwError "gas_unit: no gas of the bill"
      let d' ← match d'? with
        | some d' => pure d'
        | none =>
          unless ← c.parts.allM fun p => eqReducible p.depth first.depth do
            throwError "gas_unit: the gases of the bill are of different depths: give the depth \
              of the unit (gas_unit HB : d')"
          Term.exprToSyntax first.depth
      let L' ← match L'? with
        | some L' => pure L'
        | none =>
          unless ← c.parts.allM fun p => eqReducible p.layer first.layer do
            throwError "gas_unit: the gases of the bill are at different layers: give the layer \
              of the unit (gas_unit HB : d' at L')"
          Term.exprToSyntax first.layer
      takeCover "gas_unit" (← unitRules d' L') code h.expr false c HB

/-- `gas_choose law $$ spats with %n pat`: the step of the first `chooseNat()` in evaluation
position, after the pure steps before it (`gas_pures`), by the law `law`, as `lwp_choose` takes
it: the gases of the bill `thCarriers i D` of the token `threadExpr i C e` give the fuel of the
step (`gas_fuel`), which makes its precondition `stepPre i D ∅` (`applyChoose`). The token and
the bill come back under their names, the number chosen under `%n`, and what the law gives
beside the token and the bill under `pat`, which is given exactly when the law gives
something. When the pure steps before the choice stop for want of gas, the message names the gas
and the expression (`gasRunOut?`). -/
syntax (name := gasChoose) "gas_choose" ppSpace colGt pmTerm " with" ppSpace colGt icasesPat
  (ppSpace colGt icasesPat)? : tactic

elab_rules : tactic
  | `(tactic| gas_choose $pmt:pmTerm with $n:icasesPat $[$pat]?) => do
    let tac := "gas_choose"
    let isChoose (e : Expr) : MetaM (Option Unit) :=
      return if e.isConstOf ``Exp.chooseNat then some () else none
    let missing : TacticM (Option Expr) := withMainContext do
      let some g ← lwpGoal? (← getMainTarget)
        | throwError "{tac}: the goal is not a glwp of HeapLang in the proof mode"
      if ← isValExp g.e then throwError "{tac}: the expression is a value"
      return if (← findOnPath? g.e isChoose).isSome then none else some g.e
    if (← missing).isSome then
      try evalTactic (← `(tactic| lwp_expr_simp)) catch _ => pure ()
      try evalPures findGasHyps runGasStep "gas_pures" catch _ => pure ()
      if let some e ← missing then
        if let some m ← gasRunOut? tac then throwError m
        throwError "{tac}: no chooseNat() in{indentExpr e}"
    let (h, code) ← gasHypsOfGoal tac
    let (HF, pre) := (mkIdent (Name.mkSimple "gas✝"), mkIdent (Name.mkSimple "pre✝"))
    takeCover tac (← fuelRules) code h.expr false h.cover HF
    evalTactic (← `(tactic| icases stepPre_nil _ _ $$ $(mkIdent h.bill):ident $HF:ident with
      $pre:ident))
    applyChoose `gas_choose (← liftMacroM <| PMTerm.parse pmt) pre h.token h.bill n pat

end

end Lantana.HeapLang

end
