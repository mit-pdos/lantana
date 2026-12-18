module

public import NoStepIndex.HeapLang.TacticLemmas
public import NoStepIndex.ProgramLogic.WeakestPre.Cofix
public import Iris.ProofMode
public import Lean.Elab.Tactic.Simp

/-! # HeapLang: the tactics of the proof mode

The tactics of Iris-Lean's HeapLang proof mode (`Iris/HeapLang/ProofMode.lean`, which is not
imported because it loads Iris-Lean's step-indexed weakest precondition), under their names and
with their behaviour, at a goal `Δ ⊢ gwp β d J r g E e Φ` (or `pwp β d J g E e Φ`, the `gwp` at
`r = ⊥`) or `Δ ⊢ twp β d E e Φ`, at every bound `β`, decoder `d`, call specification `J` and
hypotheses `r g`. Each finds its redex in the evaluation contexts of the expression (Iris-Lean's
`findECtx`), applies a lemma of `HeapLang/TacticLemmas.lean` at that context, simplifies the
expression of the new goal with the simp set `wp_expr_simp` and, at a value, leaves the
postcondition (`wp_finish`).

As in Iris, where a step strips the later from the Löb hypothesis, a step of a `gwp` goal, pure or
of the heap, ends at the hypotheses `g g`: the guarded hypothesis is usable after it. Binding keeps
the hypotheses. A `twp` goal stays one.

## Main statements
* `wp_expr_simp`, `wp_finish`, `wp_value`: simplify the expression; finish at a value.
* `wp_bind e`, `wp_bind`: bind at the subexpression `e`, or at the head redex.
* `wp_pure e`, `wp_pure`, `wp_pures`, `wp_rec`, `wp_lam`, `wp_let`, `wp_seq`, `wp_if`,
  `wp_if_true`, `wp_if_false`, `wp_unop`, `wp_binop`, `wp_op`, `wp_proj`, `wp_case`, `wp_inj`,
  `wp_pair`, `wp_closure`, `wp_match`: pure steps.
* `wp_alloc l with H`, `wp_load`, `wp_store`, `wp_xchg`, `wp_faa`, `wp_free`, `wp_cmpxchg_suc`,
  `wp_cmpxchg_fail`, `wp_cmpxchg with h₁ h₂`: the heap, with the points-to of the location found
  in the spatial context.
* `wp_apply t`, `wp_fork`: a rule or specification applied at its subexpression.
* `wp_cofix as IH`: coinduction, in the place of Iris's Löb induction (`iloeb`).
* `fail_on_error t`: `t`, failing if it reported an error. -/

@[expose] public section

namespace NoStepIndex
namespace HeapLangTactics

open Iris BI Iris.ProofMode Iris.ProgramLogic
open Iris.HeapLang (Exp Val ECtxItem Loc BaseLit)

public meta section
open Lean Elab Tactic Meta Qq

/-! ## The goals -/

/-- The component `E`, `e` or `Φ` of a configuration `(E, e, Φ)`: the projections of a tuple
reduced, as `gwpConf` and `twpConf` leave them. -/
partial def reduceProj (x : Expr) : MetaM Expr := do
  let fromPair (s : Expr) (first : Bool) : MetaM (Option Expr) := do
    let s ← reduceProj s
    if s.isAppOfArity ``Prod.mk 4 then
      return some (if first then s.appFn!.appArg! else s.appArg!)
    return none
  match x with
  | .proj ``Prod i s => return (← fromPair s (i == 0)).getD x
  | _ =>
    if x.isAppOfArity ``Prod.fst 3 then return (← fromPair x.appArg! true).getD x
    if x.isAppOfArity ``Prod.snd 3 then return (← fromPair x.appArg! false).getD x
    return x

/-- A weakest precondition of HeapLang: `gwp`, or `twp` when `total`, as the constant at its
universe levels and its arguments, the last three the mask, the expression and the
postcondition. -/
structure Wp where
  /-- `twp` rather than `gwp`. -/
  total : Bool
  /-- The constant `gwp` or `twp`. -/
  fn : Expr
  /-- Its arguments. -/
  args : Array Expr

namespace Wp

/-- The expression. -/
def e (w : Wp) : Expr := w.args[w.args.size - 2]!

/-- The hypothesis `r` of a `gwp`. -/
def r (w : Wp) : Expr := w.args[15]!

/-- The hypothesis `g` of a `gwp`. -/
def g (w : Wp) : Expr := w.args[16]!

/-- The weakest precondition at the expression `e`. -/
def withExp (w : Wp) (e : Expr) : Wp := { w with args := w.args.set! (w.args.size - 2) e }

/-- The weakest precondition at the postcondition `Φ`. -/
def withPost (w : Wp) (Φ : Expr) : Wp := { w with args := w.args.set! (w.args.size - 1) Φ }

/-- The proposition; a `gwp` at the empty hypothesis `r = ⊥` is written `pwp`. -/
def toExpr (w : Wp) : Expr :=
  if !w.total && w.r.isAppOf ``noHyp then
    mkAppN (.const ``pwp w.fn.constLevels!) (w.args.extract 0 15 ++ w.args.extract 16)
  else mkAppN w.fn w.args

end Wp

/-- The weakest precondition of HeapLang that a proposition is, up to reducible definitions
(`pwp`, `gwpConf`, `pwpConf`, `twpConf`). -/
def parseWp? (P : Expr) : MetaM (Option Wp) := do
  let P ← whnfR (← instantiateMVars P)
  let total ←
    if P.isAppOfArity ``gwp 20 then pure false
    else if P.isAppOfArity ``twp 17 then pure true
    else return none
  let args := P.getAppArgs
  unless (← whnfR args[6]!).isConstOf ``Exp do return none
  let n := args.size
  let mut args' := args
  for i in [n - 3:n] do
    args' := args'.set! i (← reduceProj args[i]!)
  return some { total, fn := P.getAppFn, args := args' }

/-- A goal `Δ ⊢ W` of the proof mode whose conclusion `W` is a weakest precondition of
HeapLang. -/
structure WpGoal where
  {u : Level}
  {prop : Q(Type u)}
  {bi : Q(BI $prop)}
  {ehyps : Q($prop)}
  /-- The context `Δ`. -/
  hyps : Hyps bi ehyps
  /-- The conclusion `W`. -/
  wp : Wp

/-- Run `k` on the main goal, a weakest precondition of HeapLang. -/
def runTacticWp (tacName : Lean.Name) (k : MVarId → WpGoal → ProofModeM Unit) : TacticM Unit :=
  ProofModeM.runTactic tacName fun mvar { hyps, goal, .. } => do
    let some wp ← parseWp? goal
      | throwIPMError "the goal {goal} is not a weakest precondition of HeapLang"
    k mvar { hyps, wp }

/-! ## The lemmas at metavariables -/

/-- A lemma of `HeapLang/TacticLemmas.lean` applied to fresh metavariables, one for each of its
arguments, which have the names of its binders. -/
structure TacApp where
  /-- The lemma applied to the metavariables. -/
  proof : Expr
  /-- The metavariables. -/
  mvars : Array Expr
  /-- The conclusion `Δ ⊢ W`. -/
  concl : Expr

/-- The lemma `c` at fresh metavariables. -/
def TacApp.new (c : Lean.Name) : MetaM TacApp := do
  let lem ← mkConstWithFreshMVarLevels c
  let (mvars, _, concl) ← forallMetaTelescope (← inferType lem)
  return { proof := mkAppN lem mvars, mvars, concl }

/-- The metavariable of the argument `n`. -/
def TacApp.arg (t : TacApp) (n : Lean.Name) : MetaM Expr := do
  for m in t.mvars do
    if (← m.mvarId!.getDecl).userName == n then return m
  throwError "internal error: no argument {n}"

/-- The argument `n` unified with `v`. -/
def TacApp.set (t : TacApp) (n : Lean.Name) (v : Expr) : MetaM Unit := do
  unless ← isDefEq (← t.arg n) v do
    throwError "internal error: the argument {n} is not {v}"

/-- The proof `pf` of the hypothesis `n`, whose type is that of `n` up to the computation of
`fill`. -/
def TacApp.setProof (t : TacApp) (n : Lean.Name) (pf : Expr) : MetaM Unit := do
  (← t.arg n).mvarId!.assign pf

/-- The type of the argument `n`. -/
def TacApp.type (t : TacApp) (n : Lean.Name) : MetaM Expr := do
  instantiateMVars (← inferType (← t.arg n))

/-- The conclusion `Δ' ⊢ W'` of the lemma unified with `Δ ⊢ W`, but for the expression of `W`,
which the lemma states with `fill K`. -/
def TacApp.unify (t : TacApp) (Δ : Expr) (wp : Wp) : MetaM Unit := do
  let concl ← instantiateMVars t.concl
  let #[_, _, Δ', W'] := concl.getAppArgs
    | throwError "internal error: {concl} is not an entailment"
  unless ← isDefEq Δ' Δ do throwError "internal error: the context is not {Δ}"
  let some wp' ← parseWp? W' | throwError "internal error: {W'} is not a weakest precondition"
  unless wp'.total == wp.total do throwError "internal error: {W'} is not {wp.toExpr}"
  for i in [0:wp.args.size] do
    unless i == wp.args.size - 2 do
      unless ← isDefEq wp'.args[i]! wp.args[i]! do
        throwError "internal error: {wp'.args[i]!} is not {wp.args[i]!}"
  for m in t.mvars do
    let m := m.mvarId!
    if !(← m.isAssigned) && (← m.getKind) matches .synthetic then
      m.assign (← synthInstance (← instantiateMVars (← m.getType)))

/-- The new weakest precondition that a hypothesis `Δ' ⊢ W` of a lemma asks for, with the
expression `fill K x` of `W` computed. -/
def contWp (ty K : Expr) : MetaM Wp := do
  let some wp ← parseWp? ty.appArg!
    | throwError "internal error: {ty} is not on a weakest precondition"
  return wp.withExp (← Iris.HeapLang.fill K wp.e.appArg!)

/-! ## Simplifying the expression and finishing at a value -/

/-- The expression simplified by the simp set `wp_expr_simp`, and the proof of the equation when
it changes. -/
def simpExp (e : Expr) : MetaM (Expr × Option Expr) := do
  let some ext ← getSimpExtension? `wp_expr_simp
    | throwError "the simp set `wp_expr_simp` is not found"
  let some procs ← Simp.getSimprocExtension? `wp_expr_simp
    | throwError "the simprocs of `wp_expr_simp` are not found"
  let ctx ← Simp.mkContext (simpTheorems := #[← ext.getTheorems])
  let (res, _) ← Meta.simp e ctx (simprocs := #[← procs.getSimprocs])
  if res.expr == e then return (e, none)
  return (res.expr, some (← res.getProof))

/-- The value that an expression is. -/
def asVal? (e : Expr) : MetaM (Option Expr) := do
  let e ← instantiateMVars e
  if e.isAppOfArity ``ToVal.ofVal 4 || e.isAppOfArity ``Exp.val 1 then return some e.appArg!
  return none

/-- Whether a masked update `F` of `G` is eliminated at the goal `G` (an instance of `ElimModal`
whose side condition is solved), as Iris-Lean's `iWpValueHead` asks. -/
def elimsFUpd {u : Level} {prop : Q(Type u)} (bi : Q(BI $prop)) (F G : Q($prop)) :
    ProofModeM Bool := do
  let c ← mkFreshExprMVarQ q(Prop)
  let p' ← mkFreshExprMVarQ q(Bool)
  let A' ← mkFreshExprMVarQ q($prop)
  let Q' ← mkFreshExprMVarQ q($prop)
  let s ← saveState
  let ok := (← observing? do
    let some _ ← ProofModeM.trySynthInstanceQ q(ElimModal $c false .out $p' $F $A' $G $Q')
      | throwError "no instance"
    iSolveSidecondition c).isSome
  restoreState s
  return ok

/-- Iris-Lean's `iWpValueHead`: at a value `v`, the goal `Φ v` if it eliminates the masked update
`fupd β d E E (Φ v)`, and that update otherwise. -/
def valueHead? {u : Level} {prop : Q(Type u)} {bi : Q(BI $prop)} {ehyps : Q($prop)}
    (hyps : Hyps bi ehyps) (wp : Wp) : ProofModeM (Option Expr) := do
  let some v ← asVal? wp.e | return none
  let t ← TacApp.new (if wp.total then ``tac_twp_value else ``tac_gwp_value)
  t.set `v v
  t.unify ehyps wp
  let F : Q($prop) := (← t.type `h).appArg!
  let G : Q($prop) := F.appArg!.headBeta
  if ← elimsFUpd bi F G then
    let t' ← TacApp.new (if wp.total then ``tac_twp_value_nofupd else ``tac_gwp_value_nofupd)
    t'.set `v v
    t'.unify ehyps wp
    t'.setProof `h (← addBIGoal hyps G)
    return some t'.proof
  t.setProof `h (← addBIGoal hyps F)
  return some t.proof

/-- Iris-Lean's `iWpFinish`: the goal `Δ ⊢ wp` with its expression simplified, and at a value
its postcondition (`valueHead?`). -/
def wpFinish {u : Level} {prop : Q(Type u)} {bi : Q(BI $prop)} {ehyps : Q($prop)}
    (hyps : Hyps bi ehyps) (wp : Wp) : ProofModeM Expr := do
  let (e', heq?) ← simpExp (← instantiateMVars wp.e)
  let wp' := wp.withExp e'
  let pf ← match ← valueHead? hyps wp' with
    | some pf => pure pf
    | none => addBIGoal hyps wp'.toExpr
  let some heq := heq? | return pf
  let W ← withLocalDeclD `e (mkConst ``Exp) fun x => mkLambdaFVars #[x] (wp.withExp x).toExpr
  mkAppM ``tac_wp_expr_eq #[W, heq, pf]

/-- Simplify the expression of the weakest precondition with the simp set `wp_expr_simp`. -/
elab "wp_expr_simp" : tactic =>
  runTacticWp `wp_expr_simp fun mvar { hyps, wp, .. } => do
    let (e', heq?) ← simpExp (← instantiateMVars wp.e)
    let some heq := heq? | throwIPMError "no progress"
    let pf ← addBIGoal hyps (wp.withExp e').toExpr
    let W ← withLocalDeclD `e (mkConst ``Exp) fun x => mkLambdaFVars #[x] (wp.withExp x).toExpr
    mvar.assign (← mkAppM ``tac_wp_expr_eq #[W, heq, pf])

/-- Simplify the expression of the weakest precondition and, at a value, leave the postcondition:
`Φ v` if the goal eliminates the masked update, `fupd β d E E (Φ v)` otherwise. -/
elab "wp_finish" : tactic =>
  runTacticWp `wp_finish fun mvar { hyps, wp, .. } => do
    mvar.assign (← wpFinish hyps wp)

/-- At a value, after simplification, leave the postcondition as `wp_finish` does; fail
elsewhere. -/
elab "wp_value" : tactic =>
  runTacticWp `wp_value fun mvar { hyps, wp, .. } => do
    let (e', heq?) ← simpExp (← instantiateMVars wp.e)
    let some pf ← valueHead? hyps (wp.withExp e') | throwIPMError "{e'} is not a value"
    let some heq := heq? | mvar.assign pf
    let W ← withLocalDeclD `e (mkConst ``Exp) fun x => mkLambdaFVars #[x] (wp.withExp x).toExpr
    mvar.assign (← mkAppM ``tac_wp_expr_eq #[W, heq, pf])

/-! ## Binding -/

/-- The goal `Δ ⊢ wp` at the expression `fill K e₁` from `k` at the bound goal: at `e₁`, with the
postcondition `fun v => wp at fill K v`, at the hypotheses of the goal (`tac_gwp_bind`). -/
def wpBind (Δ : Expr) (wp : Wp) (K e₁ : Expr) (k : Wp → ProofModeM Expr) : ProofModeM Expr := do
  if K.isAppOfArity ``List.nil 1 then return ← k wp
  let t ← TacApp.new (if wp.total then ``tac_twp_bind else ``tac_gwp_bind)
  t.set `K K
  t.set `e e₁
  t.unify Δ wp
  let Φ' ← withLocalDeclD `v (mkConst ``Val) fun v => do
    have v : Q(Val) := v
    let inner ← Iris.HeapLang.fill K q(ToVal.ofVal (Expr := Exp) $v)
    mkLambdaFVars #[v] (wp.withExp inner).toExpr
  t.setProof `h (← k ((wp.withExp e₁).withPost Φ'))
  return t.proof

/-- Bind at the subexpression `e` in an evaluation context (the first, from the outside, that
`e` unifies with), keeping the hypotheses. -/
elab "wp_bind" colGt ppSpace focus:hl_exp:10 : tactic =>
  runTacticWp `wp_bind fun mvar { hyps, wp, .. } => do
    let focus ← Term.elabTermEnsuringType (← `(hl($focus))) (mkConst ``Exp)
    let some { K, e' := e₁, .. } ← Iris.HeapLang.findECtx wp.e fun _ e => do
        guard (← isDefEq e focus)
      | throwIPMError "cannot find {focus} in an evaluation context of {wp.e}"
    mvar.assign (← wpBind hyps.tm wp K e₁ fun wp' => addBIGoal hyps wp'.toExpr)

/-- Bind at the head redex, the subexpression that the next step reduces. -/
elab "wp_bind" : tactic =>
  runTacticWp `wp_bind fun mvar { hyps, wp, .. } => do
    let some { K, e' := e₁, .. } ← Iris.HeapLang.findECtxRev wp.e fun _ e => do
        guard (← asVal? e).isNone
      | throwIPMError "{wp.e} is a value"
    mvar.assign (← wpBind hyps.tm wp K e₁ fun wp' => addBIGoal hyps wp'.toExpr)

/-! ## Pure steps -/

/-- A pure step found by `find`, with its side condition `φ`, its number of steps and its
result. -/
abbrev PureStep (e₁ : Q(Exp)) :=
  (φ : Q(Prop)) × (n : Q(Nat)) × (e₂ : Q(Exp)) × Q(Language.PureExec $φ $n $e₁ $e₂)

/-- The pure step that an instance of `PureExec` gives at `e₁`. -/
def findAnyPureExec (e₁ : Q(Exp)) : ProofModeM (PureStep e₁) := do
  let φ ← mkFreshExprMVarQ q(Prop)
  let n ← mkFreshExprMVarQ q(Nat)
  let e₂ ← mkFreshExprMVarQ q(Exp)
  let some inst ← ProofModeM.trySynthInstanceQ q(Language.PureExec $φ $n $e₁ $e₂) | failure
  return ⟨φ, n, e₂, inst⟩

/-- Iris-Lean's `iWpPure`: the pure step at the first redex at which `find` gives one, its side
condition solved or left as a goal (or failing, if `failOnUnsolved`), then `wpFinish`. -/
def wpPure (w : WpGoal) (failOnUnsolved : Bool)
    (find : (e₁ : Q(Exp)) → ProofModeM (PureStep e₁)) : ProofModeM Expr := do
  let hyps := w.hyps
  let wp := w.wp
  let some res ← Iris.HeapLang.findECtx (α := Expr × Expr × Expr) wp.e fun _ e₁ => do
      let ⟨φ, _, e₂, inst⟩ ← find e₁
      return ((φ : Expr), (e₂ : Expr), (inst : Expr))
    | throwIPMError "no pure step in {wp.e}"
  let (φ, e₂, inst) := res.result
  let K := res.K
  let e₁ := res.e'
  let t ← TacApp.new (if wp.total then ``tac_twp_pure else ``tac_gwp_pure)
  t.set `K K
  t.set `e₁ e₁
  t.set `e₂ e₂
  t.set `φ φ
  let hp ← t.arg `hp
  unless ← isDefEq (← inferType hp) (← inferType inst) do
    throwIPMError "the reduction of {e₁} takes no step"
  hp.mvarId!.assign inst
  t.unify hyps.tm wp
  t.setProof `hφ (← iSolveSidecondition (← instantiateMVars φ) (failOnUnsolved := failOnUnsolved))
  let wp' ← contWp (← t.type `h) K
  t.setProof `h (← wpFinish hyps wp')
  return t.proof

/-- Take the pure step at the subexpression `e` (by default the first redex that has one) and
simplify; `+!failOnUnsolved` fails rather than leave its side condition as a goal. -/
elab "wp_pure" failOnUnsolved:("+!failOnUnsolved")? colGt ppSpace focus:hl_exp:10 : tactic =>
  runTacticWp `wp_pure fun mvar w => do
    let focus ← Term.elabTermEnsuringType (← `(hl($focus))) (mkConst ``Exp)
    mvar.assign (← wpPure w failOnUnsolved.isSome fun e₁ => do
      guard (← isDefEq e₁ focus)
      findAnyPureExec e₁)

/-- Take the first pure step and simplify (`wp_pure _`). -/
macro "wp_pure" : tactic => `(tactic| wp_pure _)

/-- Take the first pure step whose side condition is solved, and simplify. -/
macro "wp_pure" "+!failOnUnsolved" : tactic => `(tactic| wp_pure +!failOnUnsolved _)

/-- Take every pure step whose side condition is solved, then simplify and, at a value, leave
the postcondition (`wp_finish`). -/
macro "wp_pures" : tactic =>
  `(tactic| first
    | (wp_pure +!failOnUnsolved; repeat wp_pure +!failOnUnsolved)
    | wp_finish)

/-- β-reduce the first call of a function, whose head is unfolded to find it and stays folded in
the body. -/
elab "wp_rec" : tactic =>
  runTacticWp `wp_rec fun mvar w => do
    mvar.assign (← wpPure w false fun e₁ => do
      let ~q(Exp.app (ToVal.ofVal $f) (ToVal.ofVal $a)) := e₁ | failure
      let f' : Q(Val) ← whnf f
      let ~q(Val.rec_ $fb $xb $body) := f' | failure
      have : $f' =Q $f := ⟨⟩
      let e₂ := q(Exp.subst $xb $a (Exp.subst $fb $f $body))
      return ⟨_, _, e₂, q(Iris.HeapLang.instPureExecBeta)⟩)

/-- The step of a conditional. -/
macro "wp_if" : tactic => `(tactic| wp_pure (if _ then _ else _))
/-- The step of a conditional on `#true`. -/
macro "wp_if_true" : tactic => `(tactic| wp_pure (if #true then _ else _))
/-- The step of a conditional on `#false`. -/
macro "wp_if_false" : tactic => `(tactic| wp_pure (if #false then _ else _))
/-- The step of a unary operation. -/
macro "wp_unop" : tactic => `(tactic| wp_pure (&(Exp.unop _ _)))
/-- The step of a binary operation. -/
macro "wp_binop" : tactic => `(tactic| wp_pure (&(Exp.binop _ _ _)))
/-- The step of an operation. -/
macro "wp_op" : tactic => `(tactic| first | wp_unop | wp_binop)
/-- β-reduce the first call of a function (`wp_rec`). -/
macro "wp_lam" : tactic => `(tactic| wp_rec)
/-- The steps of a `let`. -/
macro "wp_let" : tactic => `(tactic| (wp_pure (rec _ &(.named _) := _); wp_pure (_ _)))
/-- The steps of a sequence `e₁; e₂` whose first part is a value. -/
macro "wp_seq" : tactic => `(tactic| (wp_pure (rec _ _ := _); wp_pure (_ _)))
/-- The step of a projection. -/
macro "wp_proj" : tactic => `(tactic| first | wp_pure (fst(_)) | wp_pure (snd(_)))
/-- The step of a case analysis. -/
macro "wp_case" : tactic => `(tactic| wp_pure (&(Exp.case _ _ _)))
/-- The step of an injection. -/
macro "wp_inj" : tactic => `(tactic| first | wp_pure (injl(_)) | wp_pure (injr(_)))
/-- The step of a pair. -/
macro "wp_pair" : tactic => `(tactic| wp_pure ((_, _)))
/-- The step of a closure. -/
macro "wp_closure" : tactic => `(tactic| wp_pure (rec &_ &_ := _))
/-- The steps of a match. -/
macro "wp_match" : tactic => `(tactic| (wp_case; wp_closure; wp_pure (_ _)))

/-! ## Applying a rule -/

/-- The goal `Δ ⊢ wp` from `k`, or for a `gwp` at the hypotheses `⊥ g` (`pwp g`, so that a rule
stated for `pwp` applies) and `⊥ ⊥`. -/
def applyAtHyps (Δ : Expr) (wp : Wp) (k : Expr → ProofModeM Expr) : ProofModeM Expr := do
  let at₀ ← observing? (k wp.toExpr)
  if let some pf := at₀ then return pf
  if !wp.total then
    for (lem, cond) in [(``tac_gwp_of_pwp, !wp.r.isAppOf ``noHyp),
        (``tac_gwp_of_pwp_bot, !wp.g.isAppOf ``noHyp)] do
      if cond then
        let pf? ← observing? do
          let t ← TacApp.new lem
          t.set `e wp.e
          t.unify Δ wp
          t.setProof `h (← k (← t.type `h).appArg!)
          return t.proof
        if let some pf := pf? then return pf
  failure

/-- Iris-Lean's `iWpApplyCore`: the rule `pmt` applied at the first evaluation context, from the
outside, at which its conclusion unifies with the bound goal (`applyAtHyps`). -/
def wpApplyCore {u : Level} {prop : Q(Type u)} {bi : Q(BI $prop)} {ehyps : Q($prop)}
    (hyps : Hyps bi ehyps) (wp : Wp) (pmt : PMTerm) : ProofModeM Expr := do
  have goal : Q($prop) := wp.toExpr
  let ⟨eΔ, hyps', p, A, posePf⟩ ← iHave hyps goal pmt true
  let Δ := q(iprop($eΔ ∗ □?$p $A))
  let some { result := pf, .. } ← Iris.HeapLang.findECtx wp.e fun K e₁ =>
      wpBind Δ wp K e₁ fun wp' => applyAtHyps Δ wp' fun goal => iApply hyps' p A goal
    | throwIPMError "cannot apply {A} at a subexpression of {wp.e}"
  return mkApp posePf pf

/-- `wp_apply` without its last steps. -/
elab "wp_apply_raw" colGt pmt:pmTerm : tactic => do
  let pmt ← liftMacroM <| PMTerm.parse pmt
  runTacticWp `wp_apply fun mvar w => do
    mvar.assign (← wpApplyCore w.hyps w.wp pmt)

/-- `wp_apply t` binds at the subexpression at which the conclusion of the rule or specification
`t`, a weakest precondition, unifies with the goal, and applies `t` there; a rule stated for
`pwp` applies at a `gwp` goal. The premises of `t` are goals, with the expressions of their
weakest preconditions simplified; `t` can be specialised with `$$`, and
`wp_apply t with pats` introduces `pats` in the last goal. -/
syntax (name := wpApply) "wp_apply" ppSpace colGt pmTerm
  (" with" (colGt ppSpace introPat)+)? : tactic

macro_rules
  | `(tactic| wp_apply $pmt:pmTerm $[with $pats*]?) => do
    let t : TSyntax `tactic ←
      if let some pats := pats then `(tactic| focusLastIrisGoal (iintro $pats*))
      else `(tactic| skip)
    `(tactic| focus (((wp_apply_raw $pmt) <;> (try wp_expr_simp)); $t:tactic))

/-- The step of `fork e`: `wp_apply` of its rule, whose first premise is the forked thread, at
the full mask, given the resources of the specialisation pattern, and whose second is the rest of
the program. -/
syntax "wp_fork" (" $$ " (colGt ppSpace specPat)+)? : tactic

macro_rules
  | `(tactic| wp_fork) =>
    `(tactic| first | wp_apply gwp_fork | wp_apply twp_fork)
  | `(tactic| wp_fork $$ $spats*) =>
    `(tactic| first | wp_apply gwp_fork $$ $spats* | wp_apply twp_fork $$ $spats*)

/-! ## The heap -/

/-- Run `k` on the main goal, a weakest precondition of HeapLang, after `wp_pures`, as
Iris-Lean's heap tactics do. -/
def runTacticHeap (tacName : Lean.Name) (k : MVarId → WpGoal → ProofModeM Unit) : TacticM Unit := do
  try evalTactic (← `(tactic| wp_pures))
  catch _ => throwError "{tacName}: the goal is not a weakest precondition of HeapLang"
  runTacticWp tacName k

/-- The redex at which `pat` gives the arguments of the lemma, with its evaluation context. -/
def findRedex (wp : Wp) (what : MessageData)
    (pat : Expr → MetaM (Option (List (Lean.Name × Expr)))) :
    ProofModeM (List (Lean.Name × Expr) × Expr) := do
  let some { result, K, .. } ← Iris.HeapLang.findECtx wp.e fun _ e₁ => do
      let some args ← pat e₁ | failure
      return args
    | throwIPMError "no {what} in {wp.e}"
  return (result, K)

/-- The location `l` of a value `#l`. -/
def asLoc? (v : Expr) : MetaM (Option Expr) := do
  have v : Q(Val) := v
  let ~q(Val.lit (BaseLit.loc $l)) := v | return none
  return some l

/-- The location of an expression `#l`. -/
def expLoc? (e : Expr) : MetaM (Option Expr) := do
  let some v ← asVal? e | return none
  asLoc? v

/-- A points-to found in the spatial context: its name, its identifier, the pattern `P` it
matches and the hypothesis as it is written. -/
structure PointsTo where
  /-- The name of the hypothesis. -/
  name : Lean.Name
  /-- Its identifier. -/
  vid : IVarId
  /-- The pattern of the lemma that it matches. -/
  P : Expr
  /-- The hypothesis. -/
  ty : Expr

/-- The lemma `lem` of a heap operation at the redex `args` in the context `K`: the context split
at the points-to `P` of the lemma's hypothesis `hsplit : Δ ⊣⊢ Δ' ∗ P`, found in the spatial
context, and the continuation `hcont : Δ' ∗ P' ⊢ W`, with `P'` under the name of `P` and the
goal `W` finished (`wpFinish`); or `k`, given the context without `P` and its proof, proves
`hcont`. -/
def heapOp (w : WpGoal) (lem : Lean.Name) (args : List (Lean.Name × Expr)) (K : Expr)
    (k : TacApp → (eΔ' : Q($w.prop)) → Hyps w.bi eΔ' → PointsTo → ProofModeM Unit) :
    ProofModeM Expr := do
  let hyps := w.hyps
  let wp := w.wp
  let t ← TacApp.new lem
  t.set `K K
  for (n, v) in args do t.set n v
  t.unify hyps.tm wp
  let P ← instantiateMVars (← t.type `hsplit).appArg!.appArg!
  let some (found, ⟨eΔ', hyps', _, _, _, _, pf⟩) ←
      hyps.removeG true fun name vid p ty => do
        unless p.isConstOf ``false do return none
        if ← isDefEq P ty then return some { name, vid, P, ty : PointsTo } else return none
    | throwIPMError "no {P} in the spatial context"
  t.set `Δ' eΔ'
  t.setProof `hsplit pf
  k t eΔ' hyps' { found with P := ← instantiateMVars P }
  return t.proof

/-- The proof of the continuation `Δ' ∗ P' ⊢ W` of a heap operation, at the context `hyps'` with
`P'` under the name of the points-to found (as it was written, if `P'` is that points-to), and
the goal `W` finished. -/
def heapCont {u : Level} {prop : Q(Type u)} {bi : Q(BI $prop)} {eΔ' : Q($prop)} (ty K : Expr)
    (hyps' : Hyps bi eΔ') (found : PointsTo) : ProofModeM Expr := do
  let P' ← instantiateMVars ty.appFn!.appArg!.appArg!
  let P' : Q($prop) := if P' == found.P then found.ty else P'
  let ⟨_, hyps'', pfAdd⟩ := hyps'.add bi found.name found.vid q(false) P'
  let pfCont ← wpFinish hyps'' (← contWp ty K)
  mkAppM ``Entails.trans #[← mkAppM ``BIBase.BiEntails.mp #[pfAdd], pfCont]

/-- The heap operation of the lemma `lem` at its redex (`findRedex`), with the continuation
`hcont`. -/
def heapStep (tacName : Lean.Name) (gwpLem twpLem : Lean.Name) (what : MessageData)
    (pat : Expr → MetaM (Option (List (Lean.Name × Expr)))) : TacticM Unit :=
  runTacticHeap tacName fun mvar w => do
    let (args, K) ← findRedex w.wp what pat
    mvar.assign (← heapOp w (if w.wp.total then twpLem else gwpLem) args K
      fun t _ hyps' found => do
        t.setProof `hcont (← heapCont (← t.type `hcont) K hyps' found))

/-- Load from the location of the first `!#l`, with the points-to of `l` in the spatial
context. -/
elab "wp_load" : tactic =>
  heapStep `wp_load ``tac_gwp_load ``tac_twp_load "load" fun e => do
    have e : Q(Exp) := e
    let ~q(Exp.load $e₁) := e | return none
    let some l ← expLoc? e₁ | return none
    return some [(`l, l)]

/-- Store at the location of the first `#l ← v`, with the points-to of `l` in the spatial context,
then take the step of a sequence (`wp_seq`) if there is one. -/
elab "wp_store" : tactic => do
  heapStep `wp_store ``tac_gwp_store ``tac_twp_store "store" fun e => do
    have e : Q(Exp) := e
    let ~q(Exp.store $e₁ $e₂) := e | return none
    let some l ← expLoc? e₁ | return none
    let some v' ← asVal? e₂ | return none
    return some [(`l, l), (`v', v')]
  evalTactic (← `(tactic| try wp_seq))

/-- Exchange at the location of the first `xchg(#l, v)`, with the points-to of `l` in the spatial
context, then take the step of a sequence (`wp_seq`) if there is one. -/
elab "wp_xchg" : tactic => do
  heapStep `wp_xchg ``tac_gwp_xchg ``tac_twp_xchg "exchange" fun e => do
    have e : Q(Exp) := e
    let ~q(Exp.xchg $e₁ $e₂) := e | return none
    let some l ← expLoc? e₁ | return none
    let some v' ← asVal? e₂ | return none
    return some [(`l, l), (`v', v')]
  evalTactic (← `(tactic| try wp_seq))

/-- Fetch and add at the location of the first `faa(#l, #i)`, with the points-to of `l`, which
holds an integer, in the spatial context. -/
elab "wp_faa" : tactic =>
  heapStep `wp_faa ``tac_gwp_faa ``tac_twp_faa "fetch and add" fun e => do
    have e : Q(Exp) := e
    let ~q(Exp.faa $e₁ $e₂) := e | return none
    let some l ← expLoc? e₁ | return none
    let some v ← asVal? e₂ | return none
    have v : Q(Val) := v
    let ~q(Val.lit (BaseLit.int $i)) := v | return none
    return some [(`l, l), (`i₂, i)]

/-- Free the location of the first `free(#l)`, with the points-to of `l` in the spatial context,
which becomes the points-to of a freed location. -/
elab "wp_free" : tactic =>
  heapStep `wp_free ``tac_gwp_free ``tac_twp_free "free" fun e => do
    have e : Q(Exp) := e
    let ~q(Exp.free $e₁) := e | return none
    let some l ← expLoc? e₁ | return none
    return some [(`l, l)]

/-- The redex `cmpXchg(#l, v₁, v₂)`. -/
def cmpXchgRedex (e : Expr) : MetaM (Option (List (Lean.Name × Expr))) := do
  have e : Q(Exp) := e
  let ~q(Exp.cmpXchg $e₀ $e₁ $e₂) := e | return none
  let some l ← expLoc? e₀ | return none
  let some v₁ ← asVal? e₁ | return none
  let some v₂ ← asVal? e₂ | return none
  return some [(`l, l), (`v₁, v₁), (`v₂, v₂)]

/-- The successful compare and exchange at the first `cmpXchg(#l, v₁, v₂)`, with the points-to of
`l` in the spatial context; the equality of the values and the safety of their comparison are
solved or left as goals. -/
elab "wp_cmpxchg_suc" : tactic =>
  runTacticHeap `wp_cmpxchg_suc fun mvar w => do
    let (args, K) ← findRedex w.wp "compare and exchange" cmpXchgRedex
    let lem := if w.wp.total then ``tac_twp_cmpXchg_suc else ``tac_gwp_cmpXchg_suc
    mvar.assign (← heapOp w lem args K fun t _ hyps' found => do
      t.setProof `heq (← iSolveSidecondition (← t.type `heq) (failOnUnsolved := false))
      t.setProof `hsafe (← iSolveSidecondition (← t.type `hsafe) (failOnUnsolved := false))
      t.setProof `hcont (← heapCont (← t.type `hcont) K hyps' found))

/-- The failing compare and exchange at the first `cmpXchg(#l, v₁, v₂)`, with the points-to of
`l` in the spatial context; the difference of the values and the safety of their comparison are
solved or left as goals. -/
elab "wp_cmpxchg_fail" : tactic =>
  runTacticHeap `wp_cmpxchg_fail fun mvar w => do
    let (args, K) ← findRedex w.wp "compare and exchange" cmpXchgRedex
    let lem := if w.wp.total then ``tac_twp_cmpXchg_fail else ``tac_gwp_cmpXchg_fail
    mvar.assign (← heapOp w lem args K fun t _ hyps' found => do
      t.setProof `hne (← iSolveSidecondition (← t.type `hne) (failOnUnsolved := false))
      t.setProof `hsafe (← iSolveSidecondition (← t.type `hsafe) (failOnUnsolved := false))
      t.setProof `hcont (← heapCont (← t.type `hcont) K hyps' found))

/-- The compare and exchange at the first `cmpXchg(#l, v₁, v₂)`, with the points-to of `l` in the
spatial context, by cases on the comparison: the success with `h₁ : v = v₁`, the failure with
`h₂ : v ≠ v₁`; the safety of the comparison is solved or left as a goal. -/
elab "wp_cmpxchg" " with" colGt ppSpace h₁:binderIdent colGt ppSpace h₂:binderIdent : tactic =>
  runTacticHeap `wp_cmpxchg fun mvar w => do
    let (args, K) ← findRedex w.wp "compare and exchange" cmpXchgRedex
    let lem := if w.wp.total then ``tac_twp_cmpXchg else ``tac_gwp_cmpXchg
    mvar.assign (← heapOp w lem args K fun t _ hyps' found => do
      t.setProof `hsafe (← iSolveSidecondition (← t.type `hsafe) (failOnUnsolved := false))
      for (n, h) in [(`hsuc, h₁), (`hfail, h₂)] do
        let ty ← t.type n
        let (hName, _) ← getFreshName h
        let pf ← withLocalDeclD hName ty.bindingDomain! fun x => do
          mkLambdaFVars #[x] (← heapCont (ty.bindingBody!.instantiate1 x) K hyps' found)
        t.setProof n pf)

/-- Allocate a location `l` at the first `ref(v)`, with its points-to as the hypothesis `H`. -/
elab "wp_alloc" colGt ppSpace loc:binderIdent " with" colGt ppSpace hyp:binderIdent : tactic =>
  runTacticHeap `wp_alloc fun mvar w => do
    let hyps := w.hyps
    let wp := w.wp
    let (args, K) ← findRedex wp "allocation" fun e => do
      have e : Q(Exp) := e
      let ~q(Exp.allocN $e₁ $e₂) := e | return none
      let some n ← asVal? e₁ | return none
      have n : Q(Val) := n
      let ~q(Val.lit (BaseLit.int 1)) := n | return none
      let some v ← asVal? e₂ | return none
      return some [(`v, v)]
    let t ← TacApp.new (if wp.total then ``tac_twp_alloc else ``tac_gwp_alloc)
    t.set `K K
    for (n, v) in args do t.set n v
    t.unify hyps.tm wp
    let ty ← t.type `hcont
    let (locName, _) ← getFreshName loc
    let pf ← withLocalDeclD locName (mkConst ``Loc) fun l => do
      let body := ty.bindingBody!.instantiate1 l
      let P := body.appFn!.appArg!.appArg!
      let ⟨_, _, hyps', pfAdd⟩ ← hyps.addWithInfo w.bi hyp q(false) P
      let some wp' ← parseWp? body.appArg! | throwIPMError "internal error: {body}"
      let pfCont ← wpFinish hyps' (wp'.withExp (← Iris.HeapLang.fill K wp'.e.appArg!))
      let pf ← mkAppM ``Entails.trans #[← mkAppM ``BIBase.BiEntails.mp #[pfAdd], pfCont]
      mkLambdaFVars #[l] pf
    t.setProof `hcont pf
    mvar.assign t.proof

/-- Allocate a location `l` at the first `ref(v)`, with its points-to as a hypothesis. -/
macro "wp_alloc" colGt ppSpace loc:binderIdent : tactic => `(tactic| wp_alloc $loc with _)

/-! ## Coinduction -/

/-- Coinduction at the telescope `Q` that the spatial context and the `targets` reverted into,
at the intuitionistic context `hyps` (`tac_gwp_cofix`): at a new guarded hypothesis `g'`, the
coinduction hypothesis is introduced as the intuitionistic `IH`, and `k` introduces the reverted
hypotheses again in the telescope at `r g'`. -/
def wpCofixCore {u : Level} {prop : Q(Type u)} {bi : Q(BI $prop)} {e : Q($prop)}
    (hyps : Hyps bi e) (goal : Q($prop)) (targets : List SelTarget)
    (IH : TSyntax ``binderIdent) : ProofModeM Q($e ⊢ $goal) :=
  iRevertIntro hyps goal targets fun {prop _ _} hyps Q k => do
    let some hΔ := hyps.buildIntuitionisticProof
      | throwIPMError "the context is not intuitionistic"
    let t ← TacApp.new ``tac_gwp_cofix
    let Qm ← t.arg `Q
    unless ← isDefEq (← inferType Qm) prop do throwIPMError "internal error: {prop}"
    t.set `Q Q
    t.set `Δ hyps.tm
    let h ← t.arg `h
    let some inst ← observing? (synthInstance (← instantiateMVars (← inferType h)))
      | throwIPMError "{Q} is not a telescope of universal quantifiers and wands that ends in \
          a weakest precondition whose hypotheses are those of every configuration"
    h.mvarId!.assign inst
    for m in t.mvars do
      let m := m.mvarId!
      if !(← m.isAssigned) && (← m.getKind) matches .synthetic then
        m.assign (← synthInstance (← instantiateMVars (← m.getType)))
    t.setProof `hΔ hΔ
    let ty ← t.type `hstep
    let gName := (← getLCtx).getUnusedName `g'
    let hgName := (← getLCtx).getUnusedName `hg
    let pf ← withLocalDeclD gName ty.bindingDomain! fun g' => do
      let ty := ty.bindingBody!.instantiate1 g'
      withLocalDeclD hgName ty.bindingDomain! fun hg => do
        let body := ty.bindingBody!.instantiate1 hg
        let goal' : Q($prop) := (← instantiateMVars body).appArg!.headBeta
        let pf ← iIntroCore hyps goal'
          [(IH, .intro ⟨IH, .intuitionistic <| ⟨IH, .one IH⟩⟩)] (k · · addBIGoal)
        mkLambdaFVars #[g', hg] pf
    t.setProof `hstep pf
    return t.proof

/-- Coinduction of the weakest precondition in the place of Iris's Löb induction (`iloeb`): the
spatial context and the hypotheses of `generalizing` are reverted, then introduced again at a new
guarded hypothesis `g'`, with the coinduction hypothesis `IH`, the reverted goal at the hypotheses
`g' g'`, intuitionistic. A step of the program makes it usable: `iapply IH` at a goal at the
hypotheses `g' g'`. `generalizing!` also reverts the hypotheses that depend on those given. -/
syntax (name := wpCofix) "wp_cofix" " as " binderIdent (generalizingSelPats)? : tactic

elab_rules : tactic
  | `(tactic| wp_cofix as $IH:binderIdent generalizing $hs:selPat*) => do
    let pats ← liftMacroM <| SelPat.parse hs
    ProofModeM.runTactic `wp_cofix fun mvar { hyps, goal, .. } => do
      let targets ← SelPat.resolve hyps (pats ++ [.spatial]) .topToBottom
      checkDependentHyps hyps targets none hs
        (fun pats => `(tactic| wp_cofix as $IH generalizing $pats*))
        (fun pats => `(tactic| wp_cofix as $IH generalizing! $pats*))
      mvar.assign (← wpCofixCore hyps goal targets IH)
  | `(tactic| wp_cofix as $IH:binderIdent $[generalizing! $hs:selPat*]?) => do
    ProofModeM.runTactic `wp_cofix fun mvar { hyps, goal, .. } => do
      let targets ← match hs with
        | none => SelPat.resolve hyps [.spatial] .topToBottom
        | some hs => do
          let pats ← liftMacroM <| SelPat.parse hs
          let targets ← SelPat.resolve hyps (pats ++ [.spatial]) .topToBottom
          let ⟨_, missingIrisHyps, allPureFVarsSorted⟩ ←
            getDependentHyps hyps targets none false
          pure <| getCompleteSelTargets targets missingIrisHyps allPureFVarsSorted
      mvar.assign (← wpCofixCore hyps goal targets IH)

/-! ## A combinator -/

/-- Run the tactic `t` and fail if it reported an error: `iapply` reports a failed instance search
as an error and keeps the goal, so `first` would not try the next alternative. -/
elab "fail_on_error " t:tactic : tactic => do
  let count : TacticM Nat := do
    return (← getThe Core.State).messages.toList.countP (·.severity == .error)
  let n ← count
  evalTactic t
  if (← count) > n then throwError "fail_on_error: the tactic reported an error"

end

end HeapLangTactics
end NoStepIndex

end
