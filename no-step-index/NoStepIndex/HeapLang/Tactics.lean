module

public import NoStepIndex.HeapLang.TacticLemmas
public import NoStepIndex.ProofMode.Cofix
public import NoStepIndex.ProofMode.Invariants
public import Iris.ProofMode
public import Lean.Elab.Tactic.Simp

/-! # HeapLang: the tactics of the proof mode

The tactics of Iris-Lean's HeapLang proof mode under their names (its `Iris/HeapLang/ProofMode.lean`
is not imported: it loads Iris-Lean's step-indexed weakest precondition), at a goal
`Δ ⊢ gwp β d J r g E e Φ`, `pwp β d J g E e Φ` or `twp β d E e Φ`. Each finds its redex in the
evaluation contexts, applies a lemma of `HeapLang/TacticLemmas.lean`, simplifies with
`wp_expr_simp` and, at a value, leaves the postcondition. No step takes a `▷`. A step of a `gwp`
goal ends at the hypotheses `g g`, so the guarded hypothesis is usable after it; so does a bind at
`r = ⊥` of an expression that is not a value.

* `wp_expr_simp`, `wp_finish`, `wp_value` (Iris-Lean's `wp_value_head`).
* `wp_bind e`; `wp_bind` binds the head redex, the whole call `f v₁ … vₙ` at a curried call.
* `wp_pure e`, `wp_pure`, `wp_pures`, `wp_rec`, `wp_lam`, `wp_let`, `wp_seq`, `wp_if`,
  `wp_if_true`, `wp_if_false`, `wp_unop`, `wp_binop`, `wp_op`, `wp_proj`, `wp_case`, `wp_inj`,
  `wp_pair`, `wp_closure`, `wp_match`.
* `wp_alloc l with H`, `wp_load`, `wp_store`, `wp_xchg`, `wp_faa`, `wp_free`, `wp_cmpxchg_suc`,
  `wp_cmpxchg_fail`, `wp_cmpxchg with h₁ h₂`. A read finds its points-to at any fraction in either
  context; a write, the whole one in the spatial context.
* `wp_apply t`, `wp_smart_apply t`: also a rule stated for `pwp`; a premise left open comes after
  the main goals, and a premise `True` or `emp` is closed.
* `wp_fork`, the thread at `g g`, and `pure_step`, the first step of the program of a claim: not
  in Iris-Lean. `wp_cofix` (`ProofMode/Cofix.lean`) replaces `iloeb`. -/

@[expose] public section

namespace NoStepIndex
namespace HeapLangTactics

open Iris BI Iris.ProofMode Iris.ProgramLogic Iris.ProgramLogic.Language
open Iris.HeapLang (Exp Val Loc BaseLit ECtxItem)
open ToVal (ofVal)
open scoped HeapLangNotation
open Ordinals (Ordinal)

public meta section
open Lean Elab Tactic Meta Qq

/-! ## The goals -/

variable {B : Q(Type)} {iB : Q(UCMRA $B)} {GF : Q(Type 1 → Type 1)}
  {iGF : Q(∀ X, UCMRA ($GF X))} {U : Q(Type 1 → Type 1)} {IU : Q(InvIn $GF $U)}
  {HI : Q(HeapLangIn $B)}

/-- The weakest precondition of a goal: `gwp` at its call specification and hypotheses, or
`twp`. -/
inductive WpKind (iB : Q(UCMRA $B)) (iGF : Q(∀ X, UCMRA ($GF X))) where
  /-- `gwp β d J r g`. -/
  | gwp (J : Q(CallSpec $B $GF Exp Val)) (r g : Q(Conf $B $GF Exp Val → iProp $B $GF))
  /-- `twp β d`. -/
  | twp

/-- A weakest precondition of HeapLang, `gwp β d J r g E e Φ` or `twp β d E e Φ`, by its
components. -/
structure Wp (iB : Q(UCMRA $B)) (iGF : Q(∀ X, UCMRA ($GF X))) (IU : Q(InvIn $GF $U))
    (HI : Q(HeapLangIn $B)) where
  /-- The bound. -/
  β : Q(Bound Ordinal.{0})
  /-- The decoder. -/
  d : Q(Label Ordinal.{0} $B $GF $U → iProp $B $GF)
  /-- `gwp` at its call specification and hypotheses, or `twp`. -/
  kind : WpKind iB iGF
  /-- The mask. -/
  E : Q(NSet Name)
  /-- The expression. -/
  e : Q(Exp)
  /-- The postcondition. -/
  Φ : Q(Val → iProp $B $GF)

/-- The proposition. -/
def Wp.toExpr (w : Wp iB iGF IU HI) : Q(iProp $B $GF) :=
  let { β, d, kind, E, e, Φ } := w
  match kind with
  | .gwp J r g => q(gwp $β $d $J $r $g $E $e $Φ)
  | .twp => q(twp $β $d $E $e $Φ)

/-- The weakest precondition at the expression `e`. -/
def Wp.withExp (w : Wp iB iGF IU HI) (e : Q(Exp)) : Wp iB iGF IU HI := { w with e }

/-- The component `E`, `e` or `Φ` of a configuration `(E, e, Φ)`: the projections of a tuple
reduced, as `gwpConf` and `twpConf` leave them. -/
partial def reduceProj (x : Expr) : MetaM Expr := do
  let fromPair (s : Expr) (first : Bool) : MetaM (Option Expr) := do
    let s ← reduceProj s
    let some (_, _, a, b) := s.app4? ``Prod.mk | return none
    return some (if first then a else b)
  match x with
  | .proj ``Prod i s => return (← fromPair s (i == 0)).getD x
  | _ =>
    if let some (_, _, s) := x.app3? ``Prod.fst then return (← fromPair s true).getD x
    if let some (_, _, s) := x.app3? ``Prod.snd then return (← fromPair s false).getD x
    return x

/-- The weakest precondition with the projections of its configuration reduced. -/
def Wp.reduce (w : Wp iB iGF IU HI) : MetaM (Wp iB iGF IU HI) :=
  return { w with E := ← reduceProj w.E, e := ← reduceProj w.e, Φ := ← reduceProj w.Φ }

/-- The weakest precondition of HeapLang that a proposition is, up to reducible definitions
(`pwp`, `gwpConf`, `pwpConf`, `twpConf`), with its instances. -/
def parseWp? (P : Q(iProp $B $GF)) : MetaM (Option ((U : Q(Type 1 → Type 1)) ×
    (IU : Q(InvIn $GF $U)) × (HI : Q(HeapLangIn $B)) × Wp iB iGF IU HI)) := do
  have P : Q(iProp $B $GF) := ← instantiateMVars P
  match P with
  | ~q(@gwp _ _ _ _ $U $IU Exp Iris.HeapLang.State _ Val _ (@heapLangProgramG _ _ _ _ $HI)
      $β $d $J $r $g $E $e $Φ) =>
    return some ⟨U, IU, HI, ← Wp.reduce { β, d, kind := .gwp J r g, E, e, Φ }⟩
  | ~q(@twp _ _ _ _ $U $IU Exp Iris.HeapLang.State _ Val _ (@heapLangProgramG _ _ _ _ $HI)
      $β $d $E $e $Φ) =>
    return some ⟨U, IU, HI, ← Wp.reduce { β, d, kind := .twp, E, e, Φ }⟩
  | _ => return none

/-- A goal `Δ ⊢ W` of the proof mode whose conclusion `W` is a weakest precondition of HeapLang,
in the propositions `iProp B GF`. -/
structure WpGoal where
  /-- The universe of the propositions of the proof mode. -/
  {u : Level}
  /-- The propositions of the proof mode. -/
  {prop : Q(Type u)}
  /-- Their BI. -/
  {bi : Q(BI $prop)}
  /-- The proposition of the context `Δ`. -/
  {ehyps : Q($prop)}
  /-- The context `Δ`. -/
  hyps : Hyps bi ehyps
  /-- The first-order resources. -/
  {B : Q(Type)}
  /-- Their camera. -/
  {iB : Q(UCMRA $B)}
  /-- The ghost constructor. -/
  {GF : Q(Type 1 → Type 1)}
  /-- Its cameras. -/
  {iGF : Q(∀ X, UCMRA ($GF X))}
  /-- The family of the labels of the invariants. -/
  {U : Q(Type 1 → Type 1)}
  /-- The ghost state of the invariants in the ghost constructor. -/
  {IU : Q(InvIn $GF $U)}
  /-- The heap in the first-order resources. -/
  {HI : Q(HeapLangIn $B)}
  /-- The conclusion `W`. -/
  wp : Wp iB iGF IU HI
  /-- The universe of the propositions. -/
  hu : QuotedLevelDefEq u 1
  /-- The propositions are `iProp B GF`. -/
  hprop : $prop =Q iProp $B $GF
  /-- With their own BI. -/
  hbi : $bi =Q Pred.instBI

/-- The goal at the conclusion `wp`, in the context `hyps`. -/
def WpGoal.with (w : WpGoal) {e : Q($(w.prop))} (hyps : Hyps w.bi e)
    (wp : Wp w.iB w.iGF w.IU w.HI) : WpGoal :=
  { w with ehyps := e, hyps, wp }

/-- Run `k` on the main goal, a weakest precondition of HeapLang. -/
def runTacticWp (tacName : Lean.Name) (k : MVarId → WpGoal → ProofModeM Unit) :
    TacticM Unit :=
  ProofModeM.runTactic tacName fun mvar { u, prop, bi, hyps, goal, .. } => do
    let notWp : ProofModeM Unit :=
      throwIPMError "the goal {goal} is not a weakest precondition of HeapLang"
    let .defEq _ ← isLevelDefEqQ u 1 | notWp
    let ~q(@iProp $B $iB $GF $iGF) := prop | notWp
    have : $prop =Q iProp $B $GF := ⟨⟩
    let ~q(Pred.instBI) := bi | notWp
    let some ⟨_, _, _, wp⟩ ← parseWp? (B := B) (iB := iB) (GF := GF) (iGF := iGF) goal | notWp
    k mvar { hyps, wp, hu := ⟨⟩, hprop := ⟨⟩, hbi := ⟨⟩ }

/-! ## Simplifying the expression and finishing at a value -/

/-- The expression simplified by the simp set `wp_expr_simp`, with the proof of the equation
when it changes. -/
def simpExp (e : Q(Exp)) : MetaM (Option ((e' : Q(Exp)) × Q($e = $e'))) := do
  let some ext ← getSimpExtension? `wp_expr_simp
    | throwError "the simp set `wp_expr_simp` is not found"
  let some procs ← Simp.getSimprocExtension? `wp_expr_simp
    | throwError "the simprocs of `wp_expr_simp` are not found"
  let ctx ← Simp.mkContext (simpTheorems := #[← ext.getTheorems])
  let (res, _) ← Meta.simp e ctx (simprocs := #[← procs.getSimprocs])
  if res.expr == e then return none
  return some ⟨res.expr, ← res.getProof⟩

/-- The proof of `Δ ⊢ W` for the weakest precondition `W` of `w` from that of `Δ ⊢ W` at the
expression `e'` and the equation `e = e'` (`tac_wp_expr_eq`). -/
def wrapExprEq (w : Wp iB iGF IU HI) (Δ : Expr) (e' : Q(Exp)) (heq : Expr) (pf : Expr) : Expr :=
  let { β, d, kind, E, e, Φ } := w
  have Δ : Q(iProp $B $GF) := Δ
  have heq : Q($e = $e') := heq
  match kind with
  | .gwp J r g =>
    have pf : Q($Δ ⊢ gwp $β $d $J $r $g $E $e' $Φ) := pf
    q(tac_wp_expr_eq (fun x => gwp $β $d $J $r $g $E x $Φ) $heq $pf)
  | .twp =>
    have pf : Q($Δ ⊢ twp $β $d $E $e' $Φ) := pf
    q(tac_wp_expr_eq (fun x => twp $β $d $E x $Φ) $heq $pf)

/-- Whether an evaluation context is the empty one. -/
def isNil (K : Q(List ECtxItem)) : MetaM Bool := do
  match K with
  | ~q([]) => return true
  | _ => return false

/-- Whether the hypothesis `r` of a `gwp` is the empty one, `⊥`. -/
def isNoHyp (r : Q(Conf $B $GF Exp Val → iProp $B $GF)) : MetaM Bool := do
  match r with
  | ~q(noHyp) => return true
  | _ => return false

/-- Whether a masked update `F` of `G` is eliminated at the goal `G` (an instance of `ElimModal`
whose side condition is solved), as Iris-Lean's `iWpValueHead` asks. -/
def elimsFUpd {u : Level} {prop : Q(Type u)} (_bi : Q(BI $prop)) (F G : Q($prop)) :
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

/-- The value that an expression is. -/
def asVal? (e : Q(Exp)) : MetaM (Option Q(Val)) := do
  have e : Q(Exp) := ← instantiateMVars e
  match e with
  | ~q(ofVal $v) => return some v
  | ~q(Exp.val $v) => return some v
  | _ => return none

/-- Iris-Lean's `iWpValueHead`: at a value `v`, the goal `Φ v` if it eliminates the masked update
`fupd β d E E (Φ v)`, and that update otherwise. -/
def valueHead? (w : WpGoal) : ProofModeM (Option Expr) := do
  let { bi, hyps, B, GF, wp, .. } := w
  let { β, d, kind, E, e, Φ } := wp
  let some v ← asVal? e | return none
  have : $e =Q ofVal $v := ⟨⟩
  have G : Q(iProp $B $GF) := Expr.headBeta q($Φ $v)
  have : $G =Q $Φ $v := ⟨⟩
  let nofupd ← elimsFUpd bi q(fupd $β $d $E $E $G) q($G)
  match kind, nofupd with
  | .gwp J r g, true =>
    let pf ← addBIGoal hyps q($G)
    return some q(tac_gwp_value_nofupd (β := $β) (d := $d) (J := $J) (r := $r) (g := $g) (E := $E)
      (Φ := $Φ) (v := $v) $pf)
  | .gwp J r g, false =>
    let pf ← addBIGoal hyps q(fupd $β $d $E $E $G)
    return some q(tac_gwp_value (J := $J) (r := $r) (g := $g) (Φ := $Φ) (v := $v) $pf)
  | .twp, true =>
    let pf ← addBIGoal hyps q($G)
    return some q(tac_twp_value_nofupd (β := $β) (d := $d) (E := $E) (Φ := $Φ) (v := $v) $pf)
  | .twp, false =>
    let pf ← addBIGoal hyps q(fupd $β $d $E $E $G)
    return some q(tac_twp_value (Φ := $Φ) (v := $v) $pf)

/-- Iris-Lean's `iWpFinish`: the goal with its expression simplified, and at a value its
postcondition (`valueHead?`). -/
def wpFinish (w : WpGoal) : ProofModeM Expr := do
  let (e', heq?) := match ← simpExp w.wp.e with
    | some ⟨e', heq⟩ => (e', some heq)
    | none => (w.wp.e, none)
  let w' := { w with wp := w.wp.withExp e' }
  let pf ← match ← valueHead? w' with
    | some pf => pure pf
    | none => addBIGoal w.hyps w'.wp.toExpr
  let some heq := heq? | return pf
  return wrapExprEq w.wp w.ehyps e' heq pf

/-- `wp_expr_simp`: simplify the expression of the weakest precondition with `wp_expr_simp`. -/
elab "wp_expr_simp" : tactic =>
  runTacticWp `wp_expr_simp fun mvar w => do
    let some ⟨e', heq⟩ ← simpExp w.wp.e | throwIPMError "no progress"
    let pf ← addBIGoal w.hyps (w.wp.withExp e').toExpr
    mvar.assign (wrapExprEq w.wp w.ehyps e' heq pf)

/-- `wp_finish`: simplify the expression and, at a value, leave the postcondition, `Φ v` if the
goal eliminates the masked update, `fupd β d E E (Φ v)` otherwise. -/
elab "wp_finish" : tactic =>
  runTacticWp `wp_finish fun mvar w => do
    mvar.assign (← wpFinish w)

/-- `wp_value`: at a value, leave the postcondition as `wp_finish` does; fail elsewhere
(Iris-Lean's `wp_value_head`). -/
elab "wp_value" : tactic =>
  runTacticWp `wp_value fun mvar w => do
    let (e', heq?) := match ← simpExp w.wp.e with
      | some ⟨e', heq⟩ => (e', some heq)
      | none => (w.wp.e, none)
    let some pf ← valueHead? { w with wp := w.wp.withExp e' }
      | throwIPMError "{e'} is not a value"
    let some heq := heq? | mvar.assign pf
    mvar.assign (wrapExprEq w.wp w.ehyps e' heq pf)

/-! ## Binding -/

/-- The proof of `toVal e = none` when the expression `e` is not a value. -/
def notValue? (e : Q(Exp)) : MetaM (Option Q(toVal $e = none)) := do
  unless ← isDefEq q(toVal $e) q((none : Option Val)) do return none
  return some (← mkEqRefl q((none : Option Val)))

/-- The proof of `Δ ⊢ W` at `fill K e₁`, from `k` at the weakest precondition of `e₁`; its
continuation at `g g` by `tac_gwp_bind_guarded`, otherwise at the hypotheses of `W`. -/
def wpBind (w : Wp iB iGF IU HI) (Δ : Expr) (K : Q(List ECtxItem)) (e₁ : Q(Exp))
    (k : Wp iB iGF IU HI → ProofModeM Expr) : ProofModeM Expr := do
  let { β, d, kind, E, Φ, .. } := w
  have Δ : Q(iProp $B $GF) := Δ
  if ← isNil K then return ← k { w with e := e₁ }
  let post (kind' : WpKind iB iGF) : MetaM Q(Val → iProp $B $GF) :=
    withLocalDeclDQ `v q(Val) fun v => do
      let ⟨inner, _⟩ ← Iris.HeapLang.fillQ K q((ofVal $v : Exp))
      mkLambdaFVars #[v] ({ w with kind := kind', e := inner } : Wp iB iGF IU HI).toExpr
  match kind with
  | .gwp J r g =>
    let guarded ← if ← isNoHyp r then notValue? e₁ else pure none
    if let some he := guarded then
      let Φ' ← post (.gwp J g g)
      have : $Φ' =Q fun v => gwp $β $d $J $g $g $E (fill $K (ofVal v : Exp)) $Φ := ⟨⟩
      have pf : Q($Δ ⊢ gwp $β $d $J noHyp $g $E $e₁ $Φ') :=
        ← k { w with kind := .gwp J q(noHyp) g, e := e₁, Φ := Φ' }
      return q(tac_gwp_bind_guarded (r := $r) $K $he $pf)
    let Φ' ← post kind
    have : $Φ' =Q fun v => gwp $β $d $J $r $g $E (fill $K (ofVal v : Exp)) $Φ := ⟨⟩
    have pf : Q($Δ ⊢ gwp $β $d $J $r $g $E $e₁ $Φ') := ← k { w with e := e₁, Φ := Φ' }
    return q(tac_gwp_bind $K $pf)
  | .twp =>
    let Φ' ← post kind
    have : $Φ' =Q fun v => twp $β $d $E (fill $K (ofVal v : Exp)) $Φ := ⟨⟩
    have pf : Q($Δ ⊢ twp $β $d $E $e₁ $Φ') := ← k { w with e := e₁, Φ := Φ' }
    return q(tac_twp_bind $K $pf)

/-- `wp_bind e`: bind at the first subexpression, from the outside, that `e` unifies with; at
`r = ⊥` and `e` not a value, the continuation is at `g g`. -/
elab "wp_bind" colGt ppSpace focus:hl_exp:10 : tactic =>
  runTacticWp `wp_bind fun mvar w => do
    let focus ← Term.elabTermEnsuringType (← `(hl($focus))) q(Exp)
    let some { K, e', .. } ← Iris.HeapLang.findECtx w.wp.e fun _ e => do
        guard (← isDefEq e focus)
      | throwIPMError "cannot find {focus} in an evaluation context of {w.wp.e}"
    mvar.assign (← wpBind w.wp w.ehyps K e' fun wp' => addBIGoal w.hyps wp'.toExpr)

/-- The head redex of `e`, the subexpression that the next step reduces, extended to the whole
call when it is the first application of a curried call `f v₁ … vₙ`. -/
partial def headRedex? (e : Q(Exp)) : ProofModeM (Option (Q(List ECtxItem) × Q(Exp))) := do
  let some { K, e', .. } ← Iris.HeapLang.findECtxRev e fun _ e => do
      guard (← asVal? e).isNone
    | return none
  let rec
    /-- The redex `e₁` at the context `K` extended by the arguments that `K` applies it to. -/
    extend (K : Q(List ECtxItem)) (e₁ : Q(Exp)) : MetaM (Q(List ECtxItem) × Q(Exp)) := do
    let ~q(Exp.app _ _) := e₁ | return (K, e₁)
    let ~q(ECtxItem.appL $v :: $K') := K | return (K, e₁)
    extend K' q(Exp.app $e₁ (ofVal $v))
  return some (← extend K e')

/-- `wp_bind`: bind at the head redex, extended to the whole call `f v₁ … vₙ` at a curried call,
as `wp_bind e` does. -/
elab "wp_bind" : tactic =>
  runTacticWp `wp_bind fun mvar w => do
    let some (K, e₁) ← headRedex? w.wp.e
      | throwIPMError "the expression has been reduced to a value, there is no redex left"
    mvar.assign (← wpBind w.wp w.ehyps K e₁ fun wp' => addBIGoal w.hyps wp'.toExpr)

/-! ## Pure steps -/

/-- A pure step found by `find`, with its side condition `φ`, its number of steps and its
result. -/
abbrev PureStep (e₁ : Q(Exp)) :=
  (φ : Q(Prop)) × (n : Q(Nat)) × (e₂ : Q(Exp)) × Q(PureExec $φ $n $e₁ $e₂)

/-- The pure step that an instance of `PureExec` gives at `e₁`. -/
def findAnyPureExec (e₁ : Q(Exp)) : ProofModeM (PureStep e₁) := do
  let φ ← mkFreshExprMVarQ q(Prop)
  let n ← mkFreshExprMVarQ q(Nat)
  let e₂ ← mkFreshExprMVarQ q(Exp)
  let some inst ← ProofModeM.trySynthInstanceQ q(PureExec $φ $n $e₁ $e₂) | failure
  return ⟨φ, n, e₂, inst⟩

/-- The proof of `Δ ⊢ W` by the pure step at the first redex at which `find` gives one, from `k`
at the reduct, at `g g` for a `gwp`; its side condition solved, or left unless `failOnUnsolved`. -/
def wpPureStep (w : Wp iB iGF IU HI) (Δ : Expr) (failOnUnsolved : Bool)
    (find : (e₁ : Q(Exp)) → ProofModeM (PureStep e₁))
    (k : Wp iB iGF IU HI → ProofModeM Expr) : ProofModeM Expr := do
  let { β, d, kind, E, e, Φ } := w
  have Δ : Q(iProp $B $GF) := Δ
  let some { result := (φ, n, e₂, inst), K, e' := e₁, .. } ←
      Iris.HeapLang.findECtx (α := Q(Prop) × Q(Nat) × Q(Exp) × Expr) e fun _ e₁ => do
        let ⟨φ, n, e₂, inst⟩ ← find e₁
        return (φ, n, e₂, inst)
    | throwIPMError "no pure step in {e}"
  have inst : Q(PureExec $φ $n $e₁ $e₂) := inst
  let hφ ← iSolveSidecondition φ (failOnUnsolved := failOnUnsolved)
  let ⟨inner, _⟩ ← Iris.HeapLang.fillQ K e₂
  match kind with
  | .gwp J r g =>
    let ~q($m + 1) := n | throwIPMError "the reduction of {e₁} takes no step"
    have pf : Q($Δ ⊢ gwp $β $d $J $g $g $E (fill $K $e₂) $Φ) :=
      ← k { w with kind := .gwp J g g, e := inner }
    return q(tac_gwp_pure (r := $r) $K $inst $hφ $pf)
  | .twp =>
    have pf : Q($Δ ⊢ twp $β $d $E (fill $K $e₂) $Φ) := ← k { w with e := inner }
    return q(tac_twp_pure $K $inst $hφ $pf)

/-- Iris-Lean's `iWpPure`: `wpPureStep`, then `wpFinish`. -/
def wpPure (w : WpGoal) (failOnUnsolved : Bool)
    (find : (e₁ : Q(Exp)) → ProofModeM (PureStep e₁)) : ProofModeM Expr :=
  wpPureStep w.wp w.ehyps failOnUnsolved find fun wp => wpFinish (w.with w.hyps wp)

/-- `wp_pure e`: take the pure step at the subexpression `e`, and simplify; `+!failOnUnsolved`
fails rather than leave its side condition as a goal. -/
elab "wp_pure" failOnUnsolved:("+!failOnUnsolved")? colGt ppSpace focus:hl_exp:10 : tactic =>
  runTacticWp `wp_pure fun mvar w => do
    let focus ← Term.elabTermEnsuringType (← `(hl($focus))) q(Exp)
    mvar.assign (← wpPure w failOnUnsolved.isSome fun e₁ => do
      guard (← isDefEq e₁ focus)
      findAnyPureExec e₁)

/-- `wp_pure`: take the first pure step and simplify (`wp_pure _`). -/
macro "wp_pure" : tactic => `(tactic| wp_pure _)

/-- `wp_pure +!failOnUnsolved`: take the first pure step whose side condition is solved. -/
macro "wp_pure" "+!failOnUnsolved" : tactic => `(tactic| wp_pure +!failOnUnsolved _)

-- The macros from `wp_pures` to `wp_match` are Iris-Lean's text (`Iris/HeapLang/ProofMode.lean`).

/-- `wp_pures`: take every pure step whose side condition is solved, then `wp_finish`. -/
macro "wp_pures" : tactic =>
  `(tactic| first
    | (wp_pure +!failOnUnsolved; repeat wp_pure +!failOnUnsolved)
    | wp_finish)

/-- The β-step of a call `f a` whose function unfolds to a recursive function; the function stays
folded in the body. -/
def recStep (e₁ : Q(Exp)) : ProofModeM (PureStep e₁) := do
  let ~q(Exp.app (ofVal $f) (ofVal $a)) := e₁ | failure
  let f' : Q(Val) ← whnf f
  let ~q(Val.rec_ $fb $xb $body) := f' | failure
  have : $f' =Q $f := ⟨⟩
  let e₂ := q(Exp.subst $xb $a (Exp.subst $fb $f $body))
  return ⟨_, _, e₂, q(Iris.HeapLang.instPureExecBeta)⟩

/-- `wp_rec`: β-reduce the first call of a function, its head unfolded to find it and kept folded
in the body. -/
elab "wp_rec" : tactic =>
  runTacticWp `wp_rec fun mvar w => do
    mvar.assign (← wpPure w false recStep)

/-- The proof of `e -ᵖ-> e'` by the one step that `wp_rec` or `wp_pure` takes, at the reduct in
the form that `wp_pure` leaves. -/
def pureStep (e : Q(Exp)) : ProofModeM ((e' : Q(Exp)) × Q(Language.PurePrimStep $e $e')) := do
  let some { result := (φ, n, e₂, inst), K, e' := e₁, .. } ←
      Iris.HeapLang.findECtx (α := Q(Prop) × Q(Nat) × Q(Exp) × Expr) e fun _ e₁ => do
        let ⟨φ, n, e₂, inst⟩ ← recStep e₁ <|> findAnyPureExec e₁
        return (φ, n, e₂, inst)
    | throwIPMError "no pure step in {e}"
  let ~q(1) := n | throwIPMError "the reduction of {e₁} is not one step"
  have inst : Q(PureExec $φ 1 $e₁ $e₂) := inst
  let hφ ← iSolveSidecondition φ
  let ⟨inner, _⟩ ← Iris.HeapLang.fillQ K e₂
  let ⟨e', heq⟩ := (← simpExp inner).getD ⟨inner, q(rfl)⟩
  have heq : Q(fill $K $e₂ = $e') := heq
  return ⟨e', q(tac_pure_step $K $inst $hφ $heq)⟩

/-- `pure_step`: close `e -ᵖ-> e'`, the first step of a claim (`Sig.known_intro_pure_step`), by the
one step that `wp_rec` or `wp_pure` takes, `e'` in the form that `wp_pure` leaves. -/
elab "pure_step" : tactic => do
  let goal ← getMainGoal
  goal.withContext do
    have tgt : Q(Prop) := (← instantiateMVars (← goal.getType)).consumeMData
    let ~q(@Language.PurePrimStep Exp Val Iris.HeapLang.State _ _ $e $e₂) := tgt
      | throwError "pure_step: the goal is not a pure step of HeapLang{indentExpr tgt}"
    let (⟨e', pf⟩, { goals }) ← ((pureStep e).run { tacName := `pure_step }).run {}
    unless goals.isEmpty do throwError "pure_step: the step of{indentExpr e}\nleaves goals"
    unless ← isDefEq e₂ e' do
      throwError "pure_step: the step of{indentExpr e}\nis to{indentExpr e'}\nnot to{indentExpr e₂}"
    goal.assign pf
    replaceMainGoal []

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

/-- The side conditions of a rule that `wp_apply` postpones until the rule is applied: its premises
left open, its instance arguments and its arguments given by a tactic (`(h : φ := by tac)`). -/
structure SideConditions where
  /-- The premises left open. -/
  premises : Array MVarId := #[]
  /-- The instance arguments. -/
  insts : Array MVarId := #[]
  /-- The arguments given by a tactic. -/
  tactics : Array (MVarId × Syntax × Term.SavedContext × Term.TacticMVarKind) := #[]

/-- After the rule is applied: each instance synthesised and each tactic run; the goals left, the
premises left open first. -/
def SideConditions.close (s : SideConditions) : ProofModeM (Array MVarId) := do
  let mut left ← s.premises.filterM fun m => return !(← m.isAssigned)
  for m in s.insts do
    unless ← m.isAssigned do
      match ← observing? (synthInstance (← instantiateMVars (← m.getType))) with
      | some inst => m.assign inst
      | none => left := left.push m
  for (m, code, ctx, kind) in s.tactics do
    unless ← m.isAssigned do
      let saved ← saveState
      let ok ← try
          Term.withSavedContext ctx (Term.runTactic m code kind (report := false))
          pure !(← instantiateMVars (.mvar m)).hasExprMVar
        catch _ => pure false
      unless ok do
        saved.restore
        left := left.push m
  for m in left do
    addMVarGoal m
  return left

/-- Whether the arguments of the class of an instance type `ty` that are not out-parameters
contain no metavariable. -/
def instInputsKnown (ty : Expr) : MetaM Bool := do
  forallTelescopeReducing (← instantiateMVars ty) fun _ body => do
    let .const c _ := body.getAppFn | return false
    let outs := (getOutParamPositions? (← getEnv) c).getD #[]
    return (body.getAppArgs.zipIdx).all fun (a, i) => outs.contains i || !a.hasExprMVar

/-- Synthesise each instance of `insts` not yet assigned whose inputs are known
(`instInputsKnown`). -/
def synthKnownInsts (insts : Array MVarId) : MetaM Unit := do
  for m in insts do
    unless ← m.isAssigned do
      let ty ← instantiateMVars (← m.getType)
      if ← instInputsKnown ty then
        if let some inst ← observing? (synthInstance ty) then m.assign inst

/-- The conclusion of a rule `A` under its wands and universal quantifiers, each instantiated by a
fresh metavariable. -/
partial def ruleConclusion (A : Expr) : MetaM Expr := do
  let A := (← instantiateMVars A).consumeMData
  if A.isAppOfArity ``BIBase.wand 4 then return ← ruleConclusion (A.getArg! 3)
  if A.isAppOfArity ``BIBase.forall 4 then
    let Φ := A.getArg! 3
    let x ← mkFreshExprMVar (← whnfD (← inferType Φ)).bindingDomain!
    return ← ruleConclusion (Φ.beta #[x])
  return A

/-- The bound, decoder and call specification of the conclusion of the rule `A` unified with the
goal's, so that a hypothesis `known(c)` given with `$$` gives `known[G](c)` at the goal's `G`. -/
def unifyKnowledge (w : Wp iB iGF IU HI) (A : Expr) : MetaM Unit := do
  let some ⟨_, _, _, w'⟩ ← parseWp? (iB := iB) (iGF := iGF) (← ruleConclusion A) | return
  let saved ← saveState
  let ok ← match w.kind, w'.kind with
    | .gwp J _ _, .gwp J' _ _ =>
      isDefEq w'.β w.β <&&> isDefEq w'.d w.d <&&> isDefEq J' J
    | .twp, .twp => isDefEq w'.β w.β <&&> isDefEq w'.d w.d
    | _, _ => pure false
  unless ok do saved.restore

/-- The rule `pmt` asserted, as Iris-Lean's `iHave`, its side conditions postponed and its
knowledge fixed by `fix`, then specialised with its patterns (`synthKnownInsts` before each). -/
def assertRule {u : Level} {prop : Q(Type u)} {bi : Q(BI $prop)} {e : Q($prop)}
    (hyps : Hyps bi e) (goal : Q($prop)) (pmt : PMTerm)
    (fix : Expr → MetaM Unit := fun _ => pure ()) :
    ProofModeM ((e' : Q($prop)) × Hyps bi e' × (p : Q(Bool)) × (A : Q($prop)) ×
      Q(($e' ∗ □?$p $A ⊢ $goal) → $e ⊢ $goal) × SideConditions) := do
  if (← observing? (hyps.findWithInfo ⟨pmt.term⟩)).isSome then
    let ⟨e', hyps', p, A, pf⟩ ← iHave hyps goal pmt true
    return ⟨e', hyps', p, A, pf, {}⟩
  let pending := (← getThe Term.State).pendingMVars
  let val ← instantiateMVars (← elabTerm pmt.term none (mayPostpone := true))
  let mut side : SideConditions := {}
  for m in (← getThe Term.State).pendingMVars do
    unless pending.contains m do
      match ← Term.getSyntheticMVarDecl? m with
      | some { kind := .tactic code ctx kind .., .. } =>
        side := { side with tactics := side.tactics.push (m, code, ctx, kind) }
      | some { kind := .typeClass .., .. } => side := { side with insts := side.insts.push m }
      | _ => pure ()
  let postponed := side.tactics.map (·.1) ++ side.insts
  modifyThe Term.State fun s =>
    { s with pendingMVars := s.pendingMVars.filter (!postponed.contains ·) }
  let (args, binders, _) ← forallMetaTelescope (← instantiateMVars (← inferType val))
  let val := mkAppN val args
  for (m, b) in args.zip binders do
    if b.isInstImplicit then side := { side with insts := side.insts.push m.mvarId! }
  for m in ← getMVarsNoDelayed val do
    unless side.insts.contains m || postponed.contains m do
      if ← isProof (.mvar m) then side := { side with premises := side.premises.push m }
      else addMVarGoal m
  let ty ← instantiateMVars (← inferType val)
  unless ← Meta.isProp ty do throwIPMError "{val} is not a proposition"
  have ty : Q(Prop) := ty
  have val : Q($ty) := val
  let A ← mkFreshExprMVarQ q($prop)
  let some _ ← ProofModeM.trySynthInstanceQ q(AsEmpValid .into $ty .in $prop $bi $A)
    | throwIPMError "{ty} is not an entailment"
  fix A
  let init : @SpecializeState u prop bi q(iprop($e ∗ □?true $A)) goal :=
    { hyps, p := q(true), out := A, pf := q(id) }
  let st ← pmt.spats.foldlM (init := init) fun st spat => do
    synthKnownInsts side.insts
    processWand st spat
  synthKnownInsts side.insts
  let pf' := st.pf
  return ⟨_, st.hyps, st.p, st.out, q(fun x => (have_asEmpValid $val).trans ($pf' x)), side⟩

/-- The proof of `Δ ⊢ W` by `k` at `W` or, for a `gwp`, at `pwp g` and `pwp ⊥`, so that a rule
stated for `pwp` applies; the last error is kept in `err`. -/
def applyAtHyps (w : Wp iB iGF IU HI) (Δ : Expr) (err : IO.Ref MessageData)
    (k : Q(iProp $B $GF) → ProofModeM Expr) : ProofModeM Expr := do
  let { β, d, kind, E, e, Φ } := w
  have Δ : Q(iProp $B $GF) := Δ
  let attempt (P : Q(iProp $B $GF)) : ProofModeM (Option Expr) := do
    let saved ← saveState
    let goals ← get
    try return some (← k P) catch ex =>
      err.set ex.toMessageData
      saved.restore
      set goals
      return none
  if let some pf ← attempt w.toExpr then return pf
  let .gwp J r g := kind | failure
  unless ← isNoHyp r do
    if let some pf ← attempt q(pwp $β $d $J $g $E $e $Φ) then
      have pf : Q($Δ ⊢ pwp $β $d $J $g $E $e $Φ) := pf
      return q(tac_gwp_of_pwp (r := $r) $pf)
  unless ← isNoHyp g do
    if let some pf ← attempt q(pwp $β $d $J noHyp $E $e $Φ) then
      have pf : Q($Δ ⊢ pwp $β $d $J noHyp $E $e $Φ) := pf
      return q(tac_gwp_of_pwp_bot (r := $r) (g := $g) $pf)
  failure

/-- The proof of `Δ ⊢ P` when `P` is syntactically `True`, or `emp` and `Δ` is affine; nothing is
unfolded. -/
def trivialProof? {u : Level} {prop : Q(Type u)} (_bi : Q(BI $prop)) (Δ P : Q($prop)) :
    MetaM (Option Q($Δ ⊢ $P)) := do
  let P' := (← instantiateMVars P).consumeMData
  if P'.isAppOfArity ``BIBase.pure 3 && (P'.getArg! 2).isConstOf ``True then
    have : $P =Q iprop(True) := ⟨⟩
    return some q(true_intro)
  if P'.isAppOfArity ``BIBase.emp 2 then
    have : $P =Q emp := ⟨⟩
    let .some _ ← trySynthInstanceQ q(Affine $Δ) | return none
    return some q(affine)
  return none

/-- Close each goal of the proof mode whose conclusion is syntactically `True` or `emp`
(`trivialProof?`). -/
def closeTrivialGoals : ProofModeM Unit := do
  let goals ← (← get).goals.filterM fun m => do
    if ← m.isAssigned then return true
    let some { bi, e, goal, .. } := parseIrisGoal? (← instantiateMVars (← m.getType))
      | return true
    let some pf ← trivialProof? bi e goal | return true
    m.assign pf
    return false
  modify fun s => { s with goals }

/-- The proof of `Δ ⊢ W` by `apply`, after as many pure steps as it needs; `fail` when no step is
left. The loop of Iris-Lean's `iWpApplyCore` for `wp_smart_apply`. -/
partial def wpPuresUntil (w : Wp iB iGF IU HI) (Δ : Expr)
    (apply : Wp iB iGF IU HI → ProofModeM (Option Expr))
    (fail : Wp iB iGF IU HI → ProofModeM Expr) : ProofModeM Expr := do
  if let some pf ← apply w then return pf
  let saved ← saveState
  let goals ← get
  let stepped ← IO.mkRef false
  try
    wpPureStep w Δ true findAnyPureExec fun w' => do
      stepped.set true
      let some ⟨e', heq⟩ ← simpExp w'.e | wpPuresUntil w' Δ apply fail
      return wrapExprEq w' Δ e' heq (← wpPuresUntil (w'.withExp e') Δ apply fail)
  catch ex =>
    if (← stepped.get) || ex.isInterrupt || ex.isRuntime then throw ex
    saved.restore
    set goals
    fail w

/-- Iris-Lean's `iWpApplyCore`: `pmt` applied at the first evaluation context at which its
conclusion unifies with the bound goal, after pure steps if `smart`; and the goals that follow. -/
def wpApplyCore (w : WpGoal) (pmt : PMTerm) (smart : Bool) :
    ProofModeM (Expr × Array MVarId) := do
  let { prop, hyps, iB, iGF, IU, HI, wp, .. } := w
  have goal : Q($prop) := wp.toExpr
  let ⟨eΔ, hyps', p, A, posePf, side⟩ ← assertRule hyps goal pmt (unifyKnowledge wp)
  let Δ : Q($prop) := q(iprop($eΔ ∗ □?$p $A))
  let err ← IO.mkRef m!""
  let apply (wp : Wp iB iGF IU HI) : ProofModeM (Option Expr) := do
    let some { result := pf, .. } ← Iris.HeapLang.findECtx wp.e fun K e₁ =>
        wpBind wp Δ K e₁ fun wp' =>
          applyAtHyps wp' Δ err fun P => do
            have P : Q($prop) := P
            iApply hyps' p A P
      | return none
    return some pf
  let fail (wp : Wp iB iGF IU HI) : ProofModeM Expr := do
    throwIPMError "cannot apply {A} at a subexpression of {wp.e}:{indentD (← err.get)}"
  let pf ← if smart then wpPuresUntil wp Δ apply fail else do
    let some pf ← apply wp | fail wp
    pure pf
  have pf : Q($eΔ ∗ □?$p $A ⊢ $goal) := pf
  let later ← side.close
  closeTrivialGoals
  return (q($posePf $pf), later)

/-- `wpApplyCore` at the main goal, its main goals left and the goals that follow returned. -/
def wpApplyRaw (tacName : Lean.Name) (smart : Bool) (pmt : PMTerm) : TacticM (List MVarId) := do
  let later ← IO.mkRef #[]
  runTacticWp tacName fun mvar w => do
    let (pf, goals) ← wpApplyCore w pmt smart
    later.set goals
    mvar.assign pf
  let later := (← later.get).toList
  setGoals ((← getGoals).filter (!later.contains ·))
  return later

/-- `wp_apply` (or `wp_smart_apply`, if `smart`): `wpApplyRaw`, the main goals simplified, `pats`
introduced in the last one. -/
def wpApplyTactic (tacName : Lean.Name) (smart : Bool) (pmt : TSyntax `pmTerm)
    (pats : Option (TSyntaxArray `introPat)) : TacticM Unit := focus do
  let later ← wpApplyRaw tacName smart (← liftMacroM <| PMTerm.parse pmt)
  evalTactic (← `(tactic| all_goals try wp_expr_simp))
  if let some pats := pats then
    evalTactic (← `(tactic| focusLastIrisGoal (iintro $pats*)))
  setGoals ((← getUnsolvedGoals) ++ (← later.filterM fun m => return !(← m.isAssigned)))

/-- `wp_apply t $$ spats with pats`: apply `t`, a rule for `pwp` included, at the subexpression at
which its conclusion unifies with the goal; its premises left open come after the main goals. -/
syntax (name := wpApply) "wp_apply" ppSpace colGt pmTerm
  (" with" (colGt ppSpace introPat)+)? : tactic

elab_rules : tactic
  | `(tactic| wp_apply $pmt:pmTerm $[with $pats*]?) => wpApplyTactic `wp_apply false pmt pats

/-- `wp_smart_apply t`: `wp_apply t` after the pure steps that the goal takes until `t`
applies. -/
syntax (name := wpSmartApply) "wp_smart_apply" ppSpace colGt pmTerm
  (" with" (colGt ppSpace introPat)+)? : tactic

elab_rules : tactic
  | `(tactic| wp_smart_apply $pmt:pmTerm $[with $pats*]?) =>
    wpApplyTactic `wp_smart_apply true pmt pats

/-- `wp_fork $$ spats`: the step of `fork e`, its goals the forked thread at the full mask, at
`g g` for a `gwp`, given the resources of `spats`, and the rest of the program. -/
syntax "wp_fork" (" $$ " (colGt ppSpace specPat)+)? : tactic

macro_rules
  | `(tactic| wp_fork) =>
    `(tactic| first | wp_apply gwp_fork_guarded | wp_apply twp_fork)
  | `(tactic| wp_fork $$ $spats*) =>
    `(tactic| first | wp_apply gwp_fork_guarded $$ $spats* | wp_apply twp_fork $$ $spats*)

/-! ## The heap -/

/-- Run `k` on the main goal, a weakest precondition of HeapLang, after `wp_pures`, as
Iris-Lean's heap tactics do. -/
def runTacticHeap (tacName : Lean.Name) (k : MVarId → WpGoal → ProofModeM Unit) :
    TacticM Unit := do
  try evalTactic (← `(tactic| wp_pures))
  catch _ => throwError "{tacName}: the goal is not a weakest precondition of HeapLang"
  let target ← instantiateMVars (← getMainTarget)
  if let some { goal, .. } := parseIrisGoal? target then
    let head ← whnfR goal
    unless head.isAppOf ``gwp || head.isAppOf ``twp do
      throwError "{tacName}: the expression has been reduced to a value, there is no redex left"
  runTacticWp tacName fun mvar w => do
    if (← asVal? w.wp.e).isSome then
      throwIPMError "the expression has been reduced to a value, there is no redex left"
    k mvar w

/-- The redex at which `pat` gives its data, with its evaluation context. -/
def findRedex {α : Type} (e : Q(Exp)) (what : MessageData) (pat : Q(Exp) → MetaM (Option α)) :
    ProofModeM (α × Q(List ECtxItem)) := do
  let some { result, K, .. } ← Iris.HeapLang.findECtx e fun _ e₁ => do
      let some a ← pat e₁ | failure
      return a
    | throwIPMError "no {what} in {e}"
  return (result, K)

/-- The location `l` of an expression `#l`. -/
def expLoc? (e : Q(Exp)) : MetaM (Option Q(Loc)) := do
  let some v ← asVal? e | return none
  let ~q(Val.lit (BaseLit.loc $l)) := v | return none
  return some l

/-- A points-to found in the spatial context, removed from it: the rest of the context, its name,
its identifier, the hypothesis as it is written, and the split of the context. -/
structure PointsTo {u : Level} {prop : Q(Type u)} (bi : Q(BI $prop)) (e : Q($prop))
    (P : Q($prop)) where
  /-- The rest of the context. -/
  {eΔ' : Q($prop)}
  /-- Its hypotheses. -/
  hyps' : Hyps bi eΔ'
  /-- The name of the hypothesis. -/
  name : Lean.Name
  /-- Its identifier. -/
  vid : IVarId
  /-- The hypothesis as it is written. -/
  ty : Q($prop)
  /-- The split of the context. -/
  pf : Q($e ⊣⊢ $eΔ' ∗ $P)

/-- The fraction of a hypothesis `ty` that is a points-to of the location `l`, up to reducible
definitions, the locations compared first. -/
def fracOfPointsTo? (ty : Expr) (l : Expr) : MetaM (Option Expr) := do
  let ty ← whnfR (← instantiateMVars ty)
  unless ty.isAppOfArity ``pointsTo 12 do return none
  unless ← isDefEq (ty.getArg! 9) l do return none
  return some (ty.getArg! 10)

/-- Whether the hypothesis `ty` is a points-to of the location `l` that unifies with `P`. -/
def isPointsTo (P ty : Expr) (l : Expr) : MetaM Bool := do
  let some _ ← fracOfPointsTo? ty l | return false
  isDefEq P ty

/-- A hypothesis of either context that is a points-to of the location `l`: its name and its
fraction. -/
def pointsToOf? {u : Level} {prop : Q(Type u)} {bi : Q(BI $prop)} {e : Q($prop)}
    (hyps : Hyps bi e) (l : Q(Loc)) : MetaM (Option (Lean.Name × Expr)) := do
  let some (a, _) ← hyps.removeG false fun name _ _ ty => do
      let some dq ← fracOfPointsTo? ty l | return none
      return some (name, dq)
    | return none
  return some a

/-- The whole points-to `P` of the location `l` removed from the spatial context, for a write; a
points-to of `l` at another fraction is refused by its name. -/
def takePointsTo {u : Level} {prop : Q(Type u)} {bi : Q(BI $prop)} {e : Q($prop)}
    (hyps : Hyps bi e) (l : Q(Loc)) (P : Q($prop)) : ProofModeM (PointsTo bi e P) := do
  let some ((name, vid, ty), ⟨_, hyps', _, _, _, _, pf⟩) ←
      hyps.removeG true fun name vid p ty => do
        unless p.isConstOf ``false do return none
        if ← isPointsTo P ty l then return some (name, vid, ty) else return none
    | if let some (name, dq) ← pointsToOf? hyps l then
        throwIPMError "the points-to {name} of {l} is at the fraction {dq}: a write needs the \
          whole points-to `{l} ↦ _` in the spatial context"
      throwIPMError "cannot find a points-to `{l} ↦ _` in the spatial context"
  return { hyps', name, vid, ty, pf }

/-- The points-to `P` of the location `l` in either context, for a read: whether it is
intuitionistic (`p`), and the split of the context. -/
def findPointsTo {u : Level} {prop : Q(Type u)} {bi : Q(BI $prop)} {e : Q($prop)}
    (hyps : Hyps bi e) (l : Q(Loc)) (P : Q($prop)) :
    ProofModeM ((eΔ' : Q($prop)) × (p : Q(Bool)) × Q($e ⊣⊢ $eΔ' ∗ □?$p $P)) := do
  let some (_, ⟨eΔ', _, _, _, p, _, pf⟩) ←
      hyps.removeG false fun _ _ _ ty => do
        if ← isPointsTo P ty l then return some () else return none
    | throwIPMError "cannot find a points-to `{l} ↦\{_} _` in the context"
  return ⟨eΔ', p, pf⟩

/-- The continuation of a heap operation: the goal at `fill K res`, finished, with the points-to
`P'` under the name of the one found; a `gwp` goal at `g g`. -/
def heapCont {u : Level} {prop : Q(Type u)} {bi : Q(BI $prop)} {ehyps P : Q($prop)}
    (found : PointsTo bi ehyps P) (wp : Wp iB iGF IU HI) (P' : Q($prop)) (K : Q(List ECtxItem))
    (res : Q(Val)) (hu : QuotedLevelDefEq u 1) (hprop : $prop =Q iProp $B $GF)
    (hbi : $bi =Q Pred.instBI) : ProofModeM Expr := do
  have P' : Q($prop) := ← instantiateMVars P'
  let P' := if ← isDefEq P' P then found.ty else P'
  let ⟨_, hyps'', pfAdd⟩ := found.hyps'.add bi found.name found.vid q(false) P'
  let ⟨inner, _⟩ ← Iris.HeapLang.fillQ K q((ofVal $res : Exp))
  let kind : WpKind iB iGF := match wp.kind with
    | .gwp J _ g => .gwp J g g
    | .twp => .twp
  let pf ← wpFinish { hyps := hyps'', IU, HI, wp := { wp with kind, e := inner }, hu, hprop, hbi }
  mkAppM ``Entails.trans #[← mkAppM ``BIBase.BiEntails.mp #[pfAdd], pf]

/-- The continuation of a read: the goal at `fill K res`, finished; a `gwp` goal at `g g`. -/
def readCont (w : WpGoal) (K : Q(List ECtxItem)) (res : Q(Val)) : ProofModeM Expr := do
  let ⟨inner, _⟩ ← Iris.HeapLang.fillQ K q((ofVal $res : Exp))
  let kind : WpKind w.iB w.iGF := match w.wp.kind with
    | .gwp J _ g => .gwp J g g
    | .twp => .twp
  wpFinish { w with wp := { w.wp with kind, e := inner } }

/-- The step of a heap operation at its redex (`findRedex`, `pat`) by `step`, after `wp_pures`. -/
def heapStep {α : Type} (tacName : Lean.Name) (what : MessageData) (pat : Q(Exp) → MetaM (Option α))
    (step : WpGoal → Q(List ECtxItem) → α → ProofModeM Expr) : TacticM Unit :=
  runTacticHeap tacName fun mvar w => do
    let (a, K) ← findRedex w.wp.e what pat
    mvar.assign (← step w K a)

/-- `wp_load`: load at the first `!#l`, with a points-to of `l` at any fraction in either
context. -/
elab "wp_load" : tactic =>
  heapStep `wp_load "load" (fun e => do
      let ~q(Exp.load $e₁) := e | return none
      expLoc? e₁)
    fun w K l => do
      let { ehyps, hyps, wp, .. } := w
      let { β, d, kind, E, Φ, .. } := wp
      let dq ← mkFreshExprMVarQ q(DFrac)
      let v ← mkFreshExprMVarQ q(Val)
      let ⟨eΔ', p, hsplit⟩ ← findPointsTo hyps l q(pointsTo $l $dq (some $v))
      have dq : Q(DFrac) := ← instantiateMVars dq
      have v : Q(Val) := ← instantiateMVars v
      have hsplit : Q($ehyps ⊣⊢ $eΔ' ∗ □?$p pointsTo $l $dq (some $v)) := hsplit
      let hcont ← readCont w K v
      match kind with
      | .gwp J r g =>
        have hcont : Q($ehyps ⊢ gwp $β $d $J $g $g $E (fill $K (ofVal $v : Exp)) $Φ) := hcont
        return q(tac_gwp_read (r := $r) (e := Exp.load (ofVal (Val.lit (BaseLit.loc $l)))) $K rfl
          (fun _ => gwp_load) $hsplit $hcont)
      | .twp =>
        have hcont : Q($ehyps ⊢ twp $β $d $E (fill $K (ofVal $v : Exp)) $Φ) := hcont
        return q(tac_twp_read $K (fun _ => twp_load) $hsplit $hcont)

/-- `wp_store`: store at the first `#l ← v`, with the whole points-to of `l`, then `wp_seq` if
there is a sequence. -/
elab "wp_store" : tactic => do
  heapStep `wp_store "store" (fun e => do
      let ~q(Exp.store $e₁ $e₂) := e | return none
      let some l ← expLoc? e₁ | return none
      let some vnew ← asVal? e₂ | return none
      return some (l, vnew))
    fun w K (l, vnew) => do
      let { ehyps, hyps, wp, hu, hprop, hbi, .. } := w
      let { β, d, kind, E, Φ, .. } := wp
      let v ← mkFreshExprMVarQ q(Val)
      let found ← takePointsTo hyps l q(pointsTo $l (DFrac.own 1) (some $v))
      have v : Q(Val) := ← instantiateMVars v
      have hsplit : Q($ehyps ⊣⊢ $(found.eΔ') ∗ pointsTo $l (DFrac.own 1) (some $v)) := found.pf
      let hcont ← heapCont found wp q(pointsTo $l (DFrac.own 1) (some $vnew)) K q(hl_val(#()))
        hu hprop hbi
      match kind with
      | .gwp J r g =>
        have hcont : Q($(found.eΔ') ∗ pointsTo $l (DFrac.own 1) (some $vnew) ⊢
          gwp $β $d $J $g $g $E (fill $K (ofVal hl_val(#()) : Exp)) $Φ) := hcont
        return q(tac_gwp_atomic (r := $r)
          (e := Exp.store (ofVal (Val.lit (BaseLit.loc $l))) (ofVal $vnew)) $K rfl
          (fun _ => gwp_store) $hsplit $hcont)
      | .twp =>
        have hcont : Q($(found.eΔ') ∗ pointsTo $l (DFrac.own 1) (some $vnew) ⊢
          twp $β $d $E (fill $K (ofVal hl_val(#()) : Exp)) $Φ) := hcont
        return q(tac_twp_atomic $K (fun _ => twp_store) $hsplit $hcont)
  evalTactic (← `(tactic| try wp_seq))

/-- `wp_xchg`: exchange at the first `xchg(#l, v)`, with the whole points-to of `l`, then `wp_seq`
if there is a sequence. -/
elab "wp_xchg" : tactic => do
  heapStep `wp_xchg "exchange" (fun e => do
      let ~q(Exp.xchg $e₁ $e₂) := e | return none
      let some l ← expLoc? e₁ | return none
      let some vnew ← asVal? e₂ | return none
      return some (l, vnew))
    fun w K (l, vnew) => do
      let { ehyps, hyps, wp, hu, hprop, hbi, .. } := w
      let { β, d, kind, E, Φ, .. } := wp
      let v ← mkFreshExprMVarQ q(Val)
      let found ← takePointsTo hyps l q(pointsTo $l (DFrac.own 1) (some $v))
      have v : Q(Val) := ← instantiateMVars v
      have hsplit : Q($ehyps ⊣⊢ $(found.eΔ') ∗ pointsTo $l (DFrac.own 1) (some $v)) := found.pf
      let hcont ← heapCont found wp q(pointsTo $l (DFrac.own 1) (some $vnew)) K v hu hprop hbi
      match kind with
      | .gwp J r g =>
        have hcont : Q($(found.eΔ') ∗ pointsTo $l (DFrac.own 1) (some $vnew) ⊢
          gwp $β $d $J $g $g $E (fill $K (ofVal $v : Exp)) $Φ) := hcont
        return q(tac_gwp_atomic (r := $r)
          (e := Exp.xchg (ofVal (Val.lit (BaseLit.loc $l))) (ofVal $vnew)) $K rfl
          (fun _ => gwp_xchg) $hsplit $hcont)
      | .twp =>
        have hcont : Q($(found.eΔ') ∗ pointsTo $l (DFrac.own 1) (some $vnew) ⊢
          twp $β $d $E (fill $K (ofVal $v : Exp)) $Φ) := hcont
        return q(tac_twp_atomic $K (fun _ => twp_xchg) $hsplit $hcont)
  evalTactic (← `(tactic| try wp_seq))

/-- `wp_faa`: fetch and add at the first `faa(#l, #i)`, with the whole points-to of `l`, which
holds an integer. -/
elab "wp_faa" : tactic =>
  heapStep `wp_faa "fetch and add" (fun e => do
      let ~q(Exp.faa $e₁ $e₂) := e | return none
      let some l ← expLoc? e₁ | return none
      let some v ← asVal? e₂ | return none
      let ~q(Val.lit (BaseLit.int $i)) := v | return none
      return some (l, i))
    fun w K (l, i₂) => do
      let { ehyps, hyps, wp, hu, hprop, hbi, .. } := w
      let { β, d, kind, E, Φ, .. } := wp
      let i₁ ← mkFreshExprMVarQ q(Int)
      let found ← takePointsTo hyps l q(pointsTo $l (DFrac.own 1) (some hl_val(#$i₁)))
      have i₁ : Q(Int) := ← instantiateMVars i₁
      have hsplit : Q($ehyps ⊣⊢ $(found.eΔ') ∗ pointsTo $l (DFrac.own 1) (some hl_val(#$i₁))) :=
        found.pf
      let hcont ← heapCont found wp q(pointsTo $l (DFrac.own 1) (some hl_val(#($i₁ + $i₂)))) K
        q(hl_val(#$i₁)) hu hprop hbi
      match kind with
      | .gwp J r g =>
        have hcont : Q($(found.eΔ') ∗ pointsTo $l (DFrac.own 1) (some hl_val(#($i₁ + $i₂))) ⊢
          gwp $β $d $J $g $g $E (fill $K (ofVal hl_val(#$i₁) : Exp)) $Φ) := hcont
        return q(tac_gwp_atomic (r := $r)
          (e := Exp.faa (ofVal (Val.lit (BaseLit.loc $l))) (ofVal (Val.lit (BaseLit.int $i₂)))) $K
          rfl (fun _ => gwp_faa) $hsplit $hcont)
      | .twp =>
        have hcont : Q($(found.eΔ') ∗ pointsTo $l (DFrac.own 1) (some hl_val(#($i₁ + $i₂))) ⊢
          twp $β $d $E (fill $K (ofVal hl_val(#$i₁) : Exp)) $Φ) := hcont
        return q(tac_twp_atomic $K (fun _ => twp_faa) $hsplit $hcont)

/-- `wp_free`: free at the first `free(#l)`, the whole points-to of `l` becoming that of a freed
location. -/
elab "wp_free" : tactic =>
  heapStep `wp_free "free" (fun e => do
      let ~q(Exp.free $e₁) := e | return none
      expLoc? e₁)
    fun w K l => do
      let { ehyps, hyps, wp, hu, hprop, hbi, .. } := w
      let { β, d, kind, E, Φ, .. } := wp
      let v ← mkFreshExprMVarQ q(Val)
      let found ← takePointsTo hyps l q(pointsTo $l (DFrac.own 1) (some $v))
      have v : Q(Val) := ← instantiateMVars v
      have hsplit : Q($ehyps ⊣⊢ $(found.eΔ') ∗ pointsTo $l (DFrac.own 1) (some $v)) := found.pf
      let hcont ← heapCont found wp q(pointsTo $l (DFrac.own 1) none) K q(hl_val(#())) hu hprop hbi
      match kind with
      | .gwp J r g =>
        have hcont : Q($(found.eΔ') ∗ pointsTo $l (DFrac.own 1) none ⊢
          gwp $β $d $J $g $g $E (fill $K (ofVal hl_val(#()) : Exp)) $Φ) := hcont
        return q(tac_gwp_atomic (r := $r) (e := Exp.free (ofVal (Val.lit (BaseLit.loc $l)))) $K rfl
          (fun _ => gwp_free) $hsplit
          $hcont)
      | .twp =>
        have hcont : Q($(found.eΔ') ∗ pointsTo $l (DFrac.own 1) none ⊢
          twp $β $d $E (fill $K (ofVal hl_val(#()) : Exp)) $Φ) := hcont
        return q(tac_twp_atomic $K (fun _ => twp_free) $hsplit $hcont)

/-- The redex `cmpXchg(#l, v₁, v₂)`. -/
def cmpXchgRedex (e : Q(Exp)) : MetaM (Option (Q(Loc) × Q(Val) × Q(Val))) := do
  let ~q(Exp.cmpXchg $e₀ $e₁ $e₂) := e | return none
  let some l ← expLoc? e₀ | return none
  let some v₁ ← asVal? e₁ | return none
  let some v₂ ← asVal? e₂ | return none
  return some (l, v₁, v₂)

/-- The compare and exchange at the first `cmpXchg(#l, v₁, v₂)`: the success if `suc`, a write,
the failure otherwise, a read; its side conditions solved or left as goals. -/
def cmpXchgStep (suc : Bool) (w : WpGoal) (K : Q(List ECtxItem))
    (lv : Q(Loc) × Q(Val) × Q(Val)) : ProofModeM Expr := do
  let { ehyps, hyps, wp, hu, hprop, hbi, .. } := w
  let { β, d, kind, E, Φ, .. } := wp
  let (l, v₁, v₂) := lv
  let v ← mkFreshExprMVarQ q(Val)
  if suc then
    let found ← takePointsTo hyps l q(pointsTo $l (DFrac.own 1) (some $v))
    have v : Q(Val) := ← instantiateMVars v
    have hsplit : Q($ehyps ⊣⊢ $(found.eΔ') ∗ pointsTo $l (DFrac.own 1) (some $v)) := found.pf
    let heq ← iSolveSidecondition q($v = $v₁) (failOnUnsolved := false)
    let hsafe ← iSolveSidecondition q(Val.compareSafe $v $v₁) (failOnUnsolved := false)
    let hcont ← heapCont found wp q(pointsTo $l (DFrac.own 1) (some $v₂)) K
      q(hl_val((&$v, #true))) hu hprop hbi
    match kind with
    | .gwp J r g =>
      have hcont : Q($(found.eΔ') ∗ pointsTo $l (DFrac.own 1) (some $v₂) ⊢
        gwp $β $d $J $g $g $E (fill $K (ofVal hl_val((&$v, #true)) : Exp)) $Φ) := hcont
      return q(tac_gwp_atomic (r := $r)
        (e := Exp.cmpXchg (ofVal (Val.lit (BaseLit.loc $l))) (ofVal $v₁) (ofVal $v₂)) $K rfl
        (fun _ => gwp_cmpXchg_suc $heq $hsafe) $hsplit $hcont)
    | .twp =>
      have hcont : Q($(found.eΔ') ∗ pointsTo $l (DFrac.own 1) (some $v₂) ⊢
        twp $β $d $E (fill $K (ofVal hl_val((&$v, #true)) : Exp)) $Φ) := hcont
      return q(tac_twp_atomic $K (fun _ => twp_cmpXchg_suc (v₂ := $v₂) $heq $hsafe) $hsplit
        $hcont)
  else
    let dq ← mkFreshExprMVarQ q(DFrac)
    let ⟨eΔ', p, hsplit⟩ ← findPointsTo hyps l q(pointsTo $l $dq (some $v))
    have dq : Q(DFrac) := ← instantiateMVars dq
    have v : Q(Val) := ← instantiateMVars v
    have hsplit : Q($ehyps ⊣⊢ $eΔ' ∗ □?$p pointsTo $l $dq (some $v)) := hsplit
    let hne ← iSolveSidecondition q($v ≠ $v₁) (failOnUnsolved := false)
    let hsafe ← iSolveSidecondition q(Val.compareSafe $v $v₁) (failOnUnsolved := false)
    let hcont ← readCont w K q(hl_val((&$v, #false)))
    match kind with
    | .gwp J r g =>
      have hcont : Q($ehyps ⊢
        gwp $β $d $J $g $g $E (fill $K (ofVal hl_val((&$v, #false)) : Exp)) $Φ) := hcont
      return q(tac_gwp_read (r := $r)
        (e := Exp.cmpXchg (ofVal (Val.lit (BaseLit.loc $l))) (ofVal $v₁) (ofVal $v₂)) $K rfl
        (fun _ => gwp_cmpXchg_fail $hne $hsafe) $hsplit $hcont)
    | .twp =>
      have hcont : Q($ehyps ⊢ twp $β $d $E (fill $K (ofVal hl_val((&$v, #false)) : Exp)) $Φ) :=
        hcont
      return q(tac_twp_read $K (fun _ => twp_cmpXchg_fail (v₂ := $v₂) $hne $hsafe) $hsplit
        $hcont)

/-- `wp_cmpxchg_suc`: the successful compare and exchange at the first `cmpXchg(#l, v₁, v₂)`,
with the whole points-to of `l`; `v = v₁` and the safety of the comparison solved or left. -/
elab "wp_cmpxchg_suc" : tactic =>
  heapStep `wp_cmpxchg_suc "compare and exchange" cmpXchgRedex (cmpXchgStep true)

/-- `wp_cmpxchg_fail`: the failing compare and exchange at the first `cmpXchg(#l, v₁, v₂)`, with a
points-to of `l` at any fraction; `v ≠ v₁` and the safety of the comparison solved or left. -/
elab "wp_cmpxchg_fail" : tactic =>
  heapStep `wp_cmpxchg_fail "compare and exchange" cmpXchgRedex (cmpXchgStep false)

/-- `wp_cmpxchg with h₁ h₂`: the compare and exchange at the first `cmpXchg(#l, v₁, v₂)`, with the
whole points-to of `l`, by cases: the success with `h₁ : v = v₁`, the failure with `h₂ : v ≠ v₁`. -/
elab "wp_cmpxchg" " with" colGt ppSpace h₁:binderIdent colGt ppSpace h₂:binderIdent : tactic =>
  heapStep `wp_cmpxchg "compare and exchange" cmpXchgRedex fun w K (l, v₁, v₂) => do
    let { ehyps, hyps, wp, hu, hprop, hbi, .. } := w
    let { β, d, kind, E, Φ, .. } := wp
    let v ← mkFreshExprMVarQ q(Val)
    let found ← takePointsTo hyps l q(pointsTo $l (DFrac.own 1) (some $v))
    have v : Q(Val) := ← instantiateMVars v
    have hsplit : Q($ehyps ⊣⊢ $(found.eΔ') ∗ pointsTo $l (DFrac.own 1) (some $v)) := found.pf
    let hsafe ← iSolveSidecondition q(Val.compareSafe $v $v₁) (failOnUnsolved := false)
    let (n₁, _) ← getFreshName h₁
    let (n₂, _) ← getFreshName h₂
    let hsuc ← withLocalDeclDQ n₁ q($v = $v₁) fun h =>
      do mkLambdaFVars #[h] (← heapCont found wp q(pointsTo $l (DFrac.own 1) (some $v₂)) K
        q(hl_val((&$v, #true))) hu hprop hbi)
    let hfail ← withLocalDeclDQ n₂ q($v ≠ $v₁) fun h =>
      do mkLambdaFVars #[h] (← heapCont found wp q(pointsTo $l (DFrac.own 1) (some $v)) K
        q(hl_val((&$v, #false))) hu hprop hbi)
    match kind with
    | .gwp J r g =>
      have hsuc : Q($v = $v₁ → $(found.eΔ') ∗ pointsTo $l (DFrac.own 1) (some $v₂) ⊢
        gwp $β $d $J $g $g $E (fill $K (ofVal hl_val((&$v, #true)) : Exp)) $Φ) := hsuc
      have hfail : Q($v ≠ $v₁ → $(found.eΔ') ∗ pointsTo $l (DFrac.own 1) (some $v) ⊢
        gwp $β $d $J $g $g $E (fill $K (ofVal hl_val((&$v, #false)) : Exp)) $Φ) := hfail
      return q(tac_gwp_cmpXchg (r := $r) $K $hsafe $hsplit $hsuc $hfail)
    | .twp =>
      have hsuc : Q($v = $v₁ → $(found.eΔ') ∗ pointsTo $l (DFrac.own 1) (some $v₂) ⊢
        twp $β $d $E (fill $K (ofVal hl_val((&$v, #true)) : Exp)) $Φ) := hsuc
      have hfail : Q($v ≠ $v₁ → $(found.eΔ') ∗ pointsTo $l (DFrac.own 1) (some $v) ⊢
        twp $β $d $E (fill $K (ofVal hl_val((&$v, #false)) : Exp)) $Φ) := hfail
      return q(tac_twp_cmpXchg $K $hsafe $hsplit $hsuc $hfail)

/-! ## The allocation of `n` locations -/

/-- The proof of `0 < n` by `omega`, or the goal `0 < n` to be left after the main goal; a count
that `omega` proves not positive is refused. -/
def positiveCount (n : Q(Int)) : ProofModeM (Q(0 < $n) × Option MVarId) := do
  have pf : Q(0 < $n) := ← mkFreshExprSyntheticOpaqueMVar q(0 < $n)
  let omega ← `(tactic| omega)
  if (← observing? (evalTacticAt omega pf.mvarId!)).isSome then
    return (pf, none)
  let neg ← mkFreshExprSyntheticOpaqueMVar q($n ≤ 0)
  if (← observing? (evalTacticAt omega neg.mvarId!)).isSome then
    throwIPMError "the allocation of {n} locations is stuck: its count is not positive"
  return (pf, some pf.mvarId!)

/-- The step of `allocN #n v` at the evaluation context `K`, for a count `n` other than `1`: the
new location `loc` with the array of `n` copies of `v` as the hypothesis `hyp`. -/
def allocNStep (w : WpGoal) (K : Q(List ECtxItem)) (n : Q(Int)) (v : Q(Val))
    (loc hyp : TSyntax ``binderIdent) : ProofModeM Expr := do
  let { bi, ehyps, hyps, iB, iGF, IU, HI, wp, hu, hprop, hbi, .. } := w
  let { β, d, kind, E, Φ, .. } := wp
  let (hn, pending) ← positiveCount n
  have count : Q(Nat) := match n.int? with
    | some i => toExpr i.toNat
    | none => q(Int.toNat $n)
  let (locName, _) ← getFreshName loc
  let cont (kind' : WpKind iB iGF) : ProofModeM Expr :=
    withLocalDeclDQ locName q(Loc) fun l => do
      let ⟨_, eΔ₁, hyps', pfAdd⟩ ←
        hyps.addWithInfo bi hyp q(false) q(array $l (DFrac.own 1) (List.replicate $count $v))
      let ⟨inner, _⟩ ← Iris.HeapLang.fillQ K q(ofVal hl_val(#$l))
      let wp' : Wp iB iGF IU HI := { wp with kind := kind', e := inner }
      have pf : Q($eΔ₁ ⊢ $(wp'.toExpr)) := ←
        wpFinish { hyps := hyps', IU, HI, wp := wp', hu, hprop, hbi }
      mkLambdaFVars #[l] q($(pfAdd).mp.trans $pf)
  let pf ← match kind with
    | .gwp J r g => do
      have hcont : Q(∀ l : Loc, $ehyps ∗ array l (DFrac.own 1) (List.replicate (Int.toNat $n) $v) ⊢
        gwp $β $d $J $g $g $E (fill $K (ofVal hl_val(#l) : Exp)) $Φ) := ← cont (.gwp J g g)
      pure q(tac_gwp_allocN (r := $r) $K $hn $hcont)
    | .twp => do
      have hcont : Q(∀ l : Loc, $ehyps ∗ array l (DFrac.own 1) (List.replicate (Int.toNat $n) $v) ⊢
        twp $β $d $E (fill $K (ofVal hl_val(#l) : Exp)) $Φ) := ← cont .twp
      pure q(tac_twp_allocN $K $hn $hcont)
  pending.forM (addMVarGoal ·)
  return pf

/-- `wp_alloc l with H`: allocate `l` at the first `allocn(#n, v)`, with `H : l ↦ v` at `ref(v)`,
`H : l ↦∗ List.replicate n v` otherwise, `0 < n` by `omega` or left after the main goal. -/
elab "wp_alloc" colGt ppSpace loc:binderIdent " with" colGt ppSpace hyp:binderIdent : tactic =>
  heapStep `wp_alloc "allocation" (fun e => do
      let ~q(Exp.allocN $e₁ $e₂) := e | return none
      let some n ← asVal? e₁ | return none
      let some v ← asVal? e₂ | return none
      return some (n, v))
    fun w K (n, v) => do
      let { bi, ehyps, hyps, iB, iGF, IU, HI, wp, hu, hprop, hbi, .. } := w
      let { β, d, kind, E, Φ, .. } := wp
      let ~q(Val.lit (BaseLit.int $count)) := n
        | throwIPMError "the count {n} of the allocation is not an integer: the allocation is stuck"
      unless count.int? == some 1 do
        return ← allocNStep w K count v loc hyp
      let (locName, _) ← getFreshName loc
      let cont (kind' : WpKind iB iGF) : ProofModeM Expr :=
        withLocalDeclDQ locName q(Loc) fun l => do
          let ⟨_, eΔ₁, hyps', pfAdd⟩ ←
            hyps.addWithInfo bi hyp q(false) q(pointsTo $l (DFrac.own 1) (some $v))
          let ⟨inner, _⟩ ← Iris.HeapLang.fillQ K q(ofVal hl_val(#$l))
          let wp' : Wp iB iGF IU HI := { wp with kind := kind', e := inner }
          have pf : Q($eΔ₁ ⊢ $(wp'.toExpr)) := ←
            wpFinish { hyps := hyps', IU, HI, wp := wp', hu, hprop, hbi }
          mkLambdaFVars #[l] q($(pfAdd).mp.trans $pf)
      match kind with
      | .gwp J r g =>
        have hcont : Q(∀ l : Loc, $ehyps ∗ pointsTo l (DFrac.own 1) (some $v) ⊢
          gwp $β $d $J $g $g $E (fill $K (ofVal hl_val(#l) : Exp)) $Φ) := ← cont (.gwp J g g)
        return q(tac_gwp_alloc (r := $r) $K $hcont)
      | .twp =>
        have hcont : Q(∀ l : Loc, $ehyps ∗ pointsTo l (DFrac.own 1) (some $v) ⊢
          twp $β $d $E (fill $K (ofVal hl_val(#l) : Exp)) $Φ) := ← cont .twp
        return q(tac_twp_alloc $K $hcont)

/-- `wp_alloc l`: `wp_alloc l with _`. -/
macro "wp_alloc" colGt ppSpace loc:binderIdent : tactic => `(tactic| wp_alloc $loc with _)

end

end HeapLangTactics
end NoStepIndex

end
