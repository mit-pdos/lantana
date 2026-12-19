module

public import NoStepIndex.ProgramLogic.WeakestPre.WeakestPre
public import Iris.ProofMode

/-! # Coinduction in the proof mode

The coinduction of the weakest precondition (`gwp_cofix`) in the form of Iris's Löb induction, and
its tactic `wp_cofix`, which replaces Iris's `iloeb`, at every language. A goal `Δ ⊢ Q` whose
context `Δ` is
intuitionistic and whose conclusion `Q` is a telescope `∀ x, H x -∗ gwp β d J r g (E x) (e x)
(Φ x)` of universal quantifiers and wands that ends in a weakest precondition (`IntoCofix`; the
hypotheses `r g` are those of every configuration of the telescope) holds if, at every guarded
hypothesis `g'` that contains `g`, the telescope at the hypotheses `r g'` follows from `Δ` and the
coinduction hypothesis, the telescope at `g' g'` (`tac_gwp_cofix`). The coinduction hypothesis
proves the weakest preconditions at `g' g'`, the hypotheses that a step leaves: as Iris's Löb
hypothesis `▷ Q`, it is usable after a step.

The tactic `wp_cofix as IH` reverts the spatial context (and the hypotheses of `generalizing`),
applies `tac_gwp_cofix` at the telescope that results, and introduces the coinduction hypothesis
as the intuitionistic `IH` and the reverted hypotheses again. It differs from Iris-Lean's `iloeb`
in its rule only: the hypothesis `IH` is the telescope at the hypotheses `g' g'` of a new guarded
hypothesis `g'`, where `iloeb`'s is `▷ Q`, and the goal is the telescope at `r g'`.

## Main statements
`IntoCofix`, `tac_gwp_cofix`, `wp_cofix` -/

@[expose] public section

namespace NoStepIndex
open Iris BI
open Iris.ProgramLogic
open Ordinals (Ordinal)

variable {B : Type} [UCMRA B] {GF : Type 1 → Type 1} [∀ X, UCMRA (GF X)]

/-- `Q` is a telescope of universal quantifiers and wands that ends in the weakest precondition
`gwp β d J r g E e Φ` of the language `Λ`: `W r' g'` is the telescope at the hypotheses `r' g'`,
and `P a` the premises of the telescope at the configuration `a`. -/
class IntoCofix {U : outParam (Type 1 → Type 1)} [IU : InvIn GF U]
    {Expr : outParam (Type _)} {State : outParam (Type _)} {Obs : outParam (Type _)}
    {Val : outParam (Type _)}
    [Λ : Language Expr State Obs Val] [PG : ProgramG B GF State Val]
    (Q : iProp B GF) (β : outParam (Bound Ordinal.{0}))
    (d : outParam (Label Ordinal.{0} B GF U → iProp B GF))
    (J : outParam (CallSpec B GF Expr Val)) (r g : outParam (Conf B GF Expr Val → iProp B GF))
    (P : outParam (Conf B GF Expr Val → iProp B GF))
    (W : outParam ((Conf B GF Expr Val → iProp B GF) → (Conf B GF Expr Val → iProp B GF) →
      iProp B GF)) : Prop where
  /-- `Q` is the telescope at its hypotheses. -/
  into_cofix_self : Q ⊣⊢ W r g
  /-- The telescope at `r' g'` is the weakest precondition at `r' g'` of the configurations of its
  premises. -/
  into_cofix : ∀ r' g', W r' g' ⊣⊢
    ∀ a, P a -∗ @gwpConf B _ GF _ U IU Expr State Obs Val Λ PG β d J r' g' a

variable {U : Type 1 → Type 1} [InvIn GF U]
variable {Expr : Type _} {State : Type _} {Obs : Type _} {Val : Type _}
  [Language Expr State Obs Val] [ProgramG B GF State Val]
  {β : Bound Ordinal.{0}} {d : Label Ordinal.{0} B GF U → iProp B GF}
  {J : CallSpec B GF Expr Val} {r g : Conf B GF Expr Val → iProp B GF}
  {P : Conf B GF Expr Val → iProp B GF}
  {W : (Conf B GF Expr Val → iProp B GF) → (Conf B GF Expr Val → iProp B GF) → iProp B GF}

/-- The weakest precondition is the telescope with no premise but its configuration. -/
instance intoCofix_gwp (E : NSet Name) (e : Expr) (Φ : Val → iProp B GF) :
    IntoCofix (gwp β d J r g E e Φ) β d J r g (fun a => iprop(⌜a = (E, e, Φ)⌝))
      (fun r' g' => gwp β d J r' g' E e Φ) where
  into_cofix_self := .rfl
  into_cofix r' g' := by
    constructor
    · iintro H %a %ha
      subst ha
      iexact H
    · iintro H
      iapply H $$ %(E, e, Φ)
      ipureintro
      rfl

/-- A wand adds its premise. -/
instance intoCofix_wand {H Q : iProp B GF} [h : IntoCofix Q β d J r g P W] :
    IntoCofix iprop(H -∗ Q) β d J r g (fun a => iprop(H ∗ P a))
      (fun r' g' => iprop(H -∗ W r' g')) where
  into_cofix_self := wand_congr .rfl h.into_cofix_self
  into_cofix r' g' := by
    constructor
    · iintro H' %a ⟨HH, HP⟩
      iapply (h.into_cofix r' g').1 $$ [H' HH] HP
      iapply H' $$ HH
    · iintro H' HH
      iapply (h.into_cofix r' g').2
      iintro %a HP
      iapply H' $$ %a [HH HP]
      iframe

/-- A universal quantifier adds its variable. -/
instance intoCofix_forall {X : Sort _} {Q : X → iProp B GF}
    {P : X → Conf B GF Expr Val → iProp B GF}
    {W : X → (Conf B GF Expr Val → iProp B GF) → (Conf B GF Expr Val → iProp B GF) → iProp B GF}
    [h : ∀ x, IntoCofix (Q x) β d J r g (P x) (W x)] :
    IntoCofix iprop(∀ x, Q x) β d J r g (fun a => iprop(∃ x, P x a))
      (fun r' g' => iprop(∀ x, W x r' g')) where
  into_cofix_self := forall_congr fun x => (h x).into_cofix_self
  into_cofix r' g' := by
    constructor
    · iintro H %a ⟨%x, HP⟩
      iapply ((h x).into_cofix r' g').1 $$ [H] HP
      iapply H
    · iintro H %x
      iapply ((h x).into_cofix r' g').2
      iintro %a HP
      iapply H $$ %a
      iexists x
      iexact HP

/-- Coinduction in the form of Löb induction: an intuitionistic context `Δ` proves the telescope
`Q` if, at every guarded hypothesis `g'` that contains `g`, it proves the telescope at `r g'`
from the coinduction hypothesis, the telescope at `g' g'`. -/
theorem tac_gwp_cofix {Q Δ : iProp B GF} [h : IntoCofix Q β d J r g P W]
    (hΔ : Δ ⊢ □ Δ)
    (hstep : ∀ g' : Conf B GF Expr Val → iProp B GF, (∀ a, g a ⊢ g' a) →
      Δ ⊢ □ W g' g' -∗ W r g') :
    Δ ⊢ Q := by
  have hcofix : ∀ a, iprop(□ Δ ∗ P a) ⊢ gwpConf β d J r g a := fun a =>
    gwp_cofix (l := fun a => iprop(□ Δ ∗ P a)) (E := a.1) (e := a.2.1) (Φ := a.2.2)
      (fun g' hg hl a => by
        have hIH : iprop(□ Δ) ⊢ iprop(□ W g' g') := by
          refine intuitionistically_intro_intuitionistically ?_
          refine Entails.trans ?_ (h.into_cofix g' g').2
          iintro #HΔ %a HP
          iapply gwp_base
          iapply hl a
          iframe HΔ HP
        have hW : iprop(□ Δ) ⊢ W r g' := by
          iintro #HΔ
          iapply (hstep g' hg)
          · iexact HΔ
          · iapply hIH
            iexact HΔ
        iintro ⟨#HΔ, HP⟩
        iapply (h.into_cofix r g').1 $$ [] HP
        iapply hW
        iexact HΔ)
  refine hΔ.trans (Entails.trans ?_ h.into_cofix_self.2)
  refine Entails.trans ?_ (h.into_cofix r g).2
  iintro #HΔ %a HP
  iapply hcofix a
  iframe HΔ HP

/-! ## The tactic -/

public meta section
open Lean Elab Tactic Meta Qq Iris.ProofMode

/-- The proposition `P` with the binder names of its universal quantifiers, outside in and under
its wands, those of `Q`, a proposition of the same shape: the telescope that `IntoCofix` builds,
whose quantifiers are named after the binders of its instances, with the names of the goal. -/
partial def renameBinders (Q P : Lean.Expr) : Lean.Expr :=
  let Q := Q.consumeMData.headBeta
  let P := P.consumeMData.headBeta
  if Q.isAppOfArity ``BIBase.forall 4 && P.isAppOfArity ``BIBase.forall 4 then
    match Q.appArg!, P.appArg! with
    | .lam n _ bQ _, .lam _ t bP bi => mkApp P.appFn! (.lam n t (renameBinders bQ bP) bi)
    | _, _ => P
  else if Q.isAppOfArity ``BIBase.wand 4 && P.isAppOfArity ``BIBase.wand 4 then
    mkApp P.appFn! (renameBinders Q.appArg! P.appArg!)
  else P

/-- The proof of `Δ ⊢ Q` for an intuitionistic `Δ` (`hΔ`) and a telescope `Q` (`IntoCofix`,
`tac_gwp_cofix`), from `intro` at the goal of its premise: at a new guarded hypothesis `g'`, the
wand from the coinduction hypothesis, the telescope at `g' g'`, to the telescope at `r g'`, both
with the names of the quantifiers of `Q` (`renameBinders`). -/
def wpCofixStep {B : Q(Type)} {iB : Q(UCMRA $B)} {GF : Q(Type 1 → Type 1)}
    {iGF : Q(∀ X, UCMRA ($GF X))} (Δ Q : Q(iProp $B $GF)) (hΔ : Q($Δ ⊢ □ $Δ))
    (intro : (goal : Q(iProp $B $GF)) → ProofModeM Q($Δ ⊢ $goal)) : ProofModeM Q($Δ ⊢ $Q) := do
  let uE ← mkFreshLevelMVar
  let uS ← mkFreshLevelMVar
  let uO ← mkFreshLevelMVar
  let uV ← mkFreshLevelMVar
  let Ex : Q(Type uE) ← mkFreshExprMVarQ q(Type uE)
  let St : Q(Type uS) ← mkFreshExprMVarQ q(Type uS)
  let Ob : Q(Type uO) ← mkFreshExprMVarQ q(Type uO)
  let Vl : Q(Type uV) ← mkFreshExprMVarQ q(Type uV)
  let Λ ← mkFreshExprMVarQ q(Language $Ex $St $Ob $Vl)
  let PG ← mkFreshExprMVarQ q(ProgramG $B $GF $St $Vl)
  let U ← mkFreshExprMVarQ q(Type 1 → Type 1)
  let IU ← mkFreshExprMVarQ q(InvIn $GF $U)
  let β ← mkFreshExprMVarQ q(Bound Ordinal.{0})
  let d ← mkFreshExprMVarQ q(Label Ordinal.{0} $B $GF $U → iProp $B $GF)
  let J ← mkFreshExprMVarQ q(CallSpec $B $GF $Ex $Vl)
  let r : Q(Conf $B $GF $Ex $Vl → iProp $B $GF) ←
    mkFreshExprMVarQ q(Conf $B $GF $Ex $Vl → iProp $B $GF)
  let g : Q(Conf $B $GF $Ex $Vl → iProp $B $GF) ←
    mkFreshExprMVarQ q(Conf $B $GF $Ex $Vl → iProp $B $GF)
  let P : Q(Conf $B $GF $Ex $Vl → iProp $B $GF) ←
    mkFreshExprMVarQ q(Conf $B $GF $Ex $Vl → iProp $B $GF)
  let W : Q((Conf $B $GF $Ex $Vl → iProp $B $GF) → (Conf $B $GF $Ex $Vl → iProp $B $GF) →
      iProp $B $GF) ← mkFreshExprMVarQ
    q((Conf $B $GF $Ex $Vl → iProp $B $GF) → (Conf $B $GF $Ex $Vl → iProp $B $GF) → iProp $B $GF)
  let T : Q(Prop) := q(@IntoCofix $B $iB $GF $iGF $U $IU $Ex $St $Ob $Vl $Λ $PG $Q $β $d $J $r $g
    $P $W)
  let some inst ← synthInstance? T
    | throwIPMError "{Q} is not a telescope of universal quantifiers and wands that ends in a \
        weakest precondition whose hypotheses are those of every configuration"
  let inst : Q($T) := inst
  let gName := (← getLCtx).getUnusedName `g'
  let hgName := (← getLCtx).getUnusedName `hg
  let hstep : Q(∀ g' : Conf $B $GF $Ex $Vl → iProp $B $GF, (∀ a, $g a ⊢ g' a) →
      $Δ ⊢ □ $W g' g' -∗ $W $r g') ←
    withLocalDeclDQ gName q(Conf $B $GF $Ex $Vl → iProp $B $GF) fun g' =>
      withLocalDeclDQ hgName q(∀ a, $g a ⊢ $g' a) fun hg => do
        let hyp : Q(iProp $B $GF) := renameBinders Q (← instantiateMVars q($W $g' $g'))
        let concl : Q(iProp $B $GF) := renameBinders Q (← instantiateMVars q($W $r $g'))
        let goal : Q(iProp $B $GF) := q(iprop(□ $hyp -∗ $concl))
        let pf ← intro goal
        return ← mkLambdaFVars #[g', hg] pf
  return q(tac_gwp_cofix (h := $inst) $hΔ $hstep)

/-- The core of `wp_cofix`: a copy of Iris-Lean's `iLoebCore` (`Iris/ProofMode/Tactics/Loeb.lean`,
private), with `wpCofixStep` in the place of Löb's rule. -/
def wpCofixCore {u : Level} {prop : Q(Type u)} {bi : Q(BI $prop)} {e : Q($prop)}
    (hyps : Hyps bi e) (goal : Q($prop)) (targets : List SelTarget)
    (IH : TSyntax ``binderIdent) : ProofModeM Q($e ⊢ $goal) :=
  iRevertIntro hyps goal targets fun {prop bi Δ} hyps Q k => do
    let notIProp : ProofModeM Q($Δ ⊢ $Q) :=
      throwIPMError "the propositions of {Q} are not those of the program logic"
    let .defEq _ ← isLevelDefEqQ u 1 | notIProp
    let ~q(@iProp $B $iB $GF $iGF) := prop | notIProp
    let ~q(Pred.instBI) := bi | notIProp
    let some hΔ := hyps.buildIntuitionisticProof
      | throwIPMError "the context is not intuitionistic"
    wpCofixStep (iB := iB) (iGF := iGF) Δ Q hΔ fun goal =>
      iIntroCore hyps goal [(IH, .intro ⟨IH, .intuitionistic ⟨IH, .one IH⟩⟩)] (k · · addBIGoal)

/-- Coinduction of the weakest precondition in the place of Iris's Löb induction (`iloeb`): the
spatial context and the hypotheses of `generalizing` are reverted, then introduced again at a new
guarded hypothesis `g'`, with the coinduction hypothesis `IH`, the reverted goal at the hypotheses
`g' g'`, intuitionistic, its variables under the names of the reverted ones; the goal is the
reverted goal at `r g'`. A step of the program makes the hypothesis usable: `iapply IH` at a goal
at the hypotheses `g' g'`. `generalizing!` also reverts the hypotheses that depend on those given.
Iris-Lean's `iloeb` gives the hypothesis `▷ Q`. -/
syntax (name := wpCofix) "wp_cofix" " as " binderIdent (generalizingSelPats)? : tactic

-- A copy of the elaborator of Iris-Lean's `iloeb` (`Iris/ProofMode/Tactics/Loeb.lean`), whose
-- core `iLoebCore` is private, with `wpCofixCore` in its place.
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

end

end NoStepIndex

end
