/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ProgramLogic.WeakestPre.WeakestPre
public import Iris.ProofMode

/-! # Coinduction in the proof mode

The coinduction of the weakest precondition (`glwp_cofix`) in the form of Iris's Löb induction
(`tac_glwp_cofix`), at a goal that is a telescope of universal quantifiers and wands ending in a
weakest precondition (`IntoCofix`), and its tactic, in the place of Iris-Lean's `iloeb`:

- `lwp_cofix as IH` reverts the spatial context and introduces it again with the coinduction
  hypothesis `IH`, intuitionistic, usable after a step as Iris's `▷ Q` is;
- `lwp_cofix as IH generalizing H₁ …` also reverts `H₁ …`;
- `lwp_cofix as IH generalizing! H₁ …` also reverts the hypotheses that depend on them;
- `… with g hg` names the new guarded hypothesis `g` and the fact `hg : ∀ a, g₀ a ⊢ g a` that it
  contains the one `g₀` of the goal (by default `g'` and `hg`).

## Main statements
`IntoCofix`, `tac_glwp_cofix`, the tactic `lwp_cofix` -/

@[expose] public section

namespace Lantana

open Iris Iris.BI NoStepIndex
open Iris.ProgramLogic (Language EvContext)
open Lantana.Model
open Ordinals (Ordinal)

variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)]

/-- `Q` is a telescope of universal quantifiers and wands that ends in the weakest precondition
`glwp β d J r g i E e Φ` of the language: `W r' g'` is the telescope at the hypotheses `r' g'`,
and `P a` the premises of the telescope at the configuration `a`. -/
class IntoCofix {U : outParam (Type 3 → Type 3)} [IU : InvIn GF U] {Idx : outParam Type}
    [MI : ModelIn Idx B] {Expr State Event Val Ectx : outParam Type}
    [Λ : Language Expr State Event Val] [EC : EvContext Expr Ectx]
    [TI : TraceIn Expr State Event B] [PG : LProgramG B GF Expr State Event Val]
    [CR : Crash Expr State Event Val] [FA : Fairness.Assumptions Idx Expr State]
    (Q : iProp B GF) (β : outParam (Bound Ordinal.{2}))
    (d : outParam (Label Ordinal.{2} B GF U → iProp B GF))
    (J : outParam (LCallSpec B GF Expr Val)) (r g : outParam (LConf B GF Expr Val → iProp B GF))
    (P : outParam (LConf B GF Expr Val → iProp B GF))
    (W : outParam ((LConf B GF Expr Val → iProp B GF) → (LConf B GF Expr Val → iProp B GF) →
      iProp B GF)) : Prop where
  /-- `Q` is the telescope at its hypotheses. -/
  into_cofix_self : Q ⊣⊢ W r g
  /-- The telescope at `r' g'` is the weakest precondition at `r' g'` of the configurations of its
  premises. -/
  into_cofix : ∀ r' g', W r' g' ⊣⊢
    ∀ a, P a -∗ @glwpConf B _ GF _ U IU Idx MI Expr State Event Val Ectx Λ EC TI PG CR FA β d J r'
      g' a

variable {U : Type 3 → Type 3} [InvIn GF U] {Idx : Type} [ModelIn Idx B]
variable {Expr State Event Val Ectx : Type} [Language Expr State Event Val]
  [EvContext Expr Ectx] [TraceIn Expr State Event B] [LProgramG B GF Expr State Event Val]
  [Crash Expr State Event Val] [Fairness.Assumptions Idx Expr State]
  {β : Bound Ordinal.{2}} {d : Label Ordinal.{2} B GF U → iProp B GF}
  {J : LCallSpec B GF Expr Val} {r g : LConf B GF Expr Val → iProp B GF}
  {P : LConf B GF Expr Val → iProp B GF}
  {W : (LConf B GF Expr Val → iProp B GF) → (LConf B GF Expr Val → iProp B GF) → iProp B GF}

/-- The weakest precondition is the telescope with no premise but its configuration. -/
instance intoCofix_glwp (i : ThreadId) (E : NSet Name) (e : Expr) (Φ : Val → iProp B GF) :
    IntoCofix (glwp (Ectx := Ectx) β d J r g i E e Φ) β d J r g
      (fun a => iprop(⌜a = (i, E, e, Φ)⌝)) (fun r' g' => glwp (Ectx := Ectx) β d J r' g' i E e Φ)
      where
  into_cofix_self := .rfl
  into_cofix r' g' := by
    constructor
    · iintro H %a %ha
      subst ha
      iexact H
    · iintro H
      iapply H $$ %(i, E, e, Φ)
      ipureintro
      rfl

/-- A wand adds its premise. -/
instance intoCofix_wand {H Q : iProp B GF} [h : IntoCofix (Ectx := Ectx) Q β d J r g P W] :
    IntoCofix (Ectx := Ectx) iprop(H -∗ Q) β d J r g (fun a => iprop(H ∗ P a))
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
    {P : X → LConf B GF Expr Val → iProp B GF}
    {W : X → (LConf B GF Expr Val → iProp B GF) → (LConf B GF Expr Val → iProp B GF) →
      iProp B GF}
    [h : ∀ x, IntoCofix (Ectx := Ectx) (Q x) β d J r g (P x) (W x)] :
    IntoCofix (Ectx := Ectx) iprop(∀ x, Q x) β d J r g (fun a => iprop(∃ x, P x a))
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
from the coinduction hypothesis, the telescope at `g' g'`, the hypotheses that a step leaves. -/
theorem tac_glwp_cofix {Q Δ : iProp B GF} [h : IntoCofix (Ectx := Ectx) Q β d J r g P W]
    (hΔ : Δ ⊢ □ Δ)
    (hstep : ∀ g' : LConf B GF Expr Val → iProp B GF, (∀ a, g a ⊢ g' a) →
      Δ ⊢ □ W g' g' -∗ W r g') :
    Δ ⊢ Q := by
  have hcofix : ∀ a, iprop(□ Δ ∗ P a) ⊢ glwpConf (Ectx := Ectx) β d J r g a := fun a =>
    glwp_cofix (l := fun a => iprop(□ Δ ∗ P a)) (i := a.1) (E := a.2.1) (e := a.2.2.1)
      (Φ := a.2.2.2) (fun g' hg hl a => by
        have hIH : iprop(□ Δ) ⊢ iprop(□ W g' g') := by
          refine intuitionistically_intro_intuitionistically ?_
          refine Entails.trans ?_ (h.into_cofix g' g').2
          iintro #HΔ %a HP
          iapply glwp_base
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

/-- `P` with the binder names of `Q`, a proposition of the same shape: the telescope that
`IntoCofix` builds, under the names of the goal. -/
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

/-- `□ H -∗ C` with the binder names of `Q` in `H` and `C`. -/
def renameStep (Q X : Lean.Expr) : Lean.Expr :=
  let X := X.consumeMData.headBeta
  if X.isAppOfArity ``BIBase.wand 4 then
    let H := X.appFn!.appArg!.consumeMData
    let H := if H.isAppOfArity ``intuitionistically 3 then
      mkApp H.appFn! (renameBinders Q H.appArg!) else H
    mkApp2 X.appFn!.appFn! H (renameBinders Q X.appArg!)
  else X

/-- The proof of `Δ ⊢ Q` by `tac_glwp_cofix`, from `intro` at the goal of its premise: the wand
from the coinduction hypothesis to the telescope at `r g'`, where the new guarded hypothesis and
the fact that it contains that of the goal are named `gName` and `hgName`. The arguments of the
lemma are found by unification and instance search, from its statement. -/
def lwpCofixStep (Δ Q hΔ : Lean.Expr) (gName hgName : Lean.Name)
    (intro : Lean.Expr → ProofModeM Lean.Expr) : ProofModeM Lean.Expr := do
  let lem ← mkConstWithFreshMVarLevels ``tac_glwp_cofix
  let (args, _, concl) ← forallMetaTelescope (← inferType lem)
  let some (_, _, Δ', Q') := parseEntails? concl
    | throwIPMError "unexpected statement of tac_glwp_cofix"
  unless ← isDefEq Q' Q <&&> isDefEq Δ' Δ do
    throwIPMError "the propositions of {Q} are not those of the program logic"
  let h := args[args.size - 3]!
  let some inst ← synthInstance? (← instantiateMVars (← inferType h))
    | throwIPMError "{Q} is not a telescope of universal quantifiers and wands that ends in a \
        weakest precondition whose hypotheses are those of every configuration"
  h.mvarId!.assign inst
  args[args.size - 2]!.mvarId!.assign hΔ
  let hstep := args.back!
  let .forallE _ gTy body _ ← instantiateMVars (← inferType hstep)
    | throwIPMError "unexpected statement of tac_glwp_cofix"
  let pf ← withLocalDeclD gName gTy fun g' => do
    let .forallE _ hgTy body _ := body.instantiate1 g'
      | throwIPMError "unexpected statement of tac_glwp_cofix"
    withLocalDeclD hgName hgTy fun hg => do
      let some (_, _, _, goal) := parseEntails? (body.instantiate1 hg)
        | throwIPMError "unexpected statement of tac_glwp_cofix"
      let goal := renameStep Q (← instantiateMVars goal)
      mkLambdaFVars #[g', hg] (← intro goal)
  hstep.mvarId!.assign pf
  instantiateMVars (mkAppN lem args)

/-- The core of `lwp_cofix`: a copy of Iris-Lean's `iLoebCore`, which is private, with
`lwpCofixStep` in the place of Löb's rule. -/
def lwpCofixCore {u : Level} {prop : Q(Type u)} {bi : Q(BI $prop)} {e : Q($prop)}
    (hyps : Hyps bi e) (goal : Q($prop)) (targets : List SelTarget)
    (IH : TSyntax ``binderIdent) (gName hgName : Option Lean.Name) : ProofModeM Q($e ⊢ $goal) :=
  iRevertIntro hyps goal targets fun {prop _bi Δ} hyps Q k => do
    let some hΔ := hyps.buildIntuitionisticProof
      | throwIPMError "the context is not intuitionistic"
    let gName := gName.getD ((← getLCtx).getUnusedName `g')
    let hgName := hgName.getD ((← getLCtx).getUnusedName `hg)
    lwpCofixStep Δ Q hΔ gName hgName fun goal => do
      let goal : Q($prop) := goal
      iIntroCore hyps goal [(IH, .intro ⟨IH, .intuitionistic ⟨IH, .one IH⟩⟩)] (k · · addBIGoal)

/-- Coinduction of the weakest precondition, in the place of Iris's `iloeb`: reverts the spatial
context and the hypotheses of `generalizing` (with `generalizing!`, also those that depend on them)
and introduces them again at a new guarded hypothesis `g'`, with `IH`, intuitionistic, the reverted
goal at the hypotheses `g' g'`, and `hg : ∀ a, g a ⊢ g' a` for the guarded hypothesis `g` of the
goal; `with g₁ hg₁` names them `g₁` and `hg₁`. After a step of the program, `iapply IH`. -/
syntax (name := lwpCofix) "lwp_cofix" " as " binderIdent (generalizingSelPats)?
  (" with " ident (ppSpace colGt ident)?)? : tactic

-- A copy of the elaborator of Iris-Lean's `iloeb`, with `lwpCofixCore` in the place of its core
-- and the names of `with`.
elab_rules : tactic
  | `(tactic| lwp_cofix as $IH:binderIdent $[$gen:generalizingSelPats]? $[with $g $[$hg]?]?) => do
    let gName := g.map (·.getId)
    let hgName := hg.join.map (·.getId)
    ProofModeM.runTactic `lwp_cofix fun mvar { hyps, goal, .. } => do
      let targets ← match gen with
        | none => SelPat.resolve hyps [.spatial] .topToBottom
        | some gen => match gen with
          | `(generalizingSelPats| generalizing $hs:selPat*) => do
            let pats ← liftMacroM <| SelPat.parse hs
            let targets ← SelPat.resolve hyps (pats ++ [.spatial]) .topToBottom
            checkDependentHyps hyps targets none hs
              (fun pats => `(tactic| lwp_cofix as $IH generalizing $pats* $[with $g $[$hg]?]?))
              (fun pats => `(tactic| lwp_cofix as $IH generalizing! $pats* $[with $g $[$hg]?]?))
            pure targets
          | `(generalizingSelPats| generalizing! $hs:selPat*) => do
            let pats ← liftMacroM <| SelPat.parse hs
            let targets ← SelPat.resolve hyps (pats ++ [.spatial]) .topToBottom
            let ⟨_, missingIrisHyps, allPureFVarsSorted⟩ ←
              getDependentHyps hyps targets none false
            pure <| getCompleteSelTargets targets missingIrisHyps allPureFVarsSorted
          | _ => throwUnsupportedSyntax
      mvar.assign (← lwpCofixCore hyps goal targets IH gName hgName)

end

end Lantana

end
