/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ProgramLogic.WeakestPre

/-! # Loops by coinduction: the tactic `lwp_coind`

`IntoLwpCoind P J r g Q F I s i E e Φ` reads
`P = ∀ x, H₁ -∗ … -∗ lWP[J]⟨r, g⟩ e @ s; i; E {{ Φ }}` as a family `I` over `F`, `Q r' g'` being
`P` at `⟨r', g'⟩`; `tac_lwp_coind` is `lwp_coind` read through it, and the tactic
`lwp_coind as IH generalizing …` applies it to the goal with the spatial context and the
generalized variables reverted. The specification `J` is any, the empty one included.
-/

@[expose] public noncomputable section

namespace Lantana

open Iris Iris.BI Iris.ProofMode

universe v w

/-- `P` is `∀ x, H₁ -∗ … -∗ lWP[J]⟨r, g⟩ e @ s; i; E {{ Φ }}`, read as the family `I` over `F` at
the thread `i` and the mask `E`; `Q r' g'` is `P` at the hypotheses `⟨r', g'⟩`. -/
class IntoLwpCoind {PROP Expr Val A B H S : Type _} [BI PROP] [Lwp PROP Expr Val A B H S]
    (P : PROP) (J : outParam S) (r g : outParam H) (Q : outParam (H → H → PROP))
    (F : outParam (Type w)) (I : outParam (F → PROP)) (s : outParam A) (i : outParam B)
    (E : outParam CoPset) (e : outParam (F → Expr)) (Φ : outParam (F → Val → PROP)) : Prop where
  into_coind : P ⊣⊢ Q r g
  family_iff (r' g' : H) : Q r' g' ⊣⊢ ∀ x, I x -∗ lWP[J]⟨r', g'⟩ (e x) @ s; i; E {{ Φ x }}

/-- The position of the instance of `Lwp` among the arguments of `IntoLwpCoind`. -/
meta def IntoLwpCoind.lwpInstArg : Nat := 8

/-- The position of the proposition `P` among the arguments of `IntoLwpCoind`. -/
meta def IntoLwpCoind.propArg : Nat := 9

/-- The position of `Q`, `P` at other hypotheses, among the arguments of `IntoLwpCoind`. -/
meta def IntoLwpCoind.atHypsArg : Nat := 13

section Instances

variable {PROP Expr Val A B H S : Type _} [BI PROP] [Lwp PROP Expr Val A B H S] {J : S}
  {r g : H} {s : A} {i : B} {E : CoPset}

/-- A judgment is the family over `Unit`. -/
instance intoLwpCoind_lwp {e : Expr} {Φ : Val → PROP} :
    IntoLwpCoind (lWP[J]⟨r, g⟩ e @ s; i; E {{ Φ }}) J r g
      (fun r g => lWP[J]⟨r, g⟩ e @ s; i; E {{ Φ }}) Unit (fun _ => emp) s i E (fun _ => e)
      (fun _ => Φ) where
  into_coind := .rfl
  family_iff _ _ := by
    constructor
    · iintro H %_ -
      iexact H
    · iintro H
      iapply H $$ %()
      iempintro

/-- A premise joins the invariant of the family. -/
instance intoLwpCoind_wand {P R : PROP} {Q : H → H → PROP} {F : Type w} {I : F → PROP}
    {e : F → Expr} {Φ : F → Val → PROP} [h : IntoLwpCoind P J r g Q F I s i E e Φ] :
    IntoLwpCoind iprop(R -∗ P) J r g (fun r g => iprop(R -∗ Q r g)) F (fun x => iprop(R ∗ I x))
      s i E e Φ where
  into_coind := ⟨wand_mono_right h.into_coind.1, wand_mono_right h.into_coind.2⟩
  family_iff r' g' := by
    constructor
    · iintro H %x ⟨HR, HI⟩
      ihave H := H $$ HR
      iapply (h.family_iff r' g').1 $$ H %x HI
    · iintro H HR
      iapply (h.family_iff r' g').2
      iintro %x HI
      iapply H $$ %x [HR HI]
      iframe

/-- A bound variable joins the index of the family. -/
instance intoLwpCoind_forall {α : Type v} {P : α → PROP} {Q : α → H → H → PROP}
    {F : α → Type w} {I : ∀ a, F a → PROP} {e : ∀ a, F a → Expr} {Φ : ∀ a, F a → Val → PROP}
    [h : ∀ a, IntoLwpCoind (P a) J r g (Q a) (F a) (I a) s i E (e a) (Φ a)] :
    IntoLwpCoind (BIBase.forall P) J r g (fun r g => iprop(∀ a, Q a r g)) ((a : α) × F a)
      (fun x => I x.1 x.2) s i E (fun x => e x.1 x.2) (fun x => Φ x.1 x.2) where
  into_coind := ⟨forall_mono fun a => (h a).into_coind.1, forall_mono fun a => (h a).into_coind.2⟩
  family_iff r' g' := by
    constructor
    · iintro H %⟨a, x⟩ HI
      ihave H := H $$ %a
      iapply ((h a).family_iff r' g').1 $$ H %x HI
    · iintro H %a
      iapply ((h a).family_iff r' g').2
      iintro %x HI
      iapply H $$ %⟨a, x⟩ HI

end Instances

section Lemma

open Iris.ProgramLogic (Language EvContext)

variable {Expr State Event Val Ectx : Type} {PROP : Type _} {G : GSig} {Nm K : Type _}
  [LogicG PROP G Nm K] {Lv : Type _}
variable [Language Expr State Event Val] [EvContext Expr Ectx] {Idx : Type} [DecGS PROP K]
  [ModelGS_gen Idx G] [Fairness.Assumptions Idx Expr State]
variable [Crash Expr State Event Val] [LantanaGS_gen Expr State Event Val Lv PROP]
  [TemporalInterp_gen Expr State Event PROP]

/-- `P` holds at `⟨r, g⟩` if it holds at `⟨r, g'⟩` for every `g' ≥ g` at which it holds at
`⟨g', g'⟩`. -/
theorem tac_lwp_coind {P : PROP} {J : lwp.CallSpec_gen Expr Val PROP}
    {r g : lwp.Hyp_gen Expr Val PROP}
    {Q : lwp.Hyp_gen Expr Val PROP → lwp.Hyp_gen Expr Val PROP → PROP} {F : Type w} {I : F → PROP}
    {s : Stuckness} {i : ThreadId} {E : CoPset} {e : F → Expr} {Φ : F → Val → PROP}
    [h : IntoLwpCoind P J r g Q F I s i E e Φ] :
    □ (∀ g', ⌜g ≤ g'⌝ -∗ □ Q g' g' -∗ Q r g') ⊢ P := by
  refine Entails.trans ?_ h.into_coind.2
  refine Entails.trans ?_ (h.family_iff r g).2
  refine Entails.trans ?_ lwp_coind
  iintro #H !> %g' %hg #IH
  iapply (h.family_iff r g').1
  iapply H $$ %g' [] []
  · ipureintro
    exact hg
  · iintro !>
    iapply (h.family_iff g' g').2
    iintro %x HI
    iapply lwp_base
    iapply IH $$ %x HI

end Lemma

/-! ## The tactic -/

section Tactic

open Lean Elab Tactic Meta Qq

/-- The judgment at the head of `P`, under `∀` and `-∗`. -/
meta partial def lwpHead? (P : Expr) : Option Expr :=
  if P.isAppOfArity ``Lwp.lwp Lwp.arity then some P
  else if P.isAppOfArity ``BIBase.wand 4 then lwpHead? P.appArg!
  else if P.isAppOfArity ``BIBase.forall 4 then
    match P.appArg! with
    | .lam _ _ b _ => lwpHead? b
    | _ => none
  else none

/-- `P` with the hypotheses of the judgment at its head replaced by `r` and `g` (closed). -/
meta partial def replaceLwpHyps (P r g : Expr) : Option Expr :=
  if P.isAppOfArity ``Lwp.lwp Lwp.arity then
    some (mkAppN P.getAppFn ((P.getAppArgs.set! Lwp.nowArg r).set! Lwp.laterArg g))
  else if P.isAppOfArity ``BIBase.wand 4 then
    (replaceLwpHyps P.appArg! r g).map (mkApp P.appFn! ·)
  else if P.isAppOfArity ``BIBase.forall 4 then
    match P.appArg! with
    | .lam n t b bi => (replaceLwpHyps b r g).map fun b => mkApp P.appFn! (.lam n t b bi)
    | _ => none
  else none

/-- `tac_lwp_coind` on the reverted goal `P` in the intuitionistic context `hyps`: introduces the
fresh hypothesis and its order by the two patterns, the curried hypothesis as `IH`, and then the
reverted context by `k`. -/
meta def iLwpCoindCore {u : Lean.Level} {prop : Q(Type u)} {bi : Q(BI $prop)} {e : Q($prop)}
    (hyps : Hyps bi e) (P : Q($prop)) (gPat hgPat : TSyntax `rcasesPat)
    (IH : TSyntax ``binderIdent) (k : ProofModeContinuationRevert) :
    ProofModeM Q($e ⊢ $P) := do
  let P' ← instantiateMVars P
  let some w := lwpHead? P' | throwIPMError "the goal is not a judgment:{indentExpr P'}"
  let lem ← mkConstWithFreshMVarLevels ``tac_lwp_coind
  let (args, binfos, ty) ← forallMetaTelescope (← inferType lem)
  let hTy ← inferType args.back!
  let hypTy ← inferType (w.getArg! Lwp.nowArg)
  let Q ← withLocalDeclD `r hypTy fun r => withLocalDeclD `g hypTy fun g => do
    let some b := replaceLwpHyps P' r g | throwIPMError "the goal is not a judgment:{indentExpr P'}"
    mkLambdaFVars #[r, g] b
  unless ← isDefEq (hTy.getArg! IntoLwpCoind.lwpInstArg) (w.getArg! Lwp.instArg) <&&>
      isDefEq (hTy.getArg! IntoLwpCoind.propArg) P' <&&>
      isDefEq (hTy.getArg! IntoLwpCoind.atHypsArg) Q do
    throwIPMError "the goal is not the judgment `lWP` of a language:{indentExpr P'}"
  let some inst ← synthInstance? (← instantiateMVars hTy)
    | throwIPMError "the goal is not a family at a fixed thread and mask:{indentExpr P'}"
  args.back!.mvarId!.assign inst
  for a in args, b in binfos do
    if b.isInstImplicit && !(← a.mvarId!.isAssigned) then
      a.mvarId!.assign (← synthInstance (← inferType a))
  let some (_, _, lhs, _) := parseEntails? (← instantiateMVars ty)
    | throwIPMError "unexpected statement of tac_lwp_coind"
  have lhs : Q($prop) := lhs
  let pats := [(gPat.raw, .intro ⟨gPat, .pure gPat⟩), (hgPat.raw, .intro ⟨hgPat, .pure hgPat⟩),
    (IH.raw, .intro ⟨IH, .intuitionistic ⟨IH, .one IH⟩⟩)]
  let pf : Q($e ⊢ $lhs) ← iModIntroCore hyps lhs (← `(_)) fun hyps goal =>
    iIntroCore hyps goal pats (k · · addBIGoal)
  have lem : Q($lhs ⊢ $P) := mkAppN lem args
  return q($(pf).trans $lem)

/-- `lwp_coind as IH generalizing %x %y` proves a loop by coinduction on a goal
`lWP[J]⟨r, g₀⟩ e @ s; i; E {{ Φ }}`, at any call specification `J` (the empty one included):
```
iintro HT HK HG Hr
lwp_coind as IH generalizing %r   -- the goal is lWP[J]⟨r₀, g⟩ e …, for a fresh g
…                                 -- after a step, lWP[J]⟨g, g⟩ e' …
iapply IH $$ %r' HT HK HG Hr      -- IH : ∀ r, HT -∗ HK -∗ HG -∗ Hr -∗ lWP[J]⟨g, g⟩ e …
```
The spatial context and the generalized variables (`generalizing!` adds the hypotheses that
depend on them) form the family, at the fixed thread and mask; afterwards the contexts are as
before. `with g hg` names the fresh hypothesis and keeps `hg : g₀ ≤ g`, with which
`lwp_hyp_mono hg hg` restates a judgment at `⟨g₀, g₀⟩` at `⟨g, g⟩` in a nested loop. -/
syntax (name := lwpCoind) "lwp_coind" " as " binderIdent (generalizingSelPats)?
  (" with " ident (ppSpace colGt ident)?)? : tactic

elab_rules : tactic
  | `(tactic| lwp_coind as $IH:binderIdent $[$gen:generalizingSelPats]? $[with $g $[$hg]?]?) => do
    let gPat ← match g with
      | some g => `(rcasesPat| $g:ident)
      | none => `(rcasesPat| $(mkIdent `g):ident)
    let hgPat ← match hg.join with
      | some hg => `(rcasesPat| $hg:ident)
      | none => `(rcasesPat| -)
    ProofModeM.runTactic `lwp_coind fun mvid { hyps, goal, .. } => do
      unless (← instantiateMVars goal).isAppOfArity ``Lwp.lwp Lwp.arity do
        throwIPMError "the goal is not a judgment `lWP[J]⟨r, g⟩ e`:{indentExpr goal}"
      let targets ← match gen with
        | none => SelPat.resolve hyps [.spatial] .topToBottom
        | some gen => match gen with
          | `(generalizingSelPats| generalizing $hs:selPat*) => do
            let targets ← SelPat.resolve hyps ((← liftMacroM <| SelPat.parse hs) ++ [.spatial])
              .topToBottom
            checkDependentHyps hyps targets none hs
              (fun pats => `(tactic| lwp_coind as $IH generalizing $pats* $[with $g $[$hg]?]?))
              (fun pats => `(tactic| lwp_coind as $IH generalizing! $pats* $[with $g $[$hg]?]?))
            pure targets
          | `(generalizingSelPats| generalizing! $hs:selPat*) => do
            let targets ← SelPat.resolve hyps ((← liftMacroM <| SelPat.parse hs) ++ [.spatial])
              .topToBottom
            let ⟨_, missing, pures⟩ ← getDependentHyps hyps targets none false
            pure (getCompleteSelTargets targets missing pures)
          | _ => throwUnsupportedSyntax
      mvid.assign (← iRevertIntro hyps goal targets fun hyps goal k =>
        iLwpCoindCore hyps goal gPat hgPat IH k)

end Tactic

end Lantana
