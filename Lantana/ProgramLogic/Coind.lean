/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ProgramLogic.WeakestPre

/-! # Loops by coinduction: the tactic `lwp_coind`

`IntoLwpCoind P r g Q F I s i E e Φ` reads `P = ∀ x, H₁ -∗ … -∗ lWP⟨r, g⟩ e @ s; i; E {{ Φ }}` as
a family `I` over `F`, `Q r' g'` being `P` at `⟨r', g'⟩`; `tac_lwp_coind` is `lwp_coind_le` read
through it, and the tactic `lwp_coind as IH generalizing …` applies it to the goal with the
spatial context and the generalized variables reverted.
-/

@[expose] public noncomputable section

namespace Lantana

open Iris Iris.BI Iris.ProofMode

universe v w

/-- `P` is `∀ x, H₁ -∗ … -∗ lWP⟨r, g⟩ e @ s; i; E {{ Φ }}`, read as the family `I` over `F` at the
thread `i` and the mask `E`; `Q r' g'` is `P` at the hypotheses `⟨r', g'⟩`. -/
class IntoLwpCoind {PROP Expr Val A B H : Type _} [BI PROP] [Lwp PROP Expr Val A B H] (P : PROP)
    (r g : outParam H) (Q : outParam (H → H → PROP)) (F : outParam (Type w))
    (I : outParam (F → PROP)) (s : outParam A) (i : outParam B) (E : outParam CoPset)
    (e : outParam (F → Expr)) (Φ : outParam (F → Val → PROP)) : Prop where
  into_coind : P ⊣⊢ Q r g
  family_iff (r' g' : H) : Q r' g' ⊣⊢ ∀ x, I x -∗ lWP⟨r', g'⟩ (e x) @ s; i; E {{ Φ x }}

section Instances

variable {PROP Expr Val A B H : Type _} [BI PROP] [Lwp PROP Expr Val A B H] {r g : H} {s : A}
  {i : B} {E : CoPset}

/-- A judgment is the family over `Unit`. -/
instance intoLwpCoind_lwp {e : Expr} {Φ : Val → PROP} :
    IntoLwpCoind (lWP⟨r, g⟩ e @ s; i; E {{ Φ }}) r g (fun r g => lWP⟨r, g⟩ e @ s; i; E {{ Φ }})
      Unit (fun _ => emp) s i E (fun _ => e) (fun _ => Φ) where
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
    {e : F → Expr} {Φ : F → Val → PROP} [h : IntoLwpCoind P r g Q F I s i E e Φ] :
    IntoLwpCoind iprop(R -∗ P) r g (fun r g => iprop(R -∗ Q r g)) F (fun x => iprop(R ∗ I x))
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
    [h : ∀ a, IntoLwpCoind (P a) r g (Q a) (F a) (I a) s i E (e a) (Φ a)] :
    IntoLwpCoind (BIBase.forall P) r g (fun r g => iprop(∀ a, Q a r g)) ((a : α) × F a)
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

variable {Expr State Event Val Ectx : Type} {GF : WorldSig}
variable [Language Expr State Event Val] [EvContext Expr Ectx] {Idx : Type} [InvGS GF]
  [InvDomain GF]
  [ModelGS Idx GF] [Fairness.Assumptions Idx Expr State]
variable [Crash Expr State Event Val] [LantanaGS Expr State Event Val GF]
  [TemporalInterp Expr State Event GF]

/-- `P` holds at `⟨r, g⟩` if it holds at `⟨r, g'⟩` for every `g' ≥ g` at which it holds at
`⟨g', g'⟩`. -/
theorem tac_lwp_coind {P : IProp GF} {r g : lwp.Hyp Expr Val GF}
    {Q : lwp.Hyp Expr Val GF → lwp.Hyp Expr Val GF → IProp GF} {F : Type w} {I : F → IProp GF}
    {s : Stuckness} {i : ThreadId} {E : CoPset} {e : F → Expr} {Φ : F → Val → IProp GF}
    [h : IntoLwpCoind P r g Q F I s i E e Φ] :
    □ (∀ g', ⌜g ≤ g'⌝ -∗ □ Q g' g' -∗ Q r g') ⊢ P := by
  refine Entails.trans ?_ h.into_coind.2
  refine Entails.trans ?_ (h.family_iff r g).2
  refine Entails.trans ?_ lwp_coind_le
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

open NoStepIndex in
/-- `lwp_coind_le` over a family with its threads and masks. -/
theorem lwp_coind_gen_le {A : Type _} {I : A → IProp GF} {s : Stuckness} {i : A → ThreadId}
    {E : A → CoPset} {e : A → Expr} {Φ : A → Val → IProp GF} {r g : lwp.Hyp Expr Val GF} :
    □ (∀ g' : lwp.Hyp Expr Val GF, ⌜g ≤ g'⌝ -∗
        □ (∀ x, I x -∗ g' (i x, E x, e x, Φ x)) -∗
        ∀ x, I x -∗ lWP⟨r, g'⟩ (e x) @ s; (i x); (E x) {{ Φ x }}) ⊢
      ∀ x, I x -∗ lWP⟨r, g⟩ (e x) @ s; (i x); (E x) {{ Φ x }} := by
  suffices h : ∀ P : IProp GF, (P ⊢ ∀ g' : lwp.Hyp Expr Val GF, ⌜g ≤ g'⌝ -∗
      □ (∀ x, I x -∗ g' (i x, E x, e x, Φ x)) -∗
        ∀ x, I x -∗ lWP⟨r, g'⟩ (e x) @ s; (i x); (E x) {{ Φ x }}) →
      □ P ⊢ ∀ x, I x -∗ lWP⟨r, g⟩ (e x) @ s; (i x); (E x) {{ Φ x }} from h _ .rfl
  intro P hP
  have key := Lattice.gpaco_cofix (F := lwp.Internal.pre' s) (clo := lwp.clo) (r := r) (g := g)
    (l := fun a => iprop(∃ y, ⌜a = (i y, E y, e y, Φ y)⌝ ∗ □ P ∗ I y))
    (lwp.Internal.pre'_mono s) lwp.clo_monotone
    fun g' hg hl => Lattice.pi_le_iff_entails.2 fun a => by
      change _ ⊢ lWP⟨r, g'⟩ a.2.2.1 @ s; a.1; a.2.1 {{ a.2.2.2 }}
      iintro ⟨%y, %ha, #HP, HI⟩
      subst ha
      iapply hP $$ HP %g' [] [] %y HI
      · ipureintro
        exact hg
      · iintro !> %z HI
        iapply (Lattice.pi_le_iff_entails.1 hl (i z, E z, e z, Φ z))
        iexists z
        isplitr
        · ipureintro
          rfl
        isplitl []
        · iexact HP
        · iexact HI
  have key' : ∀ x, _ ⊢ lWP⟨r, g⟩ (e x) @ s; (i x); (E x) {{ Φ x }} := fun x =>
    Lattice.pi_le_iff_entails.1 key (i x, E x, e x, Φ x)
  iintro #HP %x HI
  iapply key'
  iexists x
  isplitr
  · ipureintro
    rfl
  isplitl []
  · iexact HP
  · iexact HI

end Lemma

/-! ## The tactic -/

section Tactic

open Lean Elab Tactic Meta Qq

/-- The judgment at the head of `P`, under `∀` and `-∗`. -/
meta partial def lwpHead? (P : Expr) : Option Expr :=
  if P.isAppOfArity ``Lwp.lwp 14 then some P
  else if P.isAppOfArity ``BIBase.wand 4 then lwpHead? P.appArg!
  else if P.isAppOfArity ``BIBase.forall 4 then
    match P.appArg! with
    | .lam _ _ b _ => lwpHead? b
    | _ => none
  else none

/-- `P` with the hypotheses of the judgment at its head replaced by `r` and `g` (closed). -/
meta partial def replaceLwpHyps (P r g : Expr) : Option Expr :=
  if P.isAppOfArity ``Lwp.lwp 14 then
    let args := P.getAppArgs
    some (mkAppN P.getAppFn (args.extract 0 7 ++ #[r, g] ++ args.extract 9 14))
  else if P.isAppOfArity ``BIBase.wand 4 then
    (replaceLwpHyps P.appArg! r g).map (mkApp P.appFn! ·)
  else if P.isAppOfArity ``BIBase.forall 4 then
    match P.appArg! with
    | .lam n t b bi => (replaceLwpHyps b r g).map fun b => mkApp P.appFn! (.lam n t b bi)
    | _ => none
  else none

/-- `tac_lwp_coind` on the reverted goal `P` in the intuitionistic context `hyps`: introduces the
fresh hypothesis by `gPat`, its order by `hgPat`, the curried hypothesis as `IH`, and then the
reverted context by `k`. -/
meta def iLwpCoindCore {u : Level} {prop : Q(Type u)} {bi : Q(BI $prop)} {e : Q($prop)}
    (hyps : Hyps bi e) (P : Q($prop)) (gPat hgPat : TSyntax `rcasesPat)
    (IH : TSyntax ``binderIdent) (k : ProofModeContinuationRevert) :
    ProofModeM Q($e ⊢ $P) := do
  let P' ← instantiateMVars P
  let some w := lwpHead? P' | throwIPMError "the goal is not a judgment:{indentExpr P'}"
  let lem ← mkConstWithFreshMVarLevels ``tac_lwp_coind
  let (args, binfos, ty) ← forallMetaTelescope (← inferType lem)
  let hTy ← inferType args.back!
  let hypTy ← inferType (w.getArg! 7)
  let Q ← withLocalDeclD `r hypTy fun r => withLocalDeclD `g hypTy fun g => do
    let some b := replaceLwpHyps P' r g | throwIPMError "the goal is not a judgment:{indentExpr P'}"
    mkLambdaFVars #[r, g] b
  unless ← isDefEq (hTy.getArg! 7) (w.getArg! 6) <&&> isDefEq (hTy.getArg! 8) P' <&&>
      isDefEq (hTy.getArg! 11) Q do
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
`lWP⟨r, g₀⟩ e @ s; i; E {{ Φ }}`, as `iloeb` did by Löb induction:
```
iintro HT HK HG Hr
lwp_coind as IH generalizing %r   -- the goal is lWP⟨r₀, g⟩ e …, for a fresh g
…                                 -- after a step, lWP⟨g, g⟩ e' …
iapply IH $$ %r' HT HK HG Hr      -- IH : ∀ r, HT -∗ HK -∗ HG -∗ Hr -∗ lWP⟨g, g⟩ e …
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
      unless (← instantiateMVars goal).isAppOfArity ``Lwp.lwp 14 do
        throwIPMError "the goal is not a judgment `lWP⟨r, g⟩ e`:{indentExpr goal}"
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
