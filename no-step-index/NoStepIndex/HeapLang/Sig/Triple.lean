module

public import NoStepIndex.HeapLang.Sig.Printing
public import NoStepIndex.Model.Formula.ProofMode

/-! # The triple of a signature

Iris-Lean's Texan triple, read at a signature `S` (`HeapLang/Sig/Notation.lean`):
`{{ P }} e @ E {{ v, RET w; Q }}` is the specification of `e` that is usable at every knowledge
`G`, at all hypotheses `r g` of coinduction:
```
∀ {G : S.Know} {r g}, ⊢ ∀ Φ, P -∗ (∀ v, Q -∗ Φ w) -∗ S.gwpAt G r g E e Φ
```
so it holds inside a claim (at every `G`) and inside a loop (every `r g`). The form
`{{ P }} e @ G ; E {{ v, RET w; Q }}` names the knowledge, for a specification whose precondition
or postcondition is what a code means at it (`P G` under `[p.Means P]`), or that runs a claim of
`G`; it quantifies over `r g` alone. The total triple `[{ P }] e @ E [{ v, RET w; Q }]` is
`∀ {G}, ⊢ ∀ Φ, P -∗ (∀ v, Q -∗ Φ w) -∗ S.twpAt G E e Φ`. Unlike Iris's, the continuation has no
later: this logic has no step index.

A triple is applied as Iris-Lean applies one: `wp_apply spec` (or `iapply spec`), whose `G r g`
are those of the goal and whose `Φ` is the goal's postcondition. Its proof starts with `wp_start`
(`Sig.triple_intro`), which fixes the hypotheses to `⊥`, those a proof that runs no loop needs,
and names the knowledge `G`; then Iris-Lean's `iintro %Φ HP HΦ`. Its goal is then
`WP e @ G ; E {{ v, Φ v }}`. A specification that runs a loop is proved by `wp_cofix` after
`wp_start`: the coinduction generalizes the hypotheses.

A triple at what is known, at the full mask, with the precondition `emp` and a pure
postcondition is adequate (`Sig.triple_adequacy`):
`{{ emp }} e @ S.known ; ⊤ {{ v, RET v; ⌜φ v⌝ }}`, of which a triple at every knowledge,
`{{ emp }} e {{ v, RET v; ⌜φ v⌝ }}`, and one at every generated knowledge, under
`[S.Generated G]`, are cases, given as they are. So a program that uses a known claim of its own
is a triple at every generated knowledge, and is closed by it. A total triple at what is known,
`[{ emp }] e @ S.known ; ⊤ [{ v, RET v; ⌜φ v⌝ }]`, is adequate and terminates
(`Sig.total_triple_adequacy`).

The rules of Iris-Lean's weakest precondition that a proof applies by name are stated at the
weakest preconditions of the signature under Iris-Lean's names: `Sig.wp_wand`, `Sig.wp_mono`,
`Sig.wp_fupd`, `Sig.fupd_wp`, and for the total one `Sig.twp_wand`, `Sig.twp_mono`,
`Sig.twp_fupd`, `Sig.fupd_twp`. As Iris-Lean's `wp_wand`, `Sig.wp_wand` is applied with the
weakest precondition it weakens, `wp_apply Sig.wp_wand $$ H with %v Hv`. A rule that is not a
triple and holds inside a loop concludes `WP[r, g] e @ G ; E {{ Φ }}` and starts with
`Sig.gwp_of_wp`, as Iris-Lean's `wp_par` here (`HeapLang/Lib/Par.lean`).

Inside a proposition, a triple is Iris-Lean's persistent proposition at the knowledge it names,
`{{ P }} e @ G ; E {{ v, RET w; Q }}` for `□ ∀ Φ, P -∗ (∀ v, Q -∗ Φ w) -∗ S.wpAt G E e Φ`
(`HeapLang/Sig/Notation.lean`), the specification of a function that a specification takes. It
prints back as the triple (`Sig.delabTripleProp`); one whose `Φ` is in another place prints as it
is.

## Main statements
`Sig.triple_intro`, the tactic `wp_start`, `Sig.triple_adequacy`, `Sig.total_triple_adequacy`,
`Sig.gwp_of_wp`, `Sig.wp_wand`, `Sig.wp_mono`, `Sig.wp_fupd`, `Sig.fupd_wp`, `Sig.twp_wand`,
`Sig.twp_mono`, `Sig.twp_fupd`, `Sig.fupd_twp`, the printing of a triple (`Sig.delabTriple`,
`Sig.delabTotalTriple`) and of a triple in a proposition (`Sig.delabTripleProp`) -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Sig
open Iris Iris.BI Iris.ProofMode
open Iris.ProgramLogic Iris.ProgramLogic.Language
open Iris.HeapLang (Exp Val State)
open Formula

variable {S : Sig} {G : S.Know} {r g : Conf S.Base S.GF Exp Val → S.iProp} {E : NSet Name}
  {e : Exp} {P : S.iProp}
  {K : (Val → S.iProp) → S.iProp}

/-- A triple's statement at the hypotheses `r g` of coinduction from its statement at none. -/
theorem triple_intro (h : ⊢ ∀ Φ, P -∗ K Φ -∗ S.wpAt G E e Φ) :
    ⊢ ∀ Φ, P -∗ K Φ -∗ S.gwpAt G r g E e Φ := by
  iintro %Φ HP HK
  iapply gwp_of_pwp_bot
  iapply h $$ HP HK

/-- Adequacy of a triple at what is known, at the full mask, with the precondition `emp` and a
pure postcondition: from every state, no thread gets stuck and a value returned by the main
thread satisfies `φ`. A triple at every knowledge, or at every generated one, is given as it is:
its knowledge is what is known. -/
theorem triple_adequacy {φ : Val → Prop}
    (h : {{ emp }} e @ S.known ; ⊤ {{ v, RET v; ⌜φ v⌝ }}) (σ : State) : Adequate e σ φ :=
  wp_adequacy ((@h noHyp noHyp).trans <| by
    iintro H
    iapply H $$ []
    · itrivial
    · iintro %v %hv
      ipureintro; exact hv) σ

/-- Adequacy of a total triple at what is known, at the full mask, with the precondition `emp` and
a pure postcondition: from every state, no thread gets stuck, a value returned by the main thread
satisfies `φ`, and the thread pool `[e]` is strongly normalizing. A total triple at every
knowledge is given as it is. -/
theorem total_triple_adequacy {φ : Val → Prop}
    (h : [{ emp }] e @ S.known ; ⊤ [{ v, RET v; ⌜φ v⌝ }]) (σ : State) :
    Adequate e σ φ ∧ Relation.StronglyNormalizing ErasedStep ([e], σ) := by
  have h' : ⊢ S.twp ⊤ e fun v => iprop(⌜φ v⌝) := h.trans <| by
    iintro H
    iapply H $$ []
    · itrivial
    · iintro %v %hv
      ipureintro; exact hv
  exact ⟨wp_adequacy (h'.trans twp_gwp) σ, twp_total h' σ⟩

/-! ## The rules of the weakest preconditions

Iris-Lean's rules of its weakest precondition under its names, stated at the weakest precondition
at a knowledge `G` and hypotheses `r g`: each serves `WP e @ G ; E {{ Φ }}` and `WP e @ E {{ Φ }}`,
at no hypothesis, and the goal of a loop at its hypotheses. The total weakest precondition has its
own, as in Iris (`Sig.twp_wand`, …). -/

section Rules
variable {Φ Ψ : Val → S.iProp}

/-- The weakest precondition at no hypothesis gives it at all hypotheses `r g` of coinduction. A
rule that is not a triple and concludes `WP[r, g] e @ G ; E {{ Φ }}`, so that it applies inside a
loop, starts with it, as a triple starts with `wp_start`. -/
theorem gwp_of_wp : S.wpAt G E e Φ ⊢ S.gwpAt G r g E e Φ :=
  gwp_of_pwp_bot

/-- The postcondition weakened by a wand (Iris-Lean's `wp_wand`). -/
theorem wp_wand : S.gwpAt G r g E e Φ ⊢ (∀ v, Φ v -∗ Ψ v) -∗ S.gwpAt G r g E e Ψ :=
  wand_intro gwp_wand

/-- The postcondition weakened by an entailment (Iris-Lean's `wp_mono`). -/
theorem wp_mono (h : ∀ v, Φ v ⊢ Ψ v) : S.gwpAt G r g E e Φ ⊢ S.gwpAt G r g E e Ψ :=
  gwp_mono h

/-- A masked update at `G` of the postcondition is taken by the weakest precondition (Iris-Lean's
`wp_fupd`). -/
theorem wp_fupd : S.gwpAt G r g E e (fun v => S.fupdAt G E E (Φ v)) ⊢ S.gwpAt G r g E e Φ :=
  gwp_fupd

/-- A masked update at `G` before the weakest precondition is taken by it (Iris-Lean's
`fupd_wp`). -/
theorem fupd_wp : S.fupdAt G E E (S.gwpAt G r g E e Φ) ⊢ S.gwpAt G r g E e Φ :=
  fupd_gwp

/-- The postcondition of a total weakest precondition weakened by a wand (Iris's `twp_wand`). -/
theorem twp_wand : S.twpAt G E e Φ ⊢ (∀ v, Φ v -∗ Ψ v) -∗ S.twpAt G E e Ψ :=
  wand_intro NoStepIndex.twp_wand

/-- The postcondition of a total weakest precondition weakened by an entailment (Iris's
`twp_mono`). -/
theorem twp_mono (h : ∀ v, Φ v ⊢ Ψ v) : S.twpAt G E e Φ ⊢ S.twpAt G E e Ψ :=
  NoStepIndex.twp_mono h

/-- A masked update at `G` of the postcondition is taken by the total weakest precondition (Iris's
`twp_fupd`). -/
theorem twp_fupd : S.twpAt G E e (fun v => S.fupdAt G E E (Φ v)) ⊢ S.twpAt G E e Φ :=
  NoStepIndex.twp_fupd

/-- A masked update at `G` before the total weakest precondition is taken by it (Iris's
`fupd_twp`). -/
theorem fupd_twp : S.fupdAt G E E (S.twpAt G E e Φ) ⊢ S.twpAt G E e Φ :=
  NoStepIndex.fupd_twp

end Rules

public meta section
open Lean Elab Tactic Meta

/-- `wp_start`: open a triple. It introduces the knowledge `G` and the hypotheses `r g` the triple
quantifies over, and proves the triple at `r g` from its proof at `⊥` (`Sig.triple_intro`). The
knowledge is named `G` (or the next unused name), `r g` are cleared. A total triple is introduced
at its knowledge. The goal is read through its metadata (as after a `have`). -/
elab "wp_start" : tactic => do
  let goal ← getMainGoal
  let (fvs, goal) ← goal.intros
  let goal ← goal.withContext (n := MetaM) do
    let tgt := (← instantiateMVars (← goal.getType)).consumeMData
    unless tgt.isAppOfArity ``BI.BIBase.EmpValid 3 do
      throwError "wp_start: the goal is not the statement of a triple{indentExpr tgt}"
    let mut g ← goal.replaceTargetDefEq tgt
    let mut tgt := tgt
    unless (tgt.find? (·.isAppOf ``Sig.twpAt)).isSome do
      let [g'] ← g.apply (← mkConstWithFreshMVarLevels ``triple_intro)
        | throwError "wp_start: the goal is not the statement of a triple{indentExpr tgt}"
      g := g'
      tgt := (← instantiateMVars (← g'.getType)).consumeMData
    for fv in fvs.reverse do
      let ty ← instantiateMVars (← fv.getType)
      if ty.isAppOfArity ``Sig.Know 1 then
        let n := (← getLCtx).getUnusedName `G
        g ← g.rename fv n
      -- the hypotheses of coinduction, which the proof at `⊥` does not use
      else if ty.isForall && ty.bindingDomain!.isAppOf ``Conf && !(tgt.containsFVar fv) then
        g ← (g.clear fv) <|> pure g
    pure g
  replaceMainGoal [goal]

open PrettyPrinter Delaborator SubExpr

/-- A binder of the postcondition of a triple. -/
abbrev TripleBinder := TSyntax [`Lean.binderIdent, `Lean.Parser.Term.bracketedBinder]

/-- The body `∀ xs, Q -∗ Φ w` of the continuation of a triple at the postcondition `Φ`: its
binders, `Q` and `w`. -/
partial def delabTripleCont (Φ : Expr) (xs : Array TripleBinder) :
    DelabM (Array TripleBinder × Term × Term) := do
  let k ← getExpr
  if k.isAppOfArity ``BI.BIBase.forall 4 && (k.getArg! 3).isLambda then
    withNaryArg 3 <| withBindingBodyUnusedName fun x => do
      delabTripleCont Φ (xs.push ⟨(← `(binderIdent| $(⟨x⟩):ident)).raw⟩)
  else
    guard (k.isAppOfArity ``BI.BIBase.wand 4)
    let w := k.getArg! 3
    guard (w.isApp && w.appFn! == Φ)
    let Q ← unpackIprop (← withNaryArg 2 delab)
    let w ← withNaryArg 3 (withAppArg delab)
    return (xs, Q, w)

/-- Whether `k` is the continuation `∀ xs, Q -∗ Φ w` of a triple, `Φ` the loose bound variable `i`,
in no other place. -/
partial def isTripleCont (k : Expr) (i : Nat) : Bool :=
  if k.isAppOfArity ``BI.BIBase.forall 4 && (k.getArg! 3).isLambda then
    isTripleCont (k.getArg! 3).bindingBody! (i + 1)
  else if k.isAppOfArity ``BI.BIBase.wand 4 then
    let w := k.getArg! 3
    !(k.getArg! 2).hasLooseBVar i && w.isApp && w.appFn! == .bvar i && !w.appArg!.hasLooseBVar i
  else false

/-- Whether `b`, the body of `∀ Φ, b` with `Φ` the loose bound variable `0`, is the body
`P -∗ (∀ xs, Q -∗ Φ w) -∗ W` of a triple: `Φ` is the postcondition of `W`, is applied in the
continuation, and is in no other place. -/
def isTripleBody (b : Expr) : Bool :=
  if b.isAppOfArity ``BI.BIBase.wand 4 && (b.getArg! 3).isAppOfArity ``BI.BIBase.wand 4 then
    let C := b.getArg! 3
    let W := C.getArg! 3
    !(b.getArg! 2).hasLooseBVar 0 && isTripleCont (C.getArg! 2) 0 && W.isApp &&
      W.appArg! == .bvar 0 && !W.appFn!.hasLooseBVar 0
  else false

/-- The statement `⊢ ∀ Φ, P -∗ (∀ xs, Q -∗ Φ w) -∗ W` of a triple: Iris-Lean's triple
`{{ P }} e @ E {{ xs, RET w; Q }}`, the total one when `W` is `S.twpAt`. The variables `bound`
are those the triple quantifies over: `G r g` (or `r g`, the knowledge then printed) of a
triple, `G` (or none) of a total one. A statement of that shape in which `Φ` is in another place
(in `P`, `Q` or `w`) is not a triple, and prints as it is. -/
def delabTripleBody (bound : Array Expr) : Delab := do
  let e ← getExpr
  guard (e.isAppOfArity ``BI.BIBase.EmpValid 3)
  let A := e.getArg! 2
  guard (A.isAppOfArity ``BI.BIBase.forall 4 && (A.getArg! 3).isLambda)
  guard (isTripleBody (A.getArg! 3).bindingBody!)
  withNaryArg 2 <| withNaryArg 3 <| withBindingBodyUnusedName fun _ => do
    let B ← getExpr
    guard (B.isAppOfArity ``BI.BIBase.wand 4)
    let C := B.getArg! 3
    guard (C.isAppOfArity ``BI.BIBase.wand 4)
    let W := C.getArg! 3
    let total := W.isAppOfArity ``Sig.twpAt 5
    guard (total || W.isAppOfArity ``Sig.gwpAt 7)
    let Φ := W.appArg!
    guard Φ.isFVar
    -- the index of the mask in `W`, and the arguments the triple quantifies over
    let n := if total then 2 else 4
    let named := bound.size + 2 == n
    guard (named || bound.size + 1 == n)
    guard (W.getAppArgs.extract (if named then 2 else 1) n == bound)
    -- a knowledge the triple quantifies over is not printed, so its precondition and
    -- postcondition do not mention it: one that does is printed at the knowledge it names
    unless named do
      let G := W.getArg! 1
      guard (!(B.getArg! 2).containsFVar G.fvarId! && !(C.getArg! 2).containsFVar G.fvarId!)
    let G? ← if named then some <$> withNaryArg 3 (withNaryArg 3 (withNaryArg 1 delab))
      else pure none
    let P ← unpackIprop (← withNaryArg 2 delab)
    let (xs, Q, w) ← withNaryArg 3 <| withNaryArg 2 (delabTripleCont Φ #[])
    let (E, ex) ← withNaryArg 3 <| withNaryArg 3 do
      return (← withNaryArg n delab, ← withNaryArg (n + 1) delab)
    let x ← match G?, isFullMask (W.getArg! n) with
      | some G, _ => `(Iris.wpExpr| $ex:term @ $G ; $E)
      | none, true => `(Iris.wpExpr| $ex:term)
      | none, false => `(Iris.wpExpr| $ex:term @ $E)
    match total, xs.isEmpty with
    | false, true => `({{ $P }} $x:wpExpr {{ RET $w; $Q }})
    | false, false => `({{ $P }} $x:wpExpr {{ $xs* , RET $w; $Q }})
    | true, true => `([{ $P }] $x:wpExpr [{ RET $w; $Q }])
    | true, false => `([{ $P }] $x:wpExpr [{ $xs* , RET $w; $Q }])

/-- The leading implicit binders `{G} {r g}` (`{r g}`, `{G}`) of a triple, entered, and the triple
printed. -/
partial def delabTripleBinders (fvs : Array Expr) : Delab := do
  let e ← getExpr
  if e.isForall then
    guard (e.bindingInfo! == .implicit && fvs.size < 3)
    withBindingBody' e.bindingName! pure fun fv => delabTripleBinders (fvs.push fv)
  else delabTripleBody fvs

/-- A triple, `∀ {G} {r g}, ⊢ ∀ Φ, P -∗ (∀ xs, Q -∗ Φ w) -∗ S.gwpAt G r g E e Φ`, and its
forms naming the knowledge and the total ones: `{{ P }} e @ E {{ xs, RET w; Q }}`. -/
@[scoped delab forallE]
def delabTriple : Delab := whenPPOption getPPNotation do
  let e ← getExpr
  guard (e.bindingInfo! == .implicit)
  delabTripleBinders #[]

/-- The total triple naming its knowledge, `⊢ ∀ Φ, P -∗ (∀ xs, Q -∗ Φ w) -∗ S.twpAt G E e Φ`:
`[{ P }] e @ G ; E [{ xs, RET w; Q }]`. -/
@[scoped delab app.Iris.BI.BIBase.EmpValid]
def delabTotalTriple : Delab := whenPPOption getPPNotation (delabTripleBody #[])

/-- A triple in a proposition, `□ ∀ Φ, P -∗ (∀ xs, Q -∗ Φ w) -∗ S.wpAt G E e Φ`:
`{{ P }} e @ G ; E {{ xs, RET w; Q }}`, and the total one at `S.twpAt G E e Φ`,
`[{ P }] e @ G ; E [{ xs, RET w; Q }]`. A proposition of that shape at another weakest
precondition, or in which `Φ` is in another place (in `P`, `Q` or `w`), prints as it is. -/
@[scoped delab app.Iris.BI.BIBase.intuitionistically]
def delabTripleProp : Delab := whenPPOption getPPNotation do
  let e ← getExpr
  guard (e.getAppNumArgs == 3)
  let A := e.getArg! 2
  guard (A.isAppOfArity ``BI.BIBase.forall 4 && (A.getArg! 3).isLambda)
  let b := (A.getArg! 3).bindingBody!
  guard (isTripleBody b)
  let W := (b.getArg! 3).getArg! 3
  let total := W.isAppOfArity ``Sig.twpAt 5
  guard (total || W.isAppOfArity ``Sig.wpAt 5)
  withNaryArg 2 <| withNaryArg 3 <| withBindingBodyUnusedName fun _ => do
    let Φ := (((← getExpr).getArg! 3).getArg! 3).appArg!
    let P ← unpackIprop (← withNaryArg 2 delab)
    let (xs, Q, w) ← withNaryArg 3 <| withNaryArg 2 (delabTripleCont Φ #[])
    let x ← withNaryArg 3 <| withNaryArg 3 do
      `(Iris.wpExpr| $(← withNaryArg 3 delab):term @ $(← withNaryArg 1 delab) ;
        $(← withNaryArg 2 delab))
    match total, xs.isEmpty with
    | false, true => `(iprop({{ $P }} $x:wpExpr {{ RET $w; $Q }}))
    | false, false => `(iprop({{ $P }} $x:wpExpr {{ $xs* , RET $w; $Q }}))
    | true, true => `(iprop([{ $P }] $x:wpExpr [{ RET $w; $Q }]))
    | true, false => `(iprop([{ $P }] $x:wpExpr [{ $xs* , RET $w; $Q }]))

end

end Sig
end NoStepIndex

end
