/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Sig.Notation
public import Lantana.HeapLang.Sig.Rules
public import Lantana.HeapLang.TacticsHeap

/-! # The triple of a signature

The triple of HeapLang at a signature `S` (`Lantana/HeapLang/Sig/Notation.lean`),
`l{{ P }} e @ i ; E l{{ x, RET w; Q }}`, is the statement
```
∀ {G : S.Know} {r g : LConf S.Base S.GF Exp Val → S.iProp} (C : List ECtxItem),
  ⊢ ∀ Φ, threadExpr i C e ∗ P -∗ (∀ x, threadExpr i C (ofVal w) ∗ Q -∗ Φ w) -∗
    S.glwpAt G r g i E e Φ
```
at every knowledge `G`, so that it applies inside a claim; at all hypotheses of coinduction
`r g`, so that it applies inside a loop; and at every evaluation context `C` of the token of the
thread, `threadExpr i C e` before and `threadExpr i C (ofVal w)` after, so that it applies at a
subexpression bound in any context. The postcondition `Φ` is that of the caller. With
`e @ G ; i ; E` the statement is at the named `G`, with no `∀ {G}`.

A proof starts with `lwp_start` (`Sig.triple_intro`): the knowledge is named `G` (or the name
given, `lwp_start as G'`), the context `C`, the postcondition `Φ` and the token `HT`; the
hypotheses of coinduction go when nothing else mentions them. The goal left is
`P -∗ (∀ x, threadExpr i C (ofVal w) ∗ Q -∗ Φ w) -∗ S.lwpAt G i E e Φ`, the plain judgment
`LWP e @ G ; i ; E {{ Φ }}`, on which the step tactics, `lwp_bind` and `lwp_cofix` work.

A triple is applied by `lwp_apply`, which frames the token in the goal of its precondition. A
hypothesis of a known triple, `known[G](l{{ p }} e @ i ; E l{{ v, q }})` under quantifiers, is
applied as a triple too (`Sig.knownTriple_lwp`): `lwp_apply H $$ %x₁ … %xₖ spats`.

## Main statements
`Sig.triple_intro`, `Sig.knownTriple_lwp`, `tripleView?`, `lwp_start`, `lwp_apply` of a known
triple -/

@[expose] public noncomputable section

namespace Lantana
namespace Sig
open Iris Iris.BI Iris.ProofMode NoStepIndex NoStepIndex.Formula Lantana.HeapLang
open Iris.ProgramLogic.ToVal (ofVal toVal)

variable {S : Sig} {G : S.Know} {r g : LConf S.Base S.GF Exp Val → S.iProp} {i : ThreadId}
  {C : List ECtxItem} {E : NSet Name} {e : Exp} {P : S.iProp} {K : (Val → S.iProp) → S.iProp}

/-- A triple from its proof at the plain judgment, the token apart from the precondition: the
hypotheses of coinduction are not used. -/
theorem triple_intro (h : ⊢ ∀ Φ, threadExpr i C e -∗ P -∗ K Φ -∗ S.lwpAt G i E e Φ) :
    ⊢ ∀ Φ, threadExpr i C e ∗ P -∗ K Φ -∗ S.glwpAt G r g i E e Φ := by
  iintro %Φ ⟨HT, HP⟩ HK
  iapply Sig.glwp_of_lwp
  iapply h $$ HT HP HK

section Known
variable {p : ThreadId → S.Code} {q : ThreadId → Val → S.Code} {P : ThreadId → S.Know → S.iProp}
  {Q : ThreadId → Val → S.Know → S.iProp}

/-- A known triple, `known[G](l{{ p }} e @ i ; E l{{ v, q }})`, as the rule of a triple at `G`,
the knowledge first: the rule `lwp_apply` applies for a hypothesis of a known triple. -/
theorem knownTriple_lwp [∀ i, (p i).Means (P i)] [∀ i v, (q i v).Means (Q i v)]
    {E' : NSet Name} (hE : E ⊆ E' := by solve_ndisj) (hv : toVal e = none := by rfl) :
    ⊢ S.knownTriple G E e p q -∗ ∀ Φ, threadExpr i C e ∗ P i G -∗
      (∀ v, threadExpr i C (ofVal v) ∗ Q i v G -∗ Φ v) -∗
      S.glwpAt G r g i E' e Φ := by
  iintro Hf %Φ ⟨HT, HP⟩ HΦ
  iapply Sig.known_lwp_triple (G := G) (E := E) (p := p) (q := q) hE hv $$ [HT Hf HP] HΦ
  iframe HT Hf HP

end Known

public meta section
open Lean Elab Tactic Meta

/-- The binders of a triple that its statement shows: the context `C` of the token, and the
knowledge `G` and the hypotheses `r g` of its judgment, where the judgment has them. -/
structure TripleView where
  /-- The context of the token. -/
  C : Expr
  /-- The knowledge, absent at `S.lwp`. -/
  G? : Option Expr
  /-- The hypotheses of coinduction, absent at `S.lwpAt` and `S.lwp`. -/
  rg? : Option (Expr × Expr)

/-- The statement of a triple, classified by its shape: `⊢ ∀ Φ, threadExpr i C e ∗ P -∗ K -∗ W`,
the judgment `W` a word of a signature (`S.glwpAt G r g`, `S.lwpAt G` or `S.lwp`) at the
postcondition `Φ`, and `Φ` not in the precondition. -/
def tripleView? (tgt : Expr) : Option TripleView := do
  guard (tgt.isAppOfArity ``BIBase.EmpValid 3)
  let A := tgt.getArg! 2
  guard (A.isAppOfArity ``BIBase.forall 4)
  let .lam _ _ b _ := A.getArg! 3 | none
  guard (b.isAppOfArity ``BIBase.wand 4)
  let pre := b.getArg! 2
  guard (pre.isAppOfArity ``BIBase.sep 4 && !pre.hasLooseBVars)
  let T := pre.getArg! 2
  guard (T.getAppFn.isConstOf ``threadExpr && T.getAppNumArgs ≥ 3)
  let rest := b.getArg! 3
  guard (rest.isAppOfArity ``BIBase.wand 4)
  let W := rest.getArg! 3
  guard (W.isApp && W.appArg! == .bvar 0 && !W.appFn!.hasLooseBVars)
  let C := T.getArg! (T.getAppNumArgs - 2)
  if W.isAppOfArity ``Sig.glwpAt 8 then
    return { C, G? := some (W.getArg! 1), rg? := some (W.getArg! 2, W.getArg! 3) }
  if W.isAppOfArity ``Sig.lwpAt 6 then return { C, G? := some (W.getArg! 1), rg? := none }
  if W.isAppOfArity ``Sig.lwp 5 then return { C, G? := none, rg? := none }
  none

/-- `lwp_start` at the main goal: its binders introduced with their names, the triple classified
(`tripleView?`) and opened by `Sig.triple_intro`. Of the binders introduced, those at the places
of the triple's are treated: `r g` cleared when nothing mentions them; the knowledge named
`name?`, or `G` if the notation wrote it (its name inaccessible); the context named `C` if the
notation wrote it. Then the postcondition `Φ` and the token `HT` are introduced. -/
def lwpStart (name? : Option Ident) : TacticM Unit := do
  let goal ← getMainGoal
  let (fvs, goal) ← goal.introNP (getIntrosSize (← instantiateMVars (← goal.getType)))
  let goal ← goal.withContext do
    let tgt := (← instantiateMVars (← goal.getType)).consumeMData
    let some v := tripleView? tgt | throwError "lwp_start: the goal is not the statement of a \
      triple, `l\{\{ P }} e @ i ; E l\{\{ x, RET w; Q }}`:{indentExpr tgt}"
    let [g] ← goal.apply (← mkConstWithFreshMVarLevels ``triple_intro)
      | throwError "lwp_start: `Sig.triple_intro` leaves more than one goal"
    let mut g := g
    let bound (x : Expr) : Bool := x.isFVar && fvs.contains x.fvarId!
    let unnamed (x : Expr) : MetaM Bool := do
      unless bound x do return false
      return (← x.fvarId!.getUserName).hasMacroScopes
    if let some (r, g') := v.rg? then
      for x in [r, g'] do
        if bound x then
          try g ← g.clear x.fvarId! catch _ => pure ()
    match v.G?, name? with
    | some G, some n =>
      unless bound G do
        throwErrorAt n "lwp_start: the knowledge of this triple is not bound by it:{indentExpr G}"
      g ← g.rename G.fvarId! n.getId
    | some G, none =>
      if ← unnamed G then g ← g.rename G.fvarId! ((← getLCtx).getUnusedName `G)
    | none, some n => throwErrorAt n "lwp_start: this triple is at what is known, `S.known`"
    | none, none => pure ()
    if ← unnamed v.C then g ← g.rename v.C.fvarId! ((← getLCtx).getUnusedName `C)
    return g
  replaceMainGoal [goal]
  let Φ := mkIdent (← goal.withContext do return (← getLCtx).getUnusedName `Φ)
  evalTactic (← `(tactic| iintro %$Φ:ident $(mkIdent `HT):ident))

/-- `lwp_start`: open the statement of a triple, `l{{ P }} e @ i ; E l{{ x, RET w; Q }}`, at the
plain judgment (`Sig.triple_intro`). The knowledge, if the triple binds it, is named `G`, or `G'`
with `lwp_start as G'`; the context of the token `C`; the hypotheses of coinduction are cleared
when nothing mentions them; the postcondition `Φ` and the token `HT` are introduced. The goal left
is `P -∗ (∀ x, threadExpr i C (ofVal w) ∗ Q -∗ Φ w) -∗ LWP e @ G ; i ; E {{ Φ }}`. Only the
binders of the triple are renamed or cleared; the user's binders keep their names. A goal that is
not the statement of a triple is refused: the triple is classified by the shape of its statement,
not by an occurrence of a judgment. -/
syntax (name := lwpStartTac) "lwp_start" (" as " ident)? : tactic

elab_rules : tactic
  | `(tactic| lwp_start $[as $n]?) => lwpStart n

/-- The number of the universal quantifiers of `A` above a known triple, `Sig.knownTriple`; `none`
if `A` is not a known triple under universal quantifiers. -/
partial def knownTripleQuantifiers? (A : Expr) (k : Nat := 0) : Option Nat :=
  let A := A.consumeMData
  if A.isAppOfArity ``BIBase.forall 4 then
    match A.getArg! 3 with
    | .lam _ _ b _ => knownTripleQuantifiers? b (k + 1)
    | _ => none
  else if A.isAppOf ``Sig.knownTriple then some k
  else none

/-- The rule that `lwp_apply` applies for `pmt` when its term is a hypothesis of the proof mode
that holds a known triple, `known[G](l{{ p }} e @ i ; E l{{ v, q }})`, under universal
quantifiers: `Sig.knownTriple_lwp` given the hypothesis, specialised with the first pure patterns,
one for each quantifier, then the other patterns. -/
def knownTripleRule? (pmt : PMTerm) : TacticM (Option PMTerm) := withMainContext do
  let `($h:ident) := pmt.term | return none
  let some ig := parseIrisGoal? (← instantiateMVars (← getMainTarget)) | return none
  let some (_, ty) := ig.hyps.find? h.getId | return none
  let some k := knownTripleQuantifiers? (← instantiateMVars ty) | return none
  let ofH := (pmt.spats.take k).takeWhile fun s => s.spat matches .pure _
  let rest := pmt.spats.drop ofH.length
  let hyp : SpecPat := ⟨h, .ident ⟨h, ofH⟩⟩
  return some ⟨mkCIdent ``knownTriple_lwp, hyp :: rest⟩

/-- `lwp_apply H $$ %x₁ … %xₖ spats with pats` for a hypothesis `H` of a known triple under `k`
universal quantifiers, `∀ x₁ … xₖ, known[G](l{{ p }} e @ i ; E l{{ v, q }})`: the triple applied
by `Sig.knownTriple_lwp` (`knownTripleRule?`), `H` at `x₁ … xₖ`, then `spats` for the precondition
and the continuation, as for a triple. Its errors are its own: the general `lwp_apply` is not
tried after it. -/
@[no_fallback] elab_rules : tactic
  | `(tactic| lwp_apply $pmt:pmTerm $[with $pats*]?) => do
    let some pmt ← knownTripleRule? (← liftMacroM <| PMTerm.parse pmt) | throwUnsupportedSyntax
    lwpApplyTactic `lwp_apply false pmt pats

/-- `lwp_smart_apply H $$ spats with pats` for a hypothesis `H` of a known triple: as `lwp_apply`,
after the pure steps that the goal takes until it applies. -/
@[no_fallback] elab_rules : tactic
  | `(tactic| lwp_smart_apply $pmt:pmTerm $[with $pats*]?) => do
    let some pmt ← knownTripleRule? (← liftMacroM <| PMTerm.parse pmt) | throwUnsupportedSyntax
    lwpApplyTactic `lwp_smart_apply true pmt pats

end

end Sig
end Lantana

end
