module

public import NoStepIndex.HeapLang.Sig.Adequacy

/-! # The standard claims of a signature

The asks of a signature hold three kinds of claims, which a user stores in a code and finds known:
- a call claim, `S.callClaim E e p`: the program `e` runs from the mask `E`, and the value `v` it
  returns satisfies the code `p v` (a stored program);
- a total call claim, `S.totalCallClaim E e n p`: the same, terminating, of the measure `n`, which
  runs the total call claims of smaller measures;
- a stored update, `S.storedUpdateClaim E₁ E₂ p`: the masked update from `E₁` to `E₂` of the
  code `p`.

Each is the injection of a claim of the formula tier (`Code.callClaim`, `Code.totalCallClaim`,
`Code.storedUpdateClaim`) into the asks of the signature. A claim is a datum, not a proposition:
it holds at a knowledge `G` as `G c`, written `known[G](c)`, and at what is known as `S.known c`,
written `known(c)`.

The rules a user applies to them are stated with what the codes mean as the user wrote them
(`[p.Means P]`, `Model/Formula/Meaning.lean`):
- what is known is in every generated knowledge (`Sig.known_le`, under `[S.Generated G]`);
- a call claim that the knowledge `G` holds runs at `G`, at every `G`, what is known included
  (`Sig.known_wp`): the weakest precondition at `G` is against the calls at `G`;
- a call claim is known if its program takes a pure step into a weakest precondition at every
  generated knowledge `G` (`Sig.known_intro_pure_step`), where the claims of `G` run, the claim
  itself among them for a program that stores itself (`Sig.known_cofix_pure_step`); the step is
  found by `pure_step`;
- a known total call claim gives its total weakest precondition at what is known
  (`Sig.known_twp`), and is known from it at every generated knowledge at which the total call
  claims of smaller measures run (`Sig.known_of_twp`).
The step is the guard of the validity of a claim: before it, the claims of `G` do not run, so a
claim is not known from its weakest precondition at `G` alone. The stored updates are
`Sig.storedUpdate_intro` and `Sig.storedUpdate_elim` (`HeapLang/Sig/Invariants.lean`). The
programs that store functions and call themselves through a cell use them: Landin's factorial and
the callback that stores itself in `Examples/Sig/Knot.lean`, Landin's knot in
`HeapLang/Lib/LandinsKnot.lean`.

## Main statements
`Sig.callClaim`, `Sig.totalCallClaim`, `Sig.storedUpdateClaim`, `Sig.known_le`, `Sig.known_wp`,
`Sig.known_intro_pure_step`, `Sig.known_cofix_pure_step`, `Sig.known_twp`, `Sig.known_of_twp`,
the tactic `pure_step` -/

@[expose] public noncomputable section

namespace NoStepIndex
open Iris Iris.BI
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation
open Iris.HeapLang (Exp Val)
open Formula

namespace Sig

/-! ## The words -/

section Words
variable (S : Sig)

/-- The call claim of the signature `S`: the program `e` runs from the mask `E`, and a value `v`
it returns satisfies the code `p v`. -/
abbrev callClaim (E : NSet Name) (e : Exp) (p : Val → S.Code) : S.Claim :=
  Claim.inject (Code.callClaim E e p)

/-- The total call claim of the signature `S` of the measure `n`: the program `e` terminates
from the mask `E`, and a value `v` it returns satisfies the code `p v`. -/
abbrev totalCallClaim (E : NSet Name) (e : Exp) (n : Nat) (p : Val → S.Code) : S.Claim :=
  Claim.inject (Code.totalCallClaim E e n p)

/-- The stored update of the signature `S`: the masked update from `E₁` to `E₂` of the code
`p`. -/
abbrev storedUpdateClaim (E₁ E₂ : NSet Name) (p : S.Code) : S.Claim :=
  Claim.inject (Code.storedUpdateClaim E₁ E₂ p)

end Words

/-! ## The pure step of a claim -/

public meta section
open Lean Elab Tactic Meta Qq
open ToVal (ofVal)

/-- The β-step of a call `f a` whose function unfolds to a recursive function, `f` kept folded in
the reduct, as `wp_rec` takes it: the reduct and the instance of `PureExec` of the step. -/
def betaStep? (e₁ : Q(Exp)) : MetaM (Option ((e₂ : Q(Exp)) × Q(PureExec True 1 $e₁ $e₂))) := do
  let ~q(Exp.app (ofVal $f) (ofVal $a)) := e₁ | return none
  let f' : Q(Val) ← whnf f
  let ~q(Val.rec_ $fb $xb $body) := f' | return none
  have : $f' =Q $f := ⟨⟩
  return some ⟨q(Exp.subst $xb $a (Exp.subst $fb $f $body)), q(Iris.HeapLang.instPureExecBeta)⟩

/-- `pure_step`: close a goal `e -ᵖ-> e'` whose reduct `e'` may be to be found, the first step of
the program of a claim. At a call `f v` whose function unfolds to a recursive function it is the
β-step, with `f` kept folded in the reduct, as `wp_rec` takes it; otherwise the one step of an
instance of `PureExec`, as `wp_pure` finds it, its side condition closed by `trivial`. -/
elab "pure_step" : tactic => do
  let goal ← getMainGoal
  let tgt := (← instantiateMVars (← goal.getType)).consumeMData
  unless tgt.isAppOf ``Language.PurePrimStep && tgt.getAppNumArgs ≥ 2 do
    throwError "pure_step: the goal is not a pure step{indentExpr tgt}"
  let e₁ : Q(Exp) := tgt.getArg! (tgt.getAppNumArgs - 2)
  let e₂ := tgt.getArg! (tgt.getAppNumArgs - 1)
  let inst? ← goal.withContext do
    if let some ⟨e₂', inst⟩ ← betaStep? e₁ then
      if ← isDefEq e₂ e₂' then return some inst
    let φ ← mkFreshExprMVar (mkSort .zero)
    let n ← mkFreshExprMVar (mkConst ``Nat)
    let e₂' ← mkFreshExprMVar (mkConst ``Exp)
    let some (inst, _) ← Iris.ProofMode.synthInstance? (← mkAppM ``PureExec #[φ, n, e₁, e₂'])
      | return none
    unless ← isDefEq n (mkNatLit 1) <&&> isDefEq e₂ e₂' do return none
    return some inst
  let some inst := inst? | throwError "pure_step: no pure step of{indentExpr e₁}"
  let inst ← goal.withContext (Term.exprToSyntax inst)
  evalTactic (← `(tactic| exact PureExec.one_step (hp := $inst) (by trivial)))

end

/-! ## The rules, with what the codes mean -/

variable {S : Sig} {G : S.Know} {E : NSet Name} {e : Exp} {p : Val → S.Code}
  {P : Val → S.Know → S.iProp}

/-- What is known is in every generated knowledge `G`: `known(c) ⊢ known[G](c)`. -/
theorem known_le [h : S.Generated G] (c : S.Claim) : S.known c ⊢ G c :=
  h.generated.known_le c

/-- A call claim that the knowledge `G` holds runs at `G`, from the mask of the claim or a larger
one, at a program that is not a value, with what its postcondition means at `G`; at every `G`,
what is known included, and at all hypotheses of coinduction. A wand, which `wp_apply` takes with
the claim, `wp_apply Sig.known_wp $$ Hc`, and whose side conditions it closes once the rule is
applied: the masks by `solve_ndisj`, the program by `rfl`. -/
theorem known_wp [h : ∀ v, (p v).Means (P v)] {E' : NSet Name}
    {r g : Conf S.Base S.GF Exp Val → S.iProp} {Φ : Val → S.iProp}
    (hE : E ⊆ E' := by solve_ndisj) (hv : ToVal.toVal e = none := by rfl) :
    ⊢ G (S.callClaim E e p) -∗ (∀ v, P v G -∗ Φ v) -∗ S.gwpAt G r g E' e Φ := by
  have hP : ∀ v, (p v).pred G = P v G := fun v => congrFun (h v).pred_eq G
  have := Formula.gwp_run (L := S.level) (G := G) (J' := S.callsAt G) (X := r) (Y := g) (p := p)
    (Φ := Φ) CallSpec.le_union_left hE hv
  simp only [hP] at this
  exact wand_intro (wand_intro (sep_assoc.1.trans (emp_sep.1.trans this)))

/-- A call claim is known if its program `e` takes a pure step to `e'` (found by `pure_step`), and
at every generated knowledge `G` the weakest precondition of `e'` at `G`, with what its
postcondition means, holds. In tactic mode: `refine Sig.known_intro_pure_step fun G _ => ?_`. -/
theorem known_intro_pure_step [h : ∀ v, (p v).Means (P v)] {Q : S.iProp} {e' : Exp}
    (hQ : ∀ G [S.Generated G], Q ⊢ S.wpAt G E e' fun v => P v G)
    (hstep : e -ᵖ-> e' := by pure_step) :
    Q ⊢ S.known (S.callClaim E e p) :=
  S.theory.known_intro_pure_step hstep fun G hG => by
    have hP : (fun v => (p v).pred G) = fun v => P v G :=
      funext fun v => congrFun (h v).pred_eq G
    exact hP ▸ @hQ G ⟨hG⟩

/-- A call claim is known by coinduction: if its program `e` takes a pure step to `e'` (found by
`pure_step`), and at every generated knowledge `G` at which `Q` gives the claim itself, the
weakest precondition of `e'` at `G` holds. -/
theorem known_cofix_pure_step [h : ∀ v, (p v).Means (P v)] {Q : S.iProp} {e' : Exp}
    (hQ : ∀ G [S.Generated G], (Q ⊢ G (S.callClaim E e p)) →
      Q ⊢ S.wpAt G E e' fun v => P v G)
    (hstep : e -ᵖ-> e' := by pure_step) :
    Q ⊢ S.known (S.callClaim E e p) :=
  S.theory.known_cofix_pure_step hstep fun G hG hself => by
    have hP : (fun v => (p v).pred G) = fun v => P v G :=
      funext fun v => congrFun (h v).pred_eq G
    exact hP ▸ @hQ G ⟨hG⟩ hself

/-- A known total call claim gives its total weakest precondition at what is known, with what its
postcondition means there. -/
theorem known_twp (E : NSet Name) (e : Exp) (n : Nat) (p : Val → S.Code)
    [h : ∀ v, (p v).Means (P v)] :
    S.known (S.totalCallClaim E e n p) ⊢ S.twp E e fun v => P v S.known := by
  have hP : (fun v => (p v).pred S.known) = fun v => P v S.known :=
    funext fun v => congrFun (h v).pred_eq S.known
  exact hP ▸ Theory.known_twp E e n p

/-- A total call claim of the measure `n` is known if its total weakest precondition, with what its
postcondition means, holds at every generated knowledge `G` at which the total call claims of `G`
of smaller measures give theirs, with what their postconditions mean. -/
theorem known_of_twp {n : Nat} [h : ∀ v, (p v).Means (P v)] {Q : S.iProp}
    (hQ : ∀ G [S.Generated G],
      (∀ (E' : NSet Name) (e' : Exp) (m : Nat) (q : Val → S.Code) {R : Val → S.Know → S.iProp}
        [∀ v, (q v).Means (R v)], m < n →
        G (S.totalCallClaim E' e' m q) ⊢ S.twpAt G E' e' fun v => R v G) →
      Q ⊢ S.twpAt G E e fun v => P v G) :
    Q ⊢ S.known (S.totalCallClaim E e n p) :=
  S.theory.known_of_twp fun G hG hrun => by
    have hP : (fun v => (p v).pred G) = fun v => P v G :=
      funext fun v => congrFun (h v).pred_eq G
    refine hP ▸ @hQ G ⟨hG⟩ fun E' e' m q R hR hm => ?_
    have hR' : (fun v => (q v).pred G) = fun v => R v G :=
      funext fun v => congrFun (hR v).pred_eq G
    exact hR' ▸ hrun E' e' m q hm

end Sig

end NoStepIndex

end
