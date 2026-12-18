module

public import NoStepIndex.HeapLang.Sig.Adequacy

/-! # The standard claims of a signature

The asks of a signature hold three kinds of claims, which a user stores in a code and finds known:
- a triple claim, `S.tripleClaim E e p q`: from the precondition `p`, a code, the program `e`
  runs from the mask `E`, and the value `v` it returns satisfies the code `q v` (a stored
  program); the call claim `S.callClaim E e p` is the triple claim with no precondition (`p` is
  `True`);
- a total triple claim, `S.totalTripleClaim E e n p q`: the same, terminating, of the measure
  `n`, which runs the total triple claims of smaller measures; the total call claim
  `S.totalCallClaim E e n p` is the one with no precondition;
- a stored update, `S.storedUpdateClaim E₁ E₂ p`: the masked update from `E₁` to `E₂` of the
  code `p`.

Each is the injection of a claim of the formula tier (`Code.tripleClaim`, `Code.callClaim`,
`Code.totalTripleClaim`, `Code.totalCallClaim`, `Code.storedUpdateClaim`) into the asks of the
signature. A claim is a datum, not a proposition: it holds at a knowledge `G` as `G c`, written
`known[G](c)`, and at what is known as `S.known c`, written `known(c)`.

The rules a user applies to them are stated with what the codes mean as the user wrote them
(`[p.Means P]`, `Model/Formula/Meaning.lean`), each for the triple claims (`_triple`) and for their
case with no precondition, whose statement has no precondition:
- what is known is in every generated knowledge (`Sig.known_le`, under `[S.Generated G]`);
- a triple claim that the knowledge `G` holds runs at `G` from what its precondition means at `G`,
  at every `G`, what is known included (`Sig.known_wp_triple`, `Sig.known_wp`): the weakest
  precondition at `G` is against the calls at `G`;
- a triple claim is known if its program takes a pure step into a weakest precondition at every
  generated knowledge `G` under what its precondition means at `G`
  (`Sig.known_intro_pure_step_triple`, `Sig.known_intro_pure_step`), where the claims of `G` run,
  the claim itself among them for a program that stores itself
  (`Sig.known_cofix_pure_step_triple`, `Sig.known_cofix_pure_step`); the step is
  found by `pure_step`;
- a known triple claim gives a known one with a stronger precondition and a weaker postcondition
  (`Sig.known_consequence_triple`; a call claim is the case `p := True`);
- a known total triple claim gives its total weakest precondition at what is known
  (`Sig.known_twp_triple`, `Sig.known_twp`), and is known from it at every generated knowledge at
  which the total triple claims of smaller measures run (`Sig.known_of_twp_triple`,
  `Sig.known_of_twp`).
The step is the guard of the validity of a claim: before it, the claims of `G` do not run, so a
claim is not known from its weakest precondition at `G` alone. The stored updates are
`Sig.storedUpdate_intro` and `Sig.storedUpdate_elim` (`HeapLang/Sig/Invariants.lean`). The
programs that store functions and call themselves through a cell use them: Landin's knot in
`HeapLang/Lib/LandinsKnot.lean`, the callback that stores itself in
`Examples/Sig/Callback.lean`, the function whose precondition is a claim in
`Examples/Sig/StoredCaller.lean`.

## Main statements
`Sig.tripleClaim`, `Sig.callClaim`, `Sig.totalTripleClaim`, `Sig.totalCallClaim`,
`Sig.storedUpdateClaim`, `Sig.known_le`, `Sig.known_wp_triple`, `Sig.known_wp`,
`Sig.known_intro_pure_step_triple`, `Sig.known_intro_pure_step`,
`Sig.known_cofix_pure_step_triple`, `Sig.known_cofix_pure_step`, `Sig.known_consequence_triple`,
`Sig.known_twp_triple`, `Sig.known_twp`, `Sig.known_of_twp_triple`, `Sig.known_of_twp`,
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

/-- The triple claim of the signature `S`: from the precondition `p`, the program `e` runs from the
mask `E`, and a value `v` it returns satisfies the code `q v`. -/
abbrev tripleClaim (E : NSet Name) (e : Exp) (p : S.Code) (q : Val → S.Code) : S.Claim :=
  Claim.inject (Code.tripleClaim E e p q)

/-- The call claim of the signature `S`, the triple claim with no precondition: the program `e`
runs from the mask `E`, and a value `v` it returns satisfies the code `p v`. -/
abbrev callClaim (E : NSet Name) (e : Exp) (p : Val → S.Code) : S.Claim :=
  Claim.inject (Code.callClaim E e p)

/-- The total triple claim of the signature `S` of the measure `n`: from the precondition `p`, the
program `e` terminates from the mask `E`, and a value `v` it returns satisfies the code `q v`. -/
abbrev totalTripleClaim (E : NSet Name) (e : Exp) (n : Nat) (p : S.Code) (q : Val → S.Code) :
    S.Claim :=
  Claim.inject (Code.totalTripleClaim E e n p q)

/-- The total call claim of the signature `S` of the measure `n`, the total triple claim with no
precondition: the program `e` terminates from the mask `E`, and a value `v` it returns satisfies
the code `p v`. -/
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

variable {S : Sig} {G : S.Know} {E : NSet Name} {e : Exp}

/-- What is known is in every generated knowledge `G`: `known(c) ⊢ known[G](c)`. -/
theorem known_le [h : S.Generated G] (c : S.Claim) : S.known c ⊢ G c :=
  h.generated.known_le c

/-! ### Triple claims -/

section Triple
variable {p : S.Code} {q : Val → S.Code} {P : S.Know → S.iProp} {Q : Val → S.Know → S.iProp}

/-- A triple claim that the knowledge `G` holds runs at `G`, from what its precondition means at
`G`, from the mask of the claim or a larger one, at a program that is not a value, with what its
postcondition means at `G`; at every `G`, what is known included, and at all hypotheses of
coinduction. A wand, which `wp_apply` takes with the claim and the precondition,
`wp_apply Sig.known_wp_triple $$ Hc HP`, and whose side conditions it closes once the rule is
applied: the masks by `solve_ndisj`, the program by `rfl`. -/
theorem known_wp_triple [hp : p.Means P] [hq : ∀ v, (q v).Means (Q v)] {E' : NSet Name}
    {r g : Conf S.Base S.GF Exp Val → S.iProp} {Φ : Val → S.iProp}
    (hE : E ⊆ E' := by solve_ndisj) (hv : ToVal.toVal e = none := by rfl) :
    ⊢ G (S.tripleClaim E e p q) -∗ P G -∗ (∀ v, Q v G -∗ Φ v) -∗ S.gwpAt G r g E' e Φ := by
  have := Formula.gwp_run_triple (L := S.level) (G := G) (J' := S.callsAt G) (X := r) (Y := g)
    (p := p) (q := q) (Φ := Φ) CallSpec.le_union_left hE hv
  simp only [congrFun hp.pred_eq G, fun v => congrFun (hq v).pred_eq G] at this
  iintro Hc HP HΦ
  iapply this
  iframe

/-- A triple claim is known if its program `e` takes a pure step to `e'` (found by `pure_step`),
and at every generated knowledge `G`, from what the precondition means at `G`, the weakest
precondition of `e'` at `G`, with what the postcondition means, holds. In tactic mode:
`refine Sig.known_intro_pure_step_triple fun G _ => ?_`, then `iintro HP`. -/
theorem known_intro_pure_step_triple [hp : p.Means P] [hq : ∀ v, (q v).Means (Q v)]
    {R : S.iProp} {e' : Exp}
    (hR : ∀ G [S.Generated G], R ⊢ P G -∗ S.wpAt G E e' fun v => Q v G)
    (hstep : e -ᵖ-> e' := by pure_step) :
    R ⊢ S.known (S.tripleClaim E e p q) :=
  S.theory.known_intro_pure_step_triple hstep fun G hG => by
    simp only [congrFun hp.pred_eq G, fun v => congrFun (hq v).pred_eq G]
    exact @hR G ⟨hG⟩

/-- A triple claim is known by coinduction: if its program `e` takes a pure step to `e'` (found
by `pure_step`), and at every generated knowledge `G` at which `R` gives the claim itself, from
what the precondition means at `G`, the weakest precondition of `e'` at `G` holds. -/
theorem known_cofix_pure_step_triple [hp : p.Means P] [hq : ∀ v, (q v).Means (Q v)]
    {R : S.iProp} {e' : Exp}
    (hR : ∀ G [S.Generated G], (R ⊢ G (S.tripleClaim E e p q)) →
      R ⊢ P G -∗ S.wpAt G E e' fun v => Q v G)
    (hstep : e -ᵖ-> e' := by pure_step) :
    R ⊢ S.known (S.tripleClaim E e p q) :=
  S.theory.known_cofix_pure_step_triple hstep fun G hG hself => by
    simp only [congrFun hp.pred_eq G, fun v => congrFun (hq v).pred_eq G]
    exact @hR G ⟨hG⟩ hself

/-- The consequence: with the resource `R`, a known triple claim of `p` and `q` gives the known
triple claim of `p'` and `q'` about the same program at a larger mask, if at every generated
knowledge `G` the resource and what `p'` means give, after a masked update at the larger mask,
what `p` means and a wand from what `q` means to what `q'` means after a masked update at the mask
of the claim of `p`: the precondition is strengthened and the postcondition weakened. With no
precondition, `p` and `p'` are `True` (`S.callClaim`). -/
theorem known_consequence_triple {E' : NSet Name} {p' : S.Code} {q' : Val → S.Code}
    {P' : S.Know → S.iProp} {Q' : Val → S.Know → S.iProp} [hp : p.Means P]
    [hq : ∀ v, (q v).Means (Q v)] [hp' : p'.Means P'] [hq' : ∀ v, (q' v).Means (Q' v)]
    {R : S.iProp}
    (h : ∀ G [S.Generated G], R ∗ P' G ⊢
      S.fupdAt G E' E' iprop(P G ∗ ∀ v, Q v G -∗ S.fupdAt G E E (Q' v G)))
    (hE : E ⊆ E' := by solve_ndisj) :
    R ⊢ S.known (S.tripleClaim E e p q) -∗ S.known (S.tripleClaim E' e p' q') :=
  wand_intro <| S.theory.known_consequence_triple hE fun G hG => by
    simp only [congrFun hp.pred_eq G, fun v => congrFun (hq v).pred_eq G,
      congrFun hp'.pred_eq G, fun v => congrFun (hq' v).pred_eq G]
    exact @h G ⟨hG⟩

end Triple

/-! ### Call claims, the triple claims with no precondition -/

section Call
variable {p : Val → S.Code} {P : Val → S.Know → S.iProp}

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
theorem known_intro_pure_step [h : ∀ v, (p v).Means (P v)] {R : S.iProp} {e' : Exp}
    (hR : ∀ G [S.Generated G], R ⊢ S.wpAt G E e' fun v => P v G)
    (hstep : e -ᵖ-> e' := by pure_step) :
    R ⊢ S.known (S.callClaim E e p) :=
  S.theory.known_intro_pure_step hstep fun G hG => by
    have hP : (fun v => (p v).pred G) = fun v => P v G :=
      funext fun v => congrFun (h v).pred_eq G
    exact hP ▸ @hR G ⟨hG⟩

/-- A call claim is known by coinduction: if its program `e` takes a pure step to `e'` (found by
`pure_step`), and at every generated knowledge `G` at which `R` gives the claim itself, the
weakest precondition of `e'` at `G` holds. -/
theorem known_cofix_pure_step [h : ∀ v, (p v).Means (P v)] {R : S.iProp} {e' : Exp}
    (hR : ∀ G [S.Generated G], (R ⊢ G (S.callClaim E e p)) →
      R ⊢ S.wpAt G E e' fun v => P v G)
    (hstep : e -ᵖ-> e' := by pure_step) :
    R ⊢ S.known (S.callClaim E e p) :=
  S.theory.known_cofix_pure_step hstep fun G hG hself => by
    have hP : (fun v => (p v).pred G) = fun v => P v G :=
      funext fun v => congrFun (h v).pred_eq G
    exact hP ▸ @hR G ⟨hG⟩ hself

end Call

/-! ### Total triple claims -/

section Total
variable {n : Nat}

/-- A known total triple claim gives its total weakest precondition at what is known, from what its
precondition means there, with what its postcondition means there. -/
theorem known_twp_triple (E : NSet Name) (e : Exp) (n : Nat) (p : S.Code) (q : Val → S.Code)
    {P : S.Know → S.iProp} {Q : Val → S.Know → S.iProp} [hp : p.Means P]
    [hq : ∀ v, (q v).Means (Q v)] :
    S.known (S.totalTripleClaim E e n p q) ⊢ P S.known -∗ S.twp E e fun v => Q v S.known := by
  have := Theory.known_twp_triple (T := S.theory) E e n p q
  simp only [congrFun hp.pred_eq S.known, fun v => congrFun (hq v).pred_eq S.known] at this
  exact this

/-- A total triple claim of the measure `n` is known if, at every generated knowledge `G` at which
the total triple claims of `G` of smaller measures give their total weakest preconditions, from
what the precondition means at `G`, its total weakest precondition at `G` holds, with what the
postcondition means. -/
theorem known_of_twp_triple {p : S.Code} {q : Val → S.Code} {P : S.Know → S.iProp}
    {Q : Val → S.Know → S.iProp} [hp : p.Means P] [hq : ∀ v, (q v).Means (Q v)] {R : S.iProp}
    (hR : ∀ G [S.Generated G],
      (∀ (E' : NSet Name) (e' : Exp) (m : Nat) (p' : S.Code) (q' : Val → S.Code)
        {P' : S.Know → S.iProp} {Q' : Val → S.Know → S.iProp} [p'.Means P']
        [∀ v, (q' v).Means (Q' v)], m < n →
        G (S.totalTripleClaim E' e' m p' q') ⊢ P' G -∗ S.twpAt G E' e' fun v => Q' v G) →
      R ⊢ P G -∗ S.twpAt G E e fun v => Q v G) :
    R ⊢ S.known (S.totalTripleClaim E e n p q) :=
  S.theory.known_of_twp_triple fun G hG hrun => by
    simp only [congrFun hp.pred_eq G, fun v => congrFun (hq v).pred_eq G]
    refine @hR G ⟨hG⟩ fun E' e' m p' q' P' Q' hp' hq' hm => ?_
    have := hrun E' e' m p' q' hm
    simp only [congrFun hp'.pred_eq G, fun v => congrFun (hq' v).pred_eq G] at this
    exact this

variable {p : Val → S.Code} {P : Val → S.Know → S.iProp}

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
theorem known_of_twp [h : ∀ v, (p v).Means (P v)] {R : S.iProp}
    (hR : ∀ G [S.Generated G],
      (∀ (E' : NSet Name) (e' : Exp) (m : Nat) (q : Val → S.Code) {Q : Val → S.Know → S.iProp}
        [∀ v, (q v).Means (Q v)], m < n →
        G (S.totalCallClaim E' e' m q) ⊢ S.twpAt G E' e' fun v => Q v G) →
      R ⊢ S.twpAt G E e fun v => P v G) :
    R ⊢ S.known (S.totalCallClaim E e n p) :=
  S.theory.known_of_twp fun G hG hrun => by
    have hP : (fun v => (p v).pred G) = fun v => P v G :=
      funext fun v => congrFun (h v).pred_eq G
    refine hP ▸ @hR G ⟨hG⟩ fun E' e' m q Q hQ hm => ?_
    have hQ' : (fun v => (q v).pred G) = fun v => Q v G :=
      funext fun v => congrFun (hQ v).pred_eq G
    exact hQ' ▸ hrun E' e' m q hm

end Total

end Sig

end NoStepIndex

end
