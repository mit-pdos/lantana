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
it holds at a knowledge `G` as `G c`, and at what is known as `S.known c`.

The rules a user applies to them are stated with what the codes mean as the user wrote them
(`[p.Means P]`, `Model/Formula/Meaning.lean`): a known call claim gives its weakest precondition
(`Sig.known_wp`, `Sig.known_wp_wand`), and is known from it at every generated knowledge
(`Sig.known_of_wp`), or from a pure step of its program into a weakest precondition at the calls
at that knowledge, the runs of the call claims it holds (`Sig.callsAt`, `Sig.gwp_run`), with the
claim itself among them for a recursive program (`Sig.known_intro_pure_step`,
`Sig.known_cofix_pure_step`); a known total call claim gives its total weakest precondition
(`Sig.known_twp`), and is known from it at every generated knowledge at which the claims of
smaller measures run (`Sig.known_of_twp`). The stored updates are `Sig.storedUpdate_intro` and
`Sig.storedUpdate_elim` (`HeapLang/Sig/Invariants.lean`). The programs that store functions and
call themselves through a cell, Landin's factorial and the callback that stores itself, use them
in `Examples/Sig/Knot.lean`.

## Main statements
`Sig.callClaim`, `Sig.totalCallClaim`, `Sig.storedUpdateClaim`, `Sig.known_wp`,
`Sig.known_of_wp`, `Sig.known_intro_pure_step`, `Sig.known_cofix_pure_step`, `Sig.gwp_run`,
`Sig.known_twp`, `Sig.known_of_twp` -/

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

/-- The calls at the knowledge `G`: a run of a call claim that `G` holds (the licence of `G`),
against which the reduct of a pure step of a call claim runs. -/
abbrev callsAt (G : S.Know) : CallSpec S.Base S.GF Exp Val :=
  callsRelative S.level ∅ G

end Words

/-! ## The rules, with what the codes mean -/

variable {S : Sig} {G : S.Know} {E : NSet Name} {e : Exp} {p : Val → S.Code}
  {P : Val → S.Know → S.iProp}

/-- A known call claim gives its weakest precondition at what is known, with what its
postcondition means there. -/
theorem known_wp (E : NSet Name) (e : Exp) (p : Val → S.Code) [h : ∀ v, (p v).Means (P v)] :
    S.known (S.callClaim E e p) ⊢ S.wp E e fun v => P v S.known := by
  have hP : (fun v => (p v).pred S.known) = fun v => P v S.known :=
    funext fun v => congrFun (h v).pred_eq S.known
  exact hP ▸ S.theory.known_wp E e p

/-- A known call claim gives its weakest precondition at what is known, for every postcondition
that what its own means gives: a wand, so that `iapply Sig.known_wp_wand $$ H` (or `wp_apply`)
finds the claim, and its meaning, in the hypothesis `H`. -/
theorem known_wp_wand [h : ∀ v, (p v).Means (P v)] {Φ : Val → S.iProp} :
    ⊢ S.known (S.callClaim E e p) -∗ (∀ v, P v S.known -∗ Φ v) -∗ S.wp E e Φ := by
  have hP : ∀ v, (p v).pred S.known = P v S.known := fun v => congrFun (h v).pred_eq S.known
  have := S.theory.known_wp_wand (E := E) (e := e) (p := p) (Φ := Φ)
  simp only [hP] at this
  exact wand_intro (wand_intro (sep_assoc.1.trans (emp_sep.1.trans this)))

/-- A call claim is known if its weakest precondition, with what its postcondition means, holds
at every generated knowledge `G`. -/
theorem known_of_wp [h : ∀ v, (p v).Means (P v)] {Q : S.iProp}
    (hQ : ∀ G, S.theory.Generated G → Q ⊢ S.wpAt G E e fun v => P v G) :
    Q ⊢ S.known (S.callClaim E e p) :=
  S.theory.known_of_wp fun G hG => by
    have hP : (fun v => (p v).pred G) = fun v => P v G :=
      funext fun v => congrFun (h v).pred_eq G
    exact hP ▸ hQ G hG

/-- A call claim is known if its program takes a pure step to `e'`, and at every generated
knowledge `G` the weakest precondition of `e'` at the calls at `G`, with what its postcondition
means, holds. -/
theorem known_intro_pure_step [h : ∀ v, (p v).Means (P v)] {Q : S.iProp} {e' : Exp}
    (hstep : e -ᵖ-> e')
    (hQ : ∀ G, S.theory.Generated G →
      Q ⊢ S.gwpAt G (S.callsAt G) noHyp noHyp E e' fun v => P v G) :
    Q ⊢ S.known (S.callClaim E e p) :=
  S.theory.known_intro_pure_step hstep fun G hG => by
    have hP : (fun v => (p v).pred G) = fun v => P v G :=
      funext fun v => congrFun (h v).pred_eq G
    exact hP ▸ hQ G hG

/-- A call claim is known by coinduction: if its program takes a pure step to `e'`, and at every
generated knowledge `G` at which `Q` gives the claim itself, the weakest precondition of `e'` at
the calls at `G` holds. -/
theorem known_cofix_pure_step [h : ∀ v, (p v).Means (P v)] {Q : S.iProp} {e' : Exp}
    (hstep : e -ᵖ-> e')
    (hQ : ∀ G, S.theory.Generated G → (Q ⊢ G (S.callClaim E e p)) →
      Q ⊢ S.gwpAt G (S.callsAt G) noHyp noHyp E e' fun v => P v G) :
    Q ⊢ S.known (S.callClaim E e p) :=
  S.theory.known_cofix_pure_step hstep fun G hG hself => by
    have hP : (fun v => (p v).pred G) = fun v => P v G :=
      funext fun v => congrFun (h v).pred_eq G
    exact hP ▸ hQ G hG hself

/-- At the calls at `G`, a call claim that `G` holds runs: from the mask of the claim or a larger
one, at a program that is not a value, with what its postcondition means at `G`. In the form of
`Sig.known_wp_wand`, which `wp_apply` takes with the claim: `wp_apply Sig.gwp_run (e := e) hE rfl
$$ Hc`. -/
theorem gwp_run [h : ∀ v, (p v).Means (P v)] {E' : NSet Name}
    {r g : Conf S.Base S.GF Exp Val → S.iProp} {Φ : Val → S.iProp} (hE : E ⊆ E')
    (hv : ToVal.toVal e = none) :
    ⊢ G (S.callClaim E e p) -∗ (∀ v, P v G -∗ Φ v) -∗ S.gwpAt G (S.callsAt G) r g E' e Φ := by
  have hP : ∀ v, (p v).pred G = P v G := fun v => congrFun (h v).pred_eq G
  have := Formula.gwp_run (L := S.level) (G := G) (J' := S.callsAt G) (X := r) (Y := g) (p := p)
    (Φ := Φ) CallSpec.le_union_left hE hv
  simp only [hP] at this
  exact wand_intro (wand_intro (sep_assoc.1.trans (emp_sep.1.trans this)))

/-- A known total call claim gives its total weakest precondition at what is known, with what its
postcondition means there. -/
theorem known_twp (E : NSet Name) (e : Exp) (n : Nat) (p : Val → S.Code)
    [h : ∀ v, (p v).Means (P v)] :
    S.known (S.totalCallClaim E e n p) ⊢ S.twp E e fun v => P v S.known := by
  have hP : (fun v => (p v).pred S.known) = fun v => P v S.known :=
    funext fun v => congrFun (h v).pred_eq S.known
  exact hP ▸ Theory.known_twp E e n p

/-- A total call claim of the measure `n` is known if its total weakest precondition, with what its
postcondition means, holds at every generated knowledge `G` at which the total call claims of
smaller measures give theirs. -/
theorem known_of_twp {n : Nat} [h : ∀ v, (p v).Means (P v)] {Q : S.iProp}
    (hQ : ∀ G, S.theory.Generated G →
      (∀ (E' : NSet Name) (e' : Exp) (m : Nat) (q : Val → S.Code), m < n →
        G (S.totalCallClaim E' e' m q) ⊢ S.twpAt G E' e' fun v => (q v).pred G) →
      Q ⊢ S.twpAt G E e fun v => P v G) :
    Q ⊢ S.known (S.totalCallClaim E e n p) :=
  S.theory.known_of_twp fun G hG hrun => by
    have hP : (fun v => (p v).pred G) = fun v => P v G :=
      funext fun v => congrFun (h v).pred_eq G
    exact hP ▸ hQ G hG hrun

end Sig

end NoStepIndex

end
