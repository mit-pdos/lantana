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

The rules a user applies to them are stated with the reading of the codes (`Code.Reads`), the
propositions a user writes: a known call claim gives its weakest precondition (`Sig.known_wp`,
`Sig.known_wp_wand`), and is known from it at every generated knowledge (`Sig.known_of_plain`);
a known total call claim gives its total weakest precondition (`Sig.known_twp`), and is known from
it at every generated knowledge at which the claims of smaller measures run
(`Sig.known_of_twp`). The stored updates are `Sig.storedUpdate_intro` and `Sig.storedUpdate_elim`
(`HeapLang/Sig/Invariants.lean`).

## Main statements
`Sig.callClaim`, `Sig.totalCallClaim`, `Sig.storedUpdateClaim`, `Sig.known_wp`,
`Sig.known_of_plain`, `Sig.known_twp`, `Sig.known_of_twp` -/

@[expose] public noncomputable section

namespace NoStepIndex
open Iris Iris.BI
open Iris.ProgramLogic Iris.ProgramLogic.Language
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

/-! ## The rules, with the reading of the codes -/

variable {S : Sig} {G : S.Know} {E : NSet Name} {e : Exp} {p : Val → S.Code}
  {P : Val → S.Know → S.iProp}

/-- A known call claim gives its weakest precondition at what is known, with the reading of its
postcondition there. -/
theorem known_wp (E : NSet Name) (e : Exp) (p : Val → S.Code) [h : ∀ v, (p v).Reads (P v)] :
    S.known (S.callClaim E e p) ⊢ S.wp E e fun v => P v S.known := by
  have hP : (fun v => (p v).pred S.known) = fun v => P v S.known :=
    funext fun v => congrFun (h v).pred_eq S.known
  exact hP ▸ S.theory.known_wp E e p

/-- A known call claim gives its weakest precondition at what is known, for every postcondition
that the reading of its own gives: a wand, so that `iapply Sig.known_wp_wand $$ H` (or
`wp_apply`) finds the claim, and the reading, in the hypothesis `H`. -/
theorem known_wp_wand [h : ∀ v, (p v).Reads (P v)] {Φ : Val → S.iProp} :
    ⊢ S.known (S.callClaim E e p) -∗ (∀ v, P v S.known -∗ Φ v) -∗ S.wp E e Φ := by
  have hP : ∀ v, (p v).pred S.known = P v S.known := fun v => congrFun (h v).pred_eq S.known
  have := S.theory.known_wp_wand (E := E) (e := e) (p := p) (Φ := Φ)
  simp only [hP] at this
  exact wand_intro (wand_intro (sep_assoc.1.trans (emp_sep.1.trans this)))

/-- A call claim is known if its weakest precondition, with the reading of its postcondition,
holds at every generated knowledge `G`. -/
theorem known_of_plain [h : ∀ v, (p v).Reads (P v)] {Q : S.iProp}
    (hQ : ∀ G, S.theory.Generated G → Q ⊢ S.wpAt G ∅ E e fun v => P v G) :
    Q ⊢ S.known (S.callClaim E e p) :=
  S.theory.known_of_plain fun G hG => by
    have hP : (fun v => (p v).pred G) = fun v => P v G :=
      funext fun v => congrFun (h v).pred_eq G
    exact hP ▸ hQ G hG

/-- A known total call claim gives its total weakest precondition at what is known, with the
reading of its postcondition there. -/
theorem known_twp (E : NSet Name) (e : Exp) (n : Nat) (p : Val → S.Code)
    [h : ∀ v, (p v).Reads (P v)] :
    S.known (S.totalCallClaim E e n p) ⊢ S.twp E e fun v => P v S.known := by
  have hP : (fun v => (p v).pred S.known) = fun v => P v S.known :=
    funext fun v => congrFun (h v).pred_eq S.known
  exact hP ▸ Theory.known_twp E e n p

/-- A total call claim of the measure `n` is known if its total weakest precondition, with the
reading of its postcondition, holds at every generated knowledge `G` at which the total call
claims of smaller measures give theirs. -/
theorem known_of_twp {n : Nat} [h : ∀ v, (p v).Reads (P v)] {Q : S.iProp}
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
