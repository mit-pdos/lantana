module

public import NoStepIndex.HeapLang.Sig.Adequacy
public import NoStepIndex.HeapLang.Tactics

/-! # The standard claims of a signature

A claim is a datum, not a proposition, which a user stores in a code: it holds at a knowledge `G` as
`G c`, written `known[G](c)`, and at what is known as `S.known c`, written `known(c)`. The asks of a
signature hold the triple claims (`S.tripleClaim`), the call claims with no precondition
(`S.callClaim`), their total forms with a measure, and the stored updates. A claim is known from a
pure step of its program, found by `pure_step`, and the weakest precondition of the reduct at every
generated knowledge `G`, where the claims of `G` run: the claim itself among them
(`Sig.known_cofix_pure_step`), or a family of claims together (`Sig.known_cofix_map_pure_step`).
The step replaces Iris's later: before it the claims of `G` do not run. A claim that `G` holds runs
at `G` (`Sig.known_wp`). The rules take the codes by what they mean (`[p.Means P]`), each also for
triple claims (`_triple`). See `docs/no-step-index-usage.md` §7.

## Main statements
`Sig.tripleClaim`, `Sig.callClaim`, `Sig.known_le`, `Sig.known_wp`, `Sig.known_intro_pure_step`,
`Sig.known_cofix_pure_step`, `Sig.known_cofix_map_pure_step`, `Sig.known_consequence_triple`,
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

/-- The triple claim: from the precondition `p`, the program `e` runs from the mask `E`, and a value
`v` it returns satisfies the code `q v`. -/
abbrev tripleClaim (E : NSet Name) (e : Exp) (p : S.Code) (q : Val → S.Code) : S.Claim :=
  Claim.inject (Code.tripleClaim E e p q)

/-- The call claim, the triple claim with no precondition: the program `e` runs from the mask `E`,
and a value `v` it returns satisfies the code `p v`. -/
abbrev callClaim (E : NSet Name) (e : Exp) (p : Val → S.Code) : S.Claim :=
  Claim.inject (Code.callClaim E e p)

/-- The total triple claim of the measure `n`: from the precondition `p`, the program `e`
terminates from the mask `E`, and a value `v` it returns satisfies the code `q v`. -/
abbrev totalTripleClaim (E : NSet Name) (e : Exp) (n : Nat) (p : S.Code) (q : Val → S.Code) :
    S.Claim :=
  Claim.inject (Code.totalTripleClaim E e n p q)

/-- The total call claim of the measure `n`, the total triple claim with no precondition. -/
abbrev totalCallClaim (E : NSet Name) (e : Exp) (n : Nat) (p : Val → S.Code) : S.Claim :=
  Claim.inject (Code.totalCallClaim E e n p)

/-- The stored update: the masked update from `E₁` to `E₂` of the code `p`. -/
abbrev storedUpdateClaim (E₁ E₂ : NSet Name) (p : S.Code) : S.Claim :=
  Claim.inject (Code.storedUpdateClaim E₁ E₂ p)

end Words

/-! ## The rules, with what the codes mean -/

variable {S : Sig} {G : S.Know} {E : NSet Name} {e : Exp}

theorem known_le [h : S.Generated G] (c : S.Claim) : S.known c ⊢ G c :=
  h.generated.known_le c

/-- `iexact`, `iapply` and `$$` take a known claim where a claim of a generated `G` is expected. -/
instance fromAssumption_known [S.Generated G] (p : Bool) (c : S.Claim) :
    Iris.ProofMode.FromAssumption p .in (S.known c) (G c) where
  from_assumption := intuitionisticallyIf_elim.trans (known_le c)

/-- A Lean hypothesis `emp ⊢ P` is asserted as `P`, as `⊢ P` is: `ihave H := h` at the claims of a
family held at `emp` (`Sig.known_cofix_map_pure_step` at `R j := emp`). -/
instance (priority := default + 5) asEmpValid_emp_entails (io ioP : Iris.ProofMode.InOut)
    (P : S.iProp) : Iris.ProofMode.AsEmpValid0 .into (emp ⊢ P) io S.iProp inferInstance ioP P where
  as_emp_valid_0 := ⟨⟨fun _ h => h, fun h => nomatch h⟩⟩

/-! ### Triple claims -/

section Triple
variable {p : S.Code} {q : Val → S.Code} {P : S.Know → S.iProp} {Q : Val → S.Know → S.iProp}

/-- A triple claim that `G` holds runs at `G`, at every `G`, what is known included:
`wp_apply Sig.known_wp_triple $$ Hc HP`. -/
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

private theorem wand_of_triple {G : S.Know} {E : NSet Name} {e : Exp} {R A : S.iProp}
    {B : Val → S.iProp}
    (h : ∀ {r g : Conf S.Base S.GF Exp Val → S.iProp},
      ⊢ ∀ Φ, R ∗ A -∗ (∀ v, B v -∗ Φ v) -∗ S.gwpAt G r g E e Φ) :
    R ⊢ A -∗ S.wpAt G E e B := by
  iintro HR HA
  iapply h $$ %B [$HR $HA]
  iintro %v HB
  iexact HB

/-- `Sig.known_intro_pure_step_triple` with a wand from the precondition as premise. -/
theorem known_intro_pure_step_triple_wand [hp : p.Means P] [hq : ∀ v, (q v).Means (Q v)]
    {R : S.iProp} {e' : Exp}
    (hR : ∀ G [S.Generated G], R ⊢ P G -∗ S.wpAt G E e' fun v => Q v G)
    (hstep : e -ᵖ-> e' := by pure_step) :
    R ⊢ S.known (S.tripleClaim E e p q) :=
  S.theory.known_intro_pure_step_triple hstep fun G hG => by
    simp only [congrFun hp.pred_eq G, fun v => congrFun (hq v).pred_eq G]
    exact @hR G ⟨hG⟩

/-- A triple claim is known from a pure step of its program to `e'`, found by `pure_step`, and the
triple of `e'` at every generated knowledge `G`. -/
theorem known_intro_pure_step_triple [p.Means P] [∀ v, (q v).Means (Q v)] {R : S.iProp}
    {e' : Exp}
    (hR : ∀ G [S.Generated G] {r g : Conf S.Base S.GF Exp Val → S.iProp},
      ⊢ ∀ Φ, R ∗ P G -∗ (∀ v, Q v G -∗ Φ v) -∗ S.gwpAt G r g E e' Φ)
    (hstep : e -ᵖ-> e' := by pure_step) :
    R ⊢ S.known (S.tripleClaim E e p q) :=
  known_intro_pure_step_triple_wand (fun G _ => wand_of_triple (hR G)) hstep

/-- `Sig.known_cofix_map_pure_step_triple` with a wand from the precondition as premise. -/
theorem known_cofix_map_pure_step_triple_wand {α : Type _} {E : α → NSet Name} {e e' : α → Exp}
    {p : α → S.Code} {q : α → Val → S.Code} {P : α → S.Know → S.iProp}
    {Q : α → Val → S.Know → S.iProp} [hp : ∀ i, (p i).Means (P i)]
    [hq : ∀ i v, (q i v).Means (Q i v)] {R : α → S.iProp}
    (hR : ∀ G [S.Generated G], (∀ j, R j ⊢ G (S.tripleClaim (E j) (e j) (p j) (q j))) →
      ∀ i, R i ⊢ P i G -∗ S.wpAt G (E i) (e' i) fun v => Q i v G)
    (hstep : ∀ i, e i -ᵖ-> e' i) (i : α) :
    R i ⊢ S.known (S.tripleClaim (E i) (e i) (p i) (q i)) :=
  S.theory.known_cofix_map (fun i => S.tripleClaim (E i) (e i) (p i) (q i))
    (fun G hG hself i => by
      have := @hR G ⟨hG⟩ hself i
      simp only [← congrFun (hp i).pred_eq G, ← fun v => congrFun (hq i v).pred_eq G] at this
      exact this.trans (S.theory.valid_of_pure_step_triple (hstep i))) i

/-- A family of triple claims is known together, by coinduction: each premise is at a `G` at which
every `R j` gives the claim of `j`. For programs whose proofs need each other. -/
theorem known_cofix_map_pure_step_triple {α : Type _} {E : α → NSet Name} {e e' : α → Exp}
    {p : α → S.Code} {q : α → Val → S.Code} {P : α → S.Know → S.iProp}
    {Q : α → Val → S.Know → S.iProp} [∀ i, (p i).Means (P i)] [∀ i v, (q i v).Means (Q i v)]
    {R : α → S.iProp}
    (hR : ∀ G [S.Generated G], (∀ j, R j ⊢ G (S.tripleClaim (E j) (e j) (p j) (q j))) →
      ∀ i {r g : Conf S.Base S.GF Exp Val → S.iProp},
        ⊢ ∀ Φ, R i ∗ P i G -∗ (∀ v, Q i v G -∗ Φ v) -∗ S.gwpAt G r g (E i) (e' i) Φ)
    (hstep : ∀ i, e i -ᵖ-> e' i) (i : α) :
    R i ⊢ S.known (S.tripleClaim (E i) (e i) (p i) (q i)) :=
  known_cofix_map_pure_step_triple_wand (fun G _ hself i => wand_of_triple (hR G hself i)) hstep i

/-- `Sig.known_cofix_pure_step_triple` with a wand from the precondition as premise. -/
theorem known_cofix_pure_step_triple_wand [p.Means P] [∀ v, (q v).Means (Q v)] {R : S.iProp}
    {e' : Exp}
    (hR : ∀ G [S.Generated G], (R ⊢ G (S.tripleClaim E e p q)) →
      R ⊢ P G -∗ S.wpAt G E e' fun v => Q v G)
    (hstep : e -ᵖ-> e' := by pure_step) :
    R ⊢ S.known (S.tripleClaim E e p q) :=
  known_cofix_map_pure_step_triple_wand (p := fun _ => p) (q := fun _ => q)
    (fun G _ hself _ => hR G (hself ())) (fun _ => hstep) ()

/-- A triple claim is known by coinduction: the premise is at a `G` at which `R` gives the claim
itself. -/
theorem known_cofix_pure_step_triple [p.Means P] [∀ v, (q v).Means (Q v)] {R : S.iProp}
    {e' : Exp}
    (hR : ∀ G [S.Generated G], (R ⊢ G (S.tripleClaim E e p q)) →
      ∀ {r g : Conf S.Base S.GF Exp Val → S.iProp},
        ⊢ ∀ Φ, R ∗ P G -∗ (∀ v, Q v G -∗ Φ v) -∗ S.gwpAt G r g E e' Φ)
    (hstep : e -ᵖ-> e' := by pure_step) :
    R ⊢ S.known (S.tripleClaim E e p q) :=
  known_cofix_pure_step_triple_wand (fun G _ hself => wand_of_triple (hR G hself)) hstep

/-- The consequence: a known triple claim gives one of the same program at a larger mask, with a
stronger precondition and a weaker postcondition; for call claims, `p` and `p'` are `True`. -/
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

/-- A call claim that `G` holds runs at `G`, at every `G`, what is known included:
`wp_apply Sig.known_wp $$ Hc`. -/
theorem known_wp [h : ∀ v, (p v).Means (P v)] {E' : NSet Name}
    {r g : Conf S.Base S.GF Exp Val → S.iProp} {Φ : Val → S.iProp}
    (hE : E ⊆ E' := by solve_ndisj) (hv : ToVal.toVal e = none := by rfl) :
    ⊢ G (S.callClaim E e p) -∗ (∀ v, P v G -∗ Φ v) -∗ S.gwpAt G r g E' e Φ := by
  have hP : ∀ v, (p v).pred G = P v G := fun v => congrFun (h v).pred_eq G
  have := Formula.gwp_run (L := S.level) (G := G) (J' := S.callsAt G) (X := r) (Y := g) (p := p)
    (Φ := Φ) CallSpec.le_union_left hE hv
  simp only [hP] at this
  exact wand_intro (wand_intro (sep_assoc.1.trans (emp_sep.1.trans this)))

/-- A call claim is known from a pure step of its program to `e'`, found by `pure_step`, and the
weakest precondition of `e'` at every generated knowledge `G`. -/
theorem known_intro_pure_step [h : ∀ v, (p v).Means (P v)] {R : S.iProp} {e' : Exp}
    (hR : ∀ G [S.Generated G], R ⊢ S.wpAt G E e' fun v => P v G)
    (hstep : e -ᵖ-> e' := by pure_step) :
    R ⊢ S.known (S.callClaim E e p) :=
  S.theory.known_intro_pure_step hstep fun G hG => by
    have hP : (fun v => (p v).pred G) = fun v => P v G :=
      funext fun v => congrFun (h v).pred_eq G
    exact hP ▸ @hR G ⟨hG⟩

/-- A family of call claims is known together, by coinduction: each premise is at a `G` at which
every `R j` gives the claim of `j`. -/
theorem known_cofix_map_pure_step {α : Type _} {E : α → NSet Name} {e e' : α → Exp}
    {p : α → Val → S.Code} {P : α → Val → S.Know → S.iProp} [h : ∀ i v, (p i v).Means (P i v)]
    {R : α → S.iProp}
    (hR : ∀ G [S.Generated G], (∀ j, R j ⊢ G (S.callClaim (E j) (e j) (p j))) →
      ∀ i, R i ⊢ S.wpAt G (E i) (e' i) fun v => P i v G)
    (hstep : ∀ i, e i -ᵖ-> e' i) (i : α) :
    R i ⊢ S.known (S.callClaim (E i) (e i) (p i)) :=
  S.theory.known_cofix_map (fun i => S.callClaim (E i) (e i) (p i))
    (fun G hG hself i => by
      have hP : (fun v => (p i v).pred G) = fun v => P i v G :=
        funext fun v => congrFun (h i v).pred_eq G
      exact (hP ▸ @hR G ⟨hG⟩ hself i).trans (S.theory.valid_of_pure_step (hstep i))) i

/-- A call claim is known by coinduction: the premise is at a `G` at which `R` gives the claim
itself. -/
theorem known_cofix_pure_step [∀ v, (p v).Means (P v)] {R : S.iProp} {e' : Exp}
    (hR : ∀ G [S.Generated G], (R ⊢ G (S.callClaim E e p)) →
      R ⊢ S.wpAt G E e' fun v => P v G)
    (hstep : e -ᵖ-> e' := by pure_step) :
    R ⊢ S.known (S.callClaim E e p) :=
  known_cofix_map_pure_step (p := fun _ => p) (fun G _ hself _ => hR G (hself ()))
    (fun _ => hstep) ()

end Call

/-! ### Total triple claims -/

section Total
variable {n : Nat}

/-- A known total triple claim runs at what is known: `wp_apply Sig.known_twp_triple $$ Hc HP`. -/
theorem known_twp_triple {p : S.Code} {q : Val → S.Code} {P : S.Know → S.iProp}
    {Q : Val → S.Know → S.iProp} [hp : p.Means P] [hq : ∀ v, (q v).Means (Q v)]
    {Φ : Val → S.iProp} :
    ⊢ S.known (S.totalTripleClaim E e n p q) -∗ P S.known -∗ (∀ v, Q v S.known -∗ Φ v) -∗
      S.twp E e Φ := by
  have := Theory.known_twp_triple (T := S.theory) E e n p q
  simp only [congrFun hp.pred_eq S.known, fun v => congrFun (hq v).pred_eq S.known] at this
  iintro Hc HP HΦ
  iapply twp_wand
  isplitr [HΦ]
  · iapply this $$ Hc HP
  · iexact HΦ

/-- `Sig.known_of_twp_triple` with a wand from the precondition as premise. -/
theorem known_of_twp_triple_wand {p : S.Code} {q : Val → S.Code} {P : S.Know → S.iProp}
    {Q : Val → S.Know → S.iProp} [hp : p.Means P] [hq : ∀ v, (q v).Means (Q v)] {R : S.iProp}
    (hR : ∀ G [S.Generated G],
      (∀ {E' : NSet Name} {e' : Exp} {m : Nat} {p' : S.Code} {q' : Val → S.Code}
        {P' : S.Know → S.iProp} {Q' : Val → S.Know → S.iProp} [p'.Means P']
        [∀ v, (q' v).Means (Q' v)] {Φ : Val → S.iProp}, m < n →
        ⊢ G (S.totalTripleClaim E' e' m p' q') -∗ P' G -∗ (∀ v, Q' v G -∗ Φ v) -∗
          S.twpAt G E' e' Φ) →
      R ⊢ P G -∗ S.twpAt G E e fun v => Q v G) :
    R ⊢ S.known (S.totalTripleClaim E e n p q) :=
  S.theory.known_of_twp_triple fun G hG hrun => by
    simp only [congrFun hp.pred_eq G, fun v => congrFun (hq v).pred_eq G]
    refine @hR G ⟨hG⟩ fun {E' e' m p' q' P' Q'} hp' hq' {Φ} hm => ?_
    have := hrun E' e' m p' q' hm
    simp only [congrFun hp'.pred_eq G, fun v => congrFun (hq' v).pred_eq G] at this
    iintro Hc HP HΦ
    iapply twp_wand
    isplitr [HΦ]
    · iapply this $$ Hc HP
    · iexact HΦ

/-- A total triple claim of the measure `n` is known from its total triple at every generated `G`
at which the total triple claims of smaller measures run: `iapply hrun hm $$ Hc HP HΦ`. -/
theorem known_of_twp_triple {p : S.Code} {q : Val → S.Code} {P : S.Know → S.iProp}
    {Q : Val → S.Know → S.iProp} [p.Means P] [∀ v, (q v).Means (Q v)] {R : S.iProp}
    (hR : ∀ G [S.Generated G],
      (∀ {E' : NSet Name} {e' : Exp} {m : Nat} {p' : S.Code} {q' : Val → S.Code}
        {P' : S.Know → S.iProp} {Q' : Val → S.Know → S.iProp} [p'.Means P']
        [∀ v, (q' v).Means (Q' v)] {Φ : Val → S.iProp}, m < n →
        ⊢ G (S.totalTripleClaim E' e' m p' q') -∗ P' G -∗ (∀ v, Q' v G -∗ Φ v) -∗
          S.twpAt G E' e' Φ) →
      ⊢ ∀ Φ, R ∗ P G -∗ (∀ v, Q v G -∗ Φ v) -∗ S.twpAt G E e Φ) :
    R ⊢ S.known (S.totalTripleClaim E e n p q) :=
  known_of_twp_triple_wand fun G _ hrun => by
    iintro HR HP
    iapply hR G hrun $$ %(fun v => Q v G) [$HR $HP]
    iintro %v HQ
    iexact HQ

variable {p : Val → S.Code} {P : Val → S.Know → S.iProp}

/-- A known total call claim runs at what is known: `wp_apply Sig.known_twp $$ Hc`. -/
theorem known_twp [h : ∀ v, (p v).Means (P v)] {Φ : Val → S.iProp} :
    ⊢ S.known (S.totalCallClaim E e n p) -∗ (∀ v, P v S.known -∗ Φ v) -∗ S.twp E e Φ := by
  have hP : (fun v => (p v).pred S.known) = fun v => P v S.known :=
    funext fun v => congrFun (h v).pred_eq S.known
  have := hP ▸ Theory.known_twp (T := S.theory) E e n p
  iintro Hc HΦ
  iapply twp_wand
  isplitr [HΦ]
  · iapply this $$ Hc
  · iexact HΦ

/-- A total call claim of the measure `n` is known from its total weakest precondition at every
generated `G` at which the total call claims of smaller measures run. -/
theorem known_of_twp [h : ∀ v, (p v).Means (P v)] {R : S.iProp}
    (hR : ∀ G [S.Generated G],
      (∀ {E' : NSet Name} {e' : Exp} {m : Nat} {q : Val → S.Code} {Q : Val → S.Know → S.iProp}
        [∀ v, (q v).Means (Q v)] {Φ : Val → S.iProp}, m < n →
        ⊢ G (S.totalCallClaim E' e' m q) -∗ (∀ v, Q v G -∗ Φ v) -∗ S.twpAt G E' e' Φ) →
      R ⊢ S.twpAt G E e fun v => P v G) :
    R ⊢ S.known (S.totalCallClaim E e n p) :=
  S.theory.known_of_twp fun G hG hrun => by
    have hP : (fun v => (p v).pred G) = fun v => P v G :=
      funext fun v => congrFun (h v).pred_eq G
    refine hP ▸ @hR G ⟨hG⟩ fun {E' e' m q Q} hQ {Φ} hm => ?_
    have hQ' : (fun v => (q v).pred G) = fun v => Q v G :=
      funext fun v => congrFun (hQ v).pred_eq G
    have := hQ' ▸ hrun E' e' m q hm
    iintro Hc HΦ
    iapply twp_wand
    isplitr [HΦ]
    · iapply this $$ Hc
    · iexact HΦ

end Total

end Sig

end NoStepIndex

end
