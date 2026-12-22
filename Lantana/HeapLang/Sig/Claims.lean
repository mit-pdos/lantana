/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Sig.Basic
public import Lantana.HeapLang.PrimitiveLaws
public import Lantana.HeapLang.TacticLemmas
public import Lantana.ProofMode.CodeBinders

/-! # The triple claims of a signature

A claim is a datum, not a proposition, which a user stores in a code: it holds at a knowledge `G`
as `G c`, and at what is known as `S.known c`. The triple claim of HeapLang carries the token of
the running thread: `S.tripleClaim C E e p q` says that the thread `i`, from its token at `e` in
the evaluation context `C` and the precondition `p i`, runs `e` from the mask `E`, and that a
value `v` it returns comes with the token at `v` in `C` and the postcondition `q i v`. What a user
holds of a stored function is the claim at every context, `S.knownTriple G E e p q`, whose code
`S.knownTripleCode E e p q` stands in an invariant; it runs at `G` from the token in any context,
in the form of a specification (`Sig.known_lwp_triple`).

One way to know a claim is from a pure step of its program and the weakest precondition of the
reduct at every generated knowledge `G`, where the claims of `G` run: the claim itself among them
(`Sig.known_cofix_pure_step_triple`), or a family together (`Sig.known_cofix_map_pure_step_triple`).
The step replaces Iris's later: before it the claims of `G` do not run. The token of the step is
the claim's own, and the step is paid as every step of the thread is, with one unit of fuel of the
bill that its precondition gives and the witnesses (`stepPre i D W`); it gives back the token at
the reduct and the bill (`stepPost i D W`). A precondition that gives the unit of fuel only
through a basic update pays so in `Sig.known_cofix_map_bupd_pure_step_triple`. The rules take
the codes by what they mean (`[∀ i, (p i).Means (P i)]`).

## Main statements
`Sig.tripleClaim`, `Sig.knownTriple`, `Sig.knownTripleCode`, `Sig.known_le`,
`Sig.known_lwp_triple`, `Sig.known_intro_pure_step_triple`, `Sig.known_cofix_pure_step_triple`,
`Sig.known_cofix_map_pure_step_triple`, `Sig.known_cofix_map_bupd_pure_step_triple`,
`Sig.known_consequence_triple` -/

@[expose] public noncomputable section

namespace Lantana
open Iris Iris.BI Iris.ProofMode NoStepIndex NoStepIndex.Formula Lantana.Formula Lantana.Model
open Lantana.HeapLang
open Iris.ProgramLogic (toVal fill)
open Iris.ProgramLogic.Language.Notation
open Iris.ProgramLogic.ToVal (ofVal)

namespace Sig

/-! ## The words -/

section Words
variable (S : Sig)

/-- The triple claim of the thread's token at the context `C`: from its token at `e` in `C` and
the precondition `p i`, the thread `i` runs `e` from the mask `E`, and a value `v` it returns
comes with the token at `v` in `C` and satisfies the code `q i v`. -/
abbrev tripleClaim (C : List ECtxItem) (E : NSet Name) (e : Exp) (p : ThreadId → S.Code)
    (q : ThreadId → Val → S.Code) : S.Claim :=
  Claim.inject (Code.tripleClaim E e (fun i => code(threadExpr i C e ∗ p i))
    fun i v => code(threadExpr i C (ofVal v) ∗ q i v))

/-- The triple claim at every context, held by the knowledge `G`: what a user holds of a stored
function, which runs in any context. -/
abbrev knownTriple (G : S.Know) (E : NSet Name) (e : Exp) (p : ThreadId → S.Code)
    (q : ThreadId → Val → S.Code) : S.iProp :=
  iprop(∀ C : List ECtxItem, G (S.tripleClaim C E e p q))

/-- The code of the triple claim at every context: it means `S.knownTriple G E e p q` at `G`. -/
abbrev knownTripleCode (E : NSet Name) (e : Exp) (p : ThreadId → S.Code)
    (q : ThreadId → Val → S.Code) : S.Code :=
  code(∀ C : List ECtxItem, Code.ofClaim (S.tripleClaim C E e p q))

end Words

variable {S : Sig} {G : S.Know} {C : List ECtxItem} {E : NSet Name} {e : Exp}

/-- The code of the triple claim at every context means the claim at every context. -/
instance Means.knownTripleCode (E : NSet Name) (e : Exp) (p : ThreadId → S.Code)
    (q : ThreadId → Val → S.Code) :
    (S.knownTripleCode E e p q).Means fun G => S.knownTriple G E e p q :=
  ⟨rfl⟩

/-! ## What is known -/

/-- What is known holds at every generated knowledge. -/
theorem known_le [h : S.Generated G] (c : S.Claim) : S.known c ⊢ G c :=
  h.generated.known_le c

/-- `iexact`, `iapply` and `$$` take a known claim where a claim of a generated `G` is expected. -/
instance fromAssumption_known [S.Generated G] (b : Bool) (c : S.Claim) :
    FromAssumption b .in (S.known c) (G c) where
  from_assumption := intuitionisticallyIf_elim.trans (known_le c)

/-- A function known at every context is held at every context by every generated knowledge. -/
theorem knownTriple_le [S.Generated G] (E : NSet Name) (e : Exp) (p : ThreadId → S.Code)
    (q : ThreadId → Val → S.Code) : S.knownTriple S.known E e p q ⊢ S.knownTriple G E e p q :=
  forall_mono fun _ => known_le _

/-- `iexact`, `iapply` and `$$` take a function known at every context where one of a generated
`G` is expected. Of high priority, so that it is tried before Iris-Lean's
`fromAssumption_forall` (of priority `default + 10`), which does not backtrack: after it the
search fails. -/
instance (priority := high) fromAssumption_knownTriple [S.Generated G] (b : Bool) (E : NSet Name)
    (e : Exp) (p : ThreadId → S.Code) (q : ThreadId → Val → S.Code) :
    FromAssumption b .in (S.knownTriple S.known E e p q) (S.knownTriple G E e p q) where
  from_assumption := intuitionisticallyIf_elim.trans (knownTriple_le E e p q)

/-- A Lean hypothesis `emp ⊢ P` is asserted as `P`, as `⊢ P` is: `ihave H := h` at the claims of
a family held at `emp` (`Sig.known_cofix_map_pure_step_triple` at `R j := emp`). -/
instance (priority := default + 5) asEmpValid_emp_entails (io ioP : InOut) (P : S.iProp) :
    AsEmpValid0 .into (emp ⊢ P) io S.iProp inferInstance ioP P where
  as_emp_valid_0 := ⟨⟨fun _ h => h, fun h => nomatch h⟩⟩

/-! ## Triple claims -/

section Triple
variable {p : ThreadId → S.Code} {q : ThreadId → Val → S.Code} {P : ThreadId → S.Know → S.iProp}
  {Q : ThreadId → Val → S.Know → S.iProp}

/-- The precondition of the triple claim at the context `C` means the token and `P i`. -/
private theorem pred_pre [hp : ∀ i, (p i).Means (P i)] (G : S.Know) (i : ThreadId) :
    (code(threadExpr i C e ∗ p i) : S.Code).pred G = iprop(threadExpr i C e ∗ P i G) :=
  congrFun (Code.Means.pred_eq (p := code(threadExpr i C e ∗ p i))) G

/-- The postcondition of the triple claim at the context `C` means the token and `Q i v`. -/
private theorem pred_post [hq : ∀ i v, (q i v).Means (Q i v)] (G : S.Know) (i : ThreadId)
    (v : Val) :
    (code(threadExpr i C (ofVal v) ∗ q i v) : S.Code).pred G =
      iprop(threadExpr i C (ofVal v) ∗ Q i v G) :=
  congrFun (Code.Means.pred_eq (p := code(threadExpr i C (ofVal v) ∗ q i v))) G

/-- A function that `G` holds at every context runs at `G` from the token of the thread in any
context `C`: the specification of its expression, at every `G`, what is known included, at any
hypotheses `r g` and a larger mask. -/
theorem known_lwp_triple [hp : ∀ i, (p i).Means (P i)] [hq : ∀ i v, (q i v).Means (Q i v)]
    {E' : NSet Name} {r g : LConf S.Base S.GF Exp Val → S.iProp} {i : ThreadId}
    (hE : E ⊆ E' := by solve_ndisj) (hv : toVal e = none := by rfl) :
    ⊢ ∀ Φ, threadExpr i C e ∗ (S.knownTriple G E e p q ∗ P i G) -∗
      (∀ v, threadExpr i C (ofVal v) ∗ Q i v G -∗ Φ v) -∗ S.glwpAt G r g i E' e Φ := by
  iintro %Φ ⟨HT, Hf, HP⟩ HΦ
  iapply glwp_run_triple (L := S.level) (J' := S.callsAt G)
    (p := fun i => code(threadExpr i C e ∗ p i))
    (q := fun i v => code(threadExpr i C (ofVal v) ∗ q i v)) LCallSpec.le_union_left hE hv
  isplitl [Hf]
  · iapply Hf
  isplitl [HT HP]
  · iapply (BiEntails.of_eq (pred_pre (p := p) (P := P) G i)).2
    iframe HT HP
  iintro %v Hv
  iapply HΦ
  iapply (BiEntails.of_eq (pred_post (q := q) (Q := Q) G i v)).1 $$ Hv

/-- The triple claim at the context `C` is valid at `G` from a pure step of its program to `e'`:
the token of the step is the claim's own, the payment comes from the precondition, and after the
step the reduct runs at `G` from the token at `e'` and the bill back. -/
private theorem valid_tripleClaim_of_pure_step [∀ i, (p i).Means (P i)]
    [∀ i v, (q i v).Means (Q i v)] {R : S.iProp} {e' : Exp} (hstep : e -ᵖ-> e')
    (hR : ∀ i, R ∗ P i G ⊢ ∃ D W, stepPre i D W ∗ (threadExpr i C e' ∗ stepPost i D W -∗
      S.lwpAt G i E e' fun v => iprop(threadExpr i C (ofVal v) ∗ Q i v G))) :
    R ⊢ S.theory.valid G (S.tripleClaim C E e p q) := by
  refine Entails.trans ?_ (Theory.valid_of_pure_step_triple S.theory
    (ς := fun i e => threadExpr i C e) hstep (fun i => keepsCrashed i e)
    (fun _ => neverGranted_of_purePrimStep hstep))
  iintro HR %i Hpre
  ihave ⟨HT, HP⟩ := (BiEntails.of_eq (pred_pre (p := p) (P := P) G i)).1 $$ Hpre
  iframe HT
  ihave ⟨%D, %W, ⟨HD, HF, HW⟩, Hk⟩ := hR i $$ [$HR $HP]
  iexists D
  iframe HD HF
  iexists W
  iframe HW
  iintro HT HD HW
  iapply Lantana.glwp_mono fun v => (BiEntails.of_eq (pred_post (q := q) (Q := Q) G i v)).2
  iapply Hk
  simp only [stepPost]
  iframe HT HD HW

/-- `Sig.known_intro_pure_step_triple` with the weakest precondition of the reduct at its
postcondition as premise. -/
theorem known_intro_pure_step_triple_wand [∀ i, (p i).Means (P i)]
    [∀ i v, (q i v).Means (Q i v)] {R : S.iProp} {e' : Exp}
    (hR : ∀ G [S.Generated G] (C : List ECtxItem) (i : ThreadId), R ∗ P i G ⊢
      ∃ D W, stepPre i D W ∗ (threadExpr i C e' ∗ stepPost i D W -∗
        S.lwpAt G i E e' fun v => iprop(threadExpr i C (ofVal v) ∗ Q i v G)))
    (hstep : e -ᵖ-> e' := by exact purePrimStep_of_pureExecCtx (by first | trivial | decide)) :
    R ⊢ S.knownTriple S.known E e p q :=
  forall_intro fun C => S.theory.known_intro fun G hG =>
    valid_tripleClaim_of_pure_step hstep (@hR G ⟨hG⟩ C)

/-- The premise of the triple form at the postcondition `Ψ`, at the hypotheses `⊥ ⊥`. -/
private theorem wand_of_triple {G : S.Know} {i : ThreadId} {C : List ECtxItem} {e' : Exp}
    {A : S.iProp} {Ψ : Val → S.iProp}
    (h : ∀ {r g : LConf S.Base S.GF Exp Val → S.iProp}, ⊢ ∀ Φ, A -∗ (∀ v, Ψ v -∗ Φ v) -∗
      ∃ D W, stepPre i D W ∗ (threadExpr i C e' ∗ stepPost i D W -∗ S.glwpAt G r g i E e' Φ)) :
    A ⊢ ∃ D W, stepPre i D W ∗ (threadExpr i C e' ∗ stepPost i D W -∗ S.lwpAt G i E e' Ψ) := by
  iintro HA
  iapply h $$ %Ψ HA
  iintro %v HΨ
  iexact HΨ

/-- A triple claim is known at every context from a pure step of its program to `e'`, by default
the step of its redex that instance search finds, and at every generated knowledge `G`, context
`C` and thread `i`: from the precondition, the payment of the step, a bill `D` with one unit of
fuel for each of its obligations and the witnesses `W` (`stepPre i D W`), and, with the token at
`e'` and `stepPost i D W` back, the specification of `e'` at `G`. -/
theorem known_intro_pure_step_triple [∀ i, (p i).Means (P i)] [∀ i v, (q i v).Means (Q i v)]
    {R : S.iProp} {e' : Exp}
    (hR : ∀ G [S.Generated G] (C : List ECtxItem) (i : ThreadId)
      {r g : LConf S.Base S.GF Exp Val → S.iProp},
      ⊢ ∀ Φ, R ∗ P i G -∗ (∀ v, threadExpr i C (ofVal v) ∗ Q i v G -∗ Φ v) -∗
        ∃ D W, stepPre i D W ∗ (threadExpr i C e' ∗ stepPost i D W -∗ S.glwpAt G r g i E e' Φ))
    (hstep : e -ᵖ-> e' := by exact purePrimStep_of_pureExecCtx (by first | trivial | decide)) :
    R ⊢ S.knownTriple S.known E e p q :=
  known_intro_pure_step_triple_wand (fun G _ C i => wand_of_triple (hR G C i)) hstep

/-- `Sig.known_cofix_map_pure_step_triple` with the weakest precondition of the reduct at its
postcondition as premise. -/
theorem known_cofix_map_pure_step_triple_wand {α : Type _} {E : α → NSet Name} {e e' : α → Exp}
    {p : α → ThreadId → S.Code} {q : α → ThreadId → Val → S.Code}
    {P : α → ThreadId → S.Know → S.iProp} {Q : α → ThreadId → Val → S.Know → S.iProp}
    [∀ j i, (p j i).Means (P j i)] [∀ j i v, (q j i v).Means (Q j i v)] {R : α → S.iProp}
    (hR : ∀ G [S.Generated G], (∀ j, R j ⊢ S.knownTriple G (E j) (e j) (p j) (q j)) →
      ∀ j (C : List ECtxItem) (i : ThreadId), R j ∗ P j i G ⊢ ∃ D W, stepPre i D W ∗
        (threadExpr i C (e' j) ∗ stepPost i D W -∗
          S.lwpAt G i (E j) (e' j) fun v => iprop(threadExpr i C (ofVal v) ∗ Q j i v G)))
    (hstep : ∀ j, e j -ᵖ-> e' j) (j : α) :
    R j ⊢ S.knownTriple S.known (E j) (e j) (p j) (q j) := by
  refine forall_intro fun C => S.theory.known_cofix_map (P := fun x : α × List ECtxItem => R x.1)
    (fun x => S.tripleClaim x.2 (E x.1) (e x.1) (p x.1) (q x.1)) (fun G hG hself x => ?_) (j, C)
  have hG : S.Generated G := ⟨hG⟩
  have hself' : ∀ j, R j ⊢ S.knownTriple G (E j) (e j) (p j) (q j) := fun j =>
    forall_intro fun C => hself (j, C)
  exact valid_tripleClaim_of_pure_step (hstep x.1) (hR G hself' x.1 x.2)

/-- A family of triple claims is known at every context together, by coinduction: each premise is
at a `G` at which every `R j` gives the claims of `j` at every context, paid as in
`Sig.known_intro_pure_step_triple`. For programs whose proofs need each other. -/
theorem known_cofix_map_pure_step_triple {α : Type _} {E : α → NSet Name} {e e' : α → Exp}
    {p : α → ThreadId → S.Code} {q : α → ThreadId → Val → S.Code}
    {P : α → ThreadId → S.Know → S.iProp} {Q : α → ThreadId → Val → S.Know → S.iProp}
    [∀ j i, (p j i).Means (P j i)] [∀ j i v, (q j i v).Means (Q j i v)] {R : α → S.iProp}
    (hR : ∀ G [S.Generated G], (∀ j, R j ⊢ S.knownTriple G (E j) (e j) (p j) (q j)) →
      ∀ j (C : List ECtxItem) (i : ThreadId) {r g : LConf S.Base S.GF Exp Val → S.iProp},
        ⊢ ∀ Φ, R j ∗ P j i G -∗ (∀ v, threadExpr i C (ofVal v) ∗ Q j i v G -∗ Φ v) -∗
          ∃ D W, stepPre i D W ∗
            (threadExpr i C (e' j) ∗ stepPost i D W -∗ S.glwpAt G r g i (E j) (e' j) Φ))
    (hstep : ∀ j, e j -ᵖ-> e' j) (j : α) :
    R j ⊢ S.knownTriple S.known (E j) (e j) (p j) (q j) :=
  known_cofix_map_pure_step_triple_wand
    (fun G _ hself j C i => wand_of_triple (hR G hself j C i)) hstep j

/-- A triple claim valid at `G` is valid at `G` with a precondition that gives the first's
through a basic update. -/
private theorem valid_consequence_triple {p' : ThreadId → S.Code}
    {P' : ThreadId → S.Know → S.iProp} [∀ i, (p i).Means (P i)] [∀ i, (p' i).Means (P' i)]
    (h : ∀ i, P' i G ⊢ |==> P i G) :
    S.theory.valid G (S.tripleClaim C E e p q) ⊢ S.theory.valid G (S.tripleClaim C E e p' q) := by
  rw [Theory.valid_call, Theory.valid_call]
  refine emp_sep.2.trans (LClaims.valid_consequence (A := callsClaims S.level G) rfl
    Iris.Std.LawfulSet.subset_refl fun i => ?_)
  simp only [Code.eval_callPre_tripleClaim, Code.eval_callPost_tripleClaim]
  iintro ⟨-, Hpre⟩
  ihave ⟨HT, HP⟩ := (BiEntails.of_eq (pred_pre (p := p') (P := P') G i)).1 $$ Hpre
  imod h i $$ HP with HP
  imodintro
  isplitl [HT HP]
  · iapply (BiEntails.of_eq (pred_pre (p := p) (P := P) G i)).2
    iframe HT HP
  iintro %v Hv
  imodintro
  iexact Hv

/-- `Sig.known_cofix_map_pure_step_triple` for claims whose precondition pays the first step
only through a basic update: the precondition `P j i` of each claim gives by the update `hpay`
the precondition `P' j i` of the proof of its pure first step, and the premise of each is at a
`G` at which every `R j` gives the claims of the family at their own preconditions `P`. -/
theorem known_cofix_map_bupd_pure_step_triple {α : Type _} {E : α → NSet Name}
    {e e' : α → Exp} {p p' : α → ThreadId → S.Code} {q : α → ThreadId → Val → S.Code}
    {P P' : α → ThreadId → S.Know → S.iProp} {Q : α → ThreadId → Val → S.Know → S.iProp}
    [∀ j i, (p j i).Means (P j i)] [∀ j i, (p' j i).Means (P' j i)]
    [∀ j i v, (q j i v).Means (Q j i v)] {R : α → S.iProp}
    (hpay : ∀ (G : S.Know) [S.Generated G] (j : α) (i : ThreadId), P j i G ⊢ |==> P' j i G)
    (hR : ∀ G [S.Generated G], (∀ j, R j ⊢ S.knownTriple G (E j) (e j) (p j) (q j)) →
      ∀ j (C : List ECtxItem) (i : ThreadId) {r g : LConf S.Base S.GF Exp Val → S.iProp},
        ⊢ ∀ Φ, R j ∗ P' j i G -∗ (∀ v, threadExpr i C (ofVal v) ∗ Q j i v G -∗ Φ v) -∗
          ∃ D W, stepPre i D W ∗
            (threadExpr i C (e' j) ∗ stepPost i D W -∗ S.glwpAt G r g i (E j) (e' j) Φ))
    (hstep : ∀ j, e j -ᵖ-> e' j) (j : α) :
    R j ⊢ S.knownTriple S.known (E j) (e j) (p j) (q j) := by
  refine forall_intro fun C => S.theory.known_cofix_map (P := fun x : α × List ECtxItem => R x.1)
    (fun x => S.tripleClaim x.2 (E x.1) (e x.1) (p x.1) (q x.1)) (fun G hG hself x => ?_) (j, C)
  have hG : S.Generated G := ⟨hG⟩
  have hself' : ∀ j, R j ⊢ S.knownTriple G (E j) (e j) (p j) (q j) := fun j =>
    forall_intro fun C => hself (j, C)
  exact (valid_tripleClaim_of_pure_step (p := p' x.1) (hstep x.1)
    (fun i => wand_of_triple (hR G hself' x.1 x.2 i))).trans
    (valid_consequence_triple (hpay G x.1))

/-- `Sig.known_cofix_pure_step_triple` with the weakest precondition of the reduct at its
postcondition as premise. -/
theorem known_cofix_pure_step_triple_wand [∀ i, (p i).Means (P i)]
    [∀ i v, (q i v).Means (Q i v)] {R : S.iProp} {e' : Exp}
    (hR : ∀ G [S.Generated G], (R ⊢ S.knownTriple G E e p q) →
      ∀ (C : List ECtxItem) (i : ThreadId), R ∗ P i G ⊢ ∃ D W, stepPre i D W ∗
        (threadExpr i C e' ∗ stepPost i D W -∗
          S.lwpAt G i E e' fun v => iprop(threadExpr i C (ofVal v) ∗ Q i v G)))
    (hstep : e -ᵖ-> e' := by exact purePrimStep_of_pureExecCtx (by first | trivial | decide)) :
    R ⊢ S.knownTriple S.known E e p q :=
  known_cofix_map_pure_step_triple_wand (α := Unit) (p := fun _ => p) (q := fun _ => q)
    (R := fun _ => R) (fun G _ hself _ => hR G (hself ())) (fun _ => hstep) ()

/-- A triple claim is known at every context by coinduction: the premise is at a `G` at which `R`
gives the claim itself at every context, paid as in `Sig.known_intro_pure_step_triple`. -/
theorem known_cofix_pure_step_triple [∀ i, (p i).Means (P i)] [∀ i v, (q i v).Means (Q i v)]
    {R : S.iProp} {e' : Exp}
    (hR : ∀ G [S.Generated G], (R ⊢ S.knownTriple G E e p q) →
      ∀ (C : List ECtxItem) (i : ThreadId) {r g : LConf S.Base S.GF Exp Val → S.iProp},
        ⊢ ∀ Φ, R ∗ P i G -∗ (∀ v, threadExpr i C (ofVal v) ∗ Q i v G -∗ Φ v) -∗
          ∃ D W, stepPre i D W ∗ (threadExpr i C e' ∗ stepPost i D W -∗ S.glwpAt G r g i E e' Φ))
    (hstep : e -ᵖ-> e' := by exact purePrimStep_of_pureExecCtx (by first | trivial | decide)) :
    R ⊢ S.knownTriple S.known E e p q :=
  known_cofix_pure_step_triple_wand (fun G _ hself C i => wand_of_triple (hR G hself C i)) hstep

/-- The consequence: a function known at every context is known at a larger mask, with a stronger
precondition and a weaker postcondition, through masked model updates at the larger mask; the
token of the thread passes through. -/
theorem known_consequence_triple {E' : NSet Name} {p' : ThreadId → S.Code}
    {q' : ThreadId → Val → S.Code} {P' : ThreadId → S.Know → S.iProp}
    {Q' : ThreadId → Val → S.Know → S.iProp} [∀ i, (p i).Means (P i)]
    [∀ i v, (q i v).Means (Q i v)] [∀ i, (p' i).Means (P' i)] [∀ i v, (q' i v).Means (Q' i v)]
    {R : S.iProp}
    (h : ∀ G [S.Generated G] (i : ThreadId), R ∗ P' i G ⊢
      S.mupdAt G E' E' iprop(P i G ∗ ∀ v, Q i v G -∗ S.mupdAt G E' E' (Q' i v G)))
    (hE : E ⊆ E' := by solve_ndisj) :
    R ⊢ S.knownTriple S.known E e p q -∗ S.knownTriple S.known E' e p' q' := by
  refine wand_intro (forall_intro fun C => ?_)
  refine (sep_mono_right (forall_elim C)).trans ?_
  refine Theory.known_consequence_triple S.theory hE fun G hG i => ?_
  iintro ⟨HR, Hpre⟩
  ihave ⟨HT, HP⟩ := (BiEntails.of_eq (pred_pre (p := p') (P := P') G i)).1 $$ Hpre
  imod @h G ⟨hG⟩ i $$ [$HR $HP] with ⟨HP, HQ⟩
  imodintro
  isplitl [HT HP]
  · iapply (BiEntails.of_eq (pred_pre (p := p) (P := P) G i)).2
    iframe HT HP
  iintro %v Hv
  ihave ⟨HT, HQv⟩ := (BiEntails.of_eq (pred_post (q := q) (Q := Q) G i v)).1 $$ Hv
  imod HQ $$ HQv with HQ'
  imodintro
  iapply (BiEntails.of_eq (pred_post (q := q') (Q := Q') G i v)).2
  iframe HT HQ'

end Triple

end Sig

end Lantana

end
