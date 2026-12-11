import NoStepIndex.Program.Implements
import NoStepIndex.Fixpoint.BIKnowledge

/-! # Claims: stored code as a knowledge that is fixed afterwards

A weakest precondition that is to be stored in an invariant and that opens that invariant
mentions the decoder of world satisfaction on both sides of every masked update, so "the body of
the invariant is the weakest precondition at the decoder that this body defines" is an equation
of mixed variance (`pwp` is neither monotone nor antitone in the decoder,
`NoStepIndex/Examples/Blocks/SameInvariantWP.lean`). This file is the instance, on the judgment
of `NoStepIndex/Program/Judgment.lean`, of the theory of consistent knowledge
(`docs/consistent-knowledge.md`; `NoStepIndex/Fixpoint/Knowledge.lean`,
`NoStepIndex/Fixpoint/BIKnowledge.lean`), after the global knowledge of relation transition
systems (Hur, Dreyer, Neis, Vafeiadis, POPL 2012).

* **The world of a knowledge.** A family of *claims* (`Claims`) is indexed by a type `C`: the
  claim `c` is about the expression `A.expr c` at the mask `A.mask c`, with the postcondition
  `A.post G c`. A *knowledge* is a family `G : C → PROP`; `G c` is what a holder of the claim
  `c` holds. The decoder is a function `A.dec G` of the knowledge: invariant bodies mention
  `G c` where they would mention a weakest precondition.
* **The licence of a knowledge.** *Running a claim* is an operation of an interface
  (`A.runSpec G`, the "external call" of the paper): from `G c`, the expression of `c` returns
  values that satisfy its postcondition (`Claims.gwp_run`). The holder knows nothing else of
  `G c`. The judgment relative to `G` is the judgment against `A.iface J G`, the licence joined
  with an ambient interface `J` of operations that are linked later.
* **Validity.** The claim `c` is *valid at* `G` (`A.valid S J G c`) when its expression takes a
  step of the program into the judgment relative to `G`. The step is the guard: without it every
  claim would be valid by running itself (`Claims.pwp_of_claim`). A pure step gives it
  (`Claims.valid_of_pure_step`).
* **Closing.** A knowledge is *consistent* (`A.Consistent S J G`) when its claims are valid at
  it. A consistent knowledge implements its own licence, with no handle and no new name
  (`Claims.Consistent.impl`: consistency is `CallSpec.Impl`), so linking removes the licence
  (`Claims.Consistent.pwp_close`): a claim of a consistent knowledge is a weakest precondition
  against the ambient interface alone (`Claims.Consistent.pwp`), and is run at any hypotheses
  against any interface that contains the ambient one (`Claims.Consistent.gwp_run`).
* **What is known.** `A.known S J` is what is known for this validity (`known`). A claim is
  established by a proof that is parametric in the *global knowledge* (`A.Global S J G`: a
  knowledge that the validity generates; `Claims.known_intro`, `Claims.known_coind`). Such a
  proof knows of `G` that it contains what is known (`Claims.Global.le`) and whatever validity
  and meets preserve (induction on `Lattice.Generated`). What is known is consistent with no
  hypothesis (`Claims.known_consistent`), so its claims are weakest preconditions
  (`Claims.known_pwp`, `Claims.known_gwp_run`).

Total correctness is outside this file: closing is a coinduction on the calls of claims, and a
claim that runs itself through an invariant (Landin's knot) is consistent. The claims of total
correctness carry a well-founded order instead of the guard
(`NoStepIndex/Program/Total/Claims.lean`). -/

namespace NoStepIndex
open Iris BI Iris.ProofMode Registry
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open ToVal (ofVal)

/-- A family of claims indexed by `C`. The claim `c` is about the expression `expr c` at the mask
`mask c`; its postcondition `post G c` and the decoder `dec G` of world satisfaction depend on
the knowledge `G`, the family of what the holders of the claims hold. -/
structure Claims (PROP : Type _) (Nm K Expr Val C : Type _) where
  -- A family of claims of a development is best defined as an `abbrev`: the rules below state
  -- their goals with the projections (`A.dec G`, `A.expr c`), which the proof mode and the
  -- tactics of the language see through only when the family unfolds.
  /-- The decoder at a knowledge. -/
  dec : (C → PROP) → K → PROP
  /-- The mask of a claim. -/
  mask : C → NSet Nm
  /-- The expression of a claim. -/
  expr : C → Expr
  /-- The postcondition of a claim, at a knowledge. -/
  post : (C → PROP) → C → Val → PROP

namespace Claims

variable {PROP : Type _} [BI PROP] [BIAffine PROP] [BIUpdate PROP] {Nm K : Type _}
  [Registry PROP Nm K]
variable {Expr State Obs Val : Type _} [Language Expr State Obs Val] [ProgramG PROP State Val]
variable {C : Type _} (A : Claims PROP Nm K Expr Val C)

/-! ## The licence of a knowledge -/

/-- The call specification "run a claim" at the knowledge `G`: the expression of a claim `c`,
which is not a value, at a mask that contains the mask of `c`, from `G c`, returns values that
satisfy the postcondition of `c`. -/
def runSpec (G : C → PROP) : CallSpec PROP Nm Expr Val where
  spec _ E e Q := iprop(∃ c, ⌜A.expr c = e ∧ NSet.Subset (A.mask c) E ∧ toVal e = none⌝ ∗
    G c ∗ ∀ v, A.post G c v -∗ Q v)
  mono _ _ _ _ _ _ := .rfl
  wand _ E e Q Q' := by
    iintro ⟨⟨%c, %h, HG, HQ⟩, HQ'⟩
    iexists c
    isplitr
    · ipureintro; exact h
    isplitl [HG]
    · iexact HG
    · iintro %v Hv
      iapply HQ'
      iapply HQ
      iexact Hv
  not_value _ E e Q := by
    iintro ⟨%c, %h, -⟩
    ipureintro; exact h.2.2
  mask_mono _ E E' e Q hE :=
    exists_mono fun _ => sep_mono_left
      (pure_mono fun h => ⟨h.1, fun k hk => hE k (h.2.1 k hk), h.2.2⟩)

omit [BIUpdate PROP] [Registry PROP Nm K] [ProgramG PROP State Val] in
/-- The call specification "run a claim", unfolded. -/
theorem runSpec_spec {G : C → PROP} {W : NSet Nm × Expr × (Val → PROP) → PROP} {E : NSet Nm}
    {e : Expr} {Q : Val → PROP} :
    (A.runSpec G).spec W E e Q = iprop(∃ c, ⌜A.expr c = e ∧ NSet.Subset (A.mask c) E ∧
      toVal e = none⌝ ∗ G c ∗ ∀ v, A.post G c v -∗ Q v) :=
  rfl

/-- The interface of the judgment relative to the knowledge `G`: "run a claim" at `G`, joined
with the ambient interface `J`. -/
abbrev iface (J : Iface PROP Nm Expr Val) (G : C → PROP) : Iface PROP Nm Expr Val :=
  (A.runSpec G).iface ∪ J

/-! ## Validity and consistency -/

/-- The claim `c` is valid at the knowledge `G`, over the domain `S` and against the ambient
interface `J`: its expression takes a step of the program into weakest preconditions against
the interface `A.iface J G`, over the decoder at `G`. -/
def valid (S : NSet Nm) (J : Iface PROP Nm Expr Val) (G : C → PROP) (c : C) : PROP :=
  fupd S (A.dec G) (A.mask c) (A.mask c)
    (wpPre S (A.dec G) (fun a => pwp S (A.dec G) (A.iface J G) ⊥ a.1 a.2.1 a.2.2)
      (A.mask c, A.expr c, A.post G c))

/-- The knowledge `G` is consistent over `S` against `J`: each of its claims is valid at it. -/
def Consistent (S : NSet Nm) (J : Iface PROP Nm Expr Val) (G : C → PROP) : Prop :=
  ∀ c, G c ⊢ A.valid S J G c

variable {A} {S : NSet Nm} {J : Iface PROP Nm Expr Val} {G : C → PROP} {c : C}

/-- A valid claim is a weakest precondition against the interface of its knowledge. -/
theorem valid_pwp :
    A.valid S J G c ⊢ pwp S (A.dec G) (A.iface J G) ⊥ (A.mask c) (A.expr c) (A.post G c) :=
  (fupd_mono (wpPre_gwp_fold (r := ⊥) (g := ⊥) (A.mask c, A.expr c, A.post G c))).trans fupd_gwp

/-- A claim whose expression takes a pure step is valid if the reduct satisfies the weakest
precondition against the interface of the knowledge. -/
theorem valid_of_pure_step [Inhabited State] {e' : Expr} (h : A.expr c -ᵖ-> e') :
    pwp S (A.dec G) (A.iface J G) ⊥ (A.mask c) e' (A.post G c) ⊢ A.valid S J G c :=
  (wpPre_pure_step (W := fun a => pwp S (A.dec G) (A.iface J G) ⊥ a.1 a.2.1 a.2.2)
    h).trans fupd_intro

variable (A) in
/-- **Running a claim**, against an interface that contains "run a claim" at `G`, at all
hypotheses: from `G c`, the expression of `c` returns values that satisfy its postcondition.
(The family is explicit: `A.gwp_run hJ hE hv`. Elaboration would otherwise look for it by
unifying the expression of the goal with `?A.expr ?c`.) -/
theorem gwp_run {J' : Iface PROP Nm Expr Val} {r g : NSet Nm × Expr × (Val → PROP) → PROP}
    {E : NSet Nm} {Φ : Val → PROP} (hJ : (A.runSpec G).iface ≤ J')
    (hE : NSet.Subset (A.mask c) E) (hv : toVal (A.expr c) = none) :
    G c ∗ (∀ v, A.post G c v -∗ Φ v) ⊢ gwp S (A.dec G) J' r g E (A.expr c) Φ := by
  refine .trans ?_ (CallSpec.gwp_call_le hJ)
  rw [runSpec_spec]
  iintro ⟨HG, HΦ⟩
  iexists c
  isplitr
  · ipureintro; exact ⟨rfl, hE, hv⟩
  isplitl [HG]
  · iexact HG
  · iexact HΦ

variable (A) in
/-- Running a claim at its own postcondition. -/
theorem gwp_run_post {J' : Iface PROP Nm Expr Val} {r g : NSet Nm × Expr × (Val → PROP) → PROP}
    {E : NSet Nm} (hJ : (A.runSpec G).iface ≤ J') (hE : NSet.Subset (A.mask c) E)
    (hv : toVal (A.expr c) = none) :
    G c ⊢ gwp S (A.dec G) J' r g E (A.expr c) (A.post G c) :=
  (sep_emp.2.trans (sep_mono_right (forall_intro fun _ => wand_intro emp_sep.1))).trans
    (A.gwp_run hJ hE hv)

/-- **Why validity has a guard.** Against the interface of the knowledge `G`, a claim of `G`
whose expression is not a value satisfies the weakest precondition of its own expression, by
running itself: without the step of `Claims.valid`, every knowledge would be consistent, a
knowledge that holds a claim about a stuck expression included, and no interface could be
closed. (The paper's consistency asks that related functions *beta-reduce* to related
expressions for the same reason.) -/
theorem pwp_of_claim (hv : toVal (A.expr c) = none) :
    G c ⊢ pwp S (A.dec G) (A.iface J G) ⊥ (A.mask c) (A.expr c) (A.post G c) :=
  A.gwp_run_post Iface.le_union_left (NSet.Subset.refl _) hv

/-! ## Closing -/

/-- **Consistency is an implementation.** A consistent knowledge implements its own licence for
the clients against the interface of the knowledge, with no handle and no new name, against the
ambient interface: a call of a claim takes the step of the validity of the claim and continues
as client code. -/
theorem Consistent.impl (hG : A.Consistent S J G) :
    (A.runSpec G).Impl S (A.dec G) (A.iface J G) NSet.empty iprop(emp) J := fun E e Q _ => by
  rw [runSpec_spec]
  iintro ⟨-, %c, %h, HG, HQ⟩
  obtain ⟨rfl, hE, -⟩ := h
  iapply gwp_strong_mono hE (Φ := A.post G c)
  isplitl [HG]
  · iapply fupd_gwp
    have hc : G c ⊢ fupd (NSet.union S NSet.empty) (A.dec G) (A.mask c) (A.mask c)
        (wpPre S (A.dec G) (fun a => pwp S (A.dec G) (A.iface J G) ⊥ a.1 a.2.1 a.2.2)
          (A.mask c, A.expr c, A.post G c)) :=
      (hG c).trans (fupd_mono_domain (NSet.subset_union_left S NSet.empty))
    imod hc $$ HG with H
    imodintro
    iapply wpPre_linked (R := iprop(emp)) (NSet.empty_subset _)
    isplitr
    · iempintro
    · iexact H
  · iintro %v Hv
    imodintro
    iapply HQ
    iexact Hv

/-- **A consistent knowledge closes its own licence.** Over a consistent knowledge, a weakest
precondition against the interface of the knowledge is one against the ambient interface
alone: linking (`CallSpec.pwp_link_residual_names`) with the implementation
`Claims.Consistent.impl`. -/
theorem Consistent.pwp_close [J.Composable] [J.PersFrame] (hG : A.Consistent S J G)
    {E : NSet Nm} {e : Expr} {Φ : Val → PROP} :
    pwp S (A.dec G) (A.iface J G) ⊥ E e Φ ⊢ pwp S (A.dec G) J ⊥ E e Φ := by
  have h := CallSpec.pwp_link_residual_names (S := S) (d := A.dec G) (C := A.runSpec G)
    (J := J) (T := NSet.empty) (R := iprop(emp)) (E := E) (e := e) (Φ := Φ) hG.impl
    (NSet.empty_subset E)
  rw [NSet.union_empty] at h
  exact emp_sep.2.trans h

/-- A claim of a consistent knowledge is a weakest precondition against the ambient
interface. -/
theorem Consistent.pwp [J.Composable] [J.PersFrame] (hG : A.Consistent S J G) (c : C) :
    G c ⊢ pwp S (A.dec G) J ⊥ (A.mask c) (A.expr c) (A.post G c) :=
  (hG c).trans <| valid_pwp.trans hG.pwp_close

/-- **Running a claim of a consistent knowledge**, at all hypotheses, against any interface that
contains the ambient one, at any mask that contains the mask of the claim: no licence is
needed. -/
theorem Consistent.gwp_run [J.Composable] [J.PersFrame] (hG : A.Consistent S J G)
    {J' : Iface PROP Nm Expr Val} {r g : NSet Nm × Expr × (Val → PROP) → PROP} {E : NSet Nm}
    {Φ : Val → PROP} (hJ : J ≤ J') (hE : NSet.Subset (A.mask c) E) :
    G c ∗ (∀ v, A.post G c v -∗ Φ v) ⊢ gwp S (A.dec G) J' r g E (A.expr c) Φ := by
  iintro ⟨HG, HΦ⟩
  iapply gwp_strong_mono hE (Φ := A.post G c)
  isplitl [HG]
  · iapply gwp_hyp_mono (r := ⊥) (g := ⊥) (fun _ => false_elim) (fun _ => false_elim)
    iapply gwp_mono_iface hJ
    iapply hG.pwp c
    iexact HG
  · iintro %v Hv
    imodintro
    iapply HΦ
    iexact Hv

/-- Running a claim of a consistent knowledge at its own postcondition. -/
theorem Consistent.gwp_run_post [J.Composable] [J.PersFrame] (hG : A.Consistent S J G)
    {J' : Iface PROP Nm Expr Val} {r g : NSet Nm × Expr × (Val → PROP) → PROP} {E : NSet Nm}
    (hJ : J ≤ J') (hE : NSet.Subset (A.mask c) E) :
    G c ⊢ gwp S (A.dec G) J' r g E (A.expr c) (A.post G c) :=
  (sep_emp.2.trans (sep_mono_right (forall_intro fun _ => wand_intro emp_sep.1))).trans
    (hG.gwp_run hJ hE)

/-! ## What is known -/

variable (A) in
/-- The *global knowledges* over `S` against `J`: the knowledges that the validity of the claims
generates (`Lattice.Generated`). A claim is proved against an arbitrary one. -/
abbrev Global (S : NSet Nm) (J : Iface PROP Nm Expr Val) (G : C → PROP) : Prop :=
  Generated (A.valid S J) G

variable (A) in
/-- What is known over `S` against `J`: the greatest knowledge whose claims are valid at every
global knowledge above it. -/
def known (S : NSet Nm) (J : Iface PROP Nm Expr Val) : C → PROP := NoStepIndex.known (A.valid S J)

/-- A global knowledge contains what is known. -/
theorem Global.le (hG : A.Global S J G) (c : C) : A.known S J c ⊢ G c :=
  Lattice.Generated.le hG c

/-- **Elimination.** A claim that is known is valid at every global knowledge. -/
theorem Global.known_valid (hG : A.Global S J G) (c : C) : A.known S J c ⊢ A.valid S J G c :=
  Lattice.Generated.known_elim hG c

/-- What is valid at a global knowledge is a global knowledge. -/
theorem Global.valid (hG : A.Global S J G) : A.Global S J (A.valid S J G) := .apply hG

/-- What is known is a global knowledge: the least one. -/
theorem global_known : A.Global S J (A.known S J) := generated_known

/-- **Introduction.** A claim that is valid at every global knowledge is known. -/
theorem known_intro {P : PROP} (h : ∀ G, A.Global S J G → P ⊢ A.valid S J G c) :
    P ⊢ A.known S J c :=
  NoStepIndex.known_intro h

/-- **Coinduction.** A family `X` of claims is known if each of them is valid at every global
knowledge that contains `X`. -/
theorem known_coind {X : C → PROP}
    (h : ∀ G, A.Global S J G → (∀ c, X c ⊢ G c) → ∀ c, X c ⊢ A.valid S J G c) (c : C) :
    X c ⊢ A.known S J c :=
  NoStepIndex.known_coind h c

/-- Coinduction for one claim: a proposition entails a claim if it entails its validity at every
global knowledge of which it entails that claim. -/
theorem known_fix {P : PROP} (h : ∀ G, A.Global S J G → (P ⊢ G c) → P ⊢ A.valid S J G c) :
    P ⊢ A.known S J c :=
  NoStepIndex.known_fix h

variable (A) in
/-- Introduction after a pure step: a claim whose expression takes a pure step to an expression
that satisfies, at every global knowledge, the judgment relative to it. -/
theorem known_intro_pure_step [Inhabited State] {P : PROP} {e' : Expr} (hstep : A.expr c -ᵖ-> e')
    (h : ∀ G, A.Global S J G →
      P ⊢ pwp S (A.dec G) (A.iface J G) ⊥ (A.mask c) e' (A.post G c)) : P ⊢ A.known S J c :=
  known_intro fun G hG => (h G hG).trans (valid_of_pure_step hstep)

variable (A) in
/-- Coinduction for one claim after a pure step: the proof of the judgment of the reduct uses the
claim itself as a claim of the knowledge it is proved against. -/
theorem known_fix_pure_step [Inhabited State] {P : PROP} {e' : Expr} (hstep : A.expr c -ᵖ-> e')
    (h : ∀ G, A.Global S J G → (P ⊢ G c) →
      P ⊢ pwp S (A.dec G) (A.iface J G) ⊥ (A.mask c) e' (A.post G c)) : P ⊢ A.known S J c :=
  known_fix fun G hG hP => (h G hG hP).trans (valid_of_pure_step hstep)

/-- **What is known is consistent.** -/
theorem known_consistent : A.Consistent S J (A.known S J) := fun c => known_elim c

/-- **Use.** A claim that is known is a weakest precondition for its expression against the
ambient interface, over the decoder at what is known. -/
theorem known_pwp [J.Composable] [J.PersFrame] :
    A.known S J c ⊢ pwp S (A.dec (A.known S J)) J ⊥ (A.mask c) (A.expr c)
      (A.post (A.known S J) c) :=
  known_consistent.pwp c

/-- **Use, in a proof.** A claim that is known is run at all hypotheses, against any interface
that contains the ambient one. -/
theorem known_gwp_run [J.Composable] [J.PersFrame]
    {J' : Iface PROP Nm Expr Val} {r g : NSet Nm × Expr × (Val → PROP) → PROP} {E : NSet Nm}
    {Φ : Val → PROP} (hJ : J ≤ J') (hE : NSet.Subset (A.mask c) E) :
    A.known S J c ∗ (∀ v, A.post (A.known S J) c v -∗ Φ v) ⊢
      gwp S (A.dec (A.known S J)) J' r g E (A.expr c) Φ :=
  known_consistent.gwp_run hJ hE

/-- Running a claim that is known at its own postcondition. -/
theorem known_gwp_run_post [J.Composable] [J.PersFrame]
    {J' : Iface PROP Nm Expr Val} {r g : NSet Nm × Expr × (Val → PROP) → PROP} {E : NSet Nm}
    (hJ : J ≤ J') (hE : NSet.Subset (A.mask c) E) :
    A.known S J c ⊢ gwp S (A.dec (A.known S J)) J' r g E (A.expr c) (A.post (A.known S J) c) :=
  known_consistent.gwp_run_post hJ hE

end Claims

end NoStepIndex
