module

public import NoStepIndex.ProgramLogic.Judgment.Implements
public import NoStepIndex.Model.Knowledge.BIKnowledge
public import NoStepIndex.ProgramLogic.Coinduction.Closing
public import NoStepIndex.ProgramLogic.Judgment.Licence

/-! # Claims: stored code as a knowledge that is fixed afterwards

A weakest precondition that is to be stored in an invariant and that opens that invariant
mentions the decoder of world satisfaction on both sides of every masked update, so "the body of
the invariant is the weakest precondition at the decoder that this body defines" is an equation
of mixed variance (`pwp` is neither monotone nor antitone in the decoder,
`NoStepIndex/Examples/ProgramLogic/Labels/SameInvariantWP.lean`). This file is the instance, on the judgment
of `NoStepIndex/ProgramLogic/Judgment/Judgment.lean`, of the theory of consistent knowledge
(`docs/consistent-knowledge.md`; `NoStepIndex/Model/Knowledge/Knowledge.lean`,
`NoStepIndex/Model/Knowledge/BIKnowledge.lean`), after the global knowledge of relation transition
systems (Hur, Dreyer, Neis, Vafeiadis, POPL 2012).

* **The world of a knowledge.** A family of *claims* (`Claims`) is indexed by a type `C`: the
  claim `c` is about the expression `A.expr c` at the mask `A.mask c`, with the postcondition
  `A.post G c`. A *knowledge* is a family `G : C → PROP`; `G c` is what a holder of the claim
  `c` holds. The decoder is a function `A.dec G` of the knowledge: invariant bodies mention
  `G c` where they would mention a weakest precondition.
* **The licence of a knowledge.** *Running a claim* is an operation of an interface
  (`A.runSpec G`, the "external call" of the paper): from `G c`, the expression of `c` returns
  values that satisfy its postcondition (`Claims.gwp_run`). The holder knows nothing else of
  `G c`. The licence is the family over the knowledge of the specifications of single runs
  (`A.runSpec G = CallSpec.family G (A.runOne G)`,
  `NoStepIndex/ProgramLogic/Judgment/Licence.lean`): `G c` is the token of the claim `c`, and the
  construction is the one that a table of ghost tokens uses for the instances of a library. The
  judgment relative to `G` is the judgment against `A.iface J G`, the licence joined with an
  ambient interface `J` of operations that are linked later.
* **Validity.** The claim `c` is *valid at* `G` (`A.valid S J G c`) when its expression takes a
  step of the program into the judgment relative to `G`. The step is the guard: without it every
  claim would be valid by running itself (`Claims.pwp_of_claim`). A pure step gives it
  (`Claims.valid_of_pure_step`).
* **Closing.** A knowledge is *consistent* (`A.Consistent S J G`) when its claims are valid at
  it. Over a consistent knowledge, one step of the relative judgment is a plain judgment that
  may use the relative judgment after a step (the *licence law*,
  `Claims.Consistent.wpStep_iface`): a run of a claim takes the step of its validity. The
  closing theorem for a consistent knowledge (`Lattice.Consistent.sound`) then removes the licence
  (`Claims.Consistent.pwp_close`), against any ambient interface: a claim of a consistent
  knowledge is a weakest precondition against the ambient interface alone
  (`Claims.Consistent.pwp`), and is run at any hypotheses against any interface that contains
  the ambient one (`Claims.Consistent.gwp_run`).
* **Consistency is an implementation.** A consistent knowledge implements its own licence, with
  no handle and no new name (`Claims.Consistent.impl`: consistency is `CallSpec.Impl`). This is
  the bridge to linking: for a composable ambient interface the linking theorem closes the
  licence together with the implementations of other libraries.
* **What is known.** `A.known S J` is what is known for this validity (`known`). A claim is
  established by a proof that is parametric in the *global knowledge* (`A.Global S J G`: a
  knowledge that the validity generates; `Claims.known_intro`, `Claims.known_coind`). Such a
  proof knows of `G` that it contains what is known (`Claims.Global.le`) and whatever validity
  and meets preserve (induction on `Lattice.Generated`). What is known is consistent with no
  hypothesis (`Claims.known_consistent`), so its claims are weakest preconditions
  (`Claims.known_pwp`, `Claims.known_gwp_run`).
* **Larger worlds.** A claim that is known runs in every larger world, with no licence
  (`Claims.known_gwp_weaken`), and is known for another family of claims over a larger world
  whose postcondition is weaker (`Claims.known_le_known`). A level of the tower uses the claims
  of a lower level in these two ways (`NoStepIndex/Examples/ProgramLogic/Knowledge/TwoLevels.lean`).

Total correctness is outside this file: closing is a coinduction on the calls of claims, and a
claim that runs itself through an invariant (Landin's knot) is consistent. The claims of total
correctness carry a well-founded order instead of the guard
(`NoStepIndex/ProgramLogic/Knowledge/ClaimsTotal.lean`). -/

@[expose] public noncomputable section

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

/-- The specification of one run of the claim `c` at the knowledge `G`: the expression of `c`,
which is not a value, at a mask that contains the mask of `c`, returns values that satisfy the
postcondition of `c`. It does not ask for `G c`: the licence adds it, as the token of the
claim (`runSpec`). -/
def runOne (G : C → PROP) (c : C) : CallSpec PROP Nm Expr Val where
  spec _ E e Q := iprop(⌜A.expr c = e ∧ NSet.Subset (A.mask c) E ∧ toVal e = none⌝ ∗
    ∀ v, A.post G c v -∗ Q v)
  mono _ _ _ _ _ _ := .rfl
  wand _ E e Q Q' := by
    iintro ⟨⟨%h, HQ⟩, HQ'⟩
    isplitr
    · ipureintro; exact h
    · iintro %v Hv
      iapply HQ'
      iapply HQ
      iexact Hv
  not_value _ E e Q := by
    iintro ⟨%h, -⟩
    ipureintro; exact h.2.2
  mask_mono _ E E' e Q hE :=
    sep_mono_left (pure_mono fun h => ⟨h.1, fun k hk => hE k (h.2.1 k hk), h.2.2⟩)

/-- The call specification "run a claim" at the knowledge `G`, the *licence* of `G`: the family
over the knowledge `G` of the specifications of single runs (`CallSpec.family`,
`NoStepIndex/ProgramLogic/Judgment/Licence.lean`). The expression of a claim `c`, which is not a
value, at a mask that contains the mask of `c`, from `G c`, returns values that satisfy the
postcondition of `c`. -/
def runSpec (G : C → PROP) : CallSpec PROP Nm Expr Val :=
  CallSpec.family G (A.runOne G)

omit [BIUpdate PROP] [Registry PROP Nm K] [ProgramG PROP State Val] in
/-- The specification of one run of a claim, unfolded. -/
theorem runOne_spec {G : C → PROP} {c : C} {W : NSet Nm × Expr × (Val → PROP) → PROP}
    {E : NSet Nm} {e : Expr} {Q : Val → PROP} :
    (A.runOne G c).spec W E e Q = iprop(⌜A.expr c = e ∧ NSet.Subset (A.mask c) E ∧
      toVal e = none⌝ ∗ ∀ v, A.post G c v -∗ Q v) :=
  rfl

omit [BIUpdate PROP] [Registry PROP Nm K] [ProgramG PROP State Val] in
/-- The call specification "run a claim", unfolded: a call of the family, from the token `G c`
of some claim `c`, is a run of `c`. -/
theorem runSpec_spec {G : C → PROP} {W : NSet Nm × Expr × (Val → PROP) → PROP} {E : NSet Nm}
    {e : Expr} {Q : Val → PROP} :
    (A.runSpec G).spec W E e Q = iprop(∃ c, G c ∗ ⌜A.expr c = e ∧ NSet.Subset (A.mask c) E ∧
      toVal e = none⌝ ∗ ∀ v, A.post G c v -∗ Q v) :=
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
  isplitl [HG]
  · iexact HG
  isplitr
  · ipureintro; exact ⟨rfl, hE, hv⟩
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

/-! ## Closing

The closing of a consistent knowledge is the closing theorem of the program logic
(`Lattice.gpaco_bot_le_gpaco_bot_of_apply_le`, `NoStepIndex/ProgramLogic/Coinduction/Simulation.lean`), in
the form it has for a knowledge with a validity (`Lattice.Consistent.sound`,
`NoStepIndex/ProgramLogic/Coinduction/Closing.lean`), at the step of the judgment
relative to a knowledge (`wpStep` against `A.iface J G`), the plain step (`wpStep` against `J`)
and the closure of the judgment (`wpClo`). Its hypothesis is the *licence law*
(`Consistent.wpStep_iface`): a run of a claim takes the step of the validity of the claim, so one
step of the relative judgment is a plain judgment that may use the relative judgment after a
step. The conclusion is that the relative judgment is a plain one (`Consistent.pwp_close`), with
no law of the ambient interface but its monotonicity. -/

/-- **The licence law.** Over a consistent knowledge, one step of the judgment relative to the
knowledge, into that judgment, is a plain judgment (against the ambient interface alone) under
every guarded hypothesis `g` that contains the relative judgment. A step of the program and an
operation of the ambient interface, into the relative judgment, are plain steps into `g`
(`wpPre_gwp`, `iface_gwp`; of the ambient interface only `J.mono` is used). A run of a claim `c`
in an evaluation context takes the step of the validity of `c` (`hG c`) in the context
(`wpPre_bind`): the reduct is in the relative judgment, so in `g`, and so is the continuation,
which is bound to it after the step (`gwp_bind_wand` at the hypotheses `(g, g)`). -/
theorem Consistent.wpStep_iface (hG : A.Consistent S J G)
    {g : NSet Nm × Expr × (Val → PROP) → PROP}
    (hg : ∀ a, pwp S (A.dec G) (A.iface J G) ⊥ a.1 a.2.1 a.2.2 ⊢ g a)
    (a : NSet Nm × Expr × (Val → PROP)) :
    wpStep S (A.dec G) (A.iface J G) (fun a => pwp S (A.dec G) (A.iface J G) ⊥ a.1 a.2.1 a.2.2)
      a ⊢ gwp S (A.dec G) J ⊥ g a.1 a.2.1 a.2.2 := by
  obtain ⟨E, e, Φ⟩ := a
  -- The relative judgment is a plain judgment at `g`, usable at once.
  have hP : ∀ a : NSet Nm × Expr × (Val → PROP),
      pwp S (A.dec G) (A.iface J G) ⊥ a.1 a.2.1 a.2.2 ⊢ gwp S (A.dec G) J g g a.1 a.2.1 a.2.2 :=
    fun _ => (hg _).trans gwp_base
  refine wpStep_elim.trans ((fupd_mono ?_).trans fupd_gwp)
  refine or_elim ((wpPre_mono hP _).trans wpPre_gwp) (or_elim ?_ ((J.mono hP _).trans iface_gwp))
  simp only [CallSpec.iface_eq, runSpec_spec]
  iintro ⟨%ctx, %e', %h, %c, HG, %hc, HK⟩
  obtain ⟨hctx, rfl⟩ := h
  obtain ⟨rfl, hE, hv⟩ := hc
  iapply wpPre_gwp
  iapply wpPre_bind ctx hv (W := fun a => gwp S (A.dec G) J g g a.1 a.2.1 a.2.2)
    (W' := fun a => gwp S (A.dec G) J g g a.1 a.2.1 a.2.2) (Ψ := A.post G c)
    (F := iprop(∀ v, A.post G c v -∗ gwp S (A.dec G) J g g E (ctx (ofVal v)) Φ))
    (fun _ => gwp_bind_wand ctx) fun _ _ => .rfl
  isplitl [HG]
  · iapply wpPre_mono_world (W := fun a => pwp S (A.dec G) (A.iface J G) ⊥ a.1 a.2.1 a.2.2)
      (W' := fun a => gwp S (A.dec G) J g g a.1 a.2.1 a.2.2) (fun _ _ _ => .rfl) hE
      (fun _ _ => (hP _).trans (gwp_mask_mono hE)) fun _ _ => hP _
    iapply (hG c).trans fupd_wpPre
    iexact HG
  · iintro %v Hv
    iapply hP (E, ctx (ofVal v), Φ)
    iapply HK
    iexact Hv

/-- **A consistent knowledge closes its own licence.** Over a consistent knowledge, a weakest
precondition against the interface of the knowledge is one against the ambient interface alone.
This is the closing theorem `Lattice.Consistent.sound` at the step of the relative judgment, the
plain step and the closure of the judgment, with the validity of a claim at `G'` as a masked
update and a step of the program into a family (`A.valid S J G'` at the relative judgment of
`G'`); its hypothesis is the licence law (`Claims.Consistent.wpStep_iface`). No law of the
ambient interface is needed. -/
theorem Consistent.pwp_close (hG : A.Consistent S J G) {E : NSet Nm} {e : Expr}
    {Φ : Val → PROP} :
    pwp S (A.dec G) (A.iface J G) ⊥ E e Φ ⊢ pwp S (A.dec G) J ⊥ E e Φ := by
  have h := (Lattice.Consistent.sound (x := G)
    (St := fun G' => wpStep S (A.dec G') (A.iface J G')) (St₀ := fun G' => wpStep S (A.dec G') J)
    (clo := fun G' => wpClo S (A.dec G'))
    (val := fun G' w c => fupd S (A.dec G') (A.mask c) (A.mask c)
      (wpPre S (A.dec G') w (A.mask c, A.expr c, A.post G' c)))
    wpStep_monotone wpStep_monotone wpClo_monotone (fun _ _ h _ => fupd_mono (wpPre_mono h _))
    (fun _ g hg => by
      rw [← pwp_bot_eq_gpaco] at hg ⊢
      rw [← noHyp_eq_bot]
      exact hG.wpStep_iface hg)
    (by
      dsimp only [Lattice.Consistent]
      rw [← pwp_bot_eq_gpaco]
      exact hG)).1
  rw [← pwp_bot_eq_gpaco, ← pwp_bot_eq_gpaco] at h
  exact h (E, e, Φ)

/-- A claim of a consistent knowledge is a weakest precondition against the ambient
interface. -/
theorem Consistent.pwp (hG : A.Consistent S J G) (c : C) :
    G c ⊢ pwp S (A.dec G) J ⊥ (A.mask c) (A.expr c) (A.post G c) :=
  (hG c).trans <| valid_pwp.trans hG.pwp_close

/-- **Running a claim of a consistent knowledge**, at all hypotheses, against any interface that
contains the ambient one, at any mask that contains the mask of the claim: no licence is
needed. -/
theorem Consistent.gwp_run (hG : A.Consistent S J G)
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
theorem Consistent.gwp_run_post (hG : A.Consistent S J G)
    {J' : Iface PROP Nm Expr Val} {r g : NSet Nm × Expr × (Val → PROP) → PROP} {E : NSet Nm}
    (hJ : J ≤ J') (hE : NSet.Subset (A.mask c) E) :
    G c ⊢ gwp S (A.dec G) J' r g E (A.expr c) (A.post G c) :=
  (sep_emp.2.trans (sep_mono_right (forall_intro fun _ => wand_intro emp_sep.1))).trans
    (hG.gwp_run hJ hE)

/-! ## Consistency is an implementation -/

/-- **Consistency is an implementation.** A consistent knowledge implements its own licence for
the clients against the interface of the knowledge, with no handle and no new name, against the
ambient interface: a call of a claim takes the step of the validity of the claim and continues
as client code. This is the bridge to linking: by it the linking theorem
(`CallSpec.pwp_link_residual_names`) closes the licence too, together with the implementations
of other libraries, for a composable ambient interface. -/
theorem Consistent.impl (hG : A.Consistent S J G) :
    (A.runSpec G).Impl S (A.dec G) (A.iface J G) NSet.empty iprop(emp) J := fun E e Q _ => by
  rw [runSpec_spec]
  iintro ⟨-, %c, HG, %h, HQ⟩
  obtain ⟨rfl, hE, -⟩ := h
  iapply gwp_strong_mono hE (Φ := A.post G c)
  isplitl [HG]
  · iapply fupd_gwp
    have hc : G c ⊢ fupd (NSet.union S NSet.empty) (A.dec G) (A.mask c) (A.mask c)
        (wpPre S (A.dec G) (fun a => NoStepIndex.pwp S (A.dec G) (A.iface J G) ⊥ a.1 a.2.1 a.2.2)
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
theorem known_pwp :
    A.known S J c ⊢ pwp S (A.dec (A.known S J)) J ⊥ (A.mask c) (A.expr c)
      (A.post (A.known S J) c) :=
  known_consistent.pwp c

/-- **A claim that is known runs in every larger world**: over a domain and at a decoder that
extend those at what is known (`SubWorld`), at all hypotheses, against any interface that
contains the ambient one, at any mask that contains the mask of the claim. No licence: a level of
the tower runs the claims of a lower level in this way (`known_pwp`, then `pwp_weaken_wand`). -/
theorem known_gwp_weaken {S' : NSet Nm} {d' : K → PROP}
    {J' : Iface PROP Nm Expr Val} {r g : NSet Nm × Expr × (Val → PROP) → PROP} {E : NSet Nm}
    {Φ : Val → PROP} (hw : SubWorld S (A.dec (A.known S J)) S' d') (hJ : J ≤ J')
    (hE : NSet.Subset (A.mask c) E) :
    A.known S J c ∗ (∀ v, A.post (A.known S J) c v -∗ Φ v) ⊢ gwp S' d' J' r g E (A.expr c) Φ :=
  (sep_mono_left known_pwp).trans <|
    (pwp_weaken_wand (X := g) hw hJ hE).trans (gwp_hyp_mono (fun _ => false_elim) fun _ => .rfl)

/-- A claim that is known runs in every larger world at its own postcondition. -/
theorem known_gwp_weaken_post {S' : NSet Nm} {d' : K → PROP}
    {J' : Iface PROP Nm Expr Val} {r g : NSet Nm × Expr × (Val → PROP) → PROP} {E : NSet Nm}
    (hw : SubWorld S (A.dec (A.known S J)) S' d') (hJ : J ≤ J')
    (hE : NSet.Subset (A.mask c) E) :
    A.known S J c ⊢ gwp S' d' J' r g E (A.expr c) (A.post (A.known S J) c) :=
  (sep_emp.2.trans (sep_mono_right (forall_intro fun _ => wand_intro emp_sep.1))).trans
    (known_gwp_weaken hw hJ hE)

/-- **Use, in a proof.** A claim that is known is run at all hypotheses, against any interface
that contains the ambient one (`known_gwp_weaken` in the same world). -/
theorem known_gwp_run
    {J' : Iface PROP Nm Expr Val} {r g : NSet Nm × Expr × (Val → PROP) → PROP} {E : NSet Nm}
    {Φ : Val → PROP} (hJ : J ≤ J') (hE : NSet.Subset (A.mask c) E) :
    A.known S J c ∗ (∀ v, A.post (A.known S J) c v -∗ Φ v) ⊢
      gwp S (A.dec (A.known S J)) J' r g E (A.expr c) Φ :=
  known_gwp_weaken (SubWorld.refl _ _) hJ hE

/-- Running a claim that is known at its own postcondition. -/
theorem known_gwp_run_post
    {J' : Iface PROP Nm Expr Val} {r g : NSet Nm × Expr × (Val → PROP) → PROP} {E : NSet Nm}
    (hJ : J ≤ J') (hE : NSet.Subset (A.mask c) E) :
    A.known S J c ⊢ gwp S (A.dec (A.known S J)) J' r g E (A.expr c) (A.post (A.known S J) c) :=
  known_gwp_weaken_post (SubWorld.refl _ _) hJ hE

/-- **A claim that is known for one family is known for another**, over a larger world: if the
other family `A'` has the claim `c'` about the same expression at a larger mask, and at each of
its global knowledges `G'` its world extends the world at what is known for `A`, its interface
contains the ambient interface of `A`, and its postcondition is weaker. The validity of `c` at
what is known for `A` (`known_consistent`) is moved to the validity of `c'` at `G'`: the step to
the larger world (`wpPre_mono_world_post`), and the judgment after the step, whose licence is
closed first (`Consistent.pwp_close`), to the larger world (`pwp_weaken`). A level of the tower
takes the claims of a lower level in this way. -/
theorem known_le_known {C' : Type _}
    {A' : Claims PROP Nm K Expr Val C'} {S' : NSet Nm} {J' : Iface PROP Nm Expr Val} {c' : C'}
    (he : A'.expr c' = A.expr c) (hE : NSet.Subset (A.mask c) (A'.mask c'))
    (hw : ∀ G', A'.Global S' J' G' → SubWorld S (A.dec (A.known S J)) S' (A'.dec G'))
    (hJ : ∀ G', A'.Global S' J' G' → J ≤ A'.iface J' G')
    (hpost : ∀ G', A'.Global S' J' G' → ∀ v, A.post (A.known S J) c v ⊢ A'.post G' c' v) :
    A.known S J c ⊢ A'.known S' J' c' := by
  refine known_intro fun G' hG' => (known_consistent c).trans ?_
  have hW : ∀ (E₁ E₂ : NSet Nm) (e : Expr) (Φ₁ Φ₂ : Val → PROP), NSet.Subset E₁ E₂ →
      (∀ v, Φ₁ v ⊢ Φ₂ v) →
      pwp S (A.dec (A.known S J)) (A.iface J (A.known S J)) ⊥ E₁ e Φ₁ ⊢
        pwp S' (A'.dec G') (A'.iface J' G') ⊥ E₂ e Φ₂ := fun _ _ _ _ _ h hΦ =>
    known_consistent.pwp_close.trans <| (gwp_mono hΦ).trans (pwp_weaken (hw G' hG') (hJ G' hG') h)
  unfold valid
  rw [he]
  refine fupd_wpPre.trans (Entails.trans ?_ fupd_intro)
  exact wpPre_mono_world_post (hw G' hG').fupd_le hE (hpost G' hG')
    (fun e => hW _ _ e _ _ hE (hpost G' hG'))
    (fun e _ => hW _ _ e _ _ (hw G' hG').subset fun _ => .rfl)

end Claims

end NoStepIndex

end
