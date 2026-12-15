import NoStepIndex.ProgramLogic.Judgment.Call
import NoStepIndex.ProgramLogic.Judgment.World
import NoStepIndex.Model.Knowledge.BIKnowledge
import NoStepIndex.ProgramLogic.Coinduction.GPaco

/-! # Claims: stored code as a knowledge that is fixed afterwards

A weakest precondition that is to be stored in an invariant and that opens that invariant
mentions the decoder of world satisfaction on both sides of every masked update, so "the body of
the invariant is the weakest precondition at the decoder that this body defines" is an equation
of mixed variance (`pwp` is neither monotone nor antitone in the decoder). This file is the
instance, on the judgment of `ProgramLogic/Judgment/Judgment.lean`, of the theory of consistent
knowledge (`docs/consistent-knowledge.md`, §2.2; `Model/Knowledge/Knowledge.lean`,
`Model/Knowledge/BIKnowledge.lean`), after the global knowledge of relation transition systems
(Hur, Dreyer, Neis, Vafeiadis, POPL 2012).

* **The world of a knowledge.** A family of *claims* (`Claims`) is indexed by a type `C`: the
  claim `c` is about the expression `A.expr c` at the mask `A.mask c`, with the postcondition
  `A.post G c`. A *knowledge* is a family `G : C → PROP`; `G c` is what a holder of the claim
  `c` holds. The decoder is a function `A.dec G` of the knowledge: invariant bodies mention
  `G c` where they would mention a weakest precondition.
* **The licence of a knowledge.** *Running a claim* is a call of a call specification
  (`A.runSpec G`, the "external call" of the paper): from `G c`, the expression of `c` returns
  values that satisfy its postcondition (`Claims.gwp_run`). The holder knows nothing else of
  `G c`. The licence is the family over the knowledge of the specifications of single runs
  (`A.runSpec G = CallSpec.family G (A.runOne G)`, `ProgramLogic/Judgment/CallSpec.lean`):
  `G c` is the token of the claim `c`. The judgment relative to `G` is the judgment against
  `A.iface J G = A.runSpec G ∪ J`, the licence joined with an *ambient* call specification `J`:
  the operations that the stored code calls without implementing them (an operation of the
  environment, a library linked later). With `J = ∅` the stored code is closed.
* **Validity.** The claim `c` is *valid at* `G` (`A.valid S J G c`) when its expression takes
  one step of the judgment against the ambient specification (`wpStep`), a step of the program or
  a call of `J`, into the judgment relative to `G`. The step is the guard: without it every claim
  would be valid by running itself (`Claims.pwp_of_claim`). A step of the program gives it
  (`Claims.valid_of_wpPre`, `Claims.valid_of_pure_step`).
* **Closing.** A knowledge is *consistent* (`A.Consistent S J G`) when its claims are valid at
  it. A consistent knowledge implements its licence: a run of a claim is the step of its
  validity, weakened (`Claims.Consistent.runSpec_step`). So the closing of a call specification
  (`CallSpec.pwp_close`, `ProgramLogic/Judgment/Call.lean`) removes the licence
  (`Claims.Consistent.pwp_close`); its hypothesis at one step is the *licence law*
  (`Claims.Consistent.wpStep_iface`): one step of the relative judgment is a judgment against the
  ambient specification that may use the relative judgment after a step. A claim of a consistent
  knowledge is a weakest precondition against the ambient specification alone
  (`Claims.Consistent.pwp`).
* **What is known.** `A.known S J` is what is known for this validity (`Lattice.known`), and the
  *global knowledges* (`A.Global S J G`) are the knowledges that it generates
  (`Lattice.Generated`), with the rules of `Model/Knowledge/Knowledge.lean`. A claim is
  established by a proof that is parametric in the global knowledge (`Claims.known_intro`,
  `Claims.known_fix`; for a family, `Claims.known_coind_map`). Such a proof knows of `G` that it
  contains what is known (`Lattice.Generated.known_le`) and whatever validity and meets preserve
  (`Lattice.Generated.mem`). What is known is consistent with no hypothesis
  (`Lattice.known_consistent`), so its claims are weakest preconditions against the ambient
  specification (`Claims.known_pwp`). A known claim with a resource gives every claim about its
  expression at a larger mask whose postcondition follows from its own and the resource, after a
  masked update (`Claims.known_consequence`).
* **Larger worlds.** A claim that is known runs in every larger world, against every call
  specification that contains the ambient one, with no licence (`Claims.known_gwp_weaken`). A
  judgment over a smaller world whose first step is a step against the ambient specification (a
  step of the program, a call of `J`, or a run of a claim from its validity) gives validity
  (`Claims.valid_of_subWorld`); after that step, its calls may be runs of the licence. So a known
  claim is a known claim of another family of claims over a larger world, with a weaker
  postcondition, if each call of the ambient call specification is a call of the other one or a
  run of a known claim of the other family (`Claims.known_le_known`), as a lower library that runs
  the code of the library above it (`Examples/ProgramLogic/Knowledge/Linking.lean`); and code that
  takes a step before it runs claims of the licence is valid, which links libraries that call
  each other (`Examples/ProgramLogic/Knowledge/Reentrant.lean`). A level of the tower imports the
  claims of a lower level from their plain weakest preconditions over the smaller world
  (`Claims.known_of_subWorld`, `ProgramLogic/Knowledge/Positions.lean`).

Total correctness is outside this file: closing is a coinduction on the calls of claims, and a
claim that runs itself through an invariant (Landin's knot) is consistent. The claims of total
correctness carry a well-founded order instead of the guard
(`ProgramLogic/Knowledge/ClaimsTotal.lean`). -/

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
over the knowledge `G` of the specifications of single runs (`CallSpec.family`). The expression
of a claim `c`, which is not a value, at a mask that contains the mask of `c`, from `G c`,
returns values that satisfy the postcondition of `c`. -/
def runSpec (G : C → PROP) : CallSpec PROP Nm Expr Val :=
  CallSpec.family G (A.runOne G)

omit [BIUpdate PROP] [Registry PROP Nm K] [ProgramG PROP State Val] in
/-- A family of runs at the knowledge `G`, unfolded: a call of the family over the tokens `K`,
from the token `K c` of some claim `c`, is a run of `c`. -/
theorem family_runOne_spec {K G : C → PROP} {W : NSet Nm × Expr × (Val → PROP) → PROP}
    {E : NSet Nm} {e : Expr} {Q : Val → PROP} :
    (CallSpec.family K (A.runOne G)).spec W E e Q = iprop(∃ c, K c ∗ ⌜A.expr c = e ∧
      NSet.Subset (A.mask c) E ∧ toVal e = none⌝ ∗ ∀ v, A.post G c v -∗ Q v) :=
  rfl

omit [BIUpdate PROP] [Registry PROP Nm K] [ProgramG PROP State Val] in
/-- The call specification "run a claim", unfolded: a call of the family, from the token `G c`
of some claim `c`, is a run of `c` (`family_runOne_spec` at the tokens `G`). -/
theorem runSpec_spec {G : C → PROP} {W : NSet Nm × Expr × (Val → PROP) → PROP} {E : NSet Nm}
    {e : Expr} {Q : Val → PROP} :
    (A.runSpec G).spec W E e Q = iprop(∃ c, G c ∗ ⌜A.expr c = e ∧ NSet.Subset (A.mask c) E ∧
      toVal e = none⌝ ∗ ∀ v, A.post G c v -∗ Q v) :=
  A.family_runOne_spec

/-- The call specification of the judgment relative to the knowledge `G`: the licence of `G`
joined with the ambient call specification `J`. -/
abbrev iface (J : CallSpec PROP Nm Expr Val) (G : C → PROP) : CallSpec PROP Nm Expr Val :=
  A.runSpec G ∪ J

/-! ## Validity and consistency -/

/-- The claim `c` is valid at the knowledge `G`, over the domain `S` and against the ambient call
specification `J`: its expression takes one step of the judgment against `J` (`wpStep`), a step
of the program or a call of `J`, into weakest preconditions against `A.iface J G`, over the
decoder at `G`. -/
def valid (S : NSet Nm) (J : CallSpec PROP Nm Expr Val) (G : C → PROP) (c : C) : PROP :=
  wpStep S (A.dec G) J (fun a => pwp S (A.dec G) (A.iface J G) ⊥ a.1 a.2.1 a.2.2)
    (A.mask c, A.expr c, A.post G c)

/-- The *plain weakest precondition* of the claim `c` at the knowledge `G` over the domain `S`
against the ambient call specification `J`: the weakest precondition of its expression, at its
mask and its postcondition at `G`, over the decoder at `G`, against `J` alone (it runs no
claim). -/
abbrev plain (S : NSet Nm) (J : CallSpec PROP Nm Expr Val) (G : C → PROP) (c : C) : PROP :=
  pwp S (A.dec G) J ⊥ (A.mask c) (A.expr c) (A.post G c)

/-- The knowledge `G` is consistent over `S` against `J`: each of its claims is valid at it. -/
def Consistent (S : NSet Nm) (J : CallSpec PROP Nm Expr Val) (G : C → PROP) : Prop :=
  ∀ c, G c ⊢ A.valid S J G c

variable {A} {S : NSet Nm} {J : CallSpec PROP Nm Expr Val} {G : C → PROP} {c : C}

/-- A valid claim is a weakest precondition against the call specification relative to its
knowledge. -/
theorem valid_pwp :
    A.valid S J G c ⊢ pwp S (A.dec G) (A.iface J G) ⊥ (A.mask c) (A.expr c) (A.post G c) :=
  (wpStep_mono_iface CallSpec.le_union_right _).trans (wpStep_gwp_fold (r := ⊥) (g := ⊥) _)

/-- **Introduction by a step of the program**: a claim whose expression takes a step of the
program into weakest preconditions against the call specification relative to the knowledge,
after a masked update, is valid. -/
theorem valid_of_wpPre :
    fupd S (A.dec G) (A.mask c) (A.mask c)
        (wpPre S (A.dec G) (fun a => pwp S (A.dec G) (A.iface J G) ⊥ a.1 a.2.1 a.2.2)
          (A.mask c, A.expr c, A.post G c)) ⊢
      A.valid S J G c :=
  fupd_mono or_intro_l

/-- A claim whose expression takes a pure step is valid if the reduct satisfies the weakest
precondition against the call specification relative to the knowledge. -/
theorem valid_of_pure_step [Inhabited State] {e' : Expr} (h : A.expr c -ᵖ-> e') :
    pwp S (A.dec G) (A.iface J G) ⊥ (A.mask c) e' (A.post G c) ⊢ A.valid S J G c :=
  (wpPre_pure_step (W := fun a => pwp S (A.dec G) (A.iface J G) ⊥ a.1 a.2.1 a.2.2)
    h).trans wpPre_wpStep

variable (A) in
/-- **Running a claim**, against a call specification that contains "run a claim" at `G`, at all
hypotheses: from `G c`, the expression of `c` returns values that satisfy its postcondition. At
the judgment relative to `G`, `hJ` is `CallSpec.le_union_left`.
(The family is explicit: `A.gwp_run hJ hE hv`. Elaboration would otherwise look for it by
unifying the expression of the goal with `?A.expr ?c`.) -/
theorem gwp_run {J' : CallSpec PROP Nm Expr Val} {r g : NSet Nm × Expr × (Val → PROP) → PROP}
    {E : NSet Nm} {Φ : Val → PROP} (hJ : A.runSpec G ≤ J')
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
theorem gwp_run_post {J' : CallSpec PROP Nm Expr Val} {r g : NSet Nm × Expr × (Val → PROP) → PROP}
    {E : NSet Nm} (hJ : A.runSpec G ≤ J') (hE : NSet.Subset (A.mask c) E)
    (hv : toVal (A.expr c) = none) :
    G c ⊢ gwp S (A.dec G) J' r g E (A.expr c) (A.post G c) :=
  (sep_emp.2.trans (sep_mono_right (forall_intro fun _ => wand_intro emp_sep.1))).trans
    (A.gwp_run hJ hE hv)

/-- **Why validity has a guard.** Against the call specification relative to `G`, a claim of `G`
whose expression is not a value satisfies the weakest precondition of its own expression, by
running itself: without the step of `Claims.valid`, every claim about an expression that is not
a value would be valid, one about a stuck expression included, and no licence could be closed (a
claim about a value with a false postcondition would still not be valid). (The paper's
consistency asks that related functions *beta-reduce* to related expressions for the same
reason.) -/
theorem pwp_of_claim (hv : toVal (A.expr c) = none) :
    G c ⊢ pwp S (A.dec G) (A.iface J G) ⊥ (A.mask c) (A.expr c) (A.post G c) :=
  A.gwp_run_post CallSpec.le_union_left (NSet.Subset.refl _) hv

/-! ## Closing

A consistent knowledge closes its own licence (`docs/consistent-knowledge.md`, §1.6, Theorem 6):
it implements its licence (`Consistent.runSpec_step`: a run of a claim takes the step of the
validity of the claim), which is the hypothesis of the closing of a call specification
(`CallSpec.wpStep_close`, `CallSpec.pwp_close`, `ProgramLogic/Judgment/Call.lean`). -/

/-- **A run from a token that gives validity is a step.** A run at the knowledge `G` of a claim
`c` from a token `K c` that gives the validity of `c` at `G` (`hK`), at a mask `E` that contains
the mask of `c` and with a postcondition `Q` weaker than that of `c`, is the step of that
validity, weakened to `E` and `Q` (`wpStep_weaken`): one step of the judgment against the ambient
call specification into the judgment relative to `G`. -/
theorem family_runOne_step {K : C → PROP} (hK : ∀ c, K c ⊢ A.valid S J G c) (E : NSet Nm)
    (e : Expr) (Q : Val → PROP) :
    (CallSpec.family K (A.runOne G)).spec
        (fun a => pwp S (A.dec G) (A.iface J G) ⊥ a.1 a.2.1 a.2.2) E e Q ⊢
      wpStep S (A.dec G) J (fun a => pwp S (A.dec G) (A.iface J G) ⊥ a.1 a.2.1 a.2.2)
        (E, e, Q) := by
  unfold valid at hK
  show iprop(∃ c, K c ∗ ⌜A.expr c = e ∧ NSet.Subset (A.mask c) E ∧ toVal e = none⌝ ∗
    ∀ v, A.post G c v -∗ Q v) ⊢ _
  iintro ⟨%c, HK, %hc, HQ⟩
  obtain ⟨rfl, hE, -⟩ := hc
  iapply wpStep_weaken (W := fun a => pwp S (A.dec G) (A.iface J G) ⊥ a.1 a.2.1 a.2.2)
    (W' := fun a => pwp S (A.dec G) (A.iface J G) ⊥ a.1 a.2.1 a.2.2) (Ψ := A.post G c) (Φ := Q)
    hE (fun _ => gwp_weaken hE) fun _ => .rfl
  isplitl [HK]
  · iapply hK c
    iexact HK
  · iintro %v Hv
    imodintro
    iapply HQ
    iexact Hv

/-- **A consistent knowledge implements its licence.** A run of a claim of a consistent
knowledge is the step of its validity (`family_runOne_step` at the tokens `G`). -/
theorem Consistent.runSpec_step (hG : A.Consistent S J G) (E : NSet Nm) (e : Expr)
    (Q : Val → PROP) :
    (A.runSpec G).spec (fun a => pwp S (A.dec G) (A.iface J G) ⊥ a.1 a.2.1 a.2.2) E e Q ⊢
      wpStep S (A.dec G) J (fun a => pwp S (A.dec G) (A.iface J G) ⊥ a.1 a.2.1 a.2.2)
        (E, e, Q) :=
  family_runOne_step hG E e Q

/-- **The licence law.** Over a consistent knowledge, one step of the judgment relative to the
knowledge, into that judgment, is a judgment against the ambient call specification alone under
every guarded hypothesis `g` that contains the relative judgment: `CallSpec.wpStep_close` at the
licence, which the knowledge implements (`Consistent.runSpec_step`). This is the hypothesis of the
closing (`Consistent.pwp_close`). -/
theorem Consistent.wpStep_iface (hG : A.Consistent S J G)
    {g : NSet Nm × Expr × (Val → PROP) → PROP}
    (hg : ∀ a, pwp S (A.dec G) (A.iface J G) ⊥ a.1 a.2.1 a.2.2 ⊢ g a)
    (a : NSet Nm × Expr × (Val → PROP)) :
    wpStep S (A.dec G) (A.iface J G) (fun a => pwp S (A.dec G) (A.iface J G) ⊥ a.1 a.2.1 a.2.2)
      a ⊢ gwp S (A.dec G) J ⊥ g a.1 a.2.1 a.2.2 :=
  CallSpec.wpStep_close hG.runSpec_step hg a

/-- **A consistent knowledge closes its own licence** (`docs/consistent-knowledge.md`, §1.6,
Theorem 6). Over a consistent knowledge, a weakest precondition against the call specification
relative to the knowledge is one against the ambient call specification alone: the closing of a
call specification (`CallSpec.pwp_close`) at the licence, which the knowledge implements
(`Consistent.runSpec_step`). This is what the step of validity adds to consistent knowledge, the
guard; the model, which has no step, closes a knowledge only by a measure
(`Lattice.le_of_le_measured`). No law of the ambient specification is needed. -/
theorem Consistent.pwp_close (hG : A.Consistent S J G) {E : NSet Nm} {e : Expr}
    {Φ : Val → PROP} :
    pwp S (A.dec G) (A.iface J G) ⊥ E e Φ ⊢ pwp S (A.dec G) J ⊥ E e Φ :=
  CallSpec.pwp_close hG.runSpec_step

/-- A claim of a consistent knowledge is a weakest precondition against the ambient call
specification. -/
theorem Consistent.pwp (hG : A.Consistent S J G) (c : C) : G c ⊢ A.plain S J G c :=
  (hG c).trans <| valid_pwp.trans hG.pwp_close

/-! ## What is known -/

variable (A) in
/-- The *global knowledges* over `S` against `J`: the knowledges that the validity of the claims
generates (`Lattice.Generated`). A claim is proved against an arbitrary one. -/
abbrev Global (S : NSet Nm) (J : CallSpec PROP Nm Expr Val) (G : C → PROP) : Prop :=
  Generated (A.valid S J) G

variable (A) in
/-- What is known over `S` against `J`: the greatest knowledge whose claims are valid at every
global knowledge above it. -/
def known (S : NSet Nm) (J : CallSpec PROP Nm Expr Val) : C → PROP := Lattice.known (A.valid S J)

/-- What is known is a global knowledge: the least one. -/
theorem global_known : A.Global S J (A.known S J) := Lattice.generated_known

/-- **Introduction.** A claim that is valid at every global knowledge is known. -/
theorem known_intro {P : PROP} (h : ∀ G, A.Global S J G → P ⊢ A.valid S J G c) :
    P ⊢ A.known S J c :=
  NoStepIndex.known_intro h

/-- Coinduction for one claim: a proposition entails a claim if it entails its validity at every
global knowledge of which it entails that claim. -/
theorem known_fix {P : PROP} (h : ∀ G, A.Global S J G → (P ⊢ G c) → P ⊢ A.valid S J G c) :
    P ⊢ A.known S J c :=
  NoStepIndex.known_fix h

/-- **Coinduction for a family of claims**, along a map `ι` into the claims of `A`: a family `X`
entails the claims it is mapped to if it entails their validity at every global knowledge of
which it entails them. Parts whose claims are claims of one family, and run each other, are
known together: each proves the validity of its own claims, at every global knowledge that
contains the claims of all. -/
theorem known_coind_map {C' : Type _} (ι : C' → C) {X : C' → PROP}
    (h : ∀ G, A.Global S J G → (∀ c', X c' ⊢ G (ι c')) → ∀ c', X c' ⊢ A.valid S J G (ι c'))
    (c' : C') : X c' ⊢ A.known S J (ι c') :=
  NoStepIndex.known_coind_map ι h c'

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

/-- **Use.** A claim that is known is a weakest precondition for its expression against the
ambient call specification, over the decoder at what is known, which is consistent
(`Lattice.known_consistent`). -/
theorem known_pwp : A.known S J c ⊢ A.plain S J (A.known S J) c :=
  Consistent.pwp (Lattice.known_consistent (V := A.valid S J)) c

/-- **Consequence.** A known claim, with a resource `F`, gives the known claim `c'` about the same
expression at a larger mask, if at every global knowledge `F` and the postcondition of `c` give
that of `c'` after a masked update at the mask of `c`. At a global knowledge, the validity of `c`
(`Lattice.Generated.known_le_apply`) is weakened to `c'` (`wpStep_weaken`): `F` is spent on the
postcondition of the run. -/
theorem known_consequence {c' : C} {F : PROP} (he : A.expr c' = A.expr c)
    (hE : NSet.Subset (A.mask c) (A.mask c'))
    (hq : ∀ G, A.Global S J G → ∀ v,
      F ∗ A.post G c v ⊢ fupd S (A.dec G) (A.mask c) (A.mask c) (A.post G c' v)) :
    F ∗ A.known S J c ⊢ A.known S J c' := by
  refine known_intro fun G hG => (sep_mono_right (hG.known_le_apply c)).trans ?_
  unfold valid
  rw [he]
  iintro ⟨HF, H⟩
  iapply wpStep_weaken (W := fun a => pwp S (A.dec G) (A.iface J G) ⊥ a.1 a.2.1 a.2.2)
    (W' := fun a => pwp S (A.dec G) (A.iface J G) ⊥ a.1 a.2.1 a.2.2) (Ψ := A.post G c)
    (Φ := A.post G c') hE (fun _ => gwp_weaken hE) fun _ => .rfl
  isplitl [H]
  · iexact H
  · iintro %v Hv
    iapply hq G hG v
    isplitl [HF]
    · iexact HF
    · iexact Hv

/-- **A claim that is known runs in every larger world**: over a domain and at a decoder that
extend those at what is known (`SubWorld`), at all hypotheses, against every call specification
that contains the ambient one, at any mask that contains the mask of the claim. No licence
(`known_pwp`, then `pwp_weaken_wand`). The worlds of a level of the tower above another extend
the world at what is known below (`Level.Above.subWorld`), so the known claims of a level run in
this way above it. -/
theorem known_gwp_weaken {S' : NSet Nm} {d' : K → PROP}
    {J' : CallSpec PROP Nm Expr Val} {r g : NSet Nm × Expr × (Val → PROP) → PROP} {E : NSet Nm}
    {Φ : Val → PROP} (hw : SubWorld S (A.dec (A.known S J)) S' d') (hJ : J ≤ J')
    (hE : NSet.Subset (A.mask c) E) :
    A.known S J c ∗ (∀ v, A.post (A.known S J) c v -∗ Φ v) ⊢ gwp S' d' J' r g E (A.expr c) Φ :=
  (sep_mono_left known_pwp).trans <|
    (pwp_weaken_wand (X := g) hw hJ hE).trans gwp_of_pwp

variable (A) in
/-- **Validity from a guarded step over a smaller world.** Over a world that the world at `G`
extends, the expression of `c` takes one step whose calls are calls of `J` or runs of claims from
their validity at `G`, into judgments whose calls are calls of the interface relative to `G`. The
first step is the guard: a run from the validity is a step against `J` (`family_runOne_step`), a
run from `G` is not. So code whose calls run the licence of `G` after a step of its own (`J₀ = ∅`
for a call of a function value) is imported, which links libraries that call each other
(`known_coind_map`, `Examples/ProgramLogic/Knowledge/Reentrant.lean`). -/
theorem valid_of_subWorld {S₀ E : NSet Nm} {d : K → PROP} {J₀ J₁ : CallSpec PROP Nm Expr Val}
    {Φ : Val → PROP} (hw : SubWorld S₀ d S (A.dec G))
    (hJ₀ : J₀ ≤ CallSpec.family (A.valid S J G) (A.runOne G) ∪ J) (hJ₁ : J₁ ≤ A.iface J G)
    (hE : NSet.Subset E (A.mask c)) (hq : ∀ v, Φ v ⊢ A.post G c v) :
    wpStep S₀ d J₀ (fun a => pwp S₀ d J₁ ⊥ a.1 a.2.1 a.2.2) (E, A.expr c, Φ) ⊢
      A.valid S J G c := by
  have hW : ∀ (E₁ E₂ : NSet Nm) (e : Expr) (Φ₁ Φ₂ : Val → PROP), NSet.Subset E₁ E₂ →
      (∀ v, Φ₁ v ⊢ Φ₂ v) → pwp S₀ d J₁ ⊥ E₁ e Φ₁ ⊢ pwp S (A.dec G) (A.iface J G) ⊥ E₂ e Φ₂ :=
    fun _ _ _ _ _ h hΦ => (gwp_mono hΦ).trans (pwp_weaken hw hJ₁ h)
  refine (wpStep_mono_world_post hw.fupd_le hJ₀ hE hq (fun e => hW _ _ e _ _ hE hq)
    (fun e _ => hW _ _ e _ _ hw.subset fun _ => .rfl)
    (fun _ => hW _ _ _ _ _ (NSet.Subset.refl _) fun _ => .rfl)).trans ?_
  exact CallSpec.wpStep_union (fun ctx _ _ _ _ => gwp_bind ctx)
    (family_runOne_step fun _ => .rfl) _

/-- **A claim that is known for one family is known for another**, over a larger world: if the
other family `A'` has the claim `c'` about the same expression at a larger mask, and at each of
its global knowledges `G'` its world extends the world at what is known for `A`, its postcondition
is weaker, and each call of the ambient call specification `J` of `A` is a call of `J'` or a run
at `G'` of a claim of `A'` from the token of what is known for `A'` (`hJ`). With `J ≤ J'`, `hJ` is
`CallSpec.le_trans h CallSpec.le_union_right`. The validity of `c` at what is known for `A`
(`Lattice.known_consistent`), its licence closed (`Consistent.pwp_close`), is the guarded step of
`valid_of_subWorld` at `G'`, since what is known for `A'` is valid at `G'`. The rule takes a
family verified against an open `J` into a family whose known claims implement the calls of `J`:
a lower library that runs the code of the library above it
(`Examples/ProgramLogic/Knowledge/Linking.lean`). Its tokens are known claims above, so it does
not link two libraries that call each other; `valid_of_subWorld` does. A level of the tower
imports the claims of a lower level by `known_of_subWorld`, from their plain weakest
preconditions. -/
theorem known_le_known {C' : Type _}
    {A' : Claims PROP Nm K Expr Val C'} {S' : NSet Nm} {J' : CallSpec PROP Nm Expr Val} {c' : C'}
    (he : A'.expr c' = A.expr c) (hE : NSet.Subset (A.mask c) (A'.mask c'))
    (hw : ∀ G', A'.Global S' J' G' → SubWorld S (A.dec (A.known S J)) S' (A'.dec G'))
    (hJ : ∀ G', A'.Global S' J' G' →
      J ≤ CallSpec.family (A'.known S' J') (A'.runOne G') ∪ J')
    (hpost : ∀ G', A'.Global S' J' G' → ∀ v, A.post (A.known S J) c v ⊢ A'.post G' c' v) :
    A.known S J c ⊢ A'.known S' J' c' := by
  have hK : A.Consistent S J (A.known S J) := Lattice.known_consistent (V := A.valid S J)
  refine known_intro fun G' hG' => (hK c).trans ?_
  have hJ₀ := CallSpec.le_trans (hJ G' hG') <| CallSpec.union_le
    (CallSpec.le_trans (CallSpec.family_mono hG'.known_le_apply) CallSpec.le_union_left)
    CallSpec.le_union_right
  have hJ₁ := CallSpec.le_trans (hJ G' hG') <| CallSpec.union_le
    (CallSpec.le_trans (C' := A'.runSpec G') (CallSpec.family_mono hG'.known_le)
      CallSpec.le_union_left) CallSpec.le_union_right
  refine (wpStep_monotone (fun _ => hK.pwp_close) _).trans ?_
  rw [← he]
  exact A'.valid_of_subWorld (hw G' hG') hJ₀ hJ₁ hE (hpost G' hG')

end Claims

end NoStepIndex
