/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ProgramLogic.WeakestPre.Call
public import Lantana.ProgramLogic.WeakestPre.PureSteps
public import NoStepIndex.Model.Knowledge.BIKnowledge

/-! # Claims: stored programs as a knowledge that is fixed afterwards

A weakest precondition stored in an invariant that it opens mentions the decoder of world
satisfaction on both sides of every masked update, an equation of mixed variance. Consistent
knowledge answers it (a knowledge each of whose claims is valid at it: a post-fixed point of
validity, not a fixed point), after relation transition systems (Hur, Dreyer, Neis, Vafeiadis,
POPL 2012):
a family of claims (`LClaims`) gives each claim a triple at a knowledge `G`, whose pre- and
postcondition name the running thread, and running a claim is a call of the licence of `G`
(`LClaims.licence`). A claim is valid at `G` when, at every thread, its precondition gives the
guard: the postcondition at a value, otherwise a step of its expression or an ambient call,
into the weakest precondition relative to `G`. A consistent
knowledge closes its licence (`LClaims.Consistent.plwp_close`), so a known claim is, under its
precondition, a weakest precondition against the ambient call specification alone
(`LClaims.known_plain`). A guard that is a pure step is paid as every step is: with the thread's
token of the pure step, one unit of fuel of its bill and its witness layers
(`LClaims.valid_of_pure_step`); a guard that runs a claim whose token gives its validity is the
step of that validity (`LClaims.valid_of_family_runOne`). See `docs/consistent-knowledge.md` §2.2.

## Main statements
`LClaims.Consistent.plwp_close`, `LClaims.known_plain`, `LClaims.known_cofix_map`,
`LClaims.known_consequence`, `LClaims.known_cofix_pure_step` -/

@[expose] public noncomputable section

namespace Lantana

open Iris Iris.BI Iris.ProofMode Iris.Std.LawfulSet NoStepIndex
open Iris.ProgramLogic (toVal Language EvContext)
open Iris.ProgramLogic.Language (reducible_of_reducibleNoObs)
open Iris.ProgramLogic.Language.Notation
open Lantana.Model
open Ordinals (Ordinal)

/-- A family of claims indexed by `C`: a claim is a triple, an expression at a mask with a
precondition and a postcondition, which depend on the knowledge `G`, as the decoder does, and on
the thread that runs the claim. A family is best an `abbrev`, so that the proof mode sees through
`A.dec G` and `A.expr c`. -/
structure LClaims (B : Type 2) [UCMRA B] (GF U : Type 3 → Type 3) [∀ X, UCMRA (GF X)]
    (Expr Val : Type) (C : Type _) where
  /-- The decoder at a knowledge. -/
  dec : (C → iProp B GF) → Label Ordinal.{2} B GF U → iProp B GF
  /-- The mask of a claim. -/
  mask : C → NSet Name
  /-- The expression of a claim. -/
  expr : C → Expr
  /-- The precondition of a claim run by a thread, at a knowledge. -/
  pre : (C → iProp B GF) → C → ThreadId → iProp B GF
  /-- The postcondition of a claim run by a thread, at a knowledge. -/
  post : (C → iProp B GF) → C → ThreadId → Val → iProp B GF

namespace LClaims

variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)]
  {U : Type 3 → Type 3}

section Licence

variable {Expr State Event Val : Type} [Language Expr State Event Val]
variable {C : Type _} (A : LClaims B GF U Expr Val C)

/-! ## The licence of a knowledge -/

/-- One run of `c` at `G` by a thread: its expression, from its precondition, returns values that
satisfy its postcondition. The licence adds the token `G c`. -/
def runOne (G : C → iProp B GF) (c : C) : LCallSpec B GF Expr Val where
  spec _ i E e Q := iprop(⌜A.expr c = e ∧ A.mask c ⊆ E ∧ toVal e = none⌝ ∗ A.pre G c i ∗
    ∀ v, A.post G c i v -∗ Q v)
  mono _ _ _ _ _ _ _ := .rfl
  wand _ i E e Q Q' := by
    iintro ⟨⟨%h, Hpre, HQ⟩, HQ'⟩
    iframe %h Hpre
    iintro %v Hv
    iapply HQ'
    iapply HQ $$ Hv
  not_value _ i E e Q := by
    iintro ⟨%h, -⟩
    ipureintro; exact h.2.2
  mask_mono _ i E E' e Q hE :=
    sep_mono_left (pure_mono fun h => ⟨h.1, subset_trans h.2.1 hE, h.2.2⟩)

/-- The licence of `G`: the family over `G` of the runs of single claims, so `G c` is the token of
`c`. -/
def licence (G : C → iProp B GF) : LCallSpec B GF Expr Val :=
  LCallSpec.family G (A.runOne G)

theorem family_runOne_spec {tok G : C → iProp B GF}
    {W : LConf B GF Expr Val → iProp B GF} {i : ThreadId} {E : NSet Name} {e : Expr}
    {Q : Val → iProp B GF} :
    (LCallSpec.family tok (A.runOne G)).spec W i E e Q = iprop(∃ c, tok c ∗ ⌜A.expr c = e ∧
      A.mask c ⊆ E ∧ toVal e = none⌝ ∗ A.pre G c i ∗ ∀ v, A.post G c i v -∗ Q v) :=
  rfl

theorem licence_spec {G : C → iProp B GF} {W : LConf B GF Expr Val → iProp B GF}
    {i : ThreadId} {E : NSet Name} {e : Expr} {Q : Val → iProp B GF} :
    (A.licence G).spec W i E e Q = iprop(∃ c, G c ∗ ⌜A.expr c = e ∧ A.mask c ⊆ E ∧
      toVal e = none⌝ ∗ A.pre G c i ∗ ∀ v, A.post G c i v -∗ Q v) :=
  A.family_runOne_spec

/-- The call specification of the weakest precondition relative to `G`: the licence of `G` joined
with `J`. -/
abbrev relative (J : LCallSpec B GF Expr Val) (G : C → iProp B GF) :
    LCallSpec B GF Expr Val :=
  A.licence G ∪ J

end Licence

variable [InvIn GF U] {Idx : Type} [ModelIn Idx B]
variable {Expr State Event Val Ectx : Type} [Language Expr State Event Val]
  [EvContext Expr Ectx] [TraceIn Expr State Event B] [LProgramG B GF Expr State Event Val]
  [Crash Expr State Event Val] [Fairness.Assumptions Idx Expr State]
variable {C : Type _} (A : LClaims B GF U Expr Val C)

/-! ## Validity and consistency -/

/-- The claim `c` is valid at `G` under the bound `β`: at every thread, its precondition gives
`lwpStep` against `J`, the guard: the postcondition at a value; otherwise a step of the program
or a call of `J`, whose continuation is the weakest precondition against `A.relative J G`. Only
the continuation may run the claims of `G`. -/
def valid (β : Bound Ordinal.{2}) (J : LCallSpec B GF Expr Val) (G : C → iProp B GF) (c : C) :
    iProp B GF :=
  iprop(∀ i, A.pre G c i -∗ lwpStep β (A.dec G) J (plwpConf β (A.dec G) (A.relative J G) ⊥)
    (i, A.mask c, A.expr c, A.post G c i))

/-- The plain weakest precondition of `c` at `G`, under its precondition, at every thread: against
`J` alone, so it runs no claim. -/
abbrev plain (β : Bound Ordinal.{2}) (J : LCallSpec B GF Expr Val) (G : C → iProp B GF) (c : C) :
    iProp B GF :=
  iprop(∀ i, A.pre G c i -∗ plwp β (A.dec G) J ⊥ i (A.mask c) (A.expr c) (A.post G c i))

/-- The knowledge `G` is consistent under `β`: each of its claims is valid at it. -/
def Consistent (β : Bound Ordinal.{2}) (J : LCallSpec B GF Expr Val) (G : C → iProp B GF) :
    Prop :=
  ∀ c, G c ⊢ A.valid β J G c

variable {A} {β : Bound Ordinal.{2}} {J : LCallSpec B GF Expr Val} {G : C → iProp B GF} {c : C}

theorem valid_eq :
    A.valid β J G c = iprop(∀ i, A.pre G c i -∗ lwpStep β (A.dec G) J
      (plwpConf β (A.dec G) (A.relative J G) ⊥) (i, A.mask c, A.expr c, A.post G c i)) :=
  rfl

/-- A valid claim, under its precondition, is the weakest precondition of its expression
relative to `G`. -/
theorem valid_plwp :
    A.valid β J G c ⊢ ∀ i, A.pre G c i -∗
      plwp β (A.dec G) (A.relative J G) ⊥ i (A.mask c) (A.expr c) (A.post G c i) :=
  forall_mono fun _ => wand_mono_right <|
    (lwpStep_mono_callSpec LCallSpec.le_union_right _).trans (lwpStep_glwp_fold (r := ⊥) (g := ⊥) _)

/-- Validity from a first step of the program itself, under a masked model update at the mask of
the claim. -/
theorem valid_of_lwpPre :
    (∀ i, A.pre G c i -∗ mupd β (A.dec G) (A.mask c) (A.mask c)
        (lwpPre β (A.dec G) (plwpConf β (A.dec G) (A.relative J G) ⊥)
          (i, A.mask c, A.expr c, A.post G c i))) ⊢
      A.valid β J G c :=
  forall_mono fun _ => wand_mono_right ((mupd_mono lwpPre_lwpStep).trans mupd_lwpStep)

/-- A first step that is a pure step to `e'`, paid by the thread: with its token `ς i` of the
pure step, one unit of fuel of a bill `D` that it carries and the witness layers `R`; the step
gives back the token at `e'`, the bill and the credits of the witnesses. -/
theorem valid_of_pure_step [Inhabited State] {ς : ThreadId → Expr → iProp B GF}
    [∀ i, PureExecSI (Ectx := Ectx) ς i] {e' : Expr} (hstep : A.expr c -ᵖ-> e')
    (hkeep : ∀ i, KeepsCrashed (Ectx := Ectx) i (A.expr c))
    (hng : ∀ i, NeverGranted (Ectx := Ectx) (Idx := Idx) i (A.expr c)) :
    (∀ i, A.pre G c i -∗ ς i (A.expr c) ∗ ∃ D, thCarriers i D ∗ Obl.fuels D 1 ∗
      ∃ R, Wit.layers R ∗ (ς i e' -∗ thCarriers i D -∗ Wit.creds R -∗
        plwp β (A.dec G) (A.relative J G) ⊥ i (A.mask c) e' (A.post G c i))) ⊢
      A.valid β J G c := by
  refine forall_mono fun i => wand_mono_right ?_
  refine .trans ?_ <| (lwpPre_lift_pure_det_step_no_fork
    (W := plwpConf β (A.dec G) (A.relative J G) ⊥) (ς := ς) (A.mask c) (e₂ := e')
    (fun σ => reducible_of_reducibleNoObs (hstep.safe σ))
    (fun _ _ _ _ _ h => let ⟨_, h₁, h₂, h₃⟩ := hstep.deterministic h; ⟨h₁.symm, h₂.symm, h₃⟩)
    (hkeep i) (hng i)).trans lwpPre_lwpStep
  iintro ⟨Hς, %D, HD, HF, %R, HR, H⟩
  imodintro
  iframe Hς
  iexists D
  iframe HD HF
  iexists R
  iframe HR
  iintro Hς HD HW
  imodintro
  imodintro
  iapply H $$ Hς HD HW

variable (A) in
/-- The family is explicit, since elaboration would otherwise unify the goal's expression with
`?A.expr ?c`. -/
theorem glwp_run {J' : LCallSpec B GF Expr Val}
    {r g : LConf B GF Expr Val → iProp B GF} {i : ThreadId} {E : NSet Name}
    {Φ : Val → iProp B GF} (hJ : A.licence G ≤ J') (hE : A.mask c ⊆ E)
    (hv : toVal (A.expr c) = none) :
    G c ∗ A.pre G c i ∗ (∀ v, A.post G c i v -∗ Φ v) ⊢
      glwp β (A.dec G) J' r g i E (A.expr c) Φ := by
  refine .trans ?_ (LCallSpec.glwp_call_le hJ)
  rw [licence_spec]
  iintro ⟨HG, Hpre, HΦ⟩
  iexists c
  iframe HG Hpre HΦ
  ipureintro; exact ⟨rfl, hE, hv⟩

variable (A) in
/-- Running a claim of `G` from its precondition, at its postcondition. -/
theorem glwp_run_post {J' : LCallSpec B GF Expr Val}
    {r g : LConf B GF Expr Val → iProp B GF} {i : ThreadId} {E : NSet Name}
    (hJ : A.licence G ≤ J') (hE : A.mask c ⊆ E) (hv : toVal (A.expr c) = none) :
    G c ∗ A.pre G c i ⊢ glwp β (A.dec G) J' r g i E (A.expr c) (A.post G c i) :=
  (sep_mono_right (sep_emp.2.trans (sep_mono_right
    (forall_intro fun _ => wand_intro emp_sep.1)))).trans (A.glwp_run hJ hE hv)

/-- Why validity has a guard: relative to `G`, a claim of `G` gives its own weakest precondition by
running itself, so without the step of `valid` every claim about an expression that is not a value,
one about a stuck expression included, would be valid. -/
theorem plwp_of_claim (hv : toVal (A.expr c) = none) :
    G c ⊢ ∀ i, A.pre G c i -∗
      plwp β (A.dec G) (A.relative J G) ⊥ i (A.mask c) (A.expr c) (A.post G c i) :=
  forall_intro fun _ => wand_intro (A.glwp_run_post LCallSpec.le_union_left subset_refl hv)

/-! ## Closing

A consistent knowledge closes its own licence (`docs/consistent-knowledge.md` §1.6, Theorem 6). -/

/-- A run of a claim whose token gives its validity is one step against `J`. -/
theorem family_runOne_step {tok : C → iProp B GF} (htok : ∀ c, tok c ⊢ A.valid β J G c)
    (i : ThreadId) (E : NSet Name) (e : Expr) (Q : Val → iProp B GF) :
    (LCallSpec.family tok (A.runOne G)).spec
        (plwpConf β (A.dec G) (A.relative J G) ⊥) i E e Q ⊢
      lwpStep β (A.dec G) J (plwpConf β (A.dec G) (A.relative J G) ⊥)
        (i, E, e, Q) := by
  unfold valid at htok
  rw [family_runOne_spec]
  iintro ⟨%c, Htok, %hc, Hpre, HQ⟩
  obtain ⟨rfl, hE, -⟩ := hc
  iapply lwpStep_weaken (W := plwpConf β (A.dec G) (A.relative J G) ⊥)
    (W' := plwpConf β (A.dec G) (A.relative J G) ⊥) (Ψ := A.post G c i) (Φ := Q)
    hE (fun _ => glwp_weaken hE) fun _ => .rfl
  isplitl [Htok Hpre]
  · iapply htok c $$ Htok %i Hpre
  iintro %v Hv
  imodintro
  iapply HQ $$ Hv

/-- Validity from a weakest precondition whose calls are those of `J` and runs of claims at the
tokens `tok`, each of which gives the validity of its claim at `G` and its claim of `G`: a run in
the first step is the step of its validity, the guard, and a later run is a run of the licence of
`G`. -/
theorem valid_of_family_runOne {tok : C → iProp B GF} (hval : ∀ c, tok c ⊢ A.valid β J G c)
    (hG : ∀ c, tok c ⊢ G c) :
    (∀ i, A.pre G c i -∗ plwp β (A.dec G) (LCallSpec.family tok (A.runOne G) ∪ J) ⊥ i
      (A.mask c) (A.expr c) (A.post G c i)) ⊢ A.valid β J G c :=
  forall_mono fun _ => wand_mono_right <| plwp_unfold.1.trans <|
    (lwpStep_monotone (fun _ => glwp_mono_callSpec
      (LCallSpec.union_mono (LCallSpec.family_mono hG) (LCallSpec.le_refl J))) _).trans <|
    LCallSpec.lwpStep_union (fun K _ _ _ _ _ => glwp_bind K) (family_runOne_step hval) _

/-- A run of a claim of a consistent knowledge is one step against `J`. -/
theorem Consistent.licence_step (hG : A.Consistent β J G) (i : ThreadId) (E : NSet Name)
    (e : Expr) (Q : Val → iProp B GF) :
    (A.licence G).spec (plwpConf β (A.dec G) (A.relative J G) ⊥) i E e Q ⊢
      lwpStep β (A.dec G) J (plwpConf β (A.dec G) (A.relative J G) ⊥)
        (i, E, e, Q) :=
  family_runOne_step hG i E e Q

/-- The closing theorem at one step, for the licence of a consistent knowledge. -/
theorem Consistent.lwpStep_relative (hG : A.Consistent β J G)
    {g : LConf B GF Expr Val → iProp B GF}
    (hg : ∀ a, plwpConf β (A.dec G) (A.relative J G) ⊥ a ⊢ g a)
    (a : LConf B GF Expr Val) :
    lwpStep β (A.dec G) (A.relative J G)
        (plwpConf β (A.dec G) (A.relative J G) ⊥) a ⊢
      glwpConf β (A.dec G) J ⊥ g a :=
  LCallSpec.lwpStep_close hG.licence_step hg a

/-- A consistent knowledge closes its licence: the weakest precondition relative to it is one
against `J` alone. -/
theorem Consistent.plwp_close (hG : A.Consistent β J G) {i : ThreadId} {E : NSet Name}
    {e : Expr} {Φ : Val → iProp B GF} :
    plwp β (A.dec G) (A.relative J G) ⊥ i E e Φ ⊢ plwp β (A.dec G) J ⊥ i E e Φ :=
  LCallSpec.plwp_close hG.licence_step

/-- A claim of a consistent knowledge is its plain weakest precondition. -/
theorem Consistent.plain (hG : A.Consistent β J G) (c : C) : G c ⊢ A.plain β J G c :=
  (hG c).trans <| valid_plwp.trans (forall_mono fun _ => wand_mono_right hG.plwp_close)

/-! ## What is known -/

variable (A) in
/-- The generated knowledges: the knowledges that validity generates (`Lattice.Generated`). -/
abbrev Generated (β : Bound Ordinal.{2}) (J : LCallSpec B GF Expr Val) (G : C → iProp B GF) :
    Prop :=
  Lattice.Generated (A.valid β J) G

variable (A) in
/-- What is known under `β`: the greatest knowledge whose claims are valid at every generated
knowledge above it. -/
def known (β : Bound Ordinal.{2}) (J : LCallSpec B GF Expr Val) : C → iProp B GF :=
  Lattice.known (A.valid β J)

theorem generated_known : A.Generated β J (A.known β J) := Lattice.generated_known

/-- Introduction: a claim valid at every generated knowledge is known. -/
theorem known_intro {P : iProp B GF} (h : ∀ G, A.Generated β J G → P ⊢ A.valid β J G c) :
    P ⊢ A.known β J c :=
  NoStepIndex.Lattice.known_intro h

/-- Coinduction for one claim: its validity may assume that the knowledge holds it. -/
theorem known_cofix {P : iProp B GF}
    (h : ∀ G, A.Generated β J G → (P ⊢ G c) → P ⊢ A.valid β J G c) :
    P ⊢ A.known β J c :=
  NoStepIndex.Lattice.known_cofix h

/-- Parts whose claims run each other are known together. -/
theorem known_cofix_map {C' : Type _} (ι : C' → C) {P : C' → iProp B GF}
    (h : ∀ G, A.Generated β J G → (∀ c', P c' ⊢ G (ι c')) → ∀ c', P c' ⊢ A.valid β J G (ι c'))
    (c' : C') : P c' ⊢ A.known β J (ι c') :=
  NoStepIndex.Lattice.known_cofix_map ι h c'

variable (A) in
/-- Introduction by a first step that is a pure step, paid as in `valid_of_pure_step`. -/
theorem known_intro_pure_step [Inhabited State] {ς : ThreadId → Expr → iProp B GF}
    [∀ i, PureExecSI (Ectx := Ectx) ς i] {P : iProp B GF} {e' : Expr}
    (hstep : A.expr c -ᵖ-> e') (hkeep : ∀ i, KeepsCrashed (Ectx := Ectx) i (A.expr c))
    (hng : ∀ i, NeverGranted (Ectx := Ectx) (Idx := Idx) i (A.expr c))
    (h : ∀ G, A.Generated β J G → P ⊢ ∀ i, A.pre G c i -∗ ς i (A.expr c) ∗
      ∃ D, thCarriers i D ∗ Obl.fuels D 1 ∗ ∃ R, Wit.layers R ∗
        (ς i e' -∗ thCarriers i D -∗ Wit.creds R -∗
          plwp β (A.dec G) (A.relative J G) ⊥ i (A.mask c) e' (A.post G c i))) :
    P ⊢ A.known β J c :=
  known_intro fun G hG => (h G hG).trans (valid_of_pure_step hstep hkeep hng)

variable (A) in
/-- Coinduction for one claim by a first step that is a pure step, paid as in
`valid_of_pure_step`. -/
theorem known_cofix_pure_step [Inhabited State] {ς : ThreadId → Expr → iProp B GF}
    [∀ i, PureExecSI (Ectx := Ectx) ς i] {P : iProp B GF} {e' : Expr}
    (hstep : A.expr c -ᵖ-> e') (hkeep : ∀ i, KeepsCrashed (Ectx := Ectx) i (A.expr c))
    (hng : ∀ i, NeverGranted (Ectx := Ectx) (Idx := Idx) i (A.expr c))
    (h : ∀ G, A.Generated β J G → (P ⊢ G c) → P ⊢ ∀ i, A.pre G c i -∗ ς i (A.expr c) ∗
      ∃ D, thCarriers i D ∗ Obl.fuels D 1 ∗ ∃ R, Wit.layers R ∗
        (ς i e' -∗ thCarriers i D -∗ Wit.creds R -∗
          plwp β (A.dec G) (A.relative J G) ⊥ i (A.mask c) e' (A.post G c i))) :
    P ⊢ A.known β J c :=
  known_cofix fun G hG hP => (h G hG hP).trans (valid_of_pure_step hstep hkeep hng)

/-- A known claim is, under its precondition, the weakest precondition of its expression against
`J` alone, at the decoder at what is known. -/
theorem known_plain : A.known β J c ⊢ A.plain β J (A.known β J) c :=
  Consistent.plain (Lattice.known_consistent (V := A.valid β J)) c

/-- The consequence of a valid claim: a claim `c'` about the same expression at a larger mask
whose precondition, with `R`, gives that of `c` and whose postcondition follows from that of `c`;
both through masked model updates at the mask of `c'`, the form of `lwpStep_weaken`. -/
theorem valid_consequence {c' : C} {R : iProp B GF} (he : A.expr c' = A.expr c)
    (hE : A.mask c ⊆ A.mask c')
    (h : ∀ i, R ∗ A.pre G c' i ⊢ mupd β (A.dec G) (A.mask c') (A.mask c') iprop(A.pre G c i ∗
      ∀ v, A.post G c i v -∗ mupd β (A.dec G) (A.mask c') (A.mask c') (A.post G c' i v))) :
    R ∗ A.valid β J G c ⊢ A.valid β J G c' := by
  unfold valid
  rw [he]
  iintro ⟨HR, H⟩ %i Hpre
  iapply mupd_lwpStep
  imod h i $$ [HR Hpre] with ⟨Hpre, Hpost⟩
  · iframe HR Hpre
  imodintro
  iapply lwpStep_weaken (W := plwpConf β (A.dec G) (A.relative J G) ⊥)
    (W' := plwpConf β (A.dec G) (A.relative J G) ⊥) (Ψ := A.post G c i)
    (Φ := A.post G c' i) hE (fun _ => glwp_weaken hE) fun _ => .rfl
  iframe Hpost
  iapply H $$ %i Hpre

/-- The consequence of a known claim, as `valid_consequence` at every generated knowledge. -/
theorem known_consequence {c' : C} {R : iProp B GF} (he : A.expr c' = A.expr c)
    (hE : A.mask c ⊆ A.mask c')
    (h : ∀ G, A.Generated β J G → ∀ i, R ∗ A.pre G c' i ⊢
      mupd β (A.dec G) (A.mask c') (A.mask c') iprop(A.pre G c i ∗
        ∀ v, A.post G c i v -∗ mupd β (A.dec G) (A.mask c') (A.mask c') (A.post G c' i v))) :
    R ∗ A.known β J c ⊢ A.known β J c' :=
  known_intro fun G hG =>
    (sep_mono_right (hG.known_le_apply c)).trans (valid_consequence he hE (h G hG))

end LClaims

end Lantana

end
