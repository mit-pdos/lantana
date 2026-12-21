module

public import NoStepIndex.ProgramLogic.WeakestPre.Call
public import NoStepIndex.ProgramLogic.WeakestPre.Simulation
public import NoStepIndex.Model.Knowledge.BIKnowledge
public import NoStepIndex.Model.Order.GPaco

/-! # Claims: stored programs as a knowledge that is fixed afterwards

A weakest precondition stored in an invariant that it opens mentions the decoder of world
satisfaction on both sides of every masked update, an equation of mixed variance. Consistent
knowledge solves it, after relation transition systems (Hur, Dreyer, Neis, Vafeiadis, POPL 2012):
a family of claims (`Claims`) gives each claim a triple at a knowledge `G`, and running a claim is a
call of the licence of `G` (`Claims.licence`). A claim is valid at `G` when its precondition gives
one step of its expression, the guard, into the weakest precondition relative to `G`. A consistent
knowledge closes its licence (`Claims.Consistent.pwp_close`), so a known claim is, under its
precondition, a weakest precondition against the ambient call specification alone
(`Claims.known_plain`). See `docs/consistent-knowledge.md` §2.2.

## Main statements
`Claims.known_consequence`, `Claims.known_cofix_map`, `Claims.valid_of_fupdLe` -/

@[expose] public noncomputable section

namespace NoStepIndex
open Iris BI Iris.Std.LawfulSet
open Iris.ProgramLogic Language.Notation
open Ordinals (Ordinal)

/-- A family of claims indexed by `C`: a claim is a triple, an expression at a mask with a
precondition and a postcondition, which depend on the knowledge `G`, as the decoder does. A family
is best an `abbrev`, so that the proof mode sees through `A.dec G` and `A.expr c`. -/
structure Claims (B : Type) [UCMRA B] (GF U : Type 1 → Type 1) [∀ X, UCMRA (GF X)]
    (Expr Val C : Type _) where
  /-- The decoder at a knowledge. -/
  dec : (C → iProp B GF) → Label Ordinal.{0} B GF U → iProp B GF
  /-- The mask of a claim. -/
  mask : C → NSet Name
  /-- The expression of a claim. -/
  expr : C → Expr
  /-- The precondition of a claim, at a knowledge. -/
  pre : (C → iProp B GF) → C → iProp B GF
  /-- The postcondition of a claim, at a knowledge. -/
  post : (C → iProp B GF) → C → Val → iProp B GF

namespace Claims

variable {B : Type} [UCMRA B] {GF : Type 1 → Type 1} [∀ X, UCMRA (GF X)]
  {U : Type 1 → Type 1} [InvIn GF U]
variable {Expr State Obs Val : Type _} [Language Expr State Obs Val] [ProgramG B GF State Val]
variable {C : Type _} (A : Claims B GF U Expr Val C)

/-! ## The licence of a knowledge -/

/-- One run of `c` at `G`: its expression, from its precondition, returns values that satisfy its
postcondition. The licence adds the token `G c`. -/
def runOne (G : C → iProp B GF) (c : C) : CallSpec B GF Expr Val where
  spec _ E e Q := iprop(⌜A.expr c = e ∧ A.mask c ⊆ E ∧ toVal e = none⌝ ∗ A.pre G c ∗
    ∀ v, A.post G c v -∗ Q v)
  mono _ _ _ _ _ _ := .rfl
  wand _ E e Q Q' := by
    iintro ⟨⟨%h, Hpre, HQ⟩, HQ'⟩
    iframe %h Hpre
    iintro %v Hv
    iapply HQ'
    iapply HQ $$ Hv
  not_value _ E e Q := by
    iintro ⟨%h, -⟩
    ipureintro; exact h.2.2
  mask_mono _ E E' e Q hE :=
    sep_mono_left (pure_mono fun h => ⟨h.1, fun k hk => hE k (h.2.1 k hk), h.2.2⟩)

/-- The licence of `G`: the family over `G` of the runs of single claims, so `G c` is the token of
`c`. -/
def licence (G : C → iProp B GF) : CallSpec B GF Expr Val :=
  CallSpec.family G (A.runOne G)

omit [InvIn GF U] [ProgramG B GF State Val] in
theorem family_runOne_spec {tok G : C → iProp B GF}
    {W : Conf B GF Expr Val → iProp B GF} {E : NSet Name} {e : Expr}
    {Q : Val → iProp B GF} :
    (CallSpec.family tok (A.runOne G)).spec W E e Q = iprop(∃ c, tok c ∗ ⌜A.expr c = e ∧
      A.mask c ⊆ E ∧ toVal e = none⌝ ∗ A.pre G c ∗ ∀ v, A.post G c v -∗ Q v) :=
  rfl

omit [InvIn GF U] [ProgramG B GF State Val] in
theorem licence_spec {G : C → iProp B GF} {W : Conf B GF Expr Val → iProp B GF}
    {E : NSet Name} {e : Expr} {Q : Val → iProp B GF} :
    (A.licence G).spec W E e Q = iprop(∃ c, G c ∗ ⌜A.expr c = e ∧ A.mask c ⊆ E ∧
      toVal e = none⌝ ∗ A.pre G c ∗ ∀ v, A.post G c v -∗ Q v) :=
  A.family_runOne_spec

/-- The call specification of the weakest precondition relative to `G`: the licence of `G` joined
with `J`. -/
abbrev relative (J : CallSpec B GF Expr Val) (G : C → iProp B GF) :
    CallSpec B GF Expr Val :=
  A.licence G ∪ J

/-! ## Validity and consistency -/

/-- The claim `c` is valid at `G` under the bound `β`: its precondition gives one step of its
expression against `J`, the guard, into the weakest precondition against `A.relative J G`. -/
def valid (β : Bound Ordinal.{0}) (J : CallSpec B GF Expr Val) (G : C → iProp B GF) (c : C) :
    iProp B GF :=
  iprop(A.pre G c -∗ wpStep β (A.dec G) J (pwpConf β (A.dec G) (A.relative J G) ⊥)
    (A.mask c, A.expr c, A.post G c))

/-- The plain weakest precondition of `c` at `G`, under its precondition: against `J` alone, so it
runs no claim. -/
abbrev plain (β : Bound Ordinal.{0}) (J : CallSpec B GF Expr Val) (G : C → iProp B GF) (c : C) :
    iProp B GF :=
  iprop(A.pre G c -∗ pwp β (A.dec G) J ⊥ (A.mask c) (A.expr c) (A.post G c))

/-- The knowledge `G` is consistent under `β`: each of its claims is valid at it. -/
def Consistent (β : Bound Ordinal.{0}) (J : CallSpec B GF Expr Val) (G : C → iProp B GF) :
    Prop :=
  ∀ c, G c ⊢ A.valid β J G c

variable {A} {β : Bound Ordinal.{0}} {J : CallSpec B GF Expr Val} {G : C → iProp B GF} {c : C}

theorem valid_eq :
    A.valid β J G c = iprop(A.pre G c -∗ wpStep β (A.dec G) J
      (pwpConf β (A.dec G) (A.relative J G) ⊥) (A.mask c, A.expr c, A.post G c)) :=
  rfl

theorem valid_pwp :
    A.valid β J G c ⊢
      A.pre G c -∗ pwp β (A.dec G) (A.relative J G) ⊥ (A.mask c) (A.expr c) (A.post G c) :=
  wand_mono_right <|
    (wpStep_mono_callSpec CallSpec.le_union_right _).trans (wpStep_gwp_fold (r := ⊥) (g := ⊥) _)

theorem valid_of_wpPre :
    (A.pre G c -∗ fupd β (A.dec G) (A.mask c) (A.mask c)
        (wpPre β (A.dec G) (pwpConf β (A.dec G) (A.relative J G) ⊥)
          (A.mask c, A.expr c, A.post G c))) ⊢
      A.valid β J G c :=
  wand_mono_right (fupd_mono or_intro_l)

theorem valid_of_pure_step [Inhabited State] {e' : Expr} (h : A.expr c -ᵖ-> e') :
    (A.pre G c -∗ pwp β (A.dec G) (A.relative J G) ⊥ (A.mask c) e' (A.post G c)) ⊢
      A.valid β J G c :=
  wand_mono_right <| (wpPre_pure_step (W := pwpConf β (A.dec G) (A.relative J G) ⊥)
    h).trans wpPre_wpStep

variable (A) in
/-- The family is explicit, since elaboration would otherwise unify the goal's expression with
`?A.expr ?c`. -/
theorem gwp_run {J' : CallSpec B GF Expr Val}
    {r g : Conf B GF Expr Val → iProp B GF} {E : NSet Name} {Φ : Val → iProp B GF}
    (hJ : A.licence G ≤ J') (hE : A.mask c ⊆ E) (hv : toVal (A.expr c) = none) :
    G c ∗ A.pre G c ∗ (∀ v, A.post G c v -∗ Φ v) ⊢ gwp β (A.dec G) J' r g E (A.expr c) Φ := by
  refine .trans ?_ (CallSpec.gwp_call_le hJ)
  rw [licence_spec]
  iintro ⟨HG, Hpre, HΦ⟩
  iexists c
  iframe HG Hpre HΦ
  ipureintro; exact ⟨rfl, hE, hv⟩

variable (A) in
theorem gwp_run_post {J' : CallSpec B GF Expr Val}
    {r g : Conf B GF Expr Val → iProp B GF} {E : NSet Name}
    (hJ : A.licence G ≤ J') (hE : A.mask c ⊆ E) (hv : toVal (A.expr c) = none) :
    G c ∗ A.pre G c ⊢ gwp β (A.dec G) J' r g E (A.expr c) (A.post G c) :=
  (sep_mono_right (sep_emp.2.trans (sep_mono_right
    (forall_intro fun _ => wand_intro emp_sep.1)))).trans (A.gwp_run hJ hE hv)

/-- Why validity has a guard: relative to `G`, a claim of `G` gives its own weakest precondition by
running itself, so without the step of `valid` every claim about an expression that is not a value,
one about a stuck expression included, would be valid. -/
theorem pwp_of_claim (hv : toVal (A.expr c) = none) :
    G c ⊢ A.pre G c -∗ pwp β (A.dec G) (A.relative J G) ⊥ (A.mask c) (A.expr c) (A.post G c) :=
  wand_intro (A.gwp_run_post CallSpec.le_union_left subset_refl hv)

/-! ## Closing

A consistent knowledge closes its own licence (`docs/consistent-knowledge.md` §1.6, Theorem 6). -/

theorem family_runOne_step {tok : C → iProp B GF} (htok : ∀ c, tok c ⊢ A.valid β J G c)
    (E : NSet Name) (e : Expr) (Q : Val → iProp B GF) :
    (CallSpec.family tok (A.runOne G)).spec
        (pwpConf β (A.dec G) (A.relative J G) ⊥) E e Q ⊢
      wpStep β (A.dec G) J (pwpConf β (A.dec G) (A.relative J G) ⊥)
        (E, e, Q) := by
  unfold valid at htok
  rw [family_runOne_spec]
  iintro ⟨%c, Htok, %hc, Hpre, HQ⟩
  obtain ⟨rfl, hE, -⟩ := hc
  iapply wpStep_weaken (W := pwpConf β (A.dec G) (A.relative J G) ⊥)
    (W' := pwpConf β (A.dec G) (A.relative J G) ⊥) (Ψ := A.post G c) (Φ := Q)
    hE (fun _ => gwp_weaken hE) fun _ => .rfl
  isplitl [Htok Hpre]
  · iapply htok c $$ Htok Hpre
  iintro %v Hv
  imodintro
  iapply HQ $$ Hv

theorem Consistent.licence_step (hG : A.Consistent β J G) (E : NSet Name) (e : Expr)
    (Q : Val → iProp B GF) :
    (A.licence G).spec (pwpConf β (A.dec G) (A.relative J G) ⊥) E e Q ⊢
      wpStep β (A.dec G) J (pwpConf β (A.dec G) (A.relative J G) ⊥)
        (E, e, Q) :=
  family_runOne_step hG E e Q

theorem Consistent.wpStep_relative (hG : A.Consistent β J G)
    {g : Conf B GF Expr Val → iProp B GF}
    (hg : ∀ a, pwpConf β (A.dec G) (A.relative J G) ⊥ a ⊢ g a)
    (a : Conf B GF Expr Val) :
    wpStep β (A.dec G) (A.relative J G)
        (pwpConf β (A.dec G) (A.relative J G) ⊥) a ⊢
      gwpConf β (A.dec G) J ⊥ g a :=
  CallSpec.wpStep_close hG.licence_step hg a

theorem Consistent.pwp_close (hG : A.Consistent β J G) {E : NSet Name} {e : Expr}
    {Φ : Val → iProp B GF} :
    pwp β (A.dec G) (A.relative J G) ⊥ E e Φ ⊢ pwp β (A.dec G) J ⊥ E e Φ :=
  CallSpec.pwp_close hG.licence_step

theorem Consistent.plain (hG : A.Consistent β J G) (c : C) : G c ⊢ A.plain β J G c :=
  (hG c).trans <| valid_pwp.trans (wand_mono_right hG.pwp_close)

/-! ## What is known -/

variable (A) in
/-- The generated knowledges: the knowledges that validity generates (`Lattice.Generated`). -/
abbrev Generated (β : Bound Ordinal.{0}) (J : CallSpec B GF Expr Val) (G : C → iProp B GF) :
    Prop :=
  Lattice.Generated (A.valid β J) G

variable (A) in
/-- What is known under `β`: the greatest knowledge whose claims are valid at every generated
knowledge above it. -/
def known (β : Bound Ordinal.{0}) (J : CallSpec B GF Expr Val) : C → iProp B GF :=
  Lattice.known (A.valid β J)

theorem generated_known : A.Generated β J (A.known β J) := Lattice.generated_known

theorem known_intro {P : iProp B GF} (h : ∀ G, A.Generated β J G → P ⊢ A.valid β J G c) :
    P ⊢ A.known β J c :=
  NoStepIndex.Lattice.known_intro h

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
theorem known_intro_pure_step [Inhabited State] {P : iProp B GF} {e' : Expr}
    (hstep : A.expr c -ᵖ-> e')
    (h : ∀ G, A.Generated β J G →
      P ⊢ A.pre G c -∗ pwp β (A.dec G) (A.relative J G) ⊥ (A.mask c) e' (A.post G c)) :
    P ⊢ A.known β J c :=
  known_intro fun G hG => (h G hG).trans (valid_of_pure_step hstep)

variable (A) in
theorem known_cofix_pure_step [Inhabited State] {P : iProp B GF} {e' : Expr}
    (hstep : A.expr c -ᵖ-> e')
    (h : ∀ G, A.Generated β J G → (P ⊢ G c) →
      P ⊢ A.pre G c -∗ pwp β (A.dec G) (A.relative J G) ⊥ (A.mask c) e' (A.post G c)) :
    P ⊢ A.known β J c :=
  known_cofix fun G hG hP => (h G hG hP).trans (valid_of_pure_step hstep)

theorem known_plain : A.known β J c ⊢ A.plain β J (A.known β J) c :=
  Consistent.plain (Lattice.known_consistent (V := A.valid β J)) c

theorem valid_consequence {c' : C} {R : iProp B GF} (he : A.expr c' = A.expr c)
    (hE : A.mask c ⊆ A.mask c')
    (h : R ∗ A.pre G c' ⊢ fupd β (A.dec G) (A.mask c') (A.mask c') iprop(A.pre G c ∗
      ∀ v, A.post G c v -∗ fupd β (A.dec G) (A.mask c) (A.mask c) (A.post G c' v))) :
    R ∗ A.valid β J G c ⊢ A.valid β J G c' := by
  have hfupd : fupd β (A.dec G) (A.mask c') (A.mask c')
        (wpStep β (A.dec G) J (pwpConf β (A.dec G) (A.relative J G) ⊥)
          (A.mask c', A.expr c, A.post G c')) ⊢
      wpStep β (A.dec G) J (pwpConf β (A.dec G) (A.relative J G) ⊥)
        (A.mask c', A.expr c, A.post G c') := by
    rw [wpStep_eq]
    exact fupd_trans
  unfold valid
  rw [he]
  iintro ⟨HR, H⟩ Hpre
  iapply hfupd
  imod h $$ [HR Hpre] with ⟨Hpre, Hpost⟩
  · iframe HR Hpre
  imodintro
  iapply wpStep_weaken (W := pwpConf β (A.dec G) (A.relative J G) ⊥)
    (W' := pwpConf β (A.dec G) (A.relative J G) ⊥) (Ψ := A.post G c)
    (Φ := A.post G c') hE (fun _ => gwp_weaken hE) fun _ => .rfl
  iframe Hpost
  iapply H $$ Hpre

theorem known_consequence {c' : C} {R : iProp B GF} (he : A.expr c' = A.expr c)
    (hE : A.mask c ⊆ A.mask c')
    (h : ∀ G, A.Generated β J G → R ∗ A.pre G c' ⊢ fupd β (A.dec G) (A.mask c') (A.mask c')
      iprop(A.pre G c ∗
        ∀ v, A.post G c v -∗ fupd β (A.dec G) (A.mask c) (A.mask c) (A.post G c' v))) :
    R ∗ A.known β J c ⊢ A.known β J c' :=
  known_intro fun G hG =>
    (sep_mono_right (hG.known_le_apply c)).trans (valid_consequence he hE (h G hG))

theorem known_gwp_fupdLe {β' : Bound Ordinal.{0}} {d' : Label Ordinal.{0} B GF U → iProp B GF}
    {J' : CallSpec B GF Expr Val} {r g : Conf B GF Expr Val → iProp B GF}
    {E : NSet Name} {Φ : Val → iProp B GF} (hw : FUpdLe β (A.dec (A.known β J)) β' d')
    (hJ : J ≤ J') (hE : A.mask c ⊆ E) :
    A.known β J c ∗ A.pre (A.known β J) c ∗ (∀ v, A.post (A.known β J) c v -∗ Φ v) ⊢
      gwp β' d' J' r g E (A.expr c) Φ :=
  sep_assoc.2.trans <| (sep_mono_left (wand_elim known_plain)).trans <|
    (pwp_wand_fupdLe (g := g) hw hJ hE).trans gwp_of_pwp

variable (A) in
/-- Validity from a first step whose calls are calls of `J` or runs of claims from their validity:
a program that runs the licence of `G` after a step of its own is imported so, which links
libraries that call each other. -/
theorem valid_of_fupdLe {β₀ : Bound Ordinal.{0}} {E : NSet Name}
    {d : Label Ordinal.{0} B GF U → iProp B GF}
    {J₀ J₁ : CallSpec B GF Expr Val} {Φ : Val → iProp B GF}
    (hw : FUpdLe β₀ d β (A.dec G))
    (hJ₀ : J₀ ≤ CallSpec.family (A.valid β J G) (A.runOne G) ∪ J) (hJ₁ : J₁ ≤ A.relative J G)
    (hE : E ⊆ A.mask c) (hpost : ∀ v, Φ v ⊢ A.post G c v) :
    (A.pre G c -∗ wpStep β₀ d J₀ (pwpConf β₀ d J₁ ⊥) (E, A.expr c, Φ)) ⊢
      A.valid β J G c := by
  have hW : ∀ (E₁ E₂ : NSet Name) (e : Expr) (Φ₁ Φ₂ : Val → iProp B GF), E₁ ⊆ E₂ →
      (∀ v, Φ₁ v ⊢ Φ₂ v) → pwp β₀ d J₁ ⊥ E₁ e Φ₁ ⊢ pwp β (A.dec G) (A.relative J G) ⊥ E₂ e Φ₂ :=
    fun _ _ _ _ _ h hΦ => (gwp_mono hΦ).trans (pwp_mono_fupdLe hw hJ₁ h)
  rw [valid_eq]
  refine wand_mono_right <| (wpStep_mono_fupdLe_post hw.fupd_le hJ₀ hE hpost
    (fun e => hW _ _ e _ _ hE hpost) (fun _ => hW _ _ _ _ _ subset_refl fun _ => .rfl)).trans ?_
  exact CallSpec.wpStep_union (fun ctx _ _ _ _ => gwp_bind ctx)
    (family_runOne_step fun _ => .rfl) _

theorem Consistent.valid_fupdLe (hG : A.Consistent β J G) {C' : Type _}
    {A' : Claims B GF U Expr Val C'} {β' : Bound Ordinal.{0}} {J' : CallSpec B GF Expr Val}
    {G' tok : C' → iProp B GF} {c' : C'} (hvalid : ∀ c', tok c' ⊢ A'.valid β' J' G' c')
    (hclaim : ∀ c', tok c' ⊢ G' c') (hw : FUpdLe β (A.dec G) β' (A'.dec G'))
    (hJ : J ≤ CallSpec.family tok (A'.runOne G') ∪ J') (he : A'.expr c' = A.expr c)
    (hE : A.mask c ⊆ A'.mask c') (hpre : A'.pre G' c' ⊢ A.pre G c)
    (hpost : ∀ v, A.post G c v ⊢ A'.post G' c' v) :
    G c ⊢ A'.valid β' J' G' c' := by
  have hJ₀ := CallSpec.le_trans hJ <| CallSpec.union_le
    (CallSpec.le_trans (CallSpec.family_mono hvalid) CallSpec.le_union_left)
    CallSpec.le_union_right
  have hJ₁ := CallSpec.le_trans hJ <| CallSpec.union_le
    (CallSpec.le_trans (J' := A'.licence G') (CallSpec.family_mono hclaim)
      CallSpec.le_union_left) CallSpec.le_union_right
  refine (hG c).trans ?_
  rw [valid_eq, ← he]
  exact (wand_mono_right (wpStep_monotone (fun _ => hG.pwp_close) _)).trans <|
    (wand_mono_left hpre).trans (A'.valid_of_fupdLe hw hJ₀ hJ₁ hE hpost)

/-- Linking a lower library that runs the programs of the library above it. -/
theorem known_le_known {C' : Type _}
    {A' : Claims B GF U Expr Val C'} {β' : Bound Ordinal.{0}} {J' : CallSpec B GF Expr Val}
    {c' : C'}
    (he : A'.expr c' = A.expr c) (hE : A.mask c ⊆ A'.mask c')
    (hw : ∀ G', A'.Generated β' J' G' → FUpdLe β (A.dec (A.known β J)) β' (A'.dec G'))
    (hJ : ∀ G', A'.Generated β' J' G' →
      J ≤ CallSpec.family (A'.known β' J') (A'.runOne G') ∪ J')
    (hpre : ∀ G', A'.Generated β' J' G' → A'.pre G' c' ⊢ A.pre (A.known β J) c)
    (hpost : ∀ G', A'.Generated β' J' G' → ∀ v, A.post (A.known β J) c v ⊢ A'.post G' c' v) :
    A.known β J c ⊢ A'.known β' J' c' :=
  known_intro fun G' hG' =>
    Consistent.valid_fupdLe (Lattice.known_consistent (V := A.valid β J)) hG'.known_le_apply
      hG'.known_le (hw G' hG') (hJ G' hG') he hE (hpre G' hG') (hpost G' hG')

end Claims

end NoStepIndex

end
