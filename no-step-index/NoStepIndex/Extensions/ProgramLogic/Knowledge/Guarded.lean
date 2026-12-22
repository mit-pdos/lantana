module

public import NoStepIndex.ProgramLogic.Knowledge.AtRank

/-! # Guarded proofs of claims

An introduction rule for claims with no licence in it. The triples of a family at a knowledge `G`
are put in the guarded hypothesis of the weakest precondition (`Claims.obligations`), so a proof
runs a claim by the base rule once it has taken a step (`Claims.resume`), and a weakest
precondition with that hypothesis makes the claim valid (`Claims.valid_of_guarded`), for every
ambient call specification. For claims that never return, those of a language with no value among
them, the guarded form is validity itself (`Claims.guarded_eq_valid`).

## Main statements
`Claims.valid_of_guarded`, `Claims.establish`, `Claims.cofix_step`, `Claims.guarded_eq_valid` -/

@[expose] public noncomputable section

namespace NoStepIndex
open Iris BI Iris.Std.LawfulSet
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open ToVal (ofVal)
open Ordinals (Ordinal)

namespace Claims

variable {B : Type} [UCMRA B] {GF : Type 1 → Type 1} [∀ X, UCMRA (GF X)]
  {U : Type 1 → Type 1} [InvIn GF U]
variable {Expr State Obs Val : Type _} [Language Expr State Obs Val] [ProgramG B GF State Val]
variable {C : Type _} {A : Claims B GF U Expr Val C} {β : Bound Ordinal.{0}}
  {J : CallSpec B GF Expr Val} {G : C → iProp B GF} {c : C}

/-! ## The guarded form -/

variable (A) in
/-- The triples of the family at `G`, as a hypothesis of the weakest precondition: at the
configuration of a claim whose expression is not a value, its token and its precondition. -/
def obligations (G : C → iProp B GF) : Conf B GF Expr Val → iProp B GF :=
  Lattice.image (fun i => (A.mask i, A.expr i, A.post G i))
    (fun i => iprop(⌜toVal (A.expr i) = none⌝ ∗ G i ∗ A.pre G i))

variable (A) in
/-- The guarded form of validity: under its precondition, the claim `c` has a weakest precondition
against `J` alone, with the triples at `G` as the guarded hypothesis. -/
abbrev guarded (β : Bound Ordinal.{0}) (J : CallSpec B GF Expr Val) (G : C → iProp B GF) (c : C) :
    iProp B GF :=
  iprop(A.pre G c -∗ pwp β (A.dec G) J (A.obligations G) (A.mask c) (A.expr c) (A.post G c))

theorem guarded_body_le :
    gwpConf β (A.dec G) J (A.obligations G) (A.obligations G) ≤
      pwpConf β (A.dec G) (A.relative J G) ⊥ := by
  have h : A.obligations G ≤ pwpConf β (A.dec G) (A.relative J G) ⊥ := by
    apply Lattice.image_le_iff.2
    intro i
    exact pure_elim _ sep_elim_left fun hn =>
      sep_elim_right.trans (A.gwp_run_post CallSpec.le_union_left subset_refl hn)
  exact Std.le_trans (fun ⟨_, _, _⟩ => gwp_mono_callSpec CallSpec.le_union_right)
    (Std.le_trans (Lattice.gupaco_monotone wpStep_monotone h)
      (Lattice.gpaco_gupaco wpStep_monotone wpClo_monotone))

theorem valid_of_guarded : A.guarded β J G c ⊢ A.valid β J G c :=
  wand_mono_right (pwp_unfold.1.trans (wpStep_monotone guarded_body_le _))

/-! ## The rules of a proof with no ambient library -/

variable (A)

/-- The weakest precondition of a claim before its first step: the triples at `G` are guarded. -/
abbrev initialWP (β : Bound Ordinal.{0}) (G : C → iProp B GF) :
    NSet Name → Expr → (Val → iProp B GF) → iProp B GF :=
  pwp β (A.dec G) ∅ (A.obligations G)

/-- The weakest precondition after a step: the triples at `G` may be used. -/
abbrev resumeWP (β : Bound Ordinal.{0}) (G : C → iProp B GF) :
    NSet Name → Expr → (Val → iProp B GF) → iProp B GF :=
  gwp β (A.dec G) ∅ (A.obligations G) (A.obligations G)

/-- After a step, a claim is run from its token and its precondition. -/
theorem resume (hn : toVal (A.expr c) = none) :
    G c ∗ A.pre G c ⊢ A.resumeWP β G (A.mask c) (A.expr c) (A.post G c) := by
  refine Entails.trans ?_ gwp_base
  refine Entails.trans ?_ (Lattice.le_image
    (ι := fun i => (A.mask i, A.expr i, A.post G i))
    (P := fun i => iprop(⌜toVal (A.expr i) = none⌝ ∗ G i ∗ A.pre G i)) c)
  exact emp_sep.2.trans (sep_mono_left (pure_intro hn))

/-- Coinduction for one claim, whatever its first step is. -/
theorem establish {R : iProp B GF}
    (h : ∀ G, A.Generated β ∅ G → (R ⊢ G c) →
      R ∗ A.pre G c ⊢ A.initialWP β G (A.mask c) (A.expr c) (A.post G c)) :
    R ⊢ A.known β ∅ c :=
  known_cofix fun G hG hR => (wand_intro (h G hG hR)).trans valid_of_guarded

/-- Coinduction for one claim whose first step is pure. -/
theorem cofix_step [Inhabited State] {R : iProp B GF} {e' : Expr} (hstep : A.expr c -ᵖ-> e')
    (h : ∀ G, (R ⊢ G c) → R ⊢ A.pre G c -∗ A.resumeWP β G (A.mask c) e' (A.post G c)) :
    R ⊢ A.known β ∅ c :=
  A.known_cofix_pure_step hstep fun G _ hR =>
    (h G hR).trans (wand_mono_right (guarded_body_le (A := A) (G := G) (J := ∅)
      (β := β) (A.mask c, e', A.post G c)))

variable {A}

/-! ## Claims that do not return

A run of a claim that returns no value is the last thing its caller does, so it needs no step after
it, and the licence gives nothing that the guarded hypothesis does not. -/

/-- At one knowledge, from postconditions there that no value satisfies. -/
theorem le_guarded_body
    (hpost : ∀ i, toVal (A.expr i) = none → ∀ v, A.post G i v ⊢ False) :
    pwpConf β (A.dec G) (A.relative J G) ⊥ ≤
      gwpConf β (A.dec G) J (A.obligations G) (A.obligations G) := by
  refine Lattice.gpaco_cofix wpStep_monotone wpClo_monotone fun g' hh hw => ?_
  have next : pwpConf β (A.dec G) (A.relative J G) ⊥ ≤ gwpConf β (A.dec G) J g' g' :=
    fun a => (hw a).trans gwp_base
  rintro ⟨E, e, Q⟩
  refine pwp_unfold.1.trans <| (fupd_mono (or_elim ?_ ?_)).trans fupd_gwp
  · exact (wpPre_monotone next _).trans wpPre_gwp
  · refine (CallSpec.call_union _).1.trans <| or_elim ?_
      ((J.call_monotone next _).trans call_gwp)
    simp only [CallSpec.call_eq, licence_spec]
    iintro ⟨%K, %e', %h, %i, HG, %hi, HP, -⟩
    obtain ⟨hK, rfl⟩ := h
    obtain ⟨rfl, hm, hn⟩ := hi
    iapply gwp_bind_wand K (Ψ := A.post G i)
    isplitl [HG HP]
    · iapply gwp_mask_mono hm
      iapply gwp_mono_callSpec (CallSpec.empty_le J)
      iapply gwp_hyp_mono (g := A.obligations G) (fun _ => .rfl) hh
      iapply A.resume hn
      iframe HG HP
    · iintro %v Hv
      iapply false_elim
      iapply hpost i hn v $$ Hv

/-- Pointwise, at every knowledge, consistent or not, and with no condition on the variance. -/
theorem guarded_eq_valid
    (hpost : ∀ G i, toVal (A.expr i) = none → ∀ v, A.post G i v ⊢ False) :
    A.guarded β J = A.valid β J := by
  funext G i
  apply Std.le_antisymm valid_of_guarded
  exact wand_mono_right ((wpStep_monotone (le_guarded_body (hpost G)) _).trans pwp_unfold.2)

theorem known_guarded
    (hpost : ∀ G i, toVal (A.expr i) = none → ∀ v, A.post G i v ⊢ False) :
    Lattice.known (A.guarded β J) = A.known β J := by
  rw [guarded_eq_valid hpost]
  rfl

section Empty

variable [Language Expr State Obs Empty] [ProgramG B GF State Empty]
  {A : Claims B GF U Expr Empty C} {J : CallSpec B GF Expr Empty}

/-- In a language with no value, no claim returns. -/
theorem guarded_eq_valid_of_empty : A.guarded β J = A.valid β J :=
  guarded_eq_valid fun _ _ _ v => nomatch v

theorem known_guarded_of_empty : Lattice.known (A.guarded β J) = A.known β J :=
  known_guarded fun _ _ _ v => nomatch v

theorem AtRank.fits_known_guarded {b : Ordinal.{0}} [RankLe (Rank.succ Rank.zero) b]
    [J.PreservesFits b] (hA : A.AtRank b) :
    FitsAll b (Lattice.known (A.guarded (.rank b) J)) := by
  rw [known_guarded_of_empty]
  exact hA.fits_known

end Empty

end Claims

end NoStepIndex

end
