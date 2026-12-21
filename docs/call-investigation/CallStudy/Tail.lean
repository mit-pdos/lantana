import CallStudy.Direct

/-! Orthogonality of the ambient library and the guarded obligations. The two
validities coincide for nonreturning claims, even in mixed-variance families. -/

noncomputable section
namespace NoStepIndex.CallStudy
open Iris BI Iris.Std.LawfulSet Iris.ProgramLogic Iris.ProgramLogic.Language
open ToVal (ofVal)
open Ordinals (Ordinal)

variable {B : Type} [UCMRA B] {GF : Type 1 → Type 1} [∀ X, UCMRA (GF X)]
  {U : Type 1 → Type 1} [InvIn GF U]
  {Expr State Obs Val : Type _} [Language Expr State Obs Val] [ProgramG B GF State Val]
  {β : Bound Ordinal.{0}} {d : Label Ordinal.{0} B GF U → iProp B GF}
  {C : Type _} {A : Claims B GF U Expr Val C} {G : C → iProp B GF} {c : C}
  {J : CallSpec B GF Expr Val}

/-- Keep the library explicit in this layer. The obligations alone supply local calls. -/
def guarded (A : Claims B GF U Expr Val C) (β : Bound Ordinal.{0})
    (J : CallSpec B GF Expr Val) (G : C → iProp B GF) (c : C) : iProp B GF :=
  iprop(A.pre G c -∗ pwp β (A.dec G) J (obligations A G) (A.mask c) (A.expr c) (A.post G c))

theorem guarded_empty : guarded A β ∅ = direct A β :=
  funext fun _ => funext fun _ => direct_eq.symm

theorem guarded_body_le :
    gwpConf β (A.dec G) J (obligations A G) (obligations A G) ≤
      pwpConf β (A.dec G) (A.relative J G) ⊥ := by
  have h : obligations A G ≤ pwpConf β (A.dec G) (A.relative J G) ⊥ := by
    apply Lattice.image_le_iff.2
    intro i
    exact pure_elim _ sep_elim_left fun hn =>
      sep_elim_right.trans (A.gwp_run_post CallSpec.le_union_left subset_refl hn)
  exact Std.le_trans (fun ⟨_, _, _⟩ => gwp_mono_callSpec CallSpec.le_union_right)
    (Std.le_trans (Lattice.gupaco_monotone wpStep_monotone h)
      (Lattice.gpaco_gupaco wpStep_monotone wpClo_monotone))

theorem guarded_valid : guarded A β J G c ⊢ A.valid β J G c :=
  wand_mono_right (pwp_unfold.1.trans (wpStep_monotone guarded_body_le _))

/-- A sufficient condition at a single proposed knowledge. A call can progress
abstractly but cannot require a subsequent step in a returning context. -/
theorem tail_body
    (stop : ∀ i, toVal (A.expr i) = none → ∀ w, A.post G i w ⊢ False) :
    pwpConf β (A.dec G) (A.relative J G) ⊥ ≤
      gwpConf β (A.dec G) J (obligations A G) (obligations A G) := by
  refine Lattice.gpaco_cofix wpStep_monotone wpClo_monotone fun g' hh hw => ?_
  have next : pwpConf β (A.dec G) (A.relative J G) ⊥ ≤ gwpConf β (A.dec G) J g' g' :=
    fun a => (hw a).trans gwp_base
  rintro ⟨E, e, Q⟩
  refine pwp_unfold.1.trans <| (fupd_mono (or_elim ?_ ?_)).trans fupd_gwp
  · exact (wpPre_monotone next _).trans wpPre_gwp
  · refine (CallSpec.call_union _).1.trans <| or_elim ?_
      ((J.call_monotone next _).trans call_gwp)
    rw [← runs_eq]
    simp only [runs]
    iintro ⟨%i, %K, %h, HG, HP, -⟩
    obtain ⟨hK, rfl, hm, hn⟩ := h
    iapply gwp_bind_wand K (Ψ := A.post G i)
    isplitl [HG HP]
    · iapply gwp_mask_mono hm
      iapply gwp_mono_callSpec (CallSpec.empty_le J)
      iapply gwp_hyp_mono (g := obligations A G) (fun _ => .rfl) hh
      iapply run A hn
      iframe HG HP
    · iintro %w Hw
      iapply false_elim
      iapply stop i hn w $$ Hw

theorem tail_valid (stop : ∀ G i, toVal (A.expr i) = none → ∀ w, A.post G i w ⊢ False) :
    guarded A β J = A.valid β J := by
  funext G i
  apply Std.le_antisymm guarded_valid
  exact wand_mono_right ((wpStep_monotone (tail_body (stop G)) _).trans pwp_unfold.2)

theorem tail_known (stop : ∀ G i, toVal (A.expr i) = none → ∀ w, A.post G i w ⊢ False) :
    Lattice.known (guarded A β J) = A.known β J := by
  rw [tail_valid stop]
  rfl

/-- MachCSL has no expression values. No restriction on the precondition, decoder
or the way in which suspended peers occur inside them. -/
theorem empty_valid {A : Claims B GF U Expr Empty C}
    [Language Expr State Obs Empty] [ProgramG B GF State Empty] :
    direct A β = A.valid β ∅ := by
  rw [← guarded_empty]
  exact tail_valid fun _ _ _ w => nomatch w


/-- This gives both the canonical tokens and the existing rank theorem to a
presentation with only guarded assumptions. -/
theorem empty_known {A : Claims B GF U Expr Empty C}
    [Language Expr State Obs Empty] [ProgramG B GF State Empty] :
    Lattice.known (direct A β) = A.known β ∅ := by
  rw [empty_valid]
  rfl

theorem empty_fits {A : Claims B GF U Expr Empty C}
    [Language Expr State Obs Empty] [ProgramG B GF State Empty]
    {b : Ordinal.{0}} [RankLe (Rank.succ Rank.zero) b] (ranked : A.AtRank b) :
    FitsAll b (Lattice.known (direct A (.rank b))) := by
  rw [empty_known]
  exact ranked.fits_known

/-- Default user judgment after one guarded step. -/
abbrev resumeWP (A : Claims B GF U Expr Val C) (β : Bound Ordinal.{0})
    (G : C → iProp B GF) :=
  gwp β (A.dec G) ∅ (obligations A G) (obligations A G)

/-- The proof obligation before a first step. -/
abbrev initialWP (A : Claims B GF U Expr Val C) (β : Bound Ordinal.{0})
    (G : C → iProp B GF) :=
  pwp β (A.dec G) ∅ (obligations A G)

/-- Arbitrary physical guards, also for nondeterministic and stateful execution. -/
theorem establish (A : Claims B GF U Expr Val C) {R : iProp B GF}
    (h : ∀ G, Lattice.Generated (valid A β) G → (R ⊢ G c) →
      R ∗ A.pre G c ⊢ initialWP A β G (A.mask c) (A.expr c) (A.post G c)) :
    R ⊢ known A β c := by
  refine Lattice.known_cofix fun G gen ih => Entails.trans ?_ direct_valid
  rw [direct_eq]
  exact wand_intro (h G gen ih)

theorem resume (A : Claims B GF U Expr Val C) (hn : toVal (A.expr c) = none) :
    G c ∗ A.pre G c ⊢ resumeWP A β G (A.mask c) (A.expr c) (A.post G c) :=
  run A hn

end NoStepIndex.CallStudy
