import CallStudy.Physical
import NoStepIndex.ProgramLogic.Knowledge.AtRank

/-! Token-indexed obligations over a physical WP. The first definitions have
no parameter for an ambient specification. The bridge also handles ambient calls. -/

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

/-- An assumption about the surrounding program, indexed by a claim and a context.
It consumes the token, precondition and a continuation for every allowed result. -/
def runs (A : Claims B GF U Expr Val C) (G : C → iProp B GF)
    (X : Conf B GF Expr Val → iProp B GF) : Conf B GF Expr Val → iProp B GF
  | (E, e, Q) => iprop(∃ (c : C) (K : Expr → Expr),
      ⌜Context K ∧ e = K (A.expr c) ∧ A.mask c ⊆ E ∧ toVal (A.expr c) = none⌝ ∗
      G c ∗ A.pre G c ∗ ∀ w, A.post G c w -∗ X (E, K (ofVal w), Q))

/-- One real step into the WP with recursive assumptions. G is held fixed
throughout that inner calculation. -/
def valid (A : Claims B GF U Expr Val C) (β : Bound Ordinal.{0}) (G : C → iProp B GF)
    (c : C) : iProp B GF :=
  iprop(A.pre G c -∗ wpPre β (A.dec G) (assumeWP β (A.dec G) (runs A G))
    (A.mask c, A.expr c, A.post G c))

def known (A : Claims B GF U Expr Val C) (β : Bound Ordinal.{0}) : C → iProp B GF :=
  Lattice.known (valid A β)

omit [ProgramG B GF State Val] [InvIn GF U] in
theorem runs_eq : runs A G = (A.licence G).call := by
  apply Std.le_antisymm
  · rintro X ⟨E, e, Q⟩
    simp only [CallSpec.call_eq, Claims.licence_spec, runs]
    iintro ⟨%c, %K, %h, HG, HP, HK⟩
    iexists K, A.expr c
    isplitr [HG HP HK]
    · ipureintro
      exact ⟨h.1, h.2.1⟩
    · iexists c
      iframe HG HP HK
      ipureintro
      exact ⟨rfl, h.2.2⟩
  · rintro X ⟨E, e, Q⟩
    simp only [CallSpec.call_eq, Claims.licence_spec, runs]
    iintro ⟨%K, %e', %h, H⟩
    icases H with ⟨%c, HG, %ho, HP, HK⟩
    obtain ⟨rfl, hm, hn⟩ := ho
    iexists c, K
    iframe HG HP HK
    ipureintro
    exact ⟨h.1, h.2, hm, hn⟩

theorem split_ambient {S : CallSpec B GF Expr Val} :
    Split (wpStep β d J) (wpStep β d (S ∪ J)) (wpClo β d) S.call where
  phys _ := fun a => wpStep_mono_callSpec CallSpec.le_union_right a
  call _ := fun ⟨_, _, _⟩ => (CallSpec.call_le CallSpec.le_union_left _).trans call_wpStep
  cases _ _ hp ha hc := by
    rintro ⟨E, e, Q⟩
    refine (fupd_mono (or_elim (wpPre_wpStep.trans (hp _)) ?_)).trans
      ((fupdClo_wpClo (E, e, Q)).trans (hc _))
    exact (CallSpec.call_union _).1.trans (or_elim (ha _) (call_wpStep.trans (hp _)))

/-- The outer fixed point can also be taken over an ambient library WP. -/
theorem ambient_eq :
    after (wpStep β d J) (wpClo β d) (runs A G) ⊥ =
      pwpConf β d (A.relative J G) ⊥ := by
  rw [runs_eq]
  exact after_eq wpStep_monotone wpStep_monotone wpClo_monotone
    (A.licence G).call_monotone split_ambient

theorem body_eq :
    assumeWP β d (runs A G) = pwpConf β d (A.relative ∅ G) ⊥ := by
  rw [← ambient_eq, empty_step, runs_eq, assumeWP_eq]
  exact diagonal_eq.symm

/-- This equality is at every proposed knowledge, even an inconsistent one. -/
theorem valid_eq : valid A β = A.valid β ∅ := by
  funext G c
  unfold valid
  rw [body_eq, Claims.valid_eq, empty_step]

theorem known_eq : known A β = A.known β ∅ := by
  unfold known
  rw [valid_eq]
  rfl

theorem fits_known {b : Ordinal.{0}} [RankLe (Rank.succ Rank.zero) b] (h : A.AtRank b) :
    FitsAll b (known A (.rank b)) := by
  rw [known_eq]
  exact h.fits_known

end NoStepIndex.CallStudy
