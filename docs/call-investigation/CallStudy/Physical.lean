import CallStudy.Factor
import NoStepIndex.ProgramLogic.WeakestPre.WeakestPre

/-! Use just the physical step in GPaco. Recover the current weakest precondition
extensionally, including both free coinduction hypotheses. -/

noncomputable section
namespace NoStepIndex.CallStudy
open Iris BI Iris.Std.LawfulSet Iris.ProgramLogic Iris.ProgramLogic.Language
open ToVal (ofVal)
open Ordinals (Ordinal)

variable {B : Type} [UCMRA B] {GF : Type 1 → Type 1} [∀ X, UCMRA (GF X)]
  {U : Type 1 → Type 1} [InvIn GF U]
  {Expr State Obs Val : Type _} [Language Expr State Obs Val] [ProgramG B GF State Val]
  {β : Bound Ordinal.{0}} {d : Label Ordinal.{0} B GF U → iProp B GF}
  {S T J : CallSpec B GF Expr Val}
  {r g u v W : Conf B GF Expr Val → iProp B GF}
  {E : NSet Name} {e : Expr} {Φ : Val → iProp B GF}

/-- The core judgment needs no notion of an operation. -/
def physical (β : Bound Ordinal.{0}) (d : Label Ordinal.{0} B GF U → iProp B GF)
    (r g : Conf B GF Expr Val → iProp B GF) :=
  Lattice.gpaco (wpPre β d) (wpClo β d) r g

theorem empty_step :
    wpStep (Expr := Expr) β d ∅ = wpPre β d :=
  funext fun _ => Std.le_antisymm (fun ⟨_, _, _⟩ => wpStep_empty.1.trans fupd_wpPre)
    (fun ⟨_, _, _⟩ => wpPre_wpStep)

theorem physical_eq : physical β d r g = gwpConf β d ∅ r g := by
  unfold physical
  rw [← empty_step]
  rfl

theorem split_step : Split (wpPre β d) (wpStep β d S) (wpClo β d) S.call where
  phys _ := fun ⟨_, _, _⟩ => wpPre_wpStep
  call _ := fun ⟨_, _, _⟩ => call_wpStep
  cases _ _ hp ha hc := by
    rintro ⟨E, e, Q⟩
    exact (fupd_mono (or_elim (hp _) (ha _))).trans
      ((fupdClo_wpClo (E, e, Q)).trans (hc _))

/-- A direct definition of an open WP over any monotone family of assumptions.
The only physical WP here is the call-free one. -/
def openWP (β : Bound Ordinal.{0}) (d : Label Ordinal.{0} B GF U → iProp B GF)
    (A : (Conf B GF Expr Val → iProp B GF) → Conf B GF Expr Val → iProp B GF)
    (r g : Conf B GF Expr Val → iProp B GF) :=
  physical β d (Lattice.sup r (A (Lattice.gfp fun X =>
    let H := Lattice.sup (Lattice.sup g r) (A X)
    physical β d H H))) g

theorem openWP_eq : openWP β d S.call r g = gwpConf β d S r g :=
  relative_eq wpPre_monotone wpStep_monotone wpClo_monotone S.call_monotone split_step

/-- At a shared pair of hypotheses only the outer greatest fixed point is needed. -/
theorem diagonal_eq :
    after (wpPre β d) (wpClo β d) S.call g = gwpConf β d S g g :=
  after_eq wpPre_monotone wpStep_monotone wpClo_monotone S.call_monotone split_step

/-- In particular, the relative WP at empty external hypotheses. -/
def assumeWP (β : Bound Ordinal.{0}) (d : Label Ordinal.{0} B GF U → iProp B GF)
    (A : (Conf B GF Expr Val → iProp B GF) → Conf B GF Expr Val → iProp B GF) :=
  Lattice.gfp fun X => physical β d (A X) (A X)

theorem assumeWP_eq : assumeWP β d S.call = pwpConf β d S ⊥ := by
  unfold pwpConf
  rw [← diagonal_eq, noHyp_eq_bot]
  unfold after assumeWP
  exact congrArg Lattice.gfp (funext fun _ => by
    rw [Lattice.bot_sup_eq]
    rfl)

/-- Close a raw recursive generator without a CallSpec, its law fields or an
admissibility proof for an extended step. The guard here is physical. -/
theorem close_raw
    {A : (Conf B GF Expr Val → iProp B GF) → Conf B GF Expr Val → iProp B GF}
    (ha : Lattice.Monotone A)
    (impl : A (assumeWP β d A) ≤ wpPre β d (assumeWP β d A)) :
    assumeWP β d A ≤ physical β d ⊥ ⊥ := by
  refine discharge wpPre_monotone wpClo_monotone (fun _ => Std.le_refl _) ?_ impl
  rw [noHyp_eq_bot, Lattice.bot_sup_eq]
  exact Lattice.gfp_unfold_le (fun _ _ hx =>
    Lattice.gupaco_monotone wpPre_monotone (ha hx))

end NoStepIndex.CallStudy
