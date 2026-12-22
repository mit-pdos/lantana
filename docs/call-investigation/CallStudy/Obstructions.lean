import CallStudy.Feedback
import CallStudy.Paired

/-! Which hypotheses of the decoder construction matter? These countermodels
use propositions. They make no claim about a particular operational WP. -/

noncomputable section
namespace NoStepIndex.CallStudy.Obstructions
open Feedback Paired
open Std (le_refl)

def residual (d a : Prop) := a → ¬d

theorem polar (d x y : Prop) : x ≤ residual d y ↔ y ≤ residual d x :=
  ⟨fun h hy hx => h hx hy, fun h hx hy => h hy hx⟩

theorem decreasing (d : Prop) : Anti (residual d) :=
  fun _ _ sub h z => h (sub z)

/-- For every frozen decoder an exact solution exists. -/
theorem frozen (d : Prop) : Joint (fun _ _ => d) residual residual True (¬d) :=
  ⟨propext ⟨fun _ h => h, fun _ => trivial⟩,
   propext ⟨fun h _ => h, fun h => h trivial⟩⟩

/-- Even monotone decoder assembly and polarity at every fixed decoder
cannot justify the two simultaneous equations. -/
theorem no_joint : ¬ ∃ x y, Joint (fun x y => x ∧ y) residual residual x y := by
  rintro ⟨x, y, hx, hy⟩
  have notBoth : ¬ (x ∧ y) := fun h => (hx.mp h.1) h.2 h
  exact notBoth ⟨hx.mpr (fun _ => notBoth), hy.mpr (fun _ => notBoth)⟩

/-- A decoder seeing one side still needs a round-trip law. -/
theorem one_sided :
    let F := fun (d : Prop) (_ : Prop) => ¬d
    let T := fun (_ _ : Prop) => True
    (∀ d, Anti (F d) ∧ Anti (T d) ∧ Joint (fun _ _ => d) F T (¬d) True) ∧
    ¬ ∃ x y, Joint (fun x _ => x) F T x y := by
  refine ⟨fun _ => ⟨fun _ _ _ => le_refl _, fun _ _ _ => le_refl _, rfl, rfl⟩, ?_⟩
  rintro ⟨x, _, hx, _⟩
  have n : ¬ x := fun h => hx.mp h h
  exact n (hx.mpr n)

/-- An inflationary double application can fail to be monotone. -/
def varying (x : Bool → Prop) (i : Bool) := x i ∨ ¬x (!i)

theorem grows (x : Bool → Prop) : x ≤ varying x := fun _ h => .inl h

theorem not_monotone : ¬ Lattice.Monotone varying := by
  intro h
  have e : (fun _ => False) ≤ (fun b : Bool => b = true) := fun _ hh => hh.elim
  have bad := h e false (.inr (fun k => k))
  rcases bad with bad | bad
  · contradiction
  · exact bad rfl


def component (d y : Bool → Prop) (i : Bool) := residual (d (!i)) (y i)

theorem compatible : Compatible component component :=
  fun d x y h i => (polar (d (!i)) (x i) (y i)).mpr (h i)

theorem varying_eq : varying = round id component component := by
  funext x i
  apply propext
  change (x i ∨ ¬x (!i)) ↔ ((x i → ¬x (!i)) → ¬x (!i))
  constructor
  · rintro (h | h) k
    · exact k h
    · exact h
  · intro h
    by_cases hx : x i
    · exact .inl hx
    · exact .inr (h fun e => (hx e).elim)

theorem nonmonotone_solution (p : Bool → Prop) :
    ¬ Lattice.Monotone (round id component component) ∧
    ∃ x y, p ≤ x ∧ Joint (fun x _ => x) component component x y := by
  have r := polarized p id compatible
  exact ⟨varying_eq ▸ not_monotone, _, _, r.1, r.2⟩

end NoStepIndex.CallStudy.Obstructions
