import CallStudy.Evidence

/-! A proposal can lose evidence without acquiring unrelated evidence.
This supports introduction rules which capture earlier evidence as a frame. -/

noncomputable section
namespace NoStepIndex.CallStudy.Retain
open Lattice
open Std (le_of_eq le_trans le_refl le_antisymm)

section Order

variable {L : Type _} [CompleteLattice L] {F V : L → L} {x : L}

def step (V : L → L) (x : L) := x ⊓ V x
abbrev stage (V : L → L) := Generated (step V)
def final (V : L → L) := Lattice.known (step V)

theorem fixed_iff : x = step V x ↔ Consistent V x :=
  ⟨fun e => le_trans (le_of_eq e) inf_le_right, fun h => (inf_of_le_left h).symm⟩

theorem sound : Consistent V (final V) :=
  le_trans (known_consistent (V := step V)) inf_le_right

theorem at_cut : knownAt (final V) V = final V := knownAt_self sound

theorem generated (h : stage V x) : Generated V x := by
  induction h with
  | apply _ ih =>
    exact Generated.sInf (s := fun y => y = _ ∨ y = _) fun y hy =>
      hy.elim (fun e => e.symm ▸ ih) (fun e => e.symm ▸ ih.apply)
  | sInf _ ih => exact Generated.sInf ih

theorem includes : Lattice.known V ≤ final V := (generated generated_known).known_le

/-- One group of constructors may assume its own introduction rules, and
may use previously checked groups at the same stage. -/
theorem build (mono : Monotone F)
    (check : ∀ y, stage V y → F y ≤ y → F y ≤ V y) (hx : stage V x) : F x ≤ x := by
  induction hx with
  | apply h ih =>
    exact le_trans (mono inf_le_left) (le_inf ih (check _ h ih))
  | sInf h ih =>
    exact le_sInf fun y hy => le_trans (mono (sInf_le hy)) (ih y hy)

theorem closed (mono : Monotone F)
    (check : ∀ y, stage V y → F y ≤ y → F y ≤ V y) :
    F (final V) ≤ final V := build mono check generated_known

/-- Necessary and sufficient for the law at every stage. The premise
of build is stronger because it accepts fields from the whole old stage. -/
theorem all_iff (mono : Monotone F) :
    (∀ x, stage V x → F x ≤ x) ↔ ∀ x, stage V x → F (step V x) ≤ V x := by
  constructor
  · exact fun h _ hx => le_trans (h _ hx.apply) inf_le_right
  · intro h x hx
    induction hx with
    | apply hy ih =>
      exact le_inf (le_trans (mono inf_le_left) ih) (h _ hy)
    | sInf _ ih =>
      exact le_sInf fun y hy => le_trans (mono (sInf_le hy)) (ih y hy)

theorem library {S : L → Prop} (fits : ∀ x, Generated V x → S x)
    (hx : stage V x) : Evidence.accepts S V x :=
  fun _ ok => build ok.mono (fun y hy => ok.check y (fits y (generated hy))) hx

theorem registry {S : L → Prop} (fits : ∀ x, Generated V x → S x) :
    Evidence.saved S V ≤ final V :=
  Evidence.least (library fits generated_known)

theorem monotone_case (mono : Monotone V) : Lattice.known V = final V := by
  refine le_antisymm includes (known_coind fun _ _ ih => ?_)
  exact le_trans sound (mono ih)

end Order
end NoStepIndex.CallStudy.Retain
