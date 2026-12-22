import CallStudy.Exact

/-! Feedback through a varying decoder. Eliminate a role when possible.
The orbit construction uses inflation at its limit. No order on decoders. -/

noncomputable section
namespace NoStepIndex.CallStudy.Feedback
open Iris BI
open Std (le_trans le_of_eq le_refl le_antisymm)
open Lattice (CompleteLattice sSup sSup_le le_sSup)

section Orbit
variable {L : Type _} [CompleteLattice L] {p x : L} {H : L → L}

/-- Close a seed under the proposed operation and nonempty joins. -/
inductive Reach (p : L) (H : L → L) : L → Prop
  | seed : Reach p H p
  | step {x : L} : Reach p H x → Reach p H (H x)
  | join {s : L → Prop} : (∃ x, s x) → (∀ x, s x → Reach p H x) → Reach p H (sSup s)

def limit (p : L) (H : L → L) : L := sSup (Reach p H)

theorem at_limit : Reach p H (limit p H) :=
  .join ⟨p, .seed⟩ fun _ h => h

theorem contains : p ≤ limit p H := le_sSup Reach.seed

theorem closed : H (limit p H) ≤ limit p H :=
  le_sSup (Reach.step at_limit)

theorem invariant {Q : L → Prop} (base : Q p)
    (advance : ∀ x, Q x → Q (H x))
    (joins : ∀ s, (∃ x, s x) → (∀ x, s x → Q x) → Q (sSup s))
    (hx : Reach p H x) : Q x := by
  induction hx with
  | seed => exact base
  | step _ ih => exact advance _ ih
  | join ne _ ih => exact joins _ ne ih

/-- Exactness only asks for the opposite inequality on the generated
proposals. It suffices to prove it at the limit alone. -/
theorem fixed (grow : ∀ x, Reach p H x → x ≤ H x) : limit p H = H (limit p H) :=
  le_antisymm (grow _ at_limit) closed

theorem bounded {b : L} (start : p ≤ b)
    (step : ∀ x, x ≤ b → H x ≤ b) : limit p H ≤ b :=
  invariant (Q := fun x => x ≤ b) start step (fun _ _ ih => sSup_le ih) at_limit

/-- A monotone reduced map also works above any seed it extends. -/
theorem fixed_mono (mono : Lattice.Monotone H) (hp : p ≤ H p) :
    limit p H = H (limit p H) := by
  apply fixed
  intro x hx
  refine invariant (Q := fun x => x ≤ H x) hp (fun _ h => mono h) ?_ hx
  intro s _ ih
  exact sSup_le fun y hy => le_trans (ih y hy) (mono (le_sSup hy))

theorem least (mono : Lattice.Monotone H) (start : p ≤ x) (step : H x ≤ x) :
    limit p H ≤ x :=
  bounded start fun _ h => le_trans (mono h) step

end Orbit

section Roles

variable {L R D : Type _} {F : D → R → L} {T : D → L → R}

/-- The equations always use the decoder of the very pair they return. -/
def Joint (d : L → R → D) (F : D → R → L) (T : D → L → R) (x : L) (y : R) :=
  x = F (d x y) y ∧ y = T (d x y) x

def round (d : L → D) (F : D → R → L) (T : D → L → R) (x : L) :=
  F (d x) (T (d x) x)

theorem reduce {d : L → D} {x : L} {y : R} :
    Joint (fun x _ => d x) F T x y ↔ x = round d F T x ∧ y = T (d x) x := by
  simp only [Joint, round]
  constructor <;> rintro ⟨e, rfl⟩ <;> exact ⟨e, rfl⟩

variable [CompleteLattice L] [CompleteLattice R]

/-- A one-way compatibility condition, strictly weaker than requiring
a Galois connection. Each test is made at a single decoder. -/
def Compatible (F : D → R → L) (T : D → L → R) : Prop :=
  ∀ w x y, y ≤ T w x → x ≤ F w y

/-- This permits arbitrary dependence on both roles provided we can select
a consistent right side. It is exact on the left. -/
theorem selected (p : L) {d : L → R → D} {f : L → R}
    (ok : Compatible F T) (pick : ∀ x, f x ≤ T (d x (f x)) x) :
    let x := limit p (fun x => F (d x (f x)) (f x))
    p ≤ x ∧ x = F (d x (f x)) (f x) ∧ f x ≤ T (d x (f x)) x :=
  ⟨contains, fixed (fun x _ => ok _ _ _ (pick x)), pick _⟩

/-- Even for joint feedback there is a certified choice on the right for
each x. Requiring exactness on this side too is an extra test. -/
theorem hybrid (p : L) (d : L → R → D) (ok : Compatible F T) :
    ∃ x y, p ≤ x ∧ x = F (d x y) y ∧ y ≤ T (d x y) x ∧
      y = Lattice.known (fun z => T (d x z) x) := by
  let f x := Lattice.known (fun z => T (d x z) x)
  obtain ⟨lo, eq, safe⟩ := selected p (d := d) (f := f) ok
    (fun _ => Lattice.known_consistent)
  exact ⟨_, _, lo, eq, safe, rfl⟩

/-- Exact on both sides for an arbitrary one-sided decoder. -/
theorem polarized (p : L) (d : L → D) (ok : Compatible F T) :
    let x := limit p (round d F T)
    p ≤ x ∧ Joint (fun x _ => d x) F T x (T (d x) x) :=
  ⟨contains, reduce.mpr ⟨fixed (fun _ _ => ok _ _ _ (le_refl _)), rfl⟩⟩

/-- Which tests on the second side survive the choice of solution?
An upper bound on the first side and uniform tests up to this bound suffice. -/
theorem tests {p b : L} {s : R} {d : L → D} (ok : Compatible F T)
    (start : p ≤ b) (step : ∀ x, x ≤ b → round d F T x ≤ b)
    (test : ∀ x, x ≤ b → s ≤ T (d x) x) :
    ∃ x y, Joint (fun x _ => d x) F T x y ∧ p ≤ x ∧ x ≤ b ∧ s ≤ y :=
  have h := polarized p d ok
  have hi := bounded start step
  ⟨_, _, h.2, h.1, hi, test _ hi⟩

end Roles

section Rank
variable {B : Type} [UCMRA B] {GF : Type 1 → Type 1} [∀ X, UCMRA (GF X)]
  {C : Type _} {b : Ordinals.Ordinal.{0}} {p : C → iProp B GF}
  {H : (C → iProp B GF) → C → iProp B GF}

theorem fits_limit (hp : FitsAll b p) (step : ∀ x, FitsAll b x → FitsAll b (H x)) :
    FitsAll b (limit p H) :=
  invariant (Q := FitsAll b) hp step (fun _ _ ih _ =>
    Fits.sExists fun _ ⟨x, hx, e⟩ => e ▸ ih x hx _) at_limit

end Rank
end NoStepIndex.CallStudy.Feedback
