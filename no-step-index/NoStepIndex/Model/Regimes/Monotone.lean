module

public import NoStepIndex.Model.Knowledge.Cut
public import NoStepIndex.Model.Knowledge.Robust

/-! # Knowledge for a monotone validity

Consistent knowledge (`NoStepIndex/Model/Knowledge/Knowledge.lean`), robust knowledge
(`NoStepIndex/Model/Knowledge/Robust.lean`) and knowledge at a cut
(`NoStepIndex/Model/Knowledge/Cut.lean`) when the validity `V` is monotone: positive
self-reference.

* What is known is the greatest fixed point (`known_generated_eq_gfp`), and so is what is known
  among all knowledges (`knownAmong_eq_gfp`); an admissible knowledge is robust exactly when it
  is consistent (`robust_iff_consistent`); with every knowledge admissible, a constant validity
  is what is known (`knownAmong_const`).
* A cut `u` is *closed* when `V u ≤ u`. What is known at a closed cut is an exact solution
  (`knownAt_eq_apply_of_monotone`), and every consistent knowledge inside a cut is known there
  (`le_knownAt_of_monotone`, `le_knownAt_of_eq_apply`); what is known grows with the cut
  (`knownAt_mono_cut`). The open world gives the greatest fixed point
  (`knownAt_top_of_monotone`), the least closed cut the least one (`knownAt_lfp`), and the least
  fixed point is what is known in every closed world (`lfp_eq_sInf_knownAt`).
* Mixed variance. For `fun x => W x x` with `W` monotone in its first argument and antitone in
  its second, what is known among all knowledges contains the greatest fixed point of the
  polarized approximation `fun x => W x ⊤` (`gfp_le_knownAmong_of_mixed`), strictly in general
  (`exists_gfp_ne_knownAmong_of_mixed`). -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Lattice

section
variable {L : Type _} [CompleteLattice L] {A A' : L → Prop} {V V' : L → L} {x y z : L}

/-- For a monotone validity, what is known is the greatest fixed point: it is consistent, and the
greatest fixed point is valid at every generated knowledge that contains it. -/
theorem known_generated_eq_gfp (hV : Monotone V) : known V = gfp V :=
  le_antisymm (gfp_coind known_consistent)
    (known_coind fun _ _ h => le_trans (gfp_unfold_le hV) (hV h))

/-- For a monotone validity, an admissible knowledge is robust exactly when it is consistent. -/
theorem robust_iff_consistent (hV : Monotone V) (hx : A x) : Robust A V x ↔ Consistent V x :=
  ⟨fun h => h.consistent hx, fun h _ _ hxy => le_trans h (hV hxy)⟩

/-- Positive self-reference: for a monotone validity what is known among all knowledges is the
greatest fixed point. -/
theorem knownAmong_eq_gfp (hV : Monotone V) : knownAmong (fun _ => True) V = gfp V := by
  rw [knownAmong, robust_true, env_eq_of_monotone hV]

/-- A constant validity is what is known among all knowledges. -/
theorem knownAmong_const (c : L) : knownAmong (fun _ => True) (fun _ => c) = c := by
  rw [knownAmong_eq_gfp fun _ _ _ => le_refl c]; exact gfp_const c

/-- Mixed self-reference: for `W` monotone in its first argument and antitone in its second,
what is known among all knowledges for `fun x => W x x` contains the greatest fixed point of the
polarized approximation `fun x => W x ⊤`, in which the negative occurrence knows everything. -/
theorem gfp_le_knownAmong_of_mixed {W : L → L → L} (h₁ : ∀ y, Monotone fun x => W x y)
    (h₂ : ∀ x, Antitone (W x)) :
    gfp (fun x => W x ⊤) ≤ knownAmong (fun _ => True) fun x => W x x :=
  Robust.le_knownAmong fun y _ hy =>
    le_trans (gfp_unfold_le (h₁ ⊤)) (le_trans (h₁ ⊤ hy) (h₂ y (le_top y)))

end

end Lattice
end NoStepIndex

namespace NoStepIndex
namespace Lattice

section
/-! ## Replacing every occurrence is better than replacing the negative ones

On the sets of Booleans let `W x y` hold of `true` when `false ∈ y` implies `false ∈ x`. The
validity `fun x => W x x` holds of `true` at every knowledge, so `true` is known. The polarized
approximation `fun x => W x ⊤` holds of `true` only if `false ∈ x`, and `false` is never in it,
so its greatest fixed point is empty: the positive and the negative occurrence of the knowledge
must be instantiated together for the claim to be seen as valid. -/

/-- The inclusion `gfp_le_knownAmong_of_mixed` can be strict. -/
theorem exists_gfp_ne_knownAmong_of_mixed :
    ∃ W : (Bool → Prop) → (Bool → Prop) → Bool → Prop,
      (∀ y, Monotone fun x => W x y) ∧ (∀ x, Antitone (W x)) ∧
        gfp (fun x => W x ⊤) ≠ knownAmong (fun _ => True) fun x => W x x := by
  refine ⟨fun x y b => b = true ∧ (y false → x false),
    fun _ _ _ h _ hb => ⟨hb.1, fun hy => h false (hb.2 hy)⟩,
    fun _ _ _ h _ hb => ⟨hb.1, fun hy => hb.2 (h false hy)⟩, fun e => ?_⟩
  have hV : (fun x : Bool → Prop => fun b => b = true ∧ (x false → x false)) =
      fun _ b => b = true :=
    funext fun _ => funext fun _ => propext ⟨And.left, fun h => ⟨h, id⟩⟩
  rw [hV, knownAmong_const] at e
  have hmono : Monotone fun x : Bool → Prop =>
      fun b => b = true ∧ ((⊤ : Bool → Prop) false → x false) :=
    fun _ _ h _ hb => ⟨hb.1, fun hy => h false (hb.2 hy)⟩
  have ht : gfp (fun x : Bool → Prop =>
      fun b => b = true ∧ ((⊤ : Bool → Prop) false → x false)) true := e ▸ rfl
  have hf := (gfp_unfold_le hmono true ht).2 (set_top_iff.2 trivial)
  exact Bool.noConfusion (gfp_unfold_le hmono false hf).1

end

end Lattice
end NoStepIndex

namespace NoStepIndex
namespace Lattice

variable {L : Type _} [CompleteLattice L] {V : L → L} {u u' x : L}

/-- Coinduction below a cut: a consistent knowledge below the cut is known. -/
theorem le_knownAt_of_monotone (hV : Monotone V) (hx : Consistent V x) (hxu : x ≤ u) :
    x ≤ knownAt u V :=
  le_knownAt hxu fun _ _ hxy => le_trans hx (hV (le_inf hxy hxu))

/-- What is known grows with the cut. -/
theorem knownAt_mono_cut (hV : Monotone V) (h : u ≤ u') : knownAt u V ≤ knownAt u' V :=
  le_knownAt_of_monotone hV knownAt_consistent (le_trans knownAt_le h)

/-- **A closed cut gives an exact solution.** -/
theorem knownAt_eq_apply_of_monotone (hV : Monotone V) (hu : V u ≤ u) :
    knownAt u V = V (knownAt u V) :=
  knownAt_eq_apply <| le_knownAt_of_monotone hV (hV knownAt_consistent)
    (le_trans (hV knownAt_le) hu)

/-- It is the greatest solution below the cut. -/
theorem le_knownAt_of_eq_apply (hV : Monotone V) (hx : x = V x) (hxu : x ≤ u) :
    x ≤ knownAt u V :=
  le_knownAt_of_monotone hV (le_of_eq hx) hxu

/-- The open world: the greatest fixed point. -/
theorem knownAt_top_of_monotone (hV : Monotone V) : knownAt (⊤ : L) V = gfp V := by
  rw [knownAt_top, known_generated_eq_gfp hV]

/-- The least closed cut: the least fixed point. -/
theorem knownAt_lfp (hV : Monotone V) : knownAt (lfp V) V = lfp V :=
  knownAt_self (le_of_eq (lfp_unfold hV))

/-- The least fixed point is below what is known in every closed world. -/
theorem lfp_le_knownAt (hV : Monotone V) (hu : V u ≤ u) : lfp V ≤ knownAt u V :=
  lfp_ind (ge_of_eq (knownAt_eq_apply_of_monotone hV hu))

/-- **The least solution is what is known in every closed world.** -/
theorem lfp_eq_sInf_knownAt (hV : Monotone V) :
    lfp V = sInf fun z => ∃ u, V u ≤ u ∧ knownAt u V = z :=
  le_antisymm (le_sInf fun _ ⟨_, hu, e⟩ => e ▸ lfp_le_knownAt hV hu)
    (sInf_le ⟨lfp V, lfp_fold hV, knownAt_lfp hV⟩)

end Lattice
end NoStepIndex

end
