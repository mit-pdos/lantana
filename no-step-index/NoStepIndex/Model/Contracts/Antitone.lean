module

public import NoStepIndex.Model.Order.Lattice
public import NoStepIndex.Model.Regimes.Antitone

/-! # Exact fixed points of antitone maps

The order theory of `docs/fixed-points-of-relational-tests.md` ("note 3"): the interface the rest
of the development of that note builds on.

* Theorem 1 (§1.1). On a partial order with an antitone `C`, the hypotheses `Anchored C t d`
  (admissibility `t ≤ d`, internal compatibility `d ≤ C d`, sufficiency `C t ≤ d`) give
  `d = C d = C t` (`Anchored.eq_apply`, `Anchored.eq_apply_anchor`); `d` is the greatest `x` with
  `t ≤ x ≤ C x` (`Anchored.le_of_le_apply`) and the only fixed point of `C` above `t`
  (`Anchored.eq_of_eq_apply`); whatever lies between `d` and `C d` is `d`
  (`Anchored.eq_of_le_of_le_apply`). The two ways to use it are `anchored_apply` (start with the
  tests `t`, put `d = C t`) and the structure itself (start with an independently described `d`).
* Corollary 2 (§2.2). A greatest fixed point as the candidate: `anchored_gfp`.
* Two roles (§2.5). Antitone `A : M → L` and `B : L → M` are one antitone map `cross A B` on the
  product, whose fixed points are the exact pairs `x = A y`, `y = B x` (`eq_cross_iff`). Theorem 1
  on the product is the uniqueness of the exact pair above a pair of anchors
  (`Anchored.pair_unique`). A fixed point of the monotone `A ∘ B` gives an exact pair
  (`eq_cross_of_eq`).
* The relational operator (§1.2). `passes R X` is the set of the objects that pass every test in
  `X`; it is antitone (`antitone_passes`).
* Descent of a positive definition along a projection (§2.6). With `preimage π` the inverse
  image, which preserves arbitrary intersections and unions (`preservesSInf_preimage`,
  `preservesSSup_preimage`), `F (preimage π X) = preimage π (F₀ X)` for every `X` gives
  `gfp F = preimage π (gfp F₀)` and `lfp F = preimage π (lfp F₀)` (`gfp_preimage`,
  `lfp_preimage`: the map form of Knaster–Tarski, `gfp_eq_map` and `lfp_eq_map` of
  `NoStepIndex/Model/Order/Lattice.lean`).
* Theorem 1 as knowledge at a cut (`docs/consistent-knowledge.md`, §1.5). On a complete lattice,
  for an antitone `C`, `Anchored C t d` holds exactly when `t ≤ d`, what passes the tests is
  consistent, and `d` is what is known in the world closed at what passes the tests
  (`anchored_iff_knownAt`, from the antitone regime of `NoStepIndex/Model/Regimes/Antitone.lean`);
  so an anchored fixed point is that knowledge (`Anchored.eq_knownAt`), and it is also what is
  known in the world closed at itself (`Anchored.knownAt_eq`). Starting with tests that pass
  themselves, with what passes them consistent, the knowledge at their cut is anchored by them
  (`Anchored.knownAt_tests`). An anchored fixed point
  is a consistent knowledge (`Anchored.consistent`) and contains what is known in the open world
  (`Anchored.known_le`), which for an antitone validity is only what is valid at every knowledge.
  `Anchored` stays a structure of three conditions on a partial order: they are what a client
  proves, and Theorem 1 is used on partial orders that are not given as complete lattices (the
  three-element chain of `NoStepIndex/Examples/Model/Contracts/RelationalTests.lean`,
  `chainRev_limit`). The characterization is a theorem and redefines nothing. -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Lattice

/-! ## Theorem 1 (§1.1) -/

section Poset
variable {L : Type _} [LE L] [Std.IsPartialOrder L] {C : L → L} {t d x : L}

/-- The hypotheses of Theorem 1 for the equation `d = C d` with the chosen lower bound `t`. -/
structure Anchored (C : L → L) (t d : L) : Prop where
  /-- Admissibility: the tests are members. -/
  admissible : t ≤ d
  /-- Internal compatibility: every member passes every member. -/
  compatible : d ≤ C d
  /-- Sufficiency: whatever passes the tests is a member. -/
  sufficient : C t ≤ d

namespace Anchored

/-- Theorem 1: the candidate is a fixed point. -/
theorem eq_apply (hC : Antitone C) (h : Anchored C t d) : d = C d :=
  le_antisymm h.compatible (le_trans (hC h.admissible) h.sufficient)

/-- Theorem 1: the candidate is the image of the tests. -/
theorem eq_apply_anchor (hC : Antitone C) (h : Anchored C t d) : d = C t :=
  le_antisymm (le_trans h.compatible (hC h.admissible)) h.sufficient

/-- Theorem 1: the candidate is the greatest `x` with `t ≤ x ≤ C x`. -/
theorem le_of_le_apply (hC : Antitone C) (h : Anchored C t d) (ht : t ≤ x) (hx : x ≤ C x) :
    x ≤ d :=
  le_trans hx (le_trans (hC ht) h.sufficient)

/-- Theorem 1: the candidate is the only fixed point of `C` above the tests. -/
theorem eq_of_eq_apply (hC : Antitone C) (h : Anchored C t d) (ht : t ≤ x) (hx : x = C x) :
    x = d :=
  have hxd : x ≤ d := h.le_of_le_apply hC ht (le_of_eq hx)
  le_antisymm hxd (le_trans h.compatible (le_trans (hC hxd) (ge_of_eq hx)))

/-- The sandwich: whatever lies between the solution and its image is the solution. It is how a
contract of mixed variance is identified: it contains the positively defined class (composition
under the contract's own invariant) and is contained in the contextual contract `C d`. -/
theorem eq_of_le_of_le_apply (hC : Antitone C) (h : Anchored C t d) (h₁ : d ≤ x)
    (h₂ : x ≤ C d) : x = d :=
  le_antisymm (le_trans h₂ (ge_of_eq (h.eq_apply hC))) h₁

end Anchored

/-- The hypotheses of Theorem 1 say exactly that `d` is a fixed point above `t` that is the image
of `t`. -/
theorem anchored_iff (hC : Antitone C) : Anchored C t d ↔ t ≤ d ∧ d = C d ∧ d = C t :=
  ⟨fun h => ⟨h.admissible, h.eq_apply hC, h.eq_apply_anchor hC⟩,
    fun ⟨ht, hd, hdt⟩ => ⟨ht, le_of_eq hd, ge_of_eq hdt⟩⟩

/-- Starting with the tests: `C t` is the solution as soon as it contains the tests and is
internally compatible. -/
theorem anchored_apply (ht : t ≤ C t) (h : C t ≤ C (C t)) : Anchored C t (C t) :=
  ⟨ht, h, le_refl _⟩

/-- A fixed point is anchored by itself. -/
theorem anchored_self (h : d = C d) : Anchored C d d :=
  ⟨le_refl d, le_of_eq h, ge_of_eq h⟩

end Poset

/-! ## Corollary 2 (§2.2) -/

section Coinductive
variable {L : Type _} [CompleteLattice L] {C F : L → L} {t : L}

/-- Corollary 2: a greatest fixed point is the solution above `t` once it contains `t`, is
internally compatible, and `C t` is a post-fixed point of the positive operator. -/
theorem anchored_gfp (ht : t ≤ gfp F) (hc : gfp F ≤ C (gfp F)) (hs : C t ≤ F (C t)) :
    Anchored C t (gfp F) :=
  ⟨ht, hc, gfp_coind hs⟩

/-- Corollary 2, with the tests a post-fixed point of the positive operator. -/
theorem anchored_gfp_of_le_apply (ht : t ≤ F t) (hc : gfp F ≤ C (gfp F))
    (hs : C t ≤ F (C t)) : Anchored C t (gfp F) :=
  anchored_gfp (gfp_coind ht) hc hs

end Coinductive

/-! ## Two roles (§2.5) -/

section Prod
variable {L M : Type _}

/-- The joint operator of two roles: each component is computed from the opposite one. -/
def cross (A : M → L) (B : L → M) (p : L × M) : L × M := (A p.2, B p.1)

variable {A : M → L} {B : L → M}

/-- The fixed points of the joint operator are the exact pairs. -/
theorem eq_cross_iff {p : L × M} : p = cross A B p ↔ p.1 = A p.2 ∧ p.2 = B p.1 :=
  ⟨fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩, fun h => Prod.ext h.1 h.2⟩

/-- A fixed point of the round trip gives an exact pair. -/
theorem eq_cross_of_eq {x : L} (hx : x = A (B x)) : (x, B x) = cross A B (x, B x) :=
  eq_cross_iff.2 ⟨hx, rfl⟩

variable [LE L] [LE M]

theorem antitone_cross (hA : Antitone A) (hB : Antitone B) : Antitone (cross A B) :=
  fun _ _ h => ⟨hA h.2, hB h.1⟩

/-- The round trip through the opposite role is monotone. -/
theorem monotone_comp_of_antitone (hA : Antitone A) (hB : Antitone B) :
    Monotone fun x => A (B x) :=
  fun _ _ h => hA (hB h)

/-- Theorem 1 for two roles, unfolded. -/
theorem Anchored.cross_iff {t d : L} {s e : M} :
    Anchored (cross A B) (t, s) (d, e) ↔
      (t ≤ d ∧ s ≤ e) ∧ (d ≤ A e ∧ e ≤ B d) ∧ (A s ≤ d ∧ B t ≤ e) :=
  ⟨fun h => ⟨h.admissible, h.compatible, h.sufficient⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

variable [Std.IsPartialOrder L] [Std.IsPartialOrder M]

/-- Theorem 1 for two roles: an anchored pair is exact. -/
theorem Anchored.pair_eq (hA : Antitone A) (hB : Antitone B) {t d : L} {s e : M}
    (h : Anchored (cross A B) (t, s) (d, e)) : (d = A e ∧ e = B d) ∧ d = A s ∧ e = B t :=
  ⟨eq_cross_iff.1 (h.eq_apply (antitone_cross hA hB)),
    congrArg Prod.fst (h.eq_apply_anchor (antitone_cross hA hB)),
    congrArg Prod.snd (h.eq_apply_anchor (antitone_cross hA hB))⟩

/-- Theorem 1 for two roles: an anchored pair is the only exact pair above the two anchors. -/
theorem Anchored.pair_unique (hA : Antitone A) (hB : Antitone B) {t d x : L} {s e y : M}
    (h : Anchored (cross A B) (t, s) (d, e)) (hx : x = A y) (hy : y = B x)
    (ht : t ≤ x) (hs : s ≤ y) : x = d ∧ y = e :=
  have e' : (x, y) = (d, e) :=
    h.eq_of_eq_apply (antitone_cross hA hB) (x := (x, y)) ⟨ht, hs⟩ (eq_cross_iff.2 ⟨hx, hy⟩)
  ⟨congrArg Prod.fst e', congrArg Prod.snd e'⟩

end Prod

/-! ## The relational operator (§1.2) -/

section Passes
variable {U V : Type _}

/-- `passes R X` is the set of the objects that pass every test in `X`, where `R u v` reads
"`u` passes the test `v`". It is the operator `C_R` of the note when `U = V`, and one of the two
maps of the Galois connection of `R` in general. -/
def passes (R : U → V → Prop) (X : V → Prop) : U → Prop := fun u => ∀ v, X v → R u v

theorem passes_iff {R : U → V → Prop} {X : V → Prop} {u : U} :
    passes R X u ↔ ∀ v, X v → R u v := .rfl

/-- Enlarging the class supplies more tests, so fewer objects pass. -/
theorem antitone_passes (R : U → V → Prop) : Antitone (passes R) :=
  fun _ _ h _ hu v hv => hu v (h v hv)

end Passes

/-! ## Descent of a positive definition along a projection (§2.6) -/

section Preimage
variable {U U₀ : Type _} {π : U → U₀}

/-- The inverse image of a set along `π`: the lift `j = π⁻¹` of the note. -/
def preimage (π : U → U₀) (X : U₀ → Prop) : U → Prop := fun u => X (π u)

theorem preimage_iff {X : U₀ → Prop} {u : U} : preimage π X u ↔ X (π u) := .rfl

theorem monotone_preimage (π : U → U₀) : Monotone (preimage π) := fun _ _ h u => h (π u)

variable {F : (U → Prop) → (U → Prop)} {F₀ : (U₀ → Prop) → (U₀ → Prop)}

/-- The inverse image preserves arbitrary intersections (including the empty one). -/
theorem preservesSInf_preimage (π : U → U₀) : PreservesSInf (preimage π) := fun s => by
  refine le_antisymm (le_sInf fun _ ⟨_, hx, e⟩ => e ▸ monotone_preimage π (sInf_le hx)) ?_
  intro u h
  change ∀ p, (∃ f, s f ∧ f (π u) = p) → p
  rintro _ ⟨f, hf, rfl⟩
  exact (sInf_le (s := fun y => ∃ x, s x ∧ preimage π x = y) ⟨f, hf, rfl⟩ :
    sInf (fun y => ∃ x, s x ∧ preimage π x = y) ≤ preimage π f) u h

/-- The inverse image preserves arbitrary unions (including the empty one). -/
theorem preservesSSup_preimage (π : U → U₀) : PreservesSSup (preimage π) := fun s =>
  le_antisymm
    (fun u h => sSup_le (s := fun p => ∃ f, s f ∧ f (π u) = p)
      (fun _ ⟨f, hf, e⟩ => e ▸
        (le_sSup (s := fun y => ∃ x, s x ∧ preimage π x = y) ⟨f, hf, rfl⟩ : _ ≤ _) u) h)
    (sSup_le fun _ ⟨_, hx, e⟩ => e ▸ monotone_preimage π (le_sSup hx))

/-- A greatest fixed point descends along a projection that its generator commutes with (the
map form `gfp_eq_map` along the inverse image). -/
theorem gfp_preimage (hF : Monotone F) (hF₀ : Monotone F₀)
    (h : ∀ X, F (preimage π X) = preimage π (F₀ X)) : gfp F = preimage π (gfp F₀) :=
  gfp_eq_map (preservesSInf_preimage π) hF hF₀ h

/-- A least fixed point descends along a projection that its generator commutes with (the map
form `lfp_eq_map` along the inverse image). -/
theorem lfp_preimage (hF : Monotone F) (hF₀ : Monotone F₀)
    (h : ∀ X, F (preimage π X) = preimage π (F₀ X)) : lfp F = preimage π (lfp F₀) :=
  lfp_eq_map (preservesSSup_preimage π) hF hF₀ h

end Preimage

end Lattice
end NoStepIndex

namespace NoStepIndex
namespace Lattice

section
variable {L : Type _} [CompleteLattice L] {V : L → L}

/-- **An anchored knowledge is consistent.** The internal compatibility of an anchored fixed
point (note 3) is consistency: the exact solution of an antitone validity above a set of tests is
a consistent knowledge. With the cut it is a knowledge at a cut (`anchored_iff_knownAt`). -/
theorem Anchored.consistent {t d : L} (h : Anchored V t d) : Consistent V d := h.compatible

/-- **An anchored knowledge contains what is known in the open world.** For an antitone
validity what is known in the open world is below `V ⊤`, what is valid at every knowledge, and an
anchored knowledge contains everything that passes its tests. In the open world the construction
gives no more than that; at the cut of what passes the tests it gives the anchored fixed point
itself (`anchored_iff_knownAt`). -/
theorem Anchored.known_le {t d : L} (hV : Antitone V) (h : Anchored V t d) : known V ≤ d :=
  le_trans (Generated.known_le_apply generated_top) (le_trans (hV (le_top t)) h.sufficient)

end

end Lattice
end NoStepIndex

namespace NoStepIndex
namespace Lattice

variable {L : Type _} [CompleteLattice L] {C : L → L} {t d : L}

/-- **Theorem 1 as knowledge at a cut.** For an antitone `C`, `d` is anchored by the tests `t`
exactly when it contains the tests, what passes the tests is consistent, and `d` is what is
known in the world closed at what passes the tests. The proof uses the three hypotheses of
`Anchored` and the antitone regime of knowledge, and no other theorem about `Anchored`. -/
theorem anchored_iff_knownAt (hC : Antitone C) :
    Anchored C t d ↔ t ≤ d ∧ Consistent C (C t) ∧ d = knownAt (C t) C := by
  constructor
  · intro h
    have e : d = C t :=
      le_antisymm (Consistent.le_apply_of_antitone hC h.compatible h.admissible) h.sufficient
    have hc : Consistent C (C t) := e ▸ h.compatible
    exact ⟨h.admissible, hc, by rw [knownAt_tests hC hc]; exact e⟩
  · rintro ⟨ht, hc, e⟩
    rw [knownAt_tests hC hc] at e
    subst e
    exact ⟨ht, hc, le_refl _⟩

/-- An anchored fixed point is what is known at the cut of what passes its tests. -/
theorem Anchored.eq_knownAt (hC : Antitone C) (h : Anchored C t d) : d = knownAt (C t) C :=
  ((anchored_iff_knownAt hC).1 h).2.2

/-- It is also what is known in the world closed at itself. -/
theorem Anchored.knownAt_eq (h : Anchored C t d) : knownAt d C = d :=
  knownAt_self h.compatible

/-- Starting with the tests: tests that pass themselves, with what passes them consistent,
have an anchored fixed point, and it is what is known at the cut of what passes them. -/
theorem Anchored.knownAt_tests (hC : Antitone C) (ht : t ≤ C t) (hc : Consistent C (C t)) :
    Anchored C t (knownAt (C t) C) :=
  (anchored_iff_knownAt hC).2 ⟨by rw [Lattice.knownAt_tests hC hc]; exact ht, hc, rfl⟩

end Lattice
end NoStepIndex

end
