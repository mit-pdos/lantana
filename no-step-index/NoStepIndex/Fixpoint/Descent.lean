/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NoStepIndex.Fixpoint.Antitone

/-! # Stratification and descent

§2.6 of `docs/fixed-points-of-relational-tests.md` ("note 3"): two ways in which a hierarchy
simplifies the equation `D = C_R D` of the relational operator `C_R = passes R`
(`NoStepIndex/Fixpoint/Antitone.lean`).

* **Well-founded dependence.** For a failure graph `fails` (an edge `u → v` reads "`u` fails the
  test `v`"), the equation is `D = passes (fun u v => ¬ fails u v) D`, pointwise
  `D u ↔ ∀ v, fails u v → ¬ D v` (`passes_not_iff`). If the edges decrease a well-founded rank,
  well-founded recursion constructs a solution (`wfSolution`, `wfSolution_eq_passes`) and every
  solution equals it (`eq_wfSolution`, `exists_eq_passes_unique`). Acyclicity alone gives no
  uniqueness: for the edges `n → n + 1` on `Nat` both parity classes are solutions
  (`evens_eq_passes`, `odds_eq_passes`, `evens_ne_odds`), so the reversed successor relation is
  not well-founded (`not_wellFounded_succFails`).
* **Representability on a coarser carrier.** For `π : U → U₀`, a set is a preimage exactly when
  it is constant on the fibres of `π` (`FibreConst`, `fibreConst_iff_exists_preimage`); the lower
  set is unique for surjective `π` (`preimage_injective`) and in general unique on the range of
  `π` (`preimage_eq_preimage_iff`). The selected-solution principle: if Theorem 1 holds and
  passing the *whole* test family depends only on `π u`, the selected solution is a preimage
  (`Anchored.exists_eq_preimage_passes`; for any antitone `C`, `Anchored.fibreConst`,
  `Anchored.eq_preimage`), although individual tests may separate the members of a fibre and the
  test operator itself need not descend (the four-element example `Probe`).
* **The exact criterion for the test operator** (heterogeneous: `R : U → V → Prop`,
  `πU : U → U₀`, `πV : V → V₀`). With `B_b = fibreTest R πV b = passes R (πV⁻¹ {b})`:
  (i) `passes R (πV⁻¹ Y) = ⋂_{b ∈ Y} B_b` (`passes_preimage_iff`); (ii) `passes R` sends every
  union of fibres to a union of fibres iff every `B_b` is one
  (`fibreConst_passes_preimage_iff`); (iii) then, with the descended relation `DescRel`
  ("one representative of `a` belongs to `B_b`"), `passes R (πV⁻¹ Y) = πU⁻¹ (passes R̄ Y)`
  (`passes_preimage_eq_preimage`), and such a lower relation exists only under this condition
  (`exists_lower_relation_iff`). None of these needs `πU` or `πV` to be surjective. Surjectivity
  of `πU` is needed exactly for "one, equivalently every, representative"
  (`descRel_iff_forall`; it fails off the range, `descRel_of_not_mem_range`) and for the
  uniqueness of the lower relation (`eq_descRel`; without it, `apply_eq_descRel_apply` on the
  range). For surjective `π` Theorem 1 itself descends (`anchored_preimage_iff`).
* **Positive transfer, lattice form.** (a) Closure form: the greatest fixed point of a monotone
  operator lies in every set closed under arbitrary meets that the operator preserves
  (`gfp_mem_of_sInf_closed`); dually the least one, for joins (`lfp_mem_of_sSup_closed`). This is
  the principle behind `fits_gfp`/`fits_lfp`; on sets, `FibreConst.gfp`, `FibreConst.lfp`.
  (b) Map form: a map `j` that preserves arbitrary meets and commutes with the generators
  transfers the greatest fixed point (`gfp_eq_map`); for joins, the least one (`lfp_eq_map`).
  The inverse image preserves both (`preservesSInf_preimage`, `preservesSSup_preimage`), so the
  seed's `gfp_preimage` and `lfp_preimage` are instances. An operator that preserves unions of
  fibres has an exact lower generator `descendOp π F = π[F (π⁻¹ X)]` (`gfp_eq_preimage_descendOp`,
  `lfp_eq_preimage_descendOp`).

No classical logic is used: the theorems depend at most on `propext` and `Quot.sound` (equality
of sets), and the abstract lattice theorems on no axiom at all.

| note §2.6 | Lean |
|---|---|
| failure graph, `ρ(v) < ρ(u)` along `u → v` | `fails`, `WellFounded fun v u => fails u v` |
| the unique kernel | `wfSolution fails hwf` |
| `j = π⁻¹` | `preimage π` |
| membership constant on fibres | `FibreConst π D` |
| `B_b = C_R(π⁻¹{b})` | `fibreTest R πV b` |
| `a R̄ b` | `DescRel R πU πV a b` |
| `C_R(jY) = j(C_R̄ Y)` | `passes_preimage_eq_preimage` |
| `F(jX) = j F₀(X)` ⟹ `νF = j(νF₀)`, `μF = j(μF₀)` | `gfp_eq_map`, `lfp_eq_map` |
-/

@[expose] public section

namespace NoStepIndex
namespace Lattice

/-! ## Well-founded dependence -/

section WellFounded
variable {U : Type _} {fails : U → U → Prop}

/-- The relational equation of a failure graph, pointwise: `u` passes the tests in `D` iff no
member of `D` is a test that `u` fails. -/
theorem passes_not_iff {D : U → Prop} {u : U} :
    passes (fun u v => ¬fails u v) D u ↔ ∀ v, fails u v → ¬D v :=
  ⟨fun h v hf hD => h v hD hf, fun h v hD hf => h v hf hD⟩

/-- The solution of the relational equation of a failure graph whose edges decrease a
well-founded rank, by well-founded recursion: `u` is a member iff every test that `u` fails is
not a member. -/
def wfSolution (fails : U → U → Prop) (hwf : WellFounded fun v u => fails u v) : U → Prop :=
  hwf.fix (C := fun _ => Prop) fun u rec => ∀ v (h : fails u v), ¬rec v h

/-- The defining equation of the well-founded solution. -/
theorem wfSolution_iff (hwf : WellFounded fun v u => fails u v) {u : U} :
    wfSolution fails hwf u ↔ ∀ v, fails u v → ¬wfSolution fails hwf v :=
  Iff.of_eq (WellFounded.fix_eq hwf _ u)

/-- The well-founded solution solves the relational equation. -/
theorem wfSolution_eq_passes (hwf : WellFounded fun v u => fails u v) :
    wfSolution fails hwf = passes (fun u v => ¬fails u v) (wfSolution fails hwf) :=
  funext fun _ => propext ((wfSolution_iff hwf).trans passes_not_iff.symm)

/-- Every solution of the relational equation equals the well-founded solution, by induction on
the rank. -/
theorem eq_wfSolution (hwf : WellFounded fun v u => fails u v) {D : U → Prop}
    (hD : D = passes (fun u v => ¬fails u v) D) : D = wfSolution fails hwf := by
  have hD' : ∀ u, D u ↔ ∀ v, fails u v → ¬D v := fun u =>
    (Iff.of_eq (congrFun hD u)).trans passes_not_iff
  funext u
  refine propext (hwf.induction (C := fun u => D u ↔ wfSolution fails hwf u) u fun u ih => ?_)
  exact (hD' u).trans ((forall_congr' fun v => imp_congr_right fun hf => not_congr (ih v hf)).trans
    (wfSolution_iff hwf).symm)

/-- Well-founded dependence: the relational equation has exactly one solution. -/
theorem exists_eq_passes_unique (hwf : WellFounded fun v u => fails u v) :
    ∃ D : U → Prop, D = passes (fun u v => ¬fails u v) D ∧
      ∀ D', D' = passes (fun u v => ¬fails u v) D' → D' = D :=
  ⟨_, wfSolution_eq_passes hwf, fun _ hD => eq_wfSolution hwf hD⟩

/-- The failure graph `n → n + 1` on the natural numbers. -/
def SuccFails (n m : Nat) : Prop := m = n + 1

/-- The failure graph `n → n + 1` is acyclic: its edges increase `n`. -/
theorem SuccFails.lt {n m : Nat} (h : SuccFails n m) : n < m := by
  unfold SuccFails at h; omega

/-- The even numbers. -/
def Evens : Nat → Prop := fun n => n % 2 = 0

/-- The odd numbers. -/
def Odds : Nat → Prop := fun n => n % 2 = 1

/-- The even numbers solve the relational equation of `n → n + 1`. -/
theorem evens_eq_passes : Evens = passes (fun u v => ¬SuccFails u v) Evens := by
  funext n
  refine propext (Iff.trans ?_ passes_not_iff.symm)
  exact ⟨fun h m hm hm' => by unfold SuccFails at hm; unfold Evens at *; omega,
    fun h => by have := h (n + 1) rfl; unfold Evens at *; omega⟩

/-- The odd numbers solve the relational equation of `n → n + 1`. -/
theorem odds_eq_passes : Odds = passes (fun u v => ¬SuccFails u v) Odds := by
  funext n
  refine propext (Iff.trans ?_ passes_not_iff.symm)
  exact ⟨fun h m hm hm' => by unfold SuccFails at hm; unfold Odds at *; omega,
    fun h => by have := h (n + 1) rfl; unfold Odds at *; omega⟩

/-- The two parity classes are different solutions: an acyclic graph can have several kernels. -/
theorem evens_ne_odds : Evens ≠ Odds := fun h => by
  have h0 : Odds 0 := h ▸ (rfl : Evens 0)
  unfold Odds at h0; omega

/-- The edges `n → n + 1` decrease no well-founded rank: otherwise the solution would be
unique. -/
theorem not_wellFounded_succFails : ¬WellFounded fun m n => SuccFails n m := fun hwf =>
  evens_ne_odds ((eq_wfSolution hwf evens_eq_passes).trans (eq_wfSolution hwf odds_eq_passes).symm)

end WellFounded

/-! ## Representability on a coarser carrier -/

section Fibre
variable {U U₀ : Type _} {π : U → U₀} {D : U → Prop} {u u' : U}

/-- Membership in `D` is constant on every fibre of `π`: `D` is a union of fibres. -/
def FibreConst (π : U → U₀) (D : U → Prop) : Prop := ∀ u u', π u = π u' → D u → D u'

/-- The image of a set along `π`: the points of `U₀` with a representative in the set. -/
def image (π : U → U₀) (D : U → Prop) : U₀ → Prop := fun b => ∃ u, π u = b ∧ D u

/-- A set that is constant on fibres takes the same value on a fibre. -/
theorem FibreConst.iff (hD : FibreConst π D) (e : π u = π u') : D u ↔ D u' :=
  ⟨hD u u' e, hD u' u e.symm⟩

/-- A preimage is constant on fibres. -/
theorem fibreConst_preimage (π : U → U₀) (X : U₀ → Prop) : FibreConst π (preimage π X) :=
  fun u u' e (h : X (π u)) => (e ▸ h : X (π u'))

/-- A set that is constant on fibres is the preimage of its image. -/
theorem FibreConst.eq_preimage_image (hD : FibreConst π D) : D = preimage π (image π D) :=
  funext fun u => propext ⟨fun h => ⟨u, rfl, h⟩, fun ⟨u', e, h⟩ => hD u' u e h⟩

/-- Representability: a set is a preimage along `π` iff it is constant on the fibres of `π`. -/
theorem fibreConst_iff_exists_preimage : FibreConst π D ↔ ∃ D₀, D = preimage π D₀ :=
  ⟨fun h => ⟨_, h.eq_preimage_image⟩, fun ⟨_, e⟩ => e ▸ fibreConst_preimage π _⟩

/-- Two preimages are equal iff the lower sets agree on the range of `π`. -/
theorem preimage_eq_preimage_iff {X Y : U₀ → Prop} :
    preimage π X = preimage π Y ↔ ∀ u, X (π u) ↔ Y (π u) :=
  ⟨fun e u => Iff.of_eq (congrFun e u), fun h => funext fun u => propext (h u)⟩

/-- For surjective `π` the lower set of a preimage is unique. -/
theorem preimage_injective (hπ : ∀ b, ∃ u, π u = b) {X Y : U₀ → Prop}
    (e : preimage π X = preimage π Y) : X = Y :=
  funext fun b => let ⟨u, hu⟩ := hπ b; hu ▸ congrFun e u

/-- For surjective `π` the preimage reflects inclusion. -/
theorem preimage_le_preimage_iff (hπ : ∀ b, ∃ u, π u = b) {X Y : U₀ → Prop} :
    preimage π X ≤ preimage π Y ↔ X ≤ Y :=
  ⟨fun h b => let ⟨u, hu⟩ := hπ b; hu ▸ h u, fun h => monotone_preimage π h⟩

/-- The selected-solution principle: if Theorem 1 holds and the image `C T` of the tests is
constant on fibres, so is the selected solution. -/
theorem Anchored.fibreConst {C : (U → Prop) → (U → Prop)} {T : U → Prop} (hC : Antitone C)
    (h : Anchored C T D) (hT : FibreConst π (C T)) : FibreConst π D :=
  h.eq_apply_anchor hC ▸ hT

/-- The selected-solution principle: if Theorem 1 holds and the image `C T` of the tests is
constant on fibres, the selected solution is the preimage of a lower set computed from the tests
alone. -/
theorem Anchored.eq_preimage {C : (U → Prop) → (U → Prop)} {T : U → Prop} (hC : Antitone C)
    (h : Anchored C T D) (hT : FibreConst π (C T)) : D = preimage π (image π (C T)) :=
  (h.eq_apply_anchor hC).trans hT.eq_preimage_image

/-- The selected-solution principle for the test operator: if Theorem 1 holds for `C_R` and
passing the whole test family depends only on `π u`, the selected solution is constant on fibres,
hence a preimage. -/
theorem Anchored.exists_eq_preimage_passes {R : U → U → Prop} {T : U → Prop}
    (h : Anchored (passes R) T D) (hT : FibreConst π (passes R T)) :
    ∃ D₀, D = preimage π D₀ :=
  ⟨_, h.eq_preimage (antitone_passes R) hT⟩

end Fibre

/-! ## The exact criterion for the test operator -/

section Criterion
variable {U V U₀ V₀ : Type _} {R : U → V → Prop} {πU : U → U₀} {πV : V → V₀}
  {Y : V₀ → Prop} {u : U} {a : U₀} {b : V₀}

/-- `B_b`: the objects that pass every test in the fibre of `b`. -/
def fibreTest (R : U → V → Prop) (πV : V → V₀) (b : V₀) : U → Prop :=
  passes R fun v => πV v = b

/-- `B_b` is the image of a single fibre under the test operator. -/
theorem fibreTest_eq (b : V₀) : fibreTest R πV b = passes R (preimage πV fun b' => b' = b) := rfl

/-- (i) Passing a union of fibres is passing each of them: `C_R(π⁻¹ Y) = ⋂_{b ∈ Y} B_b`. -/
theorem passes_preimage_iff : passes R (preimage πV Y) u ↔ ∀ b, Y b → fibreTest R πV b u :=
  ⟨fun h b hb v (hv : πV v = b) => h v (show Y (πV v) from hv ▸ hb),
    fun h v hv => h (πV v) hv v rfl⟩

/-- (ii) The test operator sends every union of fibres to a union of fibres iff every `B_b` is a
union of fibres. Necessity takes a single fibre as input; sufficiency uses (i). -/
theorem fibreConst_passes_preimage_iff :
    (∀ Y, FibreConst πU (passes R (preimage πV Y))) ↔ ∀ b, FibreConst πU (fibreTest R πV b) :=
  ⟨fun h b => h fun b' => b' = b, fun h _ u u' e hu =>
    passes_preimage_iff.2 fun b hb => h b u u' e (passes_preimage_iff.1 hu b hb)⟩

/-- The descended relation `a R̄ b`: one representative of `a` belongs to `B_b`. -/
def DescRel (R : U → V → Prop) (πU : U → U₀) (πV : V → V₀) (a : U₀) (b : V₀) : Prop :=
  image πU (fibreTest R πV b) a

/-- On the range of `πU`, the descended relation is membership of the representative. -/
theorem descRel_apply_iff (hB : FibreConst πU (fibreTest R πV b)) :
    DescRel R πU πV (πU u) b ↔ fibreTest R πV b u :=
  ⟨fun ⟨_, e, h⟩ => hB _ u e h, fun h => ⟨u, rfl, h⟩⟩

/-- One, equivalently every, representative: for a point `a` in the range of `πU`, one
representative of `a` belongs to `B_b` iff every representative does. -/
theorem descRel_iff_forall (hB : FibreConst πU (fibreTest R πV b)) (ha : ∃ u, πU u = a) :
    DescRel R πU πV a b ↔ ∀ u, πU u = a → fibreTest R πV b u :=
  ⟨fun ⟨_, e, h⟩ u' e' => hB _ u' (e.trans e'.symm) h,
    fun h => let ⟨u, hu⟩ := ha; ⟨u, hu, h u hu⟩⟩

/-- Off the range of `πU` "one representative" fails while "every representative" holds
vacuously: the equivalence of `descRel_iff_forall` needs `a` in the range. -/
theorem descRel_of_not_mem_range (ha : ∀ u, πU u ≠ a) :
    ¬DescRel R πU πV a b ∧ ∀ u, πU u = a → fibreTest R πV b u :=
  ⟨fun ⟨u, e, _⟩ => ha u e, fun u e => (ha u e).elim⟩

/-- (iii) Under the criterion, the test operator descends: `C_R(πV⁻¹ Y) = πU⁻¹ (C_R̄ Y)`. No
surjectivity is needed. -/
theorem passes_preimage_eq_preimage (hB : ∀ b, FibreConst πU (fibreTest R πV b))
    (Y : V₀ → Prop) :
    passes R (preimage πV Y) = preimage πU (passes (DescRel R πU πV) Y) :=
  funext fun _ => propext <| passes_preimage_iff.trans
    (forall_congr' fun b => imp_congr_right fun _ => (descRel_apply_iff (hB b)).symm)

/-- A lower relation through which the test operator descends agrees with `DescRel` on the range
of `πU`. -/
theorem apply_eq_descRel_apply {R₀ : U₀ → V₀ → Prop}
    (h : ∀ Y, passes R (preimage πV Y) = preimage πU (passes R₀ Y)) (u : U) (b : V₀) :
    R₀ (πU u) b ↔ fibreTest R πV b u :=
  (⟨fun h' _ e => e ▸ h', fun h' => h' b rfl⟩ :
      R₀ (πU u) b ↔ passes R₀ (fun b' => b' = b) (πU u)).trans
    (Iff.of_eq (congrFun (h fun b' => b' = b) u)).symm

/-- The exact criterion: some lower relation `R₀` satisfies `C_R(πV⁻¹ Y) = πU⁻¹ (C_R₀ Y)` for
all `Y` iff every `B_b` is a union of fibres. -/
theorem exists_lower_relation_iff :
    (∃ R₀ : U₀ → V₀ → Prop, ∀ Y, passes R (preimage πV Y) = preimage πU (passes R₀ Y)) ↔
      ∀ b, FibreConst πU (fibreTest R πV b) :=
  ⟨fun ⟨_, h⟩ => fibreConst_passes_preimage_iff.1 fun Y => h Y ▸ fibreConst_preimage πU _,
    fun hB => ⟨_, passes_preimage_eq_preimage hB⟩⟩

/-- For surjective `πU` the lower relation is unique: it is `DescRel`. -/
theorem eq_descRel (hπ : ∀ a, ∃ u, πU u = a) (hB : ∀ b, FibreConst πU (fibreTest R πV b))
    {R₀ : U₀ → V₀ → Prop} (h : ∀ Y, passes R (preimage πV Y) = preimage πU (passes R₀ Y)) :
    R₀ = DescRel R πU πV :=
  funext fun a => funext fun b => let ⟨u, hu⟩ := hπ a
    hu ▸ propext ((apply_eq_descRel_apply h u b).trans (descRel_apply_iff (hB b)).symm)

end Criterion

/-! ## Theorem 1 along an order embedding -/

section Embedding
variable {L₀ L : Type _} [PartialOrder L₀] [PartialOrder L]

/-- Theorem 1 transfers along an order embedding that commutes with the operators: the lifted
pair is anchored iff the lower pair is. -/
theorem anchored_map_iff {j : L₀ → L} {C₀ : L₀ → L₀} {C : L → L}
    (hj : ∀ x y, j x ≤ j y ↔ x ≤ y) (h : ∀ x, C (j x) = j (C₀ x)) {t d : L₀} :
    Anchored C (j t) (j d) ↔ Anchored C₀ t d := by
  constructor
  · intro ⟨h₁, h₂, h₃⟩
    rw [h] at h₂ h₃
    exact ⟨(hj _ _).1 h₁, (hj _ _).1 h₂, (hj _ _).1 h₃⟩
  · intro ⟨h₁, h₂, h₃⟩
    refine ⟨(hj _ _).2 h₁, ?_, ?_⟩ <;> rw [h]
    · exact (hj _ _).2 h₂
    · exact (hj _ _).2 h₃

/-- For surjective `π` and a relation whose test operator descends, Theorem 1 for preimages is
Theorem 1 for the descended relation. -/
theorem anchored_preimage_iff {U U₀ : Type _} {R : U → U → Prop} {π : U → U₀}
    (hπ : ∀ a, ∃ u, π u = a) (hB : ∀ b, FibreConst π (fibreTest R π b)) {T₀ D₀ : U₀ → Prop} :
    Anchored (passes R) (preimage π T₀) (preimage π D₀) ↔
      Anchored (passes (DescRel R π π)) T₀ D₀ :=
  anchored_map_iff (fun _ _ => preimage_le_preimage_iff hπ) (passes_preimage_eq_preimage hB)

end Embedding

/-! ## A selected solution that descends while individual tests do not

Four objects: two tests `test₁`, `test₂`, and two objects `fail₁`, `fail₂` that fail the first
and the second test respectively. The tests are the selected solution (Theorem 1 with `T = D`).
The projection keeps the two tests apart and merges `fail₁` and `fail₂`. Passing the whole
family is constant on fibres, so the solution is a preimage, but the single test `test₁`
separates `fail₁` from `fail₂`, so the test operator itself does not descend. -/

section Probe

/-- Four objects: two tests and two objects that each fail one of them. -/
inductive Probe where
  /-- The first test. -/
  | test₁
  /-- The second test. -/
  | test₂
  /-- An object that fails the first test only. -/
  | fail₁
  /-- An object that fails the second test only. -/
  | fail₂
  deriving DecidableEq

/-- The passing relation: `fail₁` fails `test₁`, `fail₂` fails `test₂`, everything else
passes. -/
def ProbeRel : Probe → Probe → Prop
  | .fail₁, .test₁ => False
  | .fail₂, .test₂ => False
  | _, _ => True

/-- The tests, which are also the selected solution. -/
def ProbeTests : Probe → Prop := fun v => v = .test₁ ∨ v = .test₂

/-- The projection: the tests to `0` and `1`, the two failing objects both to `2`. -/
def probeProj : Probe → Nat
  | .test₁ => 0
  | .test₂ => 1
  | .fail₁ => 2
  | .fail₂ => 2

/-- Theorem 1 holds with `T = D` the two tests. -/
theorem anchored_probe : Anchored (passes ProbeRel) ProbeTests ProbeTests := by
  refine ⟨le_refl _, ?_, ?_⟩
  · rintro u (rfl | rfl) v (rfl | rfl) <;> trivial
  · intro u hu
    cases u
    · exact .inl rfl
    · exact .inr rfl
    · exact (hu _ (.inl rfl)).elim
    · exact (hu _ (.inr rfl)).elim

/-- Passing the whole test family depends only on the projection. -/
theorem fibreConst_probe : FibreConst probeProj (passes ProbeRel ProbeTests) := by
  have e := (anchored_probe.eq_apply_anchor (antitone_passes ProbeRel)).symm
  rw [e]
  intro u u' hp hu
  rcases hu with rfl | rfl <;> cases u' <;> first | exact .inl rfl | exact .inr rfl |
    exact absurd hp (by decide)

/-- Hence the selected solution is a preimage along the projection. -/
theorem probeTests_eq_preimage : ProbeTests = preimage probeProj (fun b => b = 0 ∨ b = 1) := by
  funext u; apply propext; cases u <;> simp [ProbeTests, preimage, probeProj]

/-- Individual test outcomes distinguish the two members of the fibre of `2`. -/
theorem probe_test_separates :
    probeProj .fail₁ = probeProj .fail₂ ∧ ¬ProbeRel .fail₁ .test₁ ∧ ProbeRel .fail₂ .test₁ :=
  ⟨rfl, id, trivial⟩

/-- The test operator itself does not descend: `B_0`, the objects passing the fibre of `0`, is not
a union of fibres. -/
theorem not_fibreConst_probe_fibreTest : ¬FibreConst probeProj (fibreTest ProbeRel probeProj 0) :=
  fun h => h .fail₂ .fail₁ rfl (fun v hv => by cases v <;> trivial)
    .test₁ rfl

end Probe

/-! ## Positive transfer, lattice form -/

section Transfer
variable {L L₀ : Type _} [CompleteLattice L] [CompleteLattice L₀] {F : L → L} {F₀ : L₀ → L₀}

/-- (a) The closure form: the greatest fixed point of a monotone operator lies in every set
closed under arbitrary meets that the operator preserves. The meet of the members of the set
above `gfp F` is in the set and is a post-fixed point, hence is `gfp F`. -/
theorem gfp_mem_of_sInf_closed {S : L → Prop} (hF : Monotone F)
    (hS : ∀ s : L → Prop, (∀ x, s x → S x) → S (sInf s)) (hFS : ∀ x, S x → S (F x)) :
    S (gfp F) := by
  have hc : S (sInf fun y => S y ∧ gfp F ≤ y) := hS _ fun _ h => h.1
  have hle : gfp F ≤ sInf fun y => S y ∧ gfp F ≤ y := le_sInf fun _ h => h.2
  have hpost : (sInf fun y => S y ∧ gfp F ≤ y) ≤ F (sInf fun y => S y ∧ gfp F ≤ y) :=
    sInf_le ⟨hFS _ hc, le_trans (gfp_unfold_le hF) (hF hle)⟩
  exact le_antisymm (gfp_coind hpost) hle ▸ hc

/-- (a) The closure form, dually: the least fixed point of a monotone operator lies in every set
closed under arbitrary joins that the operator preserves. -/
theorem lfp_mem_of_sSup_closed {S : L → Prop} (hF : Monotone F)
    (hS : ∀ s : L → Prop, (∀ x, s x → S x) → S (sSup s)) (hFS : ∀ x, S x → S (F x)) :
    S (lfp F) := by
  have hc : S (sSup fun y => S y ∧ y ≤ lfp F) := hS _ fun _ h => h.1
  have hle : (sSup fun y => S y ∧ y ≤ lfp F) ≤ lfp F := sSup_le fun _ h => h.2
  have hpre : F (sSup fun y => S y ∧ y ≤ lfp F) ≤ sSup fun y => S y ∧ y ≤ lfp F :=
    le_sSup ⟨hFS _ hc, le_trans (hF hle) (lfp_fold hF)⟩
  exact le_antisymm hle (lfp_ind hpre) ▸ hc

/-- `j` preserves arbitrary meets. -/
def PreservesSInf (j : L₀ → L) : Prop :=
  ∀ s : L₀ → Prop, j (sInf s) = sInf fun y => ∃ x, s x ∧ j x = y

/-- `j` preserves arbitrary joins. -/
def PreservesSSup (j : L₀ → L) : Prop :=
  ∀ s : L₀ → Prop, j (sSup s) = sSup fun y => ∃ x, s x ∧ j x = y

/-- A map that preserves meets is monotone. -/
theorem PreservesSInf.monotone {j : L₀ → L} (hj : PreservesSInf j) : Monotone j := by
  intro x y h
  have e : x ⊓ y = x := le_antisymm inf_le_left (le_inf (le_refl x) h)
  calc j x = j (x ⊓ y) := by rw [e]
    _ = _ := hj _
    _ ≤ j y := sInf_le ⟨y, .inr rfl, rfl⟩

/-- A map that preserves joins is monotone. -/
theorem PreservesSSup.monotone {j : L₀ → L} (hj : PreservesSSup j) : Monotone j := by
  intro x y h
  have e : x ⊔ y = y := le_antisymm (sup_le h (le_refl y)) le_sup_right
  calc j x ≤ _ := le_sSup ⟨x, .inl rfl, rfl⟩
    _ = j (x ⊔ y) := (hj _).symm
    _ = j y := by rw [e]

/-- (b) The map form: if `j` preserves arbitrary meets and `F (j x) = j (F₀ x)` for all `x`, then
`gfp F = j (gfp F₀)`. The meet of the `y` with `gfp F ≤ j y` is a post-fixed point of `F₀`. -/
theorem gfp_eq_map {j : L₀ → L} (hj : PreservesSInf j) (hF : Monotone F) (hF₀ : Monotone F₀)
    (h : ∀ x, F (j x) = j (F₀ x)) : gfp F = j (gfp F₀) := by
  refine le_antisymm ?_ (gfp_coind ?_)
  · have hl : gfp F ≤ j (sInf fun y => gfp F ≤ j y) := by
      rw [hj]; exact le_sInf fun _ ⟨_, hy, e⟩ => e ▸ hy
    have hpost : (sInf fun y => gfp F ≤ j y) ≤ F₀ (sInf fun y => gfp F ≤ j y) := by
      refine sInf_le ?_
      show gfp F ≤ j (F₀ _)
      rw [← h]
      exact le_trans (gfp_unfold_le hF) (hF hl)
    exact le_trans hl (hj.monotone (gfp_coind hpost))
  · rw [h, ← gfp_unfold hF₀]
    exact le_refl _

/-- (b) The map form, dually: if `j` preserves arbitrary joins and `F (j x) = j (F₀ x)` for all
`x`, then `lfp F = j (lfp F₀)`. -/
theorem lfp_eq_map {j : L₀ → L} (hj : PreservesSSup j) (hF : Monotone F) (hF₀ : Monotone F₀)
    (h : ∀ x, F (j x) = j (F₀ x)) : lfp F = j (lfp F₀) := by
  refine le_antisymm (lfp_ind ?_) ?_
  · rw [h, ← lfp_unfold hF₀]
    exact le_refl _
  · have hl : j (sSup fun y => j y ≤ lfp F) ≤ lfp F := by
      rw [hj]; exact sSup_le fun _ ⟨_, hy, e⟩ => e ▸ hy
    have hpre : F₀ (sSup fun y => j y ≤ lfp F) ≤ sSup fun y => j y ≤ lfp F := by
      refine le_sSup ?_
      show j (F₀ _) ≤ lfp F
      rw [← h]
      exact le_trans (hF hl) (lfp_fold hF)
    exact le_trans (hj.monotone (lfp_ind hpre)) hl

end Transfer

/-! ## The inverse image -/

section Preimage
variable {U U₀ : Type _} {π : U → U₀}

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

variable {F : (U → Prop) → (U → Prop)} {F₀ : (U₀ → Prop) → (U₀ → Prop)}

/-- The seed's `gfp_preimage`, as an instance of the map form. -/
example (hF : Monotone F) (hF₀ : Monotone F₀) (h : ∀ X, F (preimage π X) = preimage π (F₀ X)) :
    gfp F = preimage π (gfp F₀) :=
  gfp_eq_map (preservesSInf_preimage π) hF hF₀ h

/-- The seed's `lfp_preimage`, as an instance of the map form. -/
example (hF : Monotone F) (hF₀ : Monotone F₀) (h : ∀ X, F (preimage π X) = preimage π (F₀ X)) :
    lfp F = preimage π (lfp F₀) :=
  lfp_eq_map (preservesSSup_preimage π) hF hF₀ h

/-- Unions of fibres are closed under arbitrary intersections. -/
theorem fibreConst_sInf {s : (U → Prop) → Prop} (h : ∀ D, s D → FibreConst π D) :
    FibreConst π (sInf s) :=
  fun u u' e hu _ ⟨D, hD, hp⟩ => hp ▸ h D hD u u' e (hu _ ⟨D, hD, rfl⟩)

/-- Unions of fibres are closed under arbitrary unions. -/
theorem fibreConst_sSup {s : (U → Prop) → Prop} (h : ∀ D, s D → FibreConst π D) :
    FibreConst π (sSup s) :=
  fun u u' e ⟨_, ⟨D, hD, hp⟩, hu⟩ => ⟨_, ⟨D, hD, rfl⟩, h D hD u u' e (hp ▸ hu)⟩

/-- The greatest fixed point of a monotone operator that preserves unions of fibres is a union of
fibres (the closure form on sets). -/
theorem FibreConst.gfp (hF : Monotone F) (hFS : ∀ D, FibreConst π D → FibreConst π (F D)) :
    FibreConst π (gfp F) :=
  gfp_mem_of_sInf_closed hF (fun _ => fibreConst_sInf) hFS

/-- The least fixed point of a monotone operator that preserves unions of fibres is a union of
fibres. -/
theorem FibreConst.lfp (hF : Monotone F) (hFS : ∀ D, FibreConst π D → FibreConst π (F D)) :
    FibreConst π (lfp F) :=
  lfp_mem_of_sSup_closed hF (fun _ => fibreConst_sSup) hFS

/-- The lower generator of an operator on sets: lift, apply, take the image. -/
def descendOp (π : U → U₀) (F : (U → Prop) → (U → Prop)) (X : U₀ → Prop) : U₀ → Prop :=
  image π (F (preimage π X))

/-- The lower generator is monotone. -/
theorem monotone_descendOp (hF : Monotone F) : Monotone (descendOp π F) :=
  fun _ _ h _ ⟨u, e, hu⟩ => ⟨u, e, hF (monotone_preimage π h) u hu⟩

/-- An operator that preserves unions of fibres commutes with its lower generator. -/
theorem apply_preimage_eq_preimage_descendOp
    (hFS : ∀ D, FibreConst π D → FibreConst π (F D)) (X : U₀ → Prop) :
    F (preimage π X) = preimage π (descendOp π F X) :=
  (hFS _ (fibreConst_preimage π X)).eq_preimage_image

/-- The greatest fixed point of an operator that preserves unions of fibres is the preimage of
the greatest fixed point of its lower generator. -/
theorem gfp_eq_preimage_descendOp (hF : Monotone F)
    (hFS : ∀ D, FibreConst π D → FibreConst π (F D)) :
    gfp F = preimage π (gfp (descendOp π F)) :=
  gfp_eq_map (preservesSInf_preimage π) hF (monotone_descendOp hF)
    (apply_preimage_eq_preimage_descendOp hFS)

/-- The least fixed point of an operator that preserves unions of fibres is the preimage of the
least fixed point of its lower generator. -/
theorem lfp_eq_preimage_descendOp (hF : Monotone F)
    (hFS : ∀ D, FibreConst π D → FibreConst π (F D)) :
    lfp F = preimage π (lfp (descendOp π F)) :=
  lfp_eq_map (preservesSSup_preimage π) hF (monotone_descendOp hF)
    (apply_preimage_eq_preimage_descendOp hFS)

end Preimage

end Lattice
end NoStepIndex
