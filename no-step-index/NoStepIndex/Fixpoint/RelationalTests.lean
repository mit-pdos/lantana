/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NoStepIndex.Fixpoint.Descent
public import NoStepIndex.Fixpoint.Reflection

/-! # Fixed points of relational tests: the order theory of §1.1–§2.5

The remaining order theory of `docs/fixed-points-of-relational-tests.md` ("note 3"), §1.1–§2.5,
on the vocabulary of the seed `NoStepIndex/Fixpoint/Antitone.lean` (`Anchored`, `passes`,
`cross`). One section per section of the note.

* §1.1, the limit of Theorem 1. Uniqueness above `t` alone does not give `C t = d`. The note's
  `C x = 1 - x` on `[0, 1]` is replaced (there are no reals here) by the three-element chain
  `0 < 1 < 2` with `C x = 2 - x` (`chainRev`): antitone, with the single fixed point `1`, yet
  `C 0 = 2`, so the sufficiency hypothesis fails at `t = 0`, `d = 1` (`chainRev_limit`).
* §1.2, the relational equation. `passes R` sends unions to intersections (`passes_sSup`,
  `passes_iSup`, `passes_bot`, `passes_sup`, `passes_singleton_iff`); conversely an operator
  that does (`MapsSSupToSInf`) is `passes (testRel C)` (`MapsSSupToSInf.eq_passes`), and for no
  other relation (`passes_injective`, `MapsSSupToSInf.eq_passes_iff`). The equation is the two
  inclusions (`eq_passes_iff_le`, constructive) and, classically, composition plus a failing
  witness for every outsider (`eq_passes_iff_exists_fail`); neither direction of the latter is
  constructive (`dne_of_eq_passes_of_exists_fail`, `not_or_not_of_exists_fail_of_eq_passes`).
  Kernels (`IsKernel`) of the failure graph are the solutions (`isKernel_iff_eq_passes`,
  `isKernel_not_iff`); the directed triangle has none (`not_isKernel_triangle`,
  `triangle_ne_passes`), the directed two-cycle exactly two (`isKernel_twoCycle_iff`), so a
  reflexive passing relation guarantees neither existence (`exists_refl_forall_ne_passes`) nor
  uniqueness (`exists_refl_two_solutions`). Under well-founded dependence the unique kernel is
  `wfSolution` (`isKernel_iff_eq_wfSolution`).
* §2.1, composition and testing: `anchored_passes_iff`, `Anchored.eq_passes`,
  `Anchored.eq_of_eq_passes`; classically, testing is a failing witness in `T` for every outsider
  (`passes_le_iff_exists_fail`, `passes_le_iff_exists_fail_mem`), and for the guarded relation a
  compatible witness that violates `O` (`passes_guarded_le_iff`).
* §2.2, positive construction: `monotone_box` against `antitone_passes`, and a parameter in both
  positions (`mixedOp`); nested fixed points (`monotone_lfp_apply`, `gfp_lfp_eq`,
  `gfp_lfp_eq_apply`, `anchored_gfp_lfp`); coinductive composition (`map_gfp_le_gfp`,
  `le_passes_gfp`, `anchored_gfp_passes`); an arbitrary `F` (`gfp_const_ne_passes`).
* §2.4, paco: the mutual two-piece rule (`sup_le_pgfp_of_le_pgfp`) and Corollary 2 with the
  sufficiency split into two mutually dependent pieces (`anchored_gfp_of_mutual`).
* §2.5, two roles: `lfpPair` and the bounds on every exact pair (`eq_cross_between`); the Galois
  connection of a relation (`GaloisAnti`, `galoisAnti_passes`), its closure operators
  (`IsClosureOperator`, `GaloisAnti.isClosureOperator_left`) and concepts
  (`GaloisAnti.eq_cross_iff_exists`); a pair of antitone maps that is not a Galois connection
  (`not_galoisAnti_const_false`); squaring (`eq_apply_iff_of_eq_cross_self`, Boolean negation,
  the chain, and `Anchored.eq_of_eq_cross_self`).

## Precise versions of the note's statements

* §1.2, kernels. With independence read as "no arrow between members, loops included"
  (`IsKernel`), the kernels of the failure graph are the solutions for every `R`; reflexivity is
  not needed. Reflexivity (no loops) is what makes the graph-theoretic reading, independence for
  distinct vertices only, equivalent (`isKernel_iff_of_irrefl`).
* §1.2, "in classical set theory": the characterization by conditions 1 and 2 is classical in
  both directions; the backward direction gives double-negation elimination already on a
  one-point carrier, the forward one De Morgan's `¬(A ∧ B) → ¬A ∨ ¬B` on a three-point carrier.
* §2.1, the rejection set `{v ∈ D | ¬ u R v}` uses `T ⊆ D`; in general testing is a failing test
  in `T` for every outsider (`passes_le_iff_exists_fail`).
* §2.2, coinductive composition: only `F` needs to be monotone; `G` and `J` are arbitrary.
* §2.5: completeness of the lattices is needed only for the existence of exact pairs
  (`gfpPair`, `lfpPair`); the Galois connection and its closure operators live on partial orders.
  For a Galois connection the two extremal exact pairs are trivial, `(⊤, B ⊤)` and
  `(A (B ⊥), B ⊥)` (`GaloisAnti.gfpPair_eq`, `GaloisAnti.lfpPair_eq`), so for a relation only an
  anchor selects a meaningful pair.
* §1.1 and §2.5: `[0, 1]` with `1 - x` is replaced by the chain `0 < 1 < 2` with `2 - x`, which
  has the same three features (antitone, one fixed point, an involution).
* §2.5, negation: "every point is fixed by the square" (`¬¬p = p`) is classical; constructively
  the exact pairs of negation squared are the pairs `(p, ¬p)` with `p = ¬¬p`, and still none is
  diagonal (`not_eq_cross_not_diag`); the construction of §2.5 gives `(True, False)`.

## Note ↔ Lean

| note | Lean |
|---|---|
| §1.1 Theorem 1, its hypotheses | `Anchored` (seed) |
| `d = C(d) = C(t)` | `Anchored.eq_apply`, `Anchored.eq_apply_anchor` (seed) |
| greatest `x` with `t ≤ x ≤ C(x)` | `Anchored.le_of_le_apply` (seed) |
| the unique fixed point above `t` | `Anchored.eq_of_eq_apply` (seed) |
| start with `t`: `d = C(t)` | `anchored_apply` (seed) |
| uniqueness above `t` does not give `C(t) = d` | `chainRev_limit` |
| `t = d` always works | `anchored_self` (seed) |
| §1.2 `C_R`, antitone | `passes`, `antitone_passes` (seed) |
| unions to intersections, `C_R(∅) = U` | `passes_sSup`, `passes_iSup`, `passes_sup`, `passes_bot` |
| `X = ⋃_{v ∈ X} {v}`, singletons | `eq_sSup_singleton`, `passes_singleton_iff` |
| every such operator is some `C_R` | `MapsSSupToSInf.eq_passes`, `mapsSSupToSInf_iff` |
| … uniquely | `MapsSSupToSInf.eq_passes_iff`, `passes_injective` |
| `D = C_R(D)` iff conditions 1 and 2 | `eq_passes_iff_exists_fail` (classical) |
| … neither direction constructive | `dne_of_eq_passes_of_exists_fail` |
| | `not_or_not_of_exists_fail_of_eq_passes` |
| the two inclusions, constructively | `eq_passes_iff_le` |
| failure graph of a reflexive `R`, no loops | `not_fails_self_of_refl`, `isKernel_iff_of_irrefl` |
| kernels are the solutions | `IsKernel`, `isKernel_iff_eq_passes`, `isKernel_not_iff` |
| directed triangle | `triangle_mem_iff`, `triangle_ne_passes`, `not_isKernel_triangle` |
| directed two-cycle | `isKernel_twoCycle_iff`, `eq_passes_twoCycle_iff` |
| neither existence nor uniqueness | `exists_refl_forall_ne_passes`, `exists_refl_two_solutions` |
| Theorem 1 delivers both | `anchored_twoCycle` |
| failing witnesses need more assumptions | `passes_le_of_exists_fail`, `not_passes_of_le` |
| | `exists_fail_of_not_passes_mem` |
| Theorem 1 is constructive | the seed's theorems use no axiom |
| §2.1 `D ⊆ C_R(D) ⊆ C_R(T) ⊆ D` | `anchored_passes_iff`, `Anchored.eq_passes` |
| guarded relation `K ⇒ O` | `allTests_and_eq_passes` (`Reflection.lean`) |
| an exposing test | `passes_guarded_le_iff` |
| testing, classically | `passes_le_iff_exists_fail`, `passes_le_iff_exists_fail_mem` |
| a single universal test | `anchored_passes_singleton_iff` |
| infinitely many tests may be needed | `PositiveCone.passes_ne_nonneg` |
| every fixed point containing `T` equals `D` | `Anchored.eq_of_eq_passes` |
| §2.2 Tarski | `lfp_unfold`, `gfp_unfold`, `gfp_coind`, `lfp_ind` (`Lattice.lean`) |
| two positions of a parameter | `monotone_box`, `antitone_passes` |
| … a parameter in both | `not_monotone_mixedOp`, `not_antitone_mixedOp` |
| `z ↦ μy. H(z, y)` monotone | `monotone_lfp_apply` |
| `νz. μy. H(z, y)` | `gfp_lfp_eq`, `gfp_lfp_eq_apply`, `anchored_gfp_lfp` |
| Corollary 2 | `anchored_gfp`, `anchored_gfp_of_le_apply` (seed) |
| an arbitrary `F` | `gfp_const_ne_passes` |
| coinductive composition `J(νF) ≤ νG` | `map_gfp_le_gfp` |
| `J(X) = X × X`, `R = νG` | `prodSet_le_iff`, `le_passes_gfp`, `anchored_gfp_passes` |
| §2.3 | `Examples/PositiveCone.lean` |
| §2.4 `P_F`, unfold, accumulate | `pgfp`, `pgfp_unfold`, `le_pgfp_iff` (`Lattice.lean`) |
| `P_F(⊥) = νF` | `pgfp_bot` (`Lattice.lean`) |
| `y = F(r ∨ s ∨ y) = F(r ∨ y)` | `pgfp_sup_eq_of_le` |
| mutual pieces | `sup_le_pgfp_of_le_pgfp`, `anchored_gfp_of_mutual` |
| §2.5 exact pairs from `A ∘ B` | `eq_cross_of_eq` (seed), `eq_cross_iff_comp` |
| exact pairs exist | `gfpPair` (`Reflection.lean`), `lfpPair` |
| every exact pair between the two | `le_gfpPair_of_eq_cross`, `eq_cross_between` |
| Galois connection of `R` | `GaloisAnti`, `galoisAnti_passes` |
| closure operators | `GaloisAnti.isClosureOperator_left`, `passes_passes_passes` |
| closed sets give the concepts | `GaloisAnti.eq_left_right_iff`, `GaloisAnti.eq_cross_iff_exists` |
| an antitone pair that is not Galois | `not_galoisAnti_const_false` |
| squaring: the diagonal | `eq_cross_self_diag_iff`, `eq_apply_iff_of_eq_cross_self` |
| Boolean negation | `antitone_not`, `eq_cross_not_iff`, `prop_ne_not` |
| … the construction is off-diagonal | `gfpPair_not`, `lfpPair_not` |
| `1 - x` on `[0, 1]` (the chain) | `chainRev_chainRev`, `eq_cross_chainRev_iff` |
| … one diagonal solution | `eq_cross_chainRev_diag_iff` |
| Theorem 1 for the square | `Anchored.cross_self`, `Anchored.eq_cross_self` |
| … the only solution above `(t, t)` | `Anchored.eq_of_eq_cross_self` |
| §2.6 | `Descent.lean`, `Reflection.lean` |

## Classical logic

Theorem 1, Corollary 2, the Galois connection, paco, the nested and coinductive constructions,
the triangle and the existence theorems use no classical logic (at most `propext` and
`Quot.sound`, for equality of sets). Classical logic (`Classical.choice`) is used only to turn a
failed universal test into a failing witness and back (`passes_le_iff_exists_fail` and what is
built on it: conditions 1 and 2 of §1.2, kernels as solutions, the classical forms of testing),
to decide membership in the two-cycle, and for `¬¬p = p`. Each such theorem says so.
-/

@[expose] public section

namespace NoStepIndex
namespace Lattice

/-! ## The three-element chain -/

section Chain

/-- `Fin n`, ordered as natural numbers: the chain `0 < 1 < ⋯ < n - 1`. -/
instance instPartialOrderFin (n : Nat) : PartialOrder (Fin n) where
  le a b := a.val ≤ b.val
  le_refl a := Nat.le_refl a.val
  le_trans h₁ h₂ := Nat.le_trans h₁ h₂
  le_antisymm h₁ h₂ := Fin.ext (Nat.le_antisymm h₁ h₂)

/-- The order of `Fin n` is the order of the values. -/
theorem fin_le_iff {n : Nat} {a b : Fin n} : a ≤ b ↔ a.val ≤ b.val := .rfl

/-- The order-reversing involution `x ↦ 2 - x` of the chain `0 < 1 < 2`, the stand-in for the
note's `C x = 1 - x` on `[0, 1]` (there are no reals here). -/
def chainRev (x : Fin 3) : Fin 3 := 2 - x

/-- `chainRev` is antitone. -/
theorem antitone_chainRev : Antitone chainRev := by
  intro x y h
  revert x y
  decide

/-- `chainRev` is an involution: every point of the chain is fixed by its square. -/
theorem chainRev_chainRev (x : Fin 3) : chainRev (chainRev x) = x := by
  revert x; decide

/-- `chainRev` has exactly one fixed point, the middle `1`. -/
theorem eq_chainRev_iff {x : Fin 3} : x = chainRev x ↔ x = 1 := by
  revert x; decide

end Chain

/-! ## §1.1: the limit of Theorem 1 -/

section Limit

/-- §1.1: uniqueness above `t` alone does not imply `C t = d`. On the chain `0 < 1 < 2`,
`C x = 2 - x` is antitone and `d = 1` is the only fixed point above `t = 0` (indeed the only one),
yet `C 0 = 2`, so the sufficiency hypothesis `C t ≤ d` of Theorem 1 fails. -/
theorem chainRev_limit :
    Antitone chainRev ∧ (∀ x, 0 ≤ x → x = chainRev x → x = 1) ∧ chainRev 0 = 2 ∧
      ¬Anchored chainRev 0 1 :=
  ⟨antitone_chainRev, fun _ _ h => eq_chainRev_iff.1 h, rfl,
    fun h => absurd h.sufficient (by decide)⟩

end Limit

/-! ## §1.2: the relational equation -/

section UnionToInter
variable {U V : Type _} {R : U → V → Prop}

/-- Passing a union of test sets is passing each of them. -/
theorem passes_sSup_iff {S : (V → Prop) → Prop} {u : U} :
    passes R (sSup S) u ↔ ∀ X, S X → passes R X u :=
  ⟨fun h X hX v hv => h v (set_sSup_iff.2 ⟨X, hX, hv⟩),
    fun h v hv => let ⟨X, hX, hv⟩ := set_sSup_iff.1 hv; h X hX v hv⟩

/-- `passes R` sends an arbitrary union of test sets to the intersection of the images. -/
theorem passes_sSup (S : (V → Prop) → Prop) :
    passes R (sSup S) = sInf fun Y => ∃ X, S X ∧ passes R X = Y :=
  funext fun _ => propext <| passes_sSup_iff.trans
    ⟨fun h => set_sInf_iff.2 fun _ ⟨X, hX, e⟩ => e ▸ h X hX,
      fun h X hX => set_sInf_iff.1 h _ ⟨X, hX, rfl⟩⟩

/-- `passes R` sends the union of an indexed family to the intersection of the images. -/
theorem passes_iSup {ι : Type _} (X : ι → V → Prop) :
    passes R (iSup X) = iInf fun i => passes R (X i) :=
  funext fun _ => propext
    ⟨fun h => set_iInf_iff.2 fun i v hv => h v (set_iSup_iff.2 ⟨i, hv⟩),
      fun h v hv => let ⟨i, hv⟩ := set_iSup_iff.1 hv; set_iInf_iff.1 h i v hv⟩

/-- The empty union: with no tests, everything passes, `C_R(∅) = U`. -/
theorem passes_bot : passes R (⊥ : V → Prop) = ⊤ :=
  funext fun _ => propext ⟨fun _ => set_top_iff.2 trivial,
    fun _ _ hv => (set_bot_iff.1 hv).elim⟩

/-- A binary union of test sets goes to the intersection. -/
theorem passes_sup (X Y : V → Prop) : passes R (X ⊔ Y) = passes R X ⊓ passes R Y :=
  funext fun _ => propext
    ⟨fun h => set_inf_iff.2 ⟨fun v hv => h v (set_sup_iff.2 (.inl hv)),
        fun v hv => h v (set_sup_iff.2 (.inr hv))⟩,
      fun h v hv => (set_sup_iff.1 hv).elim (fun hx => (set_inf_iff.1 h).1 v hx)
        (fun hy => (set_inf_iff.1 h).2 v hy)⟩

/-- Passing a single test is the relation. -/
theorem passes_singleton_iff {u : U} {v : V} : passes R (· = v) u ↔ R u v :=
  ⟨fun h => h v rfl, fun h _ e => e ▸ h⟩

/-- Every set is the union of its singletons, `X = ⋃_{v ∈ X} {v}`. -/
theorem eq_sSup_singleton (X : V → Prop) : X = sSup fun Y => ∃ v, X v ∧ Y = (· = v) :=
  funext fun _ => propext ⟨fun h => set_sSup_iff.2 ⟨_, ⟨_, h, rfl⟩, rfl⟩,
    fun h => let ⟨_, ⟨_, hv, e⟩, hY⟩ := set_sSup_iff.1 h; (e ▸ hY : _ = _) ▸ hv⟩

end UnionToInter

section Converse
variable {U V : Type _}

/-- `C` sends arbitrary joins to meets; the empty join included, so `C ⊥ = ⊤`. -/
def MapsSSupToSInf {L K : Type _} [CompleteLattice L] [CompleteLattice K] (C : L → K) : Prop :=
  ∀ s : L → Prop, C (sSup s) = sInf fun y => ∃ x, s x ∧ C x = y

/-- `passes R` sends arbitrary unions to intersections. -/
theorem mapsSSupToSInf_passes (R : U → V → Prop) : MapsSSupToSInf (passes R) :=
  passes_sSup

/-- The relation of an operator on sets: `u` passes the test `v` iff `u ∈ C {v}`. -/
def testRel (C : (V → Prop) → U → Prop) : U → V → Prop := fun u v => C (· = v) u

/-- The relation of `passes R` is `R`. -/
theorem testRel_passes (R : U → V → Prop) : testRel (passes R) = R :=
  funext fun _ => funext fun _ => propext passes_singleton_iff

/-- A relation is determined by its test operator. -/
theorem passes_injective {R R' : U → V → Prop} (h : passes R = passes R') : R = R' := by
  rw [← testRel_passes R, h, testRel_passes]

/-- §1.2, the converse: an operator on sets that sends arbitrary unions to intersections is the
test operator of the relation `u R v ↔ u ∈ C {v}`, by writing `X = ⋃_{v ∈ X} {v}`. -/
theorem MapsSSupToSInf.eq_passes {C : (V → Prop) → U → Prop} (hC : MapsSSupToSInf C) :
    C = passes (testRel C) := by
  funext X u
  have h := hC fun Y => ∃ v, X v ∧ Y = (· = v)
  rw [← eq_sSup_singleton X] at h
  rw [h]
  apply propext
  refine set_sInf_iff.trans ⟨fun hu v hv => hu _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩, ?_⟩
  rintro hu _ ⟨Y, ⟨v, hv, rfl⟩, rfl⟩
  exact hu v hv

/-- §1.2, uniqueness: an operator that sends unions to intersections is `passes R` exactly for
`R = testRel C`. -/
theorem MapsSSupToSInf.eq_passes_iff {C : (V → Prop) → U → Prop} (hC : MapsSSupToSInf C)
    {R : U → V → Prop} : C = passes R ↔ R = testRel C :=
  ⟨fun e => (testRel_passes R).symm.trans (congrArg testRel e).symm,
    fun e => e ▸ hC.eq_passes⟩

/-- The operators on sets that send unions to intersections are exactly the test operators. -/
theorem mapsSSupToSInf_iff {C : (V → Prop) → U → Prop} :
    MapsSSupToSInf C ↔ ∃ R, C = passes R :=
  ⟨fun hC => ⟨_, hC.eq_passes⟩, fun ⟨R, e⟩ => e ▸ mapsSSupToSInf_passes R⟩

end Converse

section Witness
variable {U V : Type _} {R : U → V → Prop} {T : V → Prop} {D : U → Prop}

/-- Classical: whatever passes the tests in `T` is in `D` iff every outsider fails some test in
`T`. Both directions use classical logic: to extract a failing witness from a failed universal
test, and to conclude membership from the absence of a witness. -/
theorem passes_le_iff_exists_fail : passes R T ≤ D ↔ ∀ u, ¬D u → ∃ v, T v ∧ ¬R u v :=
  ⟨fun h u hu => Classical.byContradiction fun hne =>
      hu (h u fun v hv => Classical.byContradiction fun hr => hne ⟨v, hv, hr⟩),
    fun h u hu => Classical.byContradiction fun hd => let ⟨v, hv, hr⟩ := h u hd; hr (hu v hv)⟩

/-- The constructive half of `passes_le_iff_exists_fail`: failing witnesses suffice when
membership in `D` is stable under double negation (e.g. decidable). -/
theorem passes_le_of_exists_fail (hD : ∀ u, ¬¬D u → D u)
    (h : ∀ u, ¬D u → ∃ v, T v ∧ ¬R u v) : passes R T ≤ D :=
  fun u hu => hD u fun hd => let ⟨v, hv, hr⟩ := h u hd; hr (hu v hv)

/-- Constructively, an outsider only fails to pass the whole family: `¬ ∀ v ∈ T, u R v`. -/
theorem not_passes_of_le (h : passes R T ≤ D) {u : U} (hu : ¬D u) : ¬passes R T u :=
  fun hp => hu (h u hp)

/-- A failing witness for finitely many decidable tests, constructively: "more assumptions" under
which a negated universal test yields an explicit failing test. -/
theorem exists_fail_of_not_passes_mem {u : U} [∀ v, Decidable (R u v)] :
    ∀ l : List V, ¬passes R (· ∈ l) u → ∃ v, v ∈ l ∧ ¬R u v
  | [], h => (h fun _ hv => absurd hv List.not_mem_nil).elim
  | v :: l, h =>
    if hv : R u v then
      let ⟨w, hw, hw'⟩ := exists_fail_of_not_passes_mem l fun hl => h fun w hw =>
        (List.mem_cons.1 hw).elim (fun e => e ▸ hv) (hl w)
      ⟨w, List.mem_cons_of_mem v hw, hw'⟩
    else ⟨v, List.mem_cons_self, hv⟩

end Witness

section Equation
variable {U : Type _} {R : U → U → Prop} {D : U → Prop}

/-- Constructive: `D = C_R(D)` is the two inclusions; the first is composition, every member
passes every member. -/
theorem eq_passes_iff_le :
    D = passes R D ↔ (∀ u v, D u → D v → R u v) ∧ passes R D ≤ D :=
  ⟨fun h => ⟨fun u v hu hv => le_of_eq h u hu v hv, ge_of_eq h⟩,
    fun ⟨h₁, h₂⟩ => le_antisymm (fun u hu v hv => h₁ u v hu hv) h₂⟩

/-- §1.2, classical: `D = C_R(D)` iff (1) every member passes every member and (2) every
outsider fails some member. Both directions use classical logic (through
`passes_le_iff_exists_fail`); `eq_passes_iff_le` is the constructive form. Neither direction is
constructive: see `dne_of_eq_passes_of_exists_fail` and
`not_or_not_of_exists_fail_of_eq_passes`. -/
theorem eq_passes_iff_exists_fail :
    D = passes R D ↔ (∀ u v, D u → D v → R u v) ∧ ∀ u, ¬D u → ∃ v, D v ∧ ¬R u v :=
  eq_passes_iff_le.trans (and_congr_right fun _ => passes_le_iff_exists_fail)

end Equation

section Constructivity

/-- The backward direction of `eq_passes_iff_exists_fail` is not constructive: already on a
one-point carrier it gives double-negation elimination (constructive proof). -/
theorem dne_of_eq_passes_of_exists_fail (P : Prop)
    (h : ∀ (R : Unit → Unit → Prop) (D : Unit → Prop), (∀ u v, D u → D v → R u v) →
      (∀ u, ¬D u → ∃ v, D v ∧ ¬R u v) → D = passes R D) : ¬¬P → P := fun hnn =>
  (Iff.of_eq (congrFun (h (fun _ _ => True) (fun _ => P) (fun _ _ _ _ => trivial)
    fun _ hP => (hnn hP).elim) ())).2 fun _ _ => trivial

/-- The relation of `not_or_not_of_exists_fail_of_eq_passes`: the outsider `none` passes the test
`some true` iff `A` and the test `some false` iff `B`; everything else passes. -/
def deMorganRel (A B : Prop) : Option Bool → Option Bool → Prop
  | none, some true => A
  | none, some false => B
  | _, _ => True

/-- The solution of `not_or_not_of_exists_fail_of_eq_passes`: the two tests, and the outsider
`none` exactly when `A ∧ B`. -/
def deMorganSet (A B : Prop) : Option Bool → Prop
  | none => A ∧ B
  | some _ => True

/-- The forward direction of `eq_passes_iff_exists_fail` is not constructive: on a three-point
carrier, the failing witness of an outsider gives De Morgan's law `¬(A ∧ B) → ¬A ∨ ¬B` (weak
excluded middle; constructive proof). -/
theorem not_or_not_of_exists_fail_of_eq_passes (A B : Prop)
    (h : ∀ (R : Option Bool → Option Bool → Prop) (D : Option Bool → Prop), D = passes R D →
      ∀ u, ¬D u → ∃ v, D v ∧ ¬R u v) : ¬(A ∧ B) → ¬A ∨ ¬B := by
  intro hAB
  have hD : deMorganSet A B = passes (deMorganRel A B) (deMorganSet A B) := by
    funext u
    refine propext ⟨fun hu v _ => ?_, fun hu => ?_⟩
    · cases u with
      | none => rcases v with _ | _ | _ <;> first | exact hu.1 | exact hu.2 | trivial
      | some b => rcases v with _ | _ | _ <;> trivial
    · cases u with
      | none => exact ⟨hu (some true) trivial, hu (some false) trivial⟩
      | some b => trivial
  obtain ⟨v, hv, hr⟩ := h _ _ hD none hAB
  rcases v with _ | _ | _
  · exact (hAB hv).elim
  · exact .inr hr
  · exact .inl hr

end Constructivity

/-! ### Kernels -/

section Kernel
variable {U : Type _} {fails : U → U → Prop} {D : U → Prop}

/-- A kernel of a directed graph (`fails u v` is an arrow `u → v`): an independent set such that
every outside vertex has an arrow into it. Independence also forbids loops on members. -/
structure IsKernel (fails : U → U → Prop) (D : U → Prop) : Prop where
  /-- No arrow between two members (nor a loop on a member). -/
  independent : ∀ u v, D u → D v → ¬fails u v
  /-- Every outside vertex has an arrow into the set. -/
  absorbing : ∀ u, ¬D u → ∃ v, D v ∧ fails u v

/-- The failure graph of a reflexive passing relation has no loops. -/
theorem not_fails_self_of_refl {R : U → U → Prop} (hR : ∀ u, R u u) (u : U) :
    ¬(fun u v => ¬R u v) u u :=
  fun h => h (hR u)

/-- A kernel is a post-fixed point of the test operator of the failure graph (constructive). -/
theorem IsKernel.le_passes (h : IsKernel fails D) : D ≤ passes (fun u v => ¬fails u v) D :=
  fun u hu v hv => h.independent u v hu hv

/-- §1.2: the kernels of a failure graph are exactly the solutions of `D = C_R(D)` for the
relation `u R v ↔ ¬ fails u v`. Classical (through `eq_passes_iff_exists_fail`). No loop-freeness
is needed: independence forbids loops on members, as `R` does. -/
theorem isKernel_iff_eq_passes : IsKernel fails D ↔ D = passes (fun u v => ¬fails u v) D :=
  ⟨fun h => eq_passes_iff_exists_fail.2 ⟨h.independent, fun u hu =>
      let ⟨v, hv, hf⟩ := h.absorbing u hu; ⟨v, hv, fun h => h hf⟩⟩,
    fun h => let ⟨h₁, h₂⟩ := eq_passes_iff_exists_fail.1 h
      ⟨h₁, fun u hu => let ⟨v, hv, hf⟩ := h₂ u hu; ⟨v, hv, Classical.not_not.1 hf⟩⟩⟩

/-- For a loopless graph (the failure graph of a reflexive relation, `not_fails_self_of_refl`),
independence may be read for distinct vertices only, as in graph theory (constructive). Without
loop-freeness the two readings differ, and only `IsKernel` matches the solutions. -/
theorem isKernel_iff_of_irrefl (hirr : ∀ u, ¬fails u u) :
    IsKernel fails D ↔
      (∀ u v, D u → D v → u ≠ v → ¬fails u v) ∧ ∀ u, ¬D u → ∃ v, D v ∧ fails u v :=
  ⟨fun h => ⟨fun u v hu hv _ => h.independent u v hu hv, h.absorbing⟩,
    fun ⟨h₁, h₂⟩ => ⟨fun u v hu hv hf => h₁ u v hu hv (fun e => hirr u (e ▸ hf)) hf, h₂⟩⟩

/-- A kernel solves the relational equation of its failure graph (classical). -/
theorem IsKernel.eq_passes (h : IsKernel fails D) : D = passes (fun u v => ¬fails u v) D :=
  isKernel_iff_eq_passes.1 h

/-- §1.2: the solutions of `D = C_R(D)` are exactly the kernels of the failure graph `¬ R`
(classical). -/
theorem isKernel_not_iff {R : U → U → Prop} : IsKernel (fun u v => ¬R u v) D ↔ D = passes R D := by
  rw [isKernel_iff_eq_passes]
  have e : (fun u v => ¬¬R u v) = R := funext fun _ => funext fun _ => propext Classical.not_not
  rw [e]

/-- Under well-founded dependence the well-founded solution of `Descent.lean` is a kernel
(classical). -/
theorem isKernel_wfSolution (hwf : WellFounded fun v u => fails u v) :
    IsKernel fails (wfSolution fails hwf) :=
  isKernel_iff_eq_passes.2 (wfSolution_eq_passes hwf)

/-- Under well-founded dependence the well-founded solution is the unique kernel (classical). -/
theorem isKernel_iff_eq_wfSolution (hwf : WellFounded fun v u => fails u v) :
    IsKernel fails D ↔ D = wfSolution fails hwf :=
  ⟨fun h => eq_wfSolution hwf h.eq_passes, fun h => h ▸ isKernel_wfSolution hwf⟩

end Kernel

section Triangle

/-- The directed triangle `0 → 1 → 2 → 0`. -/
def triangleFails (u v : Fin 3) : Prop := v = u + 1

/-- In a solution for the triangle, membership of each vertex is the negation of membership of
the next. -/
theorem triangle_mem_iff {D : Fin 3 → Prop}
    (h : D = passes (fun u v => ¬triangleFails u v) D) (u : Fin 3) : D u ↔ ¬D (u + 1) :=
  (Iff.of_eq (congrFun h u)).trans (passes_not_iff.trans
    ⟨fun h' => h' (u + 1) rfl, fun h' v hv => (show v = u + 1 from hv) ▸ h'⟩)

/-- The relational equation of the directed triangle has no solution (constructive: an odd cycle
of negations). -/
theorem triangle_ne_passes (D : Fin 3 → Prop) :
    D ≠ passes (fun u v => ¬triangleFails u v) D := fun h => by
  have h0 : D 0 ↔ ¬D 1 := triangle_mem_iff h 0
  have h1 : D 1 ↔ ¬D 2 := triangle_mem_iff h 1
  have h2 : D 2 ↔ ¬D 0 := triangle_mem_iff h 2
  have np : ¬D 0 := fun p => h0.1 p (h1.2 fun r => h2.1 r p)
  exact np (h0.2 fun q => h1.1 q (h2.2 np))

/-- The directed triangle has no kernel (constructive). -/
theorem not_isKernel_triangle (D : Fin 3 → Prop) : ¬IsKernel triangleFails D := fun h => by
  have ind : ∀ u, D u → ¬D (u + 1) := fun u hu hv => h.independent u (u + 1) hu hv rfl
  have abs : ∀ u, ¬D u → D (u + 1) := fun u hu =>
    let ⟨_, hv, e⟩ := h.absorbing u hu; (show _ = u + 1 from e) ▸ hv
  have np : ¬D 0 := fun p => ind 2 (abs 1 (ind 0 p)) p
  exact np (abs 2 (ind 1 (abs 0 np)))

/-- §1.2: a reflexive passing relation does not guarantee a solution: the passing relation of the
directed triangle is reflexive and `D = C_R(D)` has no solution. -/
theorem exists_refl_forall_ne_passes :
    ∃ R : Fin 3 → Fin 3 → Prop, (∀ u, R u u) ∧ ∀ D, D ≠ passes R D :=
  ⟨fun u v => ¬triangleFails u v, fun u => show ¬(u = u + 1) by revert u; decide,
    triangle_ne_passes⟩

end Triangle

section TwoCycle

/-- The directed two-cycle `true ⇄ false`. -/
def twoCycleFails (u v : Bool) : Prop := v = !u

/-- The singleton `{true}` solves the equation of the two-cycle. -/
theorem eq_passes_twoCycle_true :
    (· = true) = passes (fun u v => ¬twoCycleFails u v) (· = true) := by
  funext u
  cases u <;> simp [passes, twoCycleFails]

/-- The singleton `{false}` solves the equation of the two-cycle. -/
theorem eq_passes_twoCycle_false :
    (· = false) = passes (fun u v => ¬twoCycleFails u v) (· = false) := by
  funext u
  cases u <;> simp [passes, twoCycleFails]

/-- §1.2: the kernels of the directed two-cycle are exactly its two singletons (classical:
membership of `true` is decided). -/
theorem isKernel_twoCycle_iff {D : Bool → Prop} :
    IsKernel twoCycleFails D ↔ D = (· = true) ∨ D = (· = false) := by
  constructor
  · intro h
    have ind : D true → ¬D false := fun ht hf => h.independent true false ht hf rfl
    have abs : ∀ u, ¬D u → D (!u) := fun u hu =>
      let ⟨_, hv, e⟩ := h.absorbing u hu; (show _ = !u from e) ▸ hv
    by_cases ht : D true
    · refine .inl (funext fun u => propext ?_)
      cases u
      · exact ⟨fun hf => absurd hf (ind ht), fun e => Bool.noConfusion e⟩
      · exact ⟨fun _ => rfl, fun _ => ht⟩
    · refine .inr (funext fun u => propext ?_)
      cases u
      · exact ⟨fun _ => rfl, fun _ => abs true ht⟩
      · exact ⟨fun h => absurd h ht, fun e => Bool.noConfusion e⟩
  · rintro (rfl | rfl)
    · exact isKernel_iff_eq_passes.2 eq_passes_twoCycle_true
    · exact isKernel_iff_eq_passes.2 eq_passes_twoCycle_false

/-- The solutions of the equation of the two-cycle are its two singletons (classical). -/
theorem eq_passes_twoCycle_iff {D : Bool → Prop} :
    D = passes (fun u v => ¬twoCycleFails u v) D ↔ D = (· = true) ∨ D = (· = false) :=
  isKernel_iff_eq_passes.symm.trans isKernel_twoCycle_iff

/-- §1.2: a reflexive passing relation does not guarantee uniqueness: the passing relation of the
directed two-cycle is reflexive and has two different solutions (constructive). -/
theorem exists_refl_two_solutions :
    ∃ R : Bool → Bool → Prop, (∀ u, R u u) ∧
      ∃ D₁ D₂ : Bool → Prop, D₁ ≠ D₂ ∧ D₁ = passes R D₁ ∧ D₂ = passes R D₂ :=
  ⟨fun u v => ¬twoCycleFails u v, fun u h => by cases u <;> simp [twoCycleFails] at h,
    (· = true), (· = false), fun e => Bool.noConfusion ((congrFun e true).mp rfl),
    eq_passes_twoCycle_true, eq_passes_twoCycle_false⟩

/-- Theorem 1 selects one of the two solutions of the two-cycle: anchored at the test `true`,
the solution is `{true}`. -/
theorem anchored_twoCycle :
    Anchored (passes fun u v => ¬twoCycleFails u v) (· = true) (· = true) :=
  anchored_self eq_passes_twoCycle_true

end TwoCycle

/-! ## §2.1: composition and testing -/

section CompositionTesting
variable {U V : Type _} {R : U → U → Prop} {T D D' : U → Prop}

/-- §2.1, the set form of Theorem 1: admissibility `T ⊆ D`, composition (every member passes
every member) and testing (whatever passes the tests in `T` is a member). -/
theorem anchored_passes_iff :
    Anchored (passes R) T D ↔
      (∀ v, T v → D v) ∧ (∀ u v, D u → D v → R u v) ∧ ∀ u, (∀ v, T v → R u v) → D u :=
  ⟨fun h => ⟨h.admissible, fun u v hu hv => h.compatible u hu v hv, h.sufficient⟩,
    fun ⟨h₁, h₂, h₃⟩ => ⟨h₁, fun u hu v hv => h₂ u v hu hv, h₃⟩⟩

/-- §2.1: composition and testing close the chain `D ⊆ C_R(D) ⊆ C_R(T) ⊆ D`, so
`D = C_R(D) = C_R(T)`. -/
theorem Anchored.eq_passes (h : Anchored (passes R) T D) : D = passes R D ∧ D = passes R T :=
  ⟨h.eq_apply (antitone_passes R), h.eq_apply_anchor (antitone_passes R)⟩

/-- §2.1: every fixed point of `C_R` containing the whole family `T` equals `D`. -/
theorem Anchored.eq_of_eq_passes (h : Anchored (passes R) T D) (hT : T ≤ D')
    (hD' : D' = passes R D') : D' = D :=
  h.eq_of_eq_apply (antitone_passes R) hT hD'

/-- §2.1, classical: when `T ⊆ D`, testing holds iff `T` meets the rejection set
`{v ∈ D | ¬ u R v}` of every outsider `u`. -/
theorem passes_le_iff_exists_fail_mem (hT : T ≤ D) :
    passes R T ≤ D ↔ ∀ u, ¬D u → ∃ v, T v ∧ D v ∧ ¬R u v :=
  passes_le_iff_exists_fail.trans (forall_congr' fun _ => imp_congr_right fun _ =>
    ⟨fun ⟨v, hv, hr⟩ => ⟨v, hv, hT v hv, hr⟩, fun ⟨v, hv, _, hr⟩ => ⟨v, hv, hr⟩⟩)

/-- §2.1, classical: for the guarded relation `u R v ↔ (K u v → O u v)`, testing holds iff every
outsider has a compatible test in `T` that violates `O`. -/
theorem passes_guarded_le_iff {K O : U → V → Prop} {T : V → Prop} :
    passes (fun u v => K u v → O u v) T ≤ D ↔ ∀ u, ¬D u → ∃ v, T v ∧ K u v ∧ ¬O u v :=
  passes_le_iff_exists_fail.trans (forall_congr' fun _ => imp_congr_right fun _ =>
    ⟨fun ⟨v, hv, hr⟩ => ⟨v, hv, Classical.byContradiction fun hk => hr fun k => absurd k hk,
        fun ho => hr fun _ => ho⟩,
      fun ⟨v, hv, hk, ho⟩ => ⟨v, hv, fun h => ho (h hk)⟩⟩)

/-- §2.1, a single universal test `v₀`: `D` is the solution anchored at `{v₀}` iff `v₀ ∈ D`,
members pass each other, and passing `v₀` suffices for membership. -/
theorem anchored_passes_singleton_iff {v₀ : U} :
    Anchored (passes R) (· = v₀) D ↔
      D v₀ ∧ (∀ u v, D u → D v → R u v) ∧ ∀ u, R u v₀ → D u :=
  anchored_passes_iff.trans <| and_congr ⟨fun h => h v₀ rfl, fun h _ e => e ▸ h⟩ <|
    and_congr_right fun _ => forall_congr' fun _ => imp_congr_left passes_singleton_iff

end CompositionTesting

/-! ## §2.2: positive construction and coinduction -/

section Positions
variable {U V : Type _}

/-- The positive operator of a fixed relation `K`: `{u | ∀ v, K u v → v ∈ X}`. The parameter
`X` occurs in the conclusion, while in `passes R X` it occurs in the hypothesis. -/
def box (K : U → V → Prop) (X : V → Prop) : U → Prop := fun u => ∀ v, K u v → X v

/-- Unfolding `box`. -/
theorem box_iff {K : U → V → Prop} {X : V → Prop} {u : U} : box K X u ↔ ∀ v, K u v → X v := .rfl

/-- §2.2: enlarging `X` preserves every successful test, so `box K` is monotone (while
`passes R` is antitone, `antitone_passes`). -/
theorem monotone_box (K : U → V → Prop) : Monotone (box K) :=
  fun _ _ h _ hu v hv => h v (hu v hv)

/-- A parameter in both positions, `X ↦ {u | u ∈ X → !u ∈ X}` on sets of booleans. -/
def mixedOp (X : Bool → Prop) : Bool → Prop := fun u => X u → X (!u)

/-- A parameter in both positions: `mixedOp` is not monotone. -/
theorem not_monotone_mixedOp : ¬Monotone mixedOp := fun h =>
  Bool.noConfusion (h (x := fun _ => False) (y := (· = false)) (fun _ h => h.elim) false id rfl)

/-- A parameter in both positions: `mixedOp` is not antitone either; its variance needs a
proof. -/
theorem not_antitone_mixedOp : ¬Antitone mixedOp := fun h =>
  Bool.noConfusion (h (x := (· = false)) (y := fun _ => True) (fun _ _ => trivial) false
    (fun _ => trivial) rfl)

end Positions

section Nested
variable {L : Type _} [CompleteLattice L] {H : L → L → L}

/-- §2.2: for `H` monotone in both arguments, `z ↦ μy. H(z, y)` is monotone, by comparison of
least fixed points. -/
theorem monotone_lfp_apply (h₁ : ∀ y, Monotone fun z => H z y) (h₂ : ∀ z, Monotone (H z)) :
    Monotone fun z => lfp (H z) :=
  fun _ _ h => lfp_mono (h₂ _) fun y => h₁ y h

/-- The nested fixed point `n = νz. μy. H(z, y)` unfolds: `n = μy. H(n, y)`. -/
theorem gfp_lfp_eq (h₁ : ∀ y, Monotone fun z => H z y) (h₂ : ∀ z, Monotone (H z)) :
    gfp (fun z => lfp (H z)) = lfp (H (gfp fun z => lfp (H z))) :=
  gfp_unfold (monotone_lfp_apply h₁ h₂)

/-- The nested fixed point `n = νz. μy. H(z, y)` satisfies `n = H(n, n)`. -/
theorem gfp_lfp_eq_apply (h₁ : ∀ y, Monotone fun z => H z y) (h₂ : ∀ z, Monotone (H z)) :
    gfp (fun z => lfp (H z)) = H (gfp fun z => lfp (H z)) (gfp fun z => lfp (H z)) := by
  have e := gfp_lfp_eq h₁ h₂
  calc _ = lfp (H (gfp fun z => lfp (H z))) := e
    _ = H (gfp fun z => lfp (H z)) (lfp (H (gfp fun z => lfp (H z)))) := lfp_unfold (h₂ _)
    _ = _ := by rw [← e]

/-- §2.2: the nested fixed point is a candidate for Corollary 2, subject to the same three
checks. -/
theorem anchored_gfp_lfp {C : L → L} {t : L} (ht : t ≤ gfp fun z => lfp (H z))
    (hc : (gfp fun z => lfp (H z)) ≤ C (gfp fun z => lfp (H z)))
    (hs : C t ≤ lfp (H (C t))) : Anchored C t (gfp fun z => lfp (H z)) :=
  anchored_gfp ht hc hs

end Nested

section CoinductiveComposition
variable {L M : Type _} [CompleteLattice L] [CompleteLattice M]

/-- §2.2, coinductive composition: for monotone `F`, any `G` and any `J`, the one-step inequality
`J (F x) ≤ G (J x)` gives `J (νF) ≤ νG`. Neither `G` nor `J` needs to be monotone. -/
theorem map_gfp_le_gfp {F : L → L} {G : M → M} {J : L → M} (hF : Monotone F)
    (h : ∀ x, J (F x) ≤ G (J x)) : J (gfp F) ≤ gfp G :=
  gfp_coind (le_trans (le_of_eq (congrArg J (gfp_unfold hF))) (h _))

variable {U V : Type _}

/-- The product `X × Y` of two sets, as a relation. -/
def prodSet (X : U → Prop) (Y : V → Prop) : U → V → Prop := fun u v => X u ∧ Y v

/-- `X × Y ⊆ R` iff every member of `X` passes every test in `Y`; with `X = Y`, this is exactly
internal compatibility `X ⊆ C_R(X)`. -/
theorem prodSet_le_iff {X : U → Prop} {Y : V → Prop} {R : U → V → Prop} :
    prodSet X Y ≤ R ↔ X ≤ passes R Y :=
  ⟨fun h u hu v hv => h u v ⟨hu, hv⟩, fun h u v ⟨hu, hv⟩ => h u hu v hv⟩

variable {F : (U → Prop) → U → Prop} {G : (U → U → Prop) → U → U → Prop}

/-- §2.2: with `J(X) = X × X`, the one-step inequality gives the internal compatibility of `νF`
for the relation `R = νG`. -/
theorem le_passes_gfp (hF : Monotone F) (h : ∀ X, prodSet (F X) (F X) ≤ G (prodSet X X)) :
    gfp F ≤ passes (gfp G) (gfp F) :=
  prodSet_le_iff.1 (map_gfp_le_gfp (J := fun X => prodSet X X) hF h)

/-- Corollary 2 with a coinductive composition proof: `νF` is the solution anchored at `T` once
`T ⊆ νF`, the one-step inequality holds for a `G` with `νG ⊆ R`, and `C_R(T)` is post-fixed
for `F`. -/
theorem anchored_gfp_passes {R : U → U → Prop} {T : U → Prop} (hF : Monotone F)
    (h : ∀ X, prodSet (F X) (F X) ≤ G (prodSet X X)) (hR : gfp G ≤ R) (hT : T ≤ gfp F)
    (hs : passes R T ≤ F (passes R T)) : Anchored (passes R) T (gfp F) :=
  anchored_gfp hT (le_trans (le_passes_gfp hF h) fun u hu v hv => hR u v (hu v hv)) hs

/-- §2.2, "an arbitrary choice of `F` gives no agreement between the equations": on sets of
`Unit`, the test operator of the trivial relation has the single fixed point `⊤` (it is
constantly `⊤`), but the monotone constant operator `F = ⊥` has `νF = ⊥`, which is not a fixed
point. -/
theorem gfp_const_ne_passes :
    passes (fun _ _ : Unit => True) = (fun _ => fun _ => True) ∧
      gfp (fun _ : Unit → Prop => fun _ => False) ≠
        passes (fun _ _ => True) (gfp fun _ : Unit → Prop => fun _ => False) := by
  refine ⟨funext fun _ => funext fun _ => propext ⟨fun _ => trivial, fun _ _ _ => trivial⟩, ?_⟩
  rw [gfp_const]
  intro h
  exact (congrFun h ()).mpr fun _ _ => trivial

end CoinductiveComposition

/-! ## §2.4: paco as an incremental proof rule -/

section Paco
variable {L : Type _} [CompleteLattice L] {F : L → L}

/-- The step of the accumulation argument of §2.4: if `s ≤ y` for `y = P_F(r ⊔ s)`, then
`y = F(r ⊔ y)`. -/
theorem pgfp_sup_eq_of_le (hF : Monotone F) {r s : L} (h : s ≤ pgfp F (r ⊔ s)) :
    pgfp F (r ⊔ s) = F (r ⊔ pgfp F (r ⊔ s)) := by
  have e : r ⊔ s ⊔ pgfp F (r ⊔ s) = r ⊔ pgfp F (r ⊔ s) :=
    le_antisymm (sup_le (sup_le le_sup_left (le_trans h le_sup_right)) le_sup_right)
      (sup_le_sup_right le_sup_left)
  rw [← e]
  exact pgfp_unfold hF (r ⊔ s)

/-- §2.4, the mutual rule: separate proofs of `s₁ ≤ P_F(r ⊔ s₂)` and `s₂ ≤ P_F(r ⊔ s₁)` give
`s₁ ⊔ s₂ ≤ P_F(r)`. -/
theorem sup_le_pgfp_of_le_pgfp (hF : Monotone F) {r s₁ s₂ : L} (h₁ : s₁ ≤ pgfp F (r ⊔ s₂))
    (h₂ : s₂ ≤ pgfp F (r ⊔ s₁)) : s₁ ⊔ s₂ ≤ pgfp F r :=
  (le_pgfp_iff hF).2 (sup_le
    (le_trans h₁ (pgfp_monotone hF (sup_le_sup_left le_sup_right)))
    (le_trans h₂ (pgfp_monotone hF (sup_le_sup_left le_sup_left))))

/-- Paco at the bottom parameter: `s ≤ P_F(s)` gives `s ≤ νF`. -/
theorem le_gfp_of_le_pgfp (hF : Monotone F) {s : L} (h : s ≤ pgfp F s) : s ≤ gfp F := by
  rw [← pgfp_bot]
  exact (le_pgfp_iff hF).2 (by rwa [bot_sup_eq])

/-- Corollary 2 with paco: the sufficiency premise `C t ≤ νF` proved as `C t ≤ P_F(C t)`. -/
theorem anchored_gfp_of_le_pgfp (hF : Monotone F) {C : L → L} {t : L} (ht : t ≤ gfp F)
    (hc : gfp F ≤ C (gfp F)) (hs : C t ≤ pgfp F (C t)) : Anchored C t (gfp F) :=
  ⟨ht, hc, le_gfp_of_le_pgfp hF hs⟩

/-- §2.4, Corollary 2 with the post-fixedness of `C t` split into two mutually dependent pieces:
`C t ≤ s₁ ⊔ s₂`, `s₁ ≤ P_F(s₂)` and `s₂ ≤ P_F(s₁)`. -/
theorem anchored_gfp_of_mutual (hF : Monotone F) {C : L → L} {t s₁ s₂ : L} (ht : t ≤ gfp F)
    (hc : gfp F ≤ C (gfp F)) (hs : C t ≤ s₁ ⊔ s₂) (h₁ : s₁ ≤ pgfp F s₂)
    (h₂ : s₂ ≤ pgfp F s₁) : Anchored C t (gfp F) := by
  refine ⟨ht, hc, le_trans hs ?_⟩
  rw [← pgfp_bot]
  exact sup_le_pgfp_of_le_pgfp hF (by rwa [bot_sup_eq]) (by rwa [bot_sup_eq])

end Paco

/-! ## §2.5: two roles and the danger of squaring -/

section Pairs
variable {L M : Type _} {A : M → L} {B : L → M}

/-- §2.5: the exact pairs are exactly the pairs `(x, B x)` with `x` a fixed point of `A ∘ B`. -/
theorem eq_cross_iff_comp {p : L × M} : p = cross A B p ↔ p.1 = A (B p.1) ∧ p.2 = B p.1 :=
  eq_cross_iff.trans ⟨fun ⟨h₁, h₂⟩ => ⟨by rw [← h₂]; exact h₁, h₂⟩,
    fun ⟨h₁, h₂⟩ => ⟨by rw [h₂]; exact h₁, h₂⟩⟩

variable [CompleteLattice L] [PartialOrder M]

/-- The exact pair of two roles selected by the least fixed point of the round trip, the
counterpart of `gfpPair`. -/
def lfpPair (A : M → L) (B : L → M) : L × M :=
  (lfp fun x => A (B x), B (lfp fun x => A (B x)))

/-- For antitone roles, `lfpPair` is an exact pair. -/
theorem lfpPair_eq_cross (hA : Antitone A) (hB : Antitone B) :
    lfpPair A B = cross A B (lfpPair A B) :=
  eq_cross_of_eq (lfp_unfold (monotone_comp_of_antitone hA hB))

/-- `lfpPair` is the least exact pair in the first role and the greatest in the second. -/
theorem lfpPair_le_of_eq_cross (hB : Antitone B) {p : L × M} (hp : p = cross A B p) :
    (lfpPair A B).1 ≤ p.1 ∧ p.2 ≤ (lfpPair A B).2 :=
  have h := eq_cross_iff_comp.1 hp
  have h1 : (lfp fun x => A (B x)) ≤ p.1 := lfp_le_of_eq h.1.symm
  ⟨h1, le_trans (le_of_eq h.2) (hB h1)⟩

/-- §2.5: every exact pair lies between `lfpPair` and `gfpPair` in the first role, and between
`gfpPair` and `lfpPair` in the second. -/
theorem eq_cross_between (hB : Antitone B) {p : L × M} (hp : p = cross A B p) :
    ((lfpPair A B).1 ≤ p.1 ∧ p.1 ≤ (gfpPair A B).1) ∧
      ((gfpPair A B).2 ≤ p.2 ∧ p.2 ≤ (lfpPair A B).2) :=
  ⟨⟨(lfpPair_le_of_eq_cross hB hp).1, (le_gfpPair_of_eq_cross hB hp).1⟩,
    ⟨(le_gfpPair_of_eq_cross hB hp).2, (lfpPair_le_of_eq_cross hB hp).2⟩⟩

end Pairs

section Galois
variable {L M : Type _} [PartialOrder L] [PartialOrder M] {A : M → L} {B : L → M}

/-- An antitone Galois connection: `x ≤ A y ↔ y ≤ B x`. -/
def GaloisAnti (A : M → L) (B : L → M) : Prop := ∀ x y, x ≤ A y ↔ y ≤ B x

/-- A closure operator: monotone, extensive and idempotent. -/
structure IsClosureOperator (c : L → L) : Prop where
  /-- A closure operator is monotone. -/
  monotone : Monotone c
  /-- A closure operator is extensive. -/
  le_apply : ∀ x, x ≤ c x
  /-- A closure operator is idempotent. -/
  apply_apply : ∀ x, c (c x) = c x

namespace GaloisAnti

/-- An antitone Galois connection is symmetric. -/
theorem symm (h : GaloisAnti A B) : GaloisAnti B A := fun y x => (h x y).symm

/-- The double application `A ∘ B` is extensive. -/
theorem le_left_right (h : GaloisAnti A B) (x : L) : x ≤ A (B x) := (h x (B x)).2 (le_refl _)

/-- The double application `B ∘ A` is extensive. -/
theorem le_right_left (h : GaloisAnti A B) (y : M) : y ≤ B (A y) := (h (A y) y).1 (le_refl _)

/-- The first map of an antitone Galois connection is antitone. -/
theorem antitone_left (h : GaloisAnti A B) : Antitone A :=
  fun y _ hy => (h _ y).2 (le_trans hy (h.le_right_left _))

/-- The second map of an antitone Galois connection is antitone. -/
theorem antitone_right (h : GaloisAnti A B) : Antitone B := h.symm.antitone_left

/-- `A (B (A y)) = A y`. -/
theorem left_right_left (h : GaloisAnti A B) (y : M) : A (B (A y)) = A y :=
  le_antisymm (h.antitone_left (h.le_right_left y)) (h.le_left_right (A y))

/-- `B (A (B x)) = B x`. -/
theorem right_left_right (h : GaloisAnti A B) (x : L) : B (A (B x)) = B x :=
  h.symm.left_right_left x

/-- The double application `A ∘ B` is a closure operator. -/
theorem isClosureOperator_left (h : GaloisAnti A B) : IsClosureOperator fun x => A (B x) :=
  ⟨monotone_comp_of_antitone h.antitone_left h.antitone_right, h.le_left_right,
    fun x => congrArg A (h.right_left_right x)⟩

/-- The double application `B ∘ A` is a closure operator. -/
theorem isClosureOperator_right (h : GaloisAnti A B) : IsClosureOperator fun y => B (A y) :=
  h.symm.isClosureOperator_left

/-- The closed elements of `A ∘ B` are the images of `A`. -/
theorem eq_left_right_iff (h : GaloisAnti A B) {x : L} : x = A (B x) ↔ ∃ y, x = A y :=
  ⟨fun hx => ⟨_, hx⟩, fun ⟨y, hy⟩ => by subst hy; exact (h.left_right_left y).symm⟩

/-- §2.5, the concepts: the exact pairs of an antitone Galois connection are the pairs
`(A y, B (A y))`; the closed elements of `A ∘ B` give them all. -/
theorem eq_cross_iff_exists (h : GaloisAnti A B) {p : L × M} :
    p = cross A B p ↔ ∃ y, p.1 = A y ∧ p.2 = B p.1 :=
  eq_cross_iff_comp.trans ⟨fun ⟨h₁, h₂⟩ => ⟨_, h₁, h₂⟩,
    fun ⟨_, h₁, h₂⟩ => ⟨h.eq_left_right_iff.2 ⟨_, h₁⟩, h₂⟩⟩

end GaloisAnti

/-- A closure operator on a complete lattice has `⊤` as its greatest fixed point. -/
theorem IsClosureOperator.gfp_eq_top {L : Type _} [CompleteLattice L] {c : L → L}
    (hc : IsClosureOperator c) : gfp c = ⊤ :=
  le_antisymm (le_top _) (gfp_coind (hc.le_apply ⊤))

/-- A closure operator on a complete lattice has `c ⊥` as its least fixed point. -/
theorem IsClosureOperator.lfp_eq_apply_bot {L : Type _} [CompleteLattice L] {c : L → L}
    (hc : IsClosureOperator c) : lfp c = c ⊥ :=
  le_antisymm (lfp_ind (le_of_eq (hc.apply_apply ⊥)))
    (le_trans (hc.monotone (bot_le _)) (lfp_fold hc.monotone))

/-- For an antitone Galois connection the pair `gfpPair` is the trivial `(⊤, B ⊤)`. -/
theorem GaloisAnti.gfpPair_eq {L : Type _} [CompleteLattice L] {A : M → L} {B : L → M}
    (h : GaloisAnti A B) : gfpPair A B = (⊤, B ⊤) := by
  have e : (gfp fun x => A (B x)) = ⊤ := h.isClosureOperator_left.gfp_eq_top
  exact Prod.ext e (congrArg B e)

/-- For an antitone Galois connection the pair `lfpPair` is the trivial `(A (B ⊥), B ⊥)`. -/
theorem GaloisAnti.lfpPair_eq {L : Type _} [CompleteLattice L] {A : M → L} {B : L → M}
    (h : GaloisAnti A B) : lfpPair A B = (A (B ⊥), B ⊥) := by
  have e : (lfp fun x => A (B x)) = A (B ⊥) := h.isClosureOperator_left.lfp_eq_apply_bot
  exact Prod.ext e ((congrArg B e).trans (h.right_left_right ⊥))

variable {U V : Type _}

/-- §2.5: the two universal tests of a relation against opposite arguments form an antitone
Galois connection, `X ⊆ A(Y) ↔ Y ⊆ B(X)` (constructive). -/
theorem galoisAnti_passes (R : U → V → Prop) :
    GaloisAnti (passes R) (passes fun v u => R u v) :=
  fun _ _ => ⟨fun h v hv u hu => h u hu v hv, fun h u hu v hv => h v hv u hu⟩

/-- §2.5, for a relation: `A (B (A Y)) = A Y`. -/
theorem passes_passes_passes (R : U → V → Prop) (Y : V → Prop) :
    passes R (passes (fun v u => R u v) (passes R Y)) = passes R Y :=
  (galoisAnti_passes R).left_right_left Y

/-- Constant maps are antitone. -/
theorem antitone_const_false : Antitone fun _ : Prop => False := fun _ _ _ => id

/-- §2.5: a pair of antitone maps that is not a Galois connection, the constant `False` twice. -/
theorem not_galoisAnti_const_false :
    ¬GaloisAnti (fun _ : Prop => False) (fun _ : Prop => False) :=
  fun h => (h True False).2 id trivial

end Galois

section Squaring
variable {L : Type _} {C : L → L}

/-- §2.5: a diagonal pair solves the squared system iff it is a fixed point. -/
theorem eq_cross_self_diag_iff {x : L} : (x, x) = cross C C (x, x) ↔ x = C x :=
  eq_cross_iff.trans ⟨fun h => h.1, fun h => ⟨h, h⟩⟩

/-- §2.5: an exact pair of the squared system is a fixed point of `C` only on the diagonal. -/
theorem eq_apply_iff_of_eq_cross_self {p : L × L} (hp : p = cross C C p) :
    p.1 = C p.1 ↔ p.1 = p.2 := by
  have h := eq_cross_iff.1 hp
  rw [← h.2]

/-- The components of an exact pair of the squared system are fixed by `C ∘ C`. -/
theorem eq_apply_apply_of_eq_cross_self {p : L × L} (hp : p = cross C C p) :
    p.1 = C (C p.1) ∧ p.2 = C (C p.2) :=
  have h := eq_cross_iff.1 hp
  ⟨by rw [← h.2]; exact h.1, by rw [← h.1]; exact h.2⟩

variable [PartialOrder L] {t d : L}

/-- §2.5: the hypotheses of Theorem 1 for `C` give those of the squared system at `(t, t)`. -/
theorem Anchored.cross_self (h : Anchored C t d) : Anchored (cross C C) (t, t) (d, d) :=
  ⟨⟨h.admissible, h.admissible⟩, ⟨h.compatible, h.compatible⟩, ⟨h.sufficient, h.sufficient⟩⟩

/-- §2.5: under the hypotheses of Theorem 1 the diagonal pair `(d, d)` solves the squared
system. -/
theorem Anchored.eq_cross_self (hC : Antitone C) (h : Anchored C t d) :
    (d, d) = cross C C (d, d) :=
  eq_cross_self_diag_iff.2 (h.eq_apply hC)

/-- §2.5: under the hypotheses of Theorem 1 the squared system has exactly one solution above
`(t, t)` (with `Anchored.eq_cross_self`), and it is diagonal. -/
theorem Anchored.eq_of_eq_cross_self (hC : Antitone C) (h : Anchored C t d) {p : L × L}
    (hp : p = cross C C p) (h₁ : t ≤ p.1) (h₂ : t ≤ p.2) : p = (d, d) :=
  have e := h.cross_self.pair_unique hC hC (eq_cross_iff.1 hp).1 (eq_cross_iff.1 hp).2 h₁ h₂
  Prod.ext e.1 e.2

end Squaring

section Negation

/-- Boolean negation is antitone. -/
theorem antitone_not : Antitone Not := fun _ _ h hq hp => hq (h hp)

/-- Boolean negation is an involution: every proposition is fixed by its square (classical). -/
theorem not_not_eq_self (p : Prop) : (¬¬p) = p := propext Classical.not_not

/-- The exact pairs of negation squared are the pairs `(p, ¬p)` (classical). -/
theorem eq_cross_not_iff {q : Prop × Prop} : q = cross Not Not q ↔ q.2 = ¬q.1 :=
  eq_cross_iff_comp.trans ⟨fun h => h.2, fun h => ⟨(not_not_eq_self _).symm, h⟩⟩

/-- No proposition is its own negation (constructive). -/
theorem prop_ne_not (p : Prop) : p ≠ ¬p := fun e =>
  have np : ¬p := fun hp => (e ▸ hp : ¬p) hp
  np (e ▸ np)

/-- Negation squared has no diagonal solution. -/
theorem not_eq_cross_not_diag (p : Prop) : (p, p) ≠ cross Not Not (p, p) :=
  fun h => prop_ne_not p (eq_cross_self_diag_iff.1 h)

/-- The construction of §2.5 with `A = B = ¬` gives the off-diagonal pair `(True, False)`
(constructive). -/
theorem gfpPair_not : gfpPair Not Not = (True, False) := by
  have e : (gfp fun x : Prop => ¬¬x) = True :=
    le_antisymm (fun _ => trivial) (gfp_coind fun _ hn => hn trivial)
  exact Prod.ext e (show (¬gfp fun x : Prop => ¬¬x) = False by
    rw [e]; exact propext ⟨fun h => h trivial, False.elim⟩)

/-- The least exact pair of negation squared is `(False, True)` (constructive). -/
theorem lfpPair_not : lfpPair Not Not = (False, True) := by
  have e : (lfp fun x : Prop => ¬¬x) = False :=
    le_antisymm (lfp_ind fun h => h id) False.elim
  exact Prod.ext e (show (¬lfp fun x : Prop => ¬¬x) = True by
    rw [e]; exact propext ⟨fun _ => trivial, fun _ h => h⟩)

end Negation

section ChainSquare

/-- On the chain, the exact pairs of the squared system are the pairs `(x, 2 - x)`. -/
theorem eq_cross_chainRev_iff {p : Fin 3 × Fin 3} :
    p = cross chainRev chainRev p ↔ p.2 = chainRev p.1 :=
  eq_cross_iff_comp.trans ⟨fun h => h.2, fun h => ⟨(chainRev_chainRev _).symm, h⟩⟩

/-- On the chain, the squared system has the single diagonal solution `(1, 1)`. -/
theorem eq_cross_chainRev_diag_iff {x : Fin 3} :
    (x, x) = cross chainRev chainRev (x, x) ↔ x = 1 :=
  eq_cross_self_diag_iff.trans eq_chainRev_iff

end ChainSquare

end Lattice
end NoStepIndex
