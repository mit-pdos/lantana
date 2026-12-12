module

public import NoStepIndex.Model.Contracts.Antitone

/-! # Test reflection, paired roles, and the descent of an anchored pair

The order-theoretic part of the Rocq proof of concept `SwitchCore.v` (`docs/xv6-switch-poc.md`,
archive `docs/xv6-switch-poc.zip`), stated on the vocabulary of
`NoStepIndex/Model/Contracts/Antitone.lean` and of `docs/fixed-points-of-relational-tests.md` ("note
3"). Its registry of handler certificates, its spatial shell and its rigid-wand counterexample are
in `NoStepIndex/Examples/Model/Contracts/Switch/ReflectionRegistry.lean`; the instance is
`NoStepIndex/Examples/Model/Contracts/Switch/`.

* *Universally quantified tests* (§1.2, §2.1). `allTests adm obs w` says that `w` passes every
  test admissible for it. It is `passes` when the admissible tests do not depend on `w`
  (`passes_eq_allTests`), and a compatibility condition in the admissibility moves into the
  relation `K ⇒ obs` of §2.1 (`allTests_and_eq_passes`).
* *Test reflection* (§2.6). `test_reflection`: if every admissible upper test projects to an
  admissible lower test whose outcome it reflects, and every admissible lower test is realized at
  every upper frame, the upper universally quantified test is the lift `preimage Prod.fst` of the
  lower one. This is the sufficient condition of §2.6, "passing the whole test family depends only
  on `π(u)`"; individual upper tests may still distinguish members of a fibre.
* *Paired roles* (§2.5). For antitone `A : M → L` and `B : L → M`, `gfpPair A B` is the exact pair
  selected by the greatest fixed point of the round trip `A ∘ B` (`gfpPair_eq_cross`); it is the
  greatest exact pair in the first role and the least in the second (`le_gfpPair_of_eq_cross`),
  so it is extremal, not anchored, and may be vacuous: an exact pair whose first role is above
  every value of `A` is `gfpPair A B` (`gfpPair_eq_of_eq_cross`). Dually `lfpPair A B`, from the
  least fixed point, is the least exact pair in the first role and the greatest in the second
  (`lfpPair_eq_cross`, `lfpPair_le_of_eq_cross`), and every exact pair lies between the two
  (`eq_cross_between`). The descent of `gfpPair` along two projections is `gfpPair_preimage`,
  from the seed's `gfp_preimage`.
* *Descent of an anchored pair* (§2.6 with Theorem 1 for two roles). `Anchored.of_descent`: upper
  role operators that commute with the lifts of lower ones, a lower exact pair, and two upper
  anchors in the lifted pair that are sufficient make the lifted pair anchored. With
  `Anchored.pair_unique` every upper exact pair above the anchors is then the lifted lower pair;
  nothing is assumed about the constancy of the upper pair on the fibres, it is a conclusion.

| Rocq (`SwitchCore.v`) | Lean |
|---|---|
| `contains X Y`, `same X Y` | `X ≤ Y`, `X = Y` |
| `lift`, `mono`, `anti` | `preimage`, `Monotone`, `Antitone` (seed) |
| `all_tests` | `allTests` |
| `test_reflection` | `test_reflection` |
| `nu`, `nu_coind`, `nu_fold` | `gfp`, `gfp_coind`, `gfp_unfold` (`Lattice.lean`); `gfp_apply_iff` |
| `nu_transfer` | `gfp_preimage` (seed) |
| `alternating`, `alternating_mono` | `fun x => A (B x)`, `monotone_comp_of_antitone` (seed) |
| `process_record`, `scheduler_record` | `(gfpPair A B).1`, `(gfpPair A B).2` |
| `process_unfold`, `scheduler_unfold` | `gfpPair_eq_cross` (with `eq_cross_iff`) |
| `anti_congr` | `congrArg` (sets are compared by equality) |
| `paired_role_transfer` | `gfpPair_preimage` |
| — | `allTests_and_eq_passes`, `le_gfpPair_of_eq_cross`, `gfpPair_eq_of_eq_cross` |
| — | `eq_cross_preimage`, `Anchored.of_descent` |

Naming: sets `α → Prop` and set-valued maps (`allTests`, `gfpPair`) are lowerCamelCase, as the
seed's `passes` and `preimage`. -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Lattice

/-! ## Universally quantified tests (§1.2, §2.1) -/

section Tests
variable {W T : Type _}

/-- `allTests adm obs w`: `w` passes every test `t` admissible for it (`adm w t`), the outcome of
`t` on `w` being `obs w t`. Unlike `passes`, the admissible tests may depend on `w`. -/
def allTests (adm obs : W → T → Prop) : W → Prop := fun w => ∀ t, adm w t → obs w t

/-- Unfolding `allTests`. -/
theorem allTests_iff {adm obs : W → T → Prop} {w : W} :
    allTests adm obs w ↔ ∀ t, adm w t → obs w t := .rfl

/-- The relational operator is the case where the admissible tests do not depend on the tested
object. -/
theorem passes_eq_allTests (R : W → T → Prop) (X : T → Prop) :
    passes R X = allTests (fun _ => X) R := rfl

/-- §2.1: a compatibility condition `K` in the admissibility moves into the relation
`R(u, v) = (K(u, v) ⇒ obs(u, v))`, and the universally quantified test is the relational operator
of the test class. -/
theorem allTests_and_eq_passes (K obs : W → T → Prop) (X : T → Prop) :
    allTests (fun w t => K w t ∧ X t) obs = passes (fun w t => K w t → obs w t) X :=
  funext fun _ => propext ⟨fun h t ht hK => h t ⟨hK, ht⟩, fun h t ⟨hK, ht⟩ => h t ht hK⟩

/-- Enlarging the admissible tests makes passing them all harder. -/
theorem allTests_anti {adm adm' obs : W → T → Prop} (h : ∀ w t, adm w t → adm' w t) :
    allTests adm' obs ≤ allTests adm obs :=
  fun w hw t ht => hw t (h w t ht)

end Tests

/-! ## Test reflection (§2.6) -/

section Reflection
variable {L G T U : Type _} {loAdm loObs : L → T → Prop} {hiAdm hiObs : L × G → U → Prop}

/-- Test reflection. Upper objects are pairs `(l, g)` of a lower object and an upper frame, and
upper tests `u` project to lower tests `erase u`. If every admissible upper test projects to an
admissible lower test, and reflects its outcome, and every admissible lower test is realized at
every upper frame by an admissible upper test whose outcome implies the lower one, then the upper
universally quantified test is the lift of the lower one; in particular it is constant on the
fibres of the projection that forgets the frame (§2.6). -/
theorem test_reflection (erase : U → T)
    (adm_project : ∀ l g u, hiAdm (l, g) u → loAdm l (erase u))
    (obs_preserve : ∀ l g u, hiAdm (l, g) u → loObs l (erase u) → hiObs (l, g) u)
    (realize : ∀ l g t, loAdm l t → ∃ u, hiAdm (l, g) u ∧ (hiObs (l, g) u → loObs l t)) :
    allTests hiAdm hiObs = preimage Prod.fst (allTests loAdm loObs) := by
  funext ⟨l, g⟩
  exact propext ⟨fun h t ht => (realize l g t ht).elim fun u hu => hu.2 (h u hu.1),
    fun h u hu => obs_preserve l g u hu (h _ (adm_project l g u hu))⟩

end Reflection

/-! ## Greatest fixed points of sets -/

/-- A greatest fixed point of sets, pointwise: the union of the post-fixed sets (the Rocq
definition of `nu`). No monotonicity is needed. -/
theorem gfp_apply_iff {α : Type _} {F : (α → Prop) → α → Prop} {a : α} :
    gfp F a ↔ ∃ X, X ≤ F X ∧ X a :=
  ⟨fun ⟨_, ⟨X, hX, e⟩, hx⟩ => ⟨X, hX, e ▸ hx⟩, fun ⟨X, hX, hx⟩ => ⟨_, ⟨X, hX, rfl⟩, hx⟩⟩

/-! ## Paired roles (§2.5) -/

section Pair
variable {L M : Type _} [CompleteLattice L] [LE M] [Std.IsPartialOrder M] {A : M → L} {B : L → M}

/-- The exact pair of two roles selected by the greatest fixed point of the round trip (§2.5):
the first role is `gfp (A ∘ B)`, the second its image under `B`. -/
def gfpPair (A : M → L) (B : L → M) : L × M :=
  (gfp fun x => A (B x), B (gfp fun x => A (B x)))

omit [Std.IsPartialOrder M] in
/-- For antitone roles, `gfpPair` is an exact pair: a fixed point of the joint operator. -/
theorem gfpPair_eq_cross (hA : Antitone A) (hB : Antitone B) :
    gfpPair A B = cross A B (gfpPair A B) :=
  eq_cross_of_eq (gfp_unfold (monotone_comp_of_antitone hA hB))

/-- `gfpPair` is extremal among the exact pairs: the greatest in the first role and the least in
the second. It is therefore not selected by any anchor, and may be vacuous. -/
theorem le_gfpPair_of_eq_cross (hB : Antitone B) {p : L × M} (hp : p = cross A B p) :
    p.1 ≤ (gfpPair A B).1 ∧ (gfpPair A B).2 ≤ p.2 :=
  have h := eq_cross_iff.1 hp
  have h1 : p.1 ≤ gfp fun x => A (B x) :=
    le_gfp_of_eq (show A (B p.1) = p.1 by rw [← h.2, ← h.1])
  ⟨h1, le_trans (hB h1) (ge_of_eq h.2)⟩

/-- A vacuous exact pair is `gfpPair`: an exact pair whose first role is above every value of the
first role operator (for instance, everything that role admits) is the pair selected by the
greatest fixed point. -/
theorem gfpPair_eq_of_eq_cross (hB : Antitone B) {p : L × M} (hp : p = cross A B p)
    (h : ∀ y, A y ≤ p.1) : gfpPair A B = p := by
  have h1 : (gfpPair A B).1 = p.1 :=
    le_antisymm (sSup_le fun _ hx => le_trans hx (h _)) (le_gfpPair_of_eq_cross hB hp).1
  refine Prod.ext h1 ?_
  change B (gfpPair A B).1 = p.2
  rw [h1, (eq_cross_iff.1 hp).2]

/-- The exact pair of two roles selected by the least fixed point of the round trip, the
counterpart of `gfpPair`. -/
def lfpPair (A : M → L) (B : L → M) : L × M :=
  (lfp fun x => A (B x), B (lfp fun x => A (B x)))

omit [Std.IsPartialOrder M] in
/-- For antitone roles, `lfpPair` is an exact pair. -/
theorem lfpPair_eq_cross (hA : Antitone A) (hB : Antitone B) :
    lfpPair A B = cross A B (lfpPair A B) :=
  eq_cross_of_eq (lfp_unfold (monotone_comp_of_antitone hA hB))

/-- `lfpPair` is the least exact pair in the first role and the greatest in the second. -/
theorem lfpPair_le_of_eq_cross (hB : Antitone B) {p : L × M} (hp : p = cross A B p) :
    (lfpPair A B).1 ≤ p.1 ∧ p.2 ≤ (lfpPair A B).2 :=
  have h := eq_cross_iff.1 hp
  have h1 : (lfp fun x => A (B x)) ≤ p.1 :=
    lfp_le_of_eq (show A (B p.1) = p.1 by rw [← h.2, ← h.1])
  ⟨h1, le_trans (le_of_eq h.2) (hB h1)⟩

/-- Every exact pair lies between `lfpPair` and `gfpPair` in the first role, and between
`gfpPair` and `lfpPair` in the second (§2.5 of note 3). -/
theorem eq_cross_between (hB : Antitone B) {p : L × M} (hp : p = cross A B p) :
    ((lfpPair A B).1 ≤ p.1 ∧ p.1 ≤ (gfpPair A B).1) ∧
      ((gfpPair A B).2 ≤ p.2 ∧ p.2 ≤ (lfpPair A B).2) :=
  ⟨⟨(lfpPair_le_of_eq_cross hB hp).1, (le_gfpPair_of_eq_cross hB hp).1⟩,
    ⟨(le_gfpPair_of_eq_cross hB hp).2, (lfpPair_le_of_eq_cross hB hp).2⟩⟩

end Pair

/-! ## Descent along two projections (§2.6) -/

section Descent
variable {U V U₀ V₀ : Type _} {πU : U → U₀} {πV : V → V₀}
  {A : (V → Prop) → U → Prop} {B : (U → Prop) → V → Prop}
  {A₀ : (V₀ → Prop) → U₀ → Prop} {B₀ : (U₀ → Prop) → V₀ → Prop}

/-- The pair selected by the greatest fixed point of the round trip descends along two
projections that the role operators commute with (Rocq's `paired_role_transfer`). -/
theorem gfpPair_preimage (hA : Antitone A) (hB : Antitone B) (hA₀ : Antitone A₀)
    (hB₀ : Antitone B₀) (hAπ : ∀ Y, A (preimage πV Y) = preimage πU (A₀ Y))
    (hBπ : ∀ X, B (preimage πU X) = preimage πV (B₀ X)) :
    gfpPair A B = (preimage πU (gfpPair A₀ B₀).1, preimage πV (gfpPair A₀ B₀).2) := by
  have h : (gfp fun x => A (B x)) = preimage πU (gfp fun x => A₀ (B₀ x)) :=
    gfp_preimage (monotone_comp_of_antitone hA hB) (monotone_comp_of_antitone hA₀ hB₀)
      fun X => by rw [hBπ, hAπ]
  refine Prod.ext h ?_
  change B (gfp fun x => A (B x)) = preimage πV (B₀ (gfp fun x => A₀ (B₀ x)))
  rw [h, hBπ]

variable {P : U₀ → Prop} {S : V₀ → Prop}

/-- The lift of a lower exact pair is an upper exact pair, when the upper role operators commute
with the lifts of the lower ones. -/
theorem eq_cross_preimage (hAπ : ∀ Y, A (preimage πV Y) = preimage πU (A₀ Y))
    (hBπ : ∀ X, B (preimage πU X) = preimage πV (B₀ X)) (hP : P = A₀ S) (hS : S = B₀ P) :
    (preimage πU P, preimage πV S) = cross A B (preimage πU P, preimage πV S) :=
  eq_cross_iff.2 ⟨by rw [hAπ, ← hP], by rw [hBπ, ← hS]⟩

/-- Descent of an anchored pair. Upper role operators `A`, `B` commute with the lifts of lower
ones `A₀`, `B₀`; `(P, S)` is a lower exact pair; the upper anchors `t` and `s` lie in the lifted
pair and are sufficient (`A s` and `B t` lie in the lifted pair). Then the lifted pair is anchored
for the joint upper operator: with `Anchored.pair_unique`, every upper exact pair above the
anchors is the lifted lower pair, whether or not it is constant on the fibres. -/
theorem Anchored.of_descent {t : U → Prop} {s : V → Prop}
    (hAπ : ∀ Y, A (preimage πV Y) = preimage πU (A₀ Y))
    (hBπ : ∀ X, B (preimage πU X) = preimage πV (B₀ X)) (hP : P = A₀ S) (hS : S = B₀ P)
    (ht : t ≤ preimage πU P) (hs : s ≤ preimage πV S)
    (hAs : A s ≤ preimage πU P) (hBt : B t ≤ preimage πV S) :
    Anchored (cross A B) (t, s) (preimage πU P, preimage πV S) :=
  ⟨⟨ht, hs⟩, le_of_eq (eq_cross_preimage hAπ hBπ hP hS), ⟨hAs, hBt⟩⟩

end Descent

end Lattice
end NoStepIndex

end
