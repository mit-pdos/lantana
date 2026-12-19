module

public import Iris.Std.Namespaces
public import Qq
public import NoStepIndex.Prelude.Iris
public import NoStepIndex.Model.Inv.Bound

/-! # Namespaces

Iris-Lean's namespaces (`Namespace`, `nroot`, `N .@ x`) read as sets of names: the name `i` is in
`↑N : NSet Name` when the positive `Pos.ofNat i` is in Iris-Lean's `↑N : CoPset`. A namespace is so
written wherever a mask or the namespace of an invariant is expected: `invP ↑N P`, `↑N ⊆ E`,
`E \ ↑N`; `.@` does not associate, so the namespace two levels below `N` is `(N .@ x) .@ y`. The
facts are Iris-Lean's, read at names, and a namespace is infinite, so that allocation in it needs
no hypothesis.

The tactic `solve_ndisj`, Rocq Iris's, closes the side conditions on masks and namespaces:
- `↑N ⊆ E`, `↑N ⊆ E \ ↑N'`, `↑N ⊆ ⊤`;
- `↑N ## ↑N'`.

## Main statements
`nclose_subset`, `ndot_ne_disjoint`, `InfiniteNames.nclose`, `solve_ndisj` -/

@[expose] public section

namespace NoStepIndex
open Iris.Std Iris.Std.LawfulSet

/-! ## A namespace as a set of names -/

/-- The names of the namespace `N`, written `↑N`: the names `i` whose positive `Pos.ofNat i` is
in Iris-Lean's set of positives of `N`, `↑N : CoPset`. -/
@[coe] def nclose (N : Namespace) : NSet Name := fun i => Pos.ofNat i ∈ (↑N : CoPset)

instance : CoeOut Namespace (NSet Name) := ⟨nclose⟩

variable {A : Type _} [Pos.Countable A]

theorem mem_nclose {N : Namespace} {i : Name} :
    i ∈ (↑N : NSet Name) ↔ Pos.ofNat i ∈ (↑N : CoPset) :=
  .rfl

theorem nclose_root : (↑nroot : NSet Name) = ⊤ :=
  LawfulSet.ext fun i =>
    ⟨fun _ => NSet.mem_univ i, fun _ => mem_nclose.2 (_root_.nclose_root ▸ CoPset.mem_full)⟩

/-- Iris-Lean's `nclose_subseteq`. -/
theorem nclose_subset (N : Namespace) (x : A) : (↑(N.@x) : NSet Name) ⊆ ↑N :=
  fun i => _root_.nclose_subseteq N x (Pos.ofNat i)

/-- Iris-Lean's `ndot_preserve_disjoint_l`. -/
theorem ndot_preserve_disjoint_left {N : Namespace} {E : NSet Name} (x : A)
    (h : (↑N : NSet Name) ## E) : (↑(N.@x) : NSet Name) ## E :=
  disjoint_subset_left (nclose_subset N x) h

/-- Iris-Lean's `ndot_preserve_disjoint_r`. -/
theorem ndot_preserve_disjoint_right {N : Namespace} {E : NSet Name} (x : A)
    (h : E ## (↑N : NSet Name)) : E ## (↑(N.@x) : NSet Name) :=
  disjoint_subset_right (nclose_subset N x) h

theorem ndot_ne_disjoint (N : Namespace) {x y : A} (h : x ≠ y) :
    (↑(N.@x) : NSet Name) ## ↑(N.@y) :=
  fun i => _root_.ndot_ne_disjoint N h (Pos.ofNat i)

/-! ## A namespace is infinite -/

/-- Iris-Lean's `nclose_infinite`. -/
instance InfiniteNames.nclose (N : Namespace) : InfiniteNames ↑N := by
  refine ⟨fun l => ?_⟩
  obtain ⟨p, hp, hpl⟩ := not_finite_infinite.1 (nclose_infinite N) (l.map Pos.ofNat)
  exact ⟨p.toNat - 1, mem_nclose.2 (by rw [Pos.ofNat_toNat_sub_one]; exact hp),
    fun hl => hpl (List.mem_map.2 ⟨_, hl, Pos.ofNat_toNat_sub_one p⟩)⟩

/-! ## The side conditions on masks and namespaces -/

open Qq in
/-- Whether `P` is an inclusion or a disjointness of sets of names, the goals of `solve_ndisj`. -/
meta def isNamesGoal (P : Q(Prop)) : Lean.Meta.MetaM Bool := do
  match P with
  | ~q(($S : NSet Name) ⊆ $T) => return true
  | ~q(($S : NSet Name) ## $T) => return true
  | _ => return false

/-- `solve_ndisj` closes a side condition on masks and namespaces, as Rocq Iris's: `↑N ⊆ E`,
`↑N ⊆ E \ ↑N'`, `↑N ⊆ ⊤` and `↑N ## ↑N'`, for namespaces built by `.@` from `nroot`, variables
and constants. It searches backwards from the facts of this file and the hypotheses:
- it closes a hypothesis, the symmetric of one, `S ⊆ ⊤`, `S ⊆ S`, and `↑(N .@ x) ## ↑(N .@ y)`
  when `x ≠ y` holds by `decide` or by a hypothesis;
- it reduces `S ⊆ T \ U` to `S ⊆ T` and `S ## U`, and `S ⊆ T ∪ U` to `S ⊆ T` or to `S ⊆ U`;
- it reduces `↑(N .@ x) ⊆ E` to `↑N ⊆ E`, `S \ U ⊆ E` to `S ⊆ E`, and `↑(N .@ x)` to `↑N` on
  either side of `##`.
It does not chain hypotheses (`↑N ⊆ E'` and `E' ⊆ E`). It matches namespaces at reducible
transparency, so that a namespace constant is seen through when it is an `abbrev`. It fails at once
on a goal that is not an inclusion or a disjointness of sets of names, or that has metavariables,
so that it never chooses a mask. -/
syntax "solve_ndisj" : tactic

open Lean Elab Tactic in
elab_rules : tactic
  | `(tactic| solve_ndisj) => do
    let goal ← instantiateMVars (← getMainTarget)
    unless ← isNamesGoal goal do
      throwError "solve_ndisj: the goal is not an inclusion or a disjointness of sets of \
        names{indentExpr goal}"
    if goal.hasExprMVar then
      throwError "solve_ndisj: the goal has metavariables{indentExpr goal}"
    evalTactic (← `(tactic| with_reducible
      (repeat' refine NSet.subset_diff_of_disjoint ?_ ?_)
      all_goals first
        | assumption
        | (apply disjoint_symm; assumption)
        | exact NSet.subset_univ _
        | exact subset_refl
        | exact ndot_ne_disjoint _ (by first | decide | assumption | exact Ne.symm (by assumption))
        | (refine subset_trans ?_ union_subset_left; solve_ndisj)
        | (refine subset_trans ?_ union_subset_right; solve_ndisj)
        | (refine subset_trans (nclose_subset _ _) ?_; solve_ndisj)
        | (refine subset_trans diff_subset_left ?_; solve_ndisj)
        | (refine ndot_preserve_disjoint_left _ ?_; solve_ndisj)
        | (refine ndot_preserve_disjoint_right _ ?_; solve_ndisj)
        | fail "solve_ndisj: no rule closes the goal"))

/-- In the namespace `NoStepIndex`, `trivial` tries `solve_ndisj`, so that Iris-Lean's solver of
the side conditions of the proof mode, which tries `trivial`, closes those on masks and namespaces
of `iinv` and of the rules of invariants. -/
scoped macro_rules | `(tactic| trivial) => `(tactic| solve_ndisj)

end NoStepIndex

end
