module

public import Iris.Std.Namespaces
public import NoStepIndex.Prelude.Iris
public import NoStepIndex.Model.Inv.Bound

/-! # Namespaces

Iris-Lean's namespaces (`Iris/Std/Namespaces.lean`: the type `Namespace`, the root `nroot`, the
namespace `N .@ x` below `N`) read as sets of names, the namespaces and masks of `Model/Inv/`: the
name `i` is in `↑N : NSet Name` when the positive `Pos.ofNat i` is in Iris-Lean's `↑N : CoPset`.
A namespace is so written wherever a mask or the namespace of an invariant is expected:
`invP ↑N P`, `↑N ⊆ E`, `E \ ↑N`. Iris-Lean's `.@` does not associate: the namespace two levels
below `N` is `(N .@ x) .@ y`.

The facts are Iris-Lean's, read at names, under its names: the root is the full mask
(`nclose_root`), a namespace below `N` is included in `N` (`nclose_subset`, Iris-Lean's
`nclose_subseteq`), and the namespaces below one namespace at distinct components are disjoint
(`ndot_ne_disjoint`). A namespace is infinite: the class `InfiniteNames`, of which the full mask
and every namespace are instances (`InfiniteNames.univ`, `InfiniteNames.nclose`), gives the
freshness hypothesis of allocation, `PredInfinite (· ∈ N)`, by instance search.

The tactic `solve_ndisj`, Iris's, closes the side conditions of the rules of invariants on masks
and namespaces: `↑N ⊆ E`, `↑N ⊆ E \ ↑N'`, `↑N ⊆ NSet.univ` and `↑N ## ↑N'`, from these facts and
the hypotheses; its docstring says which goals it closes.

## Main statements
`nclose_root`, `nclose_subset`, `ndot_ne_disjoint`, `InfiniteNames.nclose`, `solve_ndisj` -/

@[expose] public section

namespace NoStepIndex
open Iris.Std Iris.Std.LawfulSet

/-! ## A namespace as a set of names -/

/-- The names of the namespace `N`, written `↑N`: the names `i` whose positive `Pos.ofNat i` is
in Iris-Lean's set of positives of `N`, `↑N : CoPset`. -/
@[coe] def nclose (N : Namespace) : NSet Name := fun i => Pos.ofNat i ∈ (↑N : CoPset)

instance : CoeOut Namespace (NSet Name) := ⟨nclose⟩

variable {A : Type} [Pos.Countable A]

/-- A name is in a namespace when its positive is in Iris-Lean's set of positives of it. -/
theorem mem_nclose {N : Namespace} {i : Name} :
    i ∈ (↑N : NSet Name) ↔ Pos.ofNat i ∈ (↑N : CoPset) :=
  .rfl

/-- The root namespace is the full mask (Iris-Lean's `nclose_root`). -/
theorem nclose_root : (↑nroot : NSet Name) = NSet.univ :=
  LawfulSet.ext fun i =>
    ⟨fun _ => NSet.mem_univ i, fun _ => mem_nclose.2 (_root_.nclose_root ▸ CoPset.mem_full)⟩

/-- A namespace below `N` is included in `N` (Iris-Lean's `nclose_subseteq`). -/
theorem nclose_subset (N : Namespace) (x : A) : (↑(N.@x) : NSet Name) ⊆ ↑N :=
  fun i => _root_.nclose_subseteq N x (Pos.ofNat i)

/-- The namespaces below `N` at two distinct components are disjoint (Iris-Lean's
`ndot_ne_disjoint`). -/
theorem ndot_ne_disjoint (N : Namespace) {x y : A} (h : x ≠ y) :
    (↑(N.@x) : NSet Name) ## ↑(N.@y) :=
  fun i => _root_.ndot_ne_disjoint N h (Pos.ofNat i)

/-! ## Sets with infinitely many names -/

/-- The set of names `N` is infinite, so that an invariant is allocated in it at a fresh name:
the hypothesis of allocation as a class, of which the full mask and every namespace are
instances. -/
class InfiniteNames (N : NSet Name) : Prop where
  /-- Outside every list of names there is a name of `N`. -/
  predInfinite : PredInfinite (· ∈ N)

namespace InfiniteNames

/-- The full mask is infinite. -/
instance univ : InfiniteNames NSet.univ :=
  ⟨NSet.predInfinite_univ⟩

/-- A namespace is infinite: Iris-Lean's `nclose_infinite`, read at names. -/
instance nclose (N : Namespace) : InfiniteNames ↑N := by
  refine ⟨fun l => ?_⟩
  obtain ⟨p, hp, hpl⟩ := not_finite_infinite.1 (nclose_infinite N) (l.map Pos.ofNat)
  exact ⟨p.toNat - 1, mem_nclose.2 (by rw [Pos.ofNat_toNat_sub_one]; exact hp),
    fun hl => hpl (List.mem_map.2 ⟨_, hl, Pos.ofNat_toNat_sub_one p⟩)⟩

end InfiniteNames

/-! ## The side conditions on masks and namespaces -/

/-- `solve_ndisj` closes a side condition on masks and namespaces, as Iris's `solve_ndisj`:
`↑N ⊆ E`, `↑N ⊆ E \ ↑N'`, `↑N ⊆ NSet.univ` and `↑N ## ↑N'`, for namespaces built by `.@` from
`nroot`, variables and constants, with components that are literals (strings, numerals) or
variables. It searches backwards from the facts of this file and the hypotheses in the context:
- it closes a goal that is a hypothesis, a disjointness whose symmetric is one, `S ⊆ NSet.univ`,
  `S ⊆ S`, and `↑(N .@ x) ## ↑(N .@ y)` when `x ≠ y` holds by `decide` or by a hypothesis;
- it reduces `S ⊆ T \ U` to `S ⊆ T` and `S ## U`, and `S ⊆ T ∪ U` to `S ⊆ T` or to `S ⊆ U`;
- it reduces `↑(N .@ x) ⊆ E` to `↑N ⊆ E`, `S \ U ⊆ E` to `S ⊆ E`, `↑(N .@ x) ## T` to
  `↑N ## T`, and `T ## ↑(N .@ x)` to `T ## ↑N`.
It closes no other goal: it does not chain hypotheses (`↑N ⊆ E'` and `E' ⊆ E`), nor prove a
disjointness of masks that are not namespaces (`↑N ## E \ ↑N`) or of namespaces whose components
have distinct types. It matches namespaces at reducible transparency, so that a namespace constant
is seen through when it is an `abbrev` and is an atom otherwise. It fails on a goal with
metavariables, so that it never chooses a mask. -/
syntax "solve_ndisj" : tactic

open Lean Elab Tactic in
elab_rules : tactic
  | `(tactic| solve_ndisj) => do
    let goal ← instantiateMVars (← getMainTarget)
    if goal.hasExprMVar then
      throwError "solve_ndisj: the goal has metavariables{indentExpr goal}"
    evalTactic (← `(tactic| with_reducible
      (repeat' refine NSet.subset_diff_of_disjoint ?_ ?_)
      all_goals first
        | assumption
        | (apply disjoint_symm; assumption)
        -- the full mask also where an instance names it
        | with_reducible_and_instances exact NSet.subset_univ _
        | exact subset_refl
        | exact ndot_ne_disjoint _ (by first | decide | assumption | exact Ne.symm (by assumption))
        | (refine subset_trans ?_ union_subset_left; solve_ndisj)
        | (refine subset_trans ?_ union_subset_right; solve_ndisj)
        | (refine subset_trans (nclose_subset _ _) ?_; solve_ndisj)
        | (refine subset_trans diff_subset_left ?_; solve_ndisj)
        | (refine disjoint_subset_left (nclose_subset _ _) ?_; solve_ndisj)
        | (refine disjoint_subset_right (nclose_subset _ _) ?_; solve_ndisj)
        | fail "solve_ndisj: no rule closes the goal"))

end NoStepIndex

end
