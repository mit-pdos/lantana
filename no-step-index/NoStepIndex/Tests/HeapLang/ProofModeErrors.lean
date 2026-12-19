module

public import NoStepIndex.HeapLang.HeapLang

/-! # The refusals of the proof mode of HeapLang

The errors of the tactics of `HeapLang/Tactics.lean`, of `wp_cofix` and of `solve_ndisj`, pinned
by their messages (`#guard_msgs`): a heap tactic at a value, a points-to that is not in the
context, a write at a fraction of the points-to of its location (owned or discarded), a
subexpression that is not in an evaluation context, a rule that applies nowhere (with the error of
its last attempt; by `wp_smart_apply`, after the pure steps), an allocation at a count that is
not positive or not an integer, a goal that is not a telescope, a side condition that
`+!failOnUnsolved` does not leave, and `solve_ndisj` and `trivial` off their goals. A side
condition of `iinv` that `solve_ndisj` does not close is left as a goal. -/

@[expose] public section

namespace NoStepIndex
namespace Tests.HeapLang.ProofModeErrors
open Iris BI Iris.ProofMode
open Iris.ProgramLogic
open Iris.HeapLang (Loc Exp Val)
open HeapLangNotation
open Ordinals (Ordinal)

-- `solve_ndisj` off an inclusion or a disjointness of sets of names.
/--
error: solve_ndisj: the goal is not an inclusion or a disjointness of sets of names
  1 = 1
-/
#guard_msgs in
example : (1 : Nat) = 1 := by
  solve_ndisj

-- `trivial` off its goals keeps its message: the extension by `solve_ndisj` fails at once.
/--
error: Tactic `assumption` failed

⊢ 1 = 2
-/
#guard_msgs in
example : (1 : Nat) = 2 := by
  trivial

variable {B : Type} [UCMRA B] {GF : Type 1 → Type 1} [∀ X, UCMRA (GF X)]
  {U : Type 1 → Type 1} [InvIn GF U] [HeapLangIn B]
variable {β : Bound Ordinal.{0}} {d : Label Ordinal.{0} B GF U → iProp B GF}
  {J : CallSpec B GF Exp Val} {E : NSet Name} {r g : Conf B GF Exp Val → iProp B GF}

-- A heap tactic at a value.
/-- error: wp_load: the expression has been reduced to a value, there is no redex left -/
#guard_msgs in
example (Φ : Val → iProp B GF) : Φ hl_val(#1) ⊢ gwp β d J r g E hl(#1) Φ := by
  iintro HΦ
  wp_load

-- A load without a points-to of its location.
/-- error: wp_load: cannot find a points-to `l ↦{_} _` in the context -/
#guard_msgs in
example (l : Loc) (Φ : Val → iProp B GF) : ⊢ gwp β d J r g E hl(!#l) Φ := by
  wp_load

-- A store at an owned fraction of the points-to of its location.
/--
error: wp_store: the points-to Hl of l is at the fraction DFrac.own q: a write needs the whole
  points-to `l ↦ _` in the spatial context
-/
#guard_msgs (whitespace := lax) in
example (l : Loc) (q : Qp) (Φ : Val → iProp B GF) :
    l ↦{.own q} hl_val(#1) ⊢ gwp β d J r g E hl(#l ← #2) Φ := by
  iintro Hl
  wp_store

-- A store at a persistent points-to of its location, in the intuitionistic context.
/--
error: wp_store: the points-to Hl of l is at the fraction DFrac.discard: a write needs the whole
  points-to `l ↦ _` in the spatial context
-/
#guard_msgs (whitespace := lax) in
example (l : Loc) (Φ : Val → iProp B GF) :
    l ↦□ hl_val(#1) ⊢ twp β d E hl(#l ← #2) Φ := by
  iintro #Hl
  wp_store

-- `wp_bind e` at a subexpression that is not in an evaluation context: a branch.
/--
error: wp_bind: cannot find hl((#1 + #2)) in an evaluation context of
  hl(if #true then (#1 + #2) else #0)
-/
#guard_msgs (whitespace := lax) in
example (Φ : Val → iProp B GF) : ⊢ gwp β d J r g E hl(if #true then #1 + #2 else #0) Φ := by
  wp_bind (#1 + #2)

-- A rule whose expression occurs nowhere: the error of its last attempt, at the innermost
-- subexpression and the hypotheses `⊥ ⊥`, is shown under the refusal.
/--
error: wp_apply: cannot apply gwp β d J r g E hl(!#l) ?Ψ at a subexpression of hl((#1 + #2)):
  wp_apply: cannot apply gwp β d J r g E hl(!#l) ?Ψ to pwp β d J ⊥ E hl(#1) fun v =>
    gwp β d J r g E hl((v(&v) + #2)) Φ
-/
#guard_msgs (whitespace := lax) in
example (l : Loc) (Φ : Val → iProp B GF)
    (spec : ∀ Ψ : Val → iProp B GF, ⊢ gwp β d J r g E hl(!#l) Ψ) :
    ⊢ gwp β d J r g E hl(#1 + #2) Φ := by
  wp_apply spec

-- `wp_smart_apply` of a rule that applies nowhere: it takes the pure steps, and the refusal is at
-- the value at which no step is left.
/--
error: wp_smart_apply: cannot apply gwp β d J r g E hl(!#l) ?Ψ at a subexpression of hl(#3):
  wp_smart_apply: cannot apply gwp β d J r g E hl(!#l) ?Ψ to pwp β d J ⊥ E hl(#3) Φ
-/
#guard_msgs (whitespace := lax) in
example (l : Loc) (Φ : Val → iProp B GF)
    (spec : ∀ Ψ : Val → iProp B GF, ⊢ gwp β d J r g E hl(!#l) Ψ) :
    ⊢ gwp β d J r g E hl(#1 + #2) Φ := by
  wp_smart_apply spec

-- An allocation of no location, which is stuck.
/--
error: wp_alloc: the allocation of 0 locations is stuck: its count is not positive
-/
#guard_msgs (whitespace := lax) in
example (Φ : Val → iProp B GF) : ⊢ gwp β d J r g E hl(allocn(#0, #0)) Φ := by
  wp_alloc l with Hl

-- An allocation at a count that the hypotheses make not positive, at `twp`.
/--
error: wp_alloc: the allocation of n locations is stuck: its count is not positive
-/
#guard_msgs (whitespace := lax) in
example (n : Int) (hn : n ≤ 0) (Φ : Val → iProp B GF) : ⊢ twp β d E hl(allocn(#n, #0)) Φ := by
  wp_alloc l with Hl

-- An allocation at a count that is not an integer.
/--
error: wp_alloc: the count hl_val(#true) of the allocation is not an integer: the allocation is
  stuck
-/
#guard_msgs (whitespace := lax) in
example (Φ : Val → iProp B GF) : ⊢ gwp β d J r g E hl(allocn(#true, #0)) Φ := by
  wp_alloc l with Hl

-- `wp_cofix` at a goal that is not a telescope ending in a weakest precondition.
/--
error: wp_cofix: fupd β d E E
  P is not a telescope of universal quantifiers and wands that ends in a weakest precondition
  whose hypotheses are those of every configuration
-/
#guard_msgs (whitespace := lax) in
example (P : iProp B GF) : ⊢ fupd β d E E P := by
  wp_cofix as IH

-- `wp_pure +!failOnUnsolved` at a pure step whose side condition is not solved.
/--
error: wp_pure: failed to solve side condition (BinOp.plus.eval v hl_val(#1)).isSome = true
-/
#guard_msgs in
example (v : Val) (Φ : Val → iProp B GF) : ⊢ gwp β d J r g E hl(v(&v) + #1) Φ := by
  wp_pure +!failOnUnsolved

-- `pure_step` at a value.
/-- error: pure_step: no pure step in hl(#1) -/
#guard_msgs in
example : Iris.ProgramLogic.Language.PurePrimStep hl(#1 + #1) hl(#2) ∧
    Iris.ProgramLogic.Language.PurePrimStep hl(#1) hl(#1) :=
  ⟨by pure_step, by pure_step⟩

section Inv

variable [NativeLabel U] {D : (r : Ordinal.{0}) → LabelAt B GF U r → iProp B GF} [ReadsNative D]
  {rk : Ordinal.{0}} [RankIn rk β]

/-- A side condition of `iinv` that `solve_ndisj` does not close, the inclusion of the
invariant's namespace in the mask with the instances that the accessor reads, is left as a goal,
before the main goal. -/
example (N : NSet Name) (P : iProp B GF) [HasRank P rk] (hN : N = E) :
    invP N P ⊢ fupd β (dec D) E E iprop(True) := by
  iintro #HI
  iinv HI with HP Hclose
  · subst hN
    exact ⟨⟨Iris.Std.LawfulSet.subset_refl, inferInstance, inferInstance⟩, trivial⟩
  imod Hclose $$ HP
  imodintro
  itrivial

end Inv

end Tests.HeapLang.ProofModeErrors
end NoStepIndex

end
