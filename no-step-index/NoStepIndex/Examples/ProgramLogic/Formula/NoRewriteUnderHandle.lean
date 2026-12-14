import NoStepIndex.Examples.ProgramLogic.Formula.World

/-! # No rewriting under an operation that observes a formula

The meaning of a code is what its formula reads at a global knowledge (`Encoded.read`,
`NoStepIndex/ProgramLogic/Formula/Code.lean`). A formula is more than its reading: an operation of
a fragment may observe the formulas of its children, as the handles of invariants do
(`handlesAlgebra`, `NoStepIndex/ProgramLogic/Formula/Invariants.lean`), and two formulas that read
alike are then not interchangeable under it. This file shows it, after the experiment of
`docs/syntax/lantana-cris-syntax.md` (§4).

* **Equal readings, distinct tags** (`equal_reading_distinct_tags`). At every level where the
  connectives are installed, the native leaf `p` of `emp` and the separating conjunction `q` of
  `p` with itself read alike at every knowledge, global or not. They are two formulas: a native
  leaf is not a node (`Form.native_ne_put`, `NoStepIndex/ProgramLogic/Formula/Formula.lean`).
  Their registry tags differ at every name: the point world of the tag of a name with the label
  `p` owns that tag and no other tag of the rank (`tagAt_holds_point`, `eq_of_tagAt_holds_point`,
  `NoStepIndex/Model/InvTower/Registry.lean`). At the world of the examples
  (`NoStepIndex/Examples/ProgramLogic/Formula/World.lean`), at the rank `0`:
  `level_equal_reading_distinct_tags`.
* **The handle is stable in the knowledge** (`eval_inv_wandCode`). The code of the wand from a
  claim `c` to `False` (`wandCode`) means `G c -∗ False` at the knowledge `G`, and its reading
  changes with the knowledge (`eval_wandCode`; `eval_wandCode_ne`, at the knowledges where every
  claim is `False` and where every claim is `True`). The code of its handle reads as the same
  handle at every two knowledges: the algebra of the handles observes the formula of the child,
  not its reading (`Encoded.eval_inv`, by the local reduction law `Level.reduce`).
* **Allocation owes the meaning of the child** (`wandCode_inv_alloc`). The invariant of the code
  of the wand is allocated at a global knowledge `G` from `G c -∗ False`, the meaning of the code
  at `G` (`Encoded.inv_alloc`): the handle ignores the meaning of its child, and the rule that
  allocates it uses it.

**The consequence for automation.** Rewriting a decoded goal by the meaning of a code is sound:
at a global knowledge the formula of a code reads as its meaning (`Encoded.read`), and a proof
works with meanings. Replacing a child under an operation that observes it by a formula with the
same meaning is another matter: it changes what the operation observes (the tags of `p` and `q`
differ), and it needs a theorem of its own about that operation. A proof keeps the formula of a
handle as it was allocated, to open and close it. The result is about registry tags: it does not
say that every handle distinguishes every two names.

| Statement | Here |
|---|---|
| equal readings, distinct tags, at every level with connectives | `equal_reading_distinct_tags` |
| the same at the world, at the rank `0` | `level_equal_reading_distinct_tags` |
| the code of a wand from a claim to `False`, its meaning | `wandCode`, `wandCode_pred` |
| its reading, which changes with the knowledge | `eval_wandCode`, `eval_wandCode_ne` |
| **the reading of the code of its handle does not** | `eval_inv_wandCode` |
| **allocation owes the meaning of the child** | `wandCode_inv_alloc` | -/

noncomputable section

namespace NoStepIndex
namespace FormulaWorld
namespace NoRewriteUnderHandle
open Formula
open Iris Iris.BI ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language

universe u v l

section AnyLevel
variable {I : Type u} [Rank I] {Mask : Type u} {Expr Val : Type l} {S : Signature.{max u v l}}
  {B : Type (max v l)} [UCMRA B] {GF : Type (max u v l) → Type (max u v l)}
  [∀ X, UCMRA (GF X)] [InvIn GF (Form Mask Expr Val S)] {r : I}
  {Code : Type (max u v l)} {El : Type (max u v l) → Code → Type (max u v l)}

set_option hygiene false in
/-- The formulas of the rank `r`. -/
local notation "Fm" => Form Mask Expr Val S (Carrier B GF r)

set_option hygiene false in
/-- The claims of the rank `r`. -/
local notation "Cl" => Claim Mask Expr Val S (Carrier B GF r)

set_option hygiene false in
/-- The knowledges of the rank `r`. -/
local notation "Know" => Claim Mask Expr Val S (Carrier B GF r) → IProp I B GF

/-! ## Equal readings, distinct tags -/

/-- **Equal readings, distinct tags.** At every level `L` where the connectives are installed,
the native leaf `p` of `emp` and the separating conjunction `q` of `p` with itself read alike at
every knowledge; they are two formulas (`Form.native_ne_put`), and their registry tags differ at
every name: the point world of the tag of `p` owns no other tag of the rank. -/
theorem equal_reading_distinct_tags (L : Level Mask Expr Val S B GF r) [Connectives L El] :
    ∃ p q : Fm, (∀ G : Know, L.eval G p = L.eval G q) ∧ p ≠ q ∧
      ∀ i, (tagAt r i (.inr p) : IProp I B GF) ≠ tagAt r i (.inr q) := by
  let p : Fm := .native (repr r iprop(emp))
  let q : Fm := Form.put (F := logic El) .sep fun _ => p
  have hne : p ≠ q := Form.native_ne_put _ _ _
  refine ⟨p, q, fun G => ?_, hne, fun i e => ?_⟩
  · have hp : L.eval G p = iprop(emp) := lift_repr (fits_emp r)
    have hq : L.eval G q = iprop(L.eval G p ∗ L.eval G p) :=
      L.reduce (logicAlgebra El) G .sep fun _ => p
    have h : (iprop(emp ∗ emp) : IProp I B GF) ⊣⊢ iprop(emp) := sep_emp
    rw [hq, hp]
    exact Pred.ext fun w => ⟨h.2 w, h.1 w⟩
  · have owned : (tagAt r i (.inr p) : IProp I B GF).holds
        (World.tagPoint (U := Form Mask Expr Val S) r i (.inr p)) := tagAt_holds_point
    rw [e] at owned
    exact hne (Sum.inr.inj (eq_of_tagAt_holds_point owned).2).symm

/-! ## The handle of a wand -/

variable {State Obs : Type _} [Language Expr State Obs Val] [ProgramG (IProp I B GF) State Val]
  {s : I} [ProgramRank I B GF State Val s] [RankLe s (Rank.succ r)]
  (L : Level Mask Expr Val S B GF r) [Connectives L El]

/-- **The code of the wand from the claim `c` to `False`.** -/
def wandCode (c : Cl) : Encoded L :=
  (Encoded.call c).wand (Encoded.fact False)

/-- The meaning of the code of the wand: the claim at the knowledge, to `False`. -/
@[simp] theorem wandCode_pred (c : Cl) (G : Know) :
    (wandCode L c).pred G = iprop(G c -∗ False) :=
  rfl

/-- The reading of the code of the wand at every knowledge `G`: the claim at `G`, floored at
`Rank.succ r`, to `False`. -/
theorem eval_wandCode (c : Cl) (G : Know) :
    L.eval G (wandCode L c).form = iprop(floor (Rank.succ r) (G c) -∗ False) := by
  have hf : L.eval G (Encoded.fact (L := L) False).form = iprop(False) :=
    L.reduce (logicAlgebra El) G (.fact False) _
  have hw : L.eval G (wandCode L c).form = iprop(L.eval G (Encoded.call (L := L) c).form -∗
      L.eval G (Encoded.fact (L := L) False).form) :=
    L.reduce (logicAlgebra El) G .wand _
  rw [hw, hf]
  rfl

/-- **The reading of the code of the wand changes with the knowledge**: at the knowledge where
every claim is `False` it is `False -∗ False`, at the one where every claim is `True` it is
`True -∗ False`, and the logic is consistent. -/
theorem eval_wandCode_ne (c : Cl) :
    L.eval (fun _ => iprop(False)) (wandCode L c).form ≠
      L.eval (fun _ => iprop(True)) (wandCode L c).form := by
  rw [eval_wandCode, eval_wandCode, floor_of_fits (fits_false _), floor_of_fits (fits_true _)]
  intro e
  have h : ⊢ (iprop(False -∗ False) : IProp I B GF) := wand_intro emp_sep.1
  rw [e] at h
  exact Pred.consistency ((emp_sep.2.trans (sep_mono_right true_intro)).trans (wand_elim h))

/-- **Allocation owes the meaning of the child**: the invariant of the code of the wand is
allocated at a global knowledge `G` from `G c -∗ False`, its meaning at `G`
(`Encoded.inv_alloc`). -/
theorem wandCode_inv_alloc {G : Know} (hG : L.Global G) (c : Cl) {N : Name → Prop}
    (hN : NSet.Infinite N) {E : NSet (IName I)} :
    iprop(G c -∗ False) ⊢ fupd L.domain (L.claims.dec G) E E ((wandCode L c).handle N) :=
  (wandCode L c).inv_alloc hG hN

variable [Handles L]

/-- **The handle is stable in the knowledge**: the code of the handle of the code of the wand
reads as the same handle at every two knowledges (`Encoded.eval_inv`), although the code of the
wand does not (`eval_wandCode_ne`). -/
theorem eval_inv_wandCode (c : Cl) (N : Name → Prop) (G G' : Know) :
    L.eval G ((wandCode L c).inv N).form = L.eval G' ((wandCode L c).inv N).form := by
  rw [Encoded.eval_inv, Encoded.eval_inv]

end AnyLevel

/-! ## At the world -/

/-- **Equal readings, distinct tags, at the world**, at the rank `0`
(`equal_reading_distinct_tags`). -/
theorem level_equal_reading_distinct_tags :
    ∃ p q : F, (∀ G : Know, level.eval G p = level.eval G q) ∧ p ≠ q ∧
      ∀ i, (tagAt 0 i (.inr p) : Logic) ≠ tagAt 0 i (.inr q) :=
  equal_reading_distinct_tags level

end NoRewriteUnderHandle
end FormulaWorld
end NoStepIndex

end
