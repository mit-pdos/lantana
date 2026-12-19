module

public import NoStepIndex.Model.Formula.Invariants
public import NoStepIndex.Model.Formula.Connectives

/-! # No rewriting under an operation that observes a formula

A formula is more than its reading: the native leaf of `emp` and its separating conjunction with
itself read alike at every knowledge but have distinct tags at every name
(`equal_reading_distinct_tags`), so under an operation that observes the formulas of its children,
as a handle does, one does not replace the other. And the handle of the code of a wand reads alike
at every knowledge while the wand does not (`eval_inv_wandCode`, `eval_wandCode_ne`). See
`docs/two-foundations.md` §5. -/

@[expose] public section

namespace NoStepIndex
namespace Limits.Model.NoRewriteUnderHandle
open NoStepIndex.Formula
open Iris Iris.BI ORA

universe u v

section AnyLevel
variable {I : Type u} [Rank I] {S A : Signature.{max u v}} {B : Type v} [UCMRA B]
  {GF : Type (max u v) → Type (max u v)} [∀ X, UCMRA (GF X)] [InvIn GF (Form S A)] {r : I}
  {TyCode : Type (max u v)} {El : Type (max u v) → TyCode → Type (max u v)}

/-! ## Equal readings, distinct tags -/

theorem equal_reading_distinct_tags (L : Level S A B GF r) [Connectives L El] :
    ∃ x y : L.Fm, (∀ G : L.Know, L.eval G x = L.eval G y) ∧ x ≠ y ∧
      ∀ i, (tagAt r i x : IProp I B GF) ≠ tagAt r i y := by
  let x : L.Fm := .native (repr r iprop(emp))
  let y : L.Fm := Form.put (F := connectives El) .sep fun _ => x
  have hne : x ≠ y := Form.native_ne_put _ _ _
  refine ⟨x, y, fun G => ?_, hne, fun i e => ?_⟩
  · have hx : L.eval G x = iprop(emp) := lift_repr (fits_emp r)
    have hy : L.eval G y = iprop(L.eval G x ∗ L.eval G x) :=
      L.reduce (connectivesAlgebra El) G .sep fun _ => x
    have h : (iprop(emp ∗ emp) : IProp I B GF) ⊣⊢ iprop(emp) := sep_emp
    rw [hy, hx]
    exact Pred.ext fun w => ⟨h.2 w, h.1 w⟩
  · have owned : (tagAt r i x : IProp I B GF).holds
        (World.tagPoint (U := Form S A) r i x) := tagAt_holds_point
    rw [e] at owned
    exact hne (eq_of_tagAt_holds_point owned).2.symm

/-! ## The handle of a wand -/

variable (L : Level S A B GF r) [Connectives L El]

/-- The code of the wand from the ask of the claim `c` to `False`. -/
def wandCode (c : L.Claim) : Code L :=
  (Code.ofClaim c).wand (Code.pure False)

omit [InvIn GF (Form S A)] in
theorem eval_wandCode (c : L.Claim) (G : L.Know) :
    L.eval G (wandCode L c).form = iprop(G c -∗ False) :=
  (wandCode L c).read G

omit [InvIn GF (Form S A)] in
theorem eval_wandCode_ne (c : L.Claim) :
    L.eval (fun _ => iprop(False)) (wandCode L c).form ≠
      L.eval (fun _ => iprop(True)) (wandCode L c).form := by
  rw [eval_wandCode, eval_wandCode]
  intro e
  have h : ⊢ (iprop(False -∗ False) : IProp I B GF) := wand_intro emp_sep.1
  rw [e] at h
  exact Pred.consistency ((emp_sep.2.trans (sep_mono_right true_intro)).trans (wand_elim h))

theorem wandCode_handle_alloc (G : L.Know) (c : L.Claim) (N : NSet Name) [InfiniteNames N]
    {E : NSet Name} :
    iprop(G c -∗ False) ⊢ L.fupdAt G E E ((wandCode L c).handle N) :=
  (wandCode L c).handle_alloc G N

variable [FragmentIn handles.{max u v} S] [Handles L]

theorem eval_inv_wandCode (c : L.Claim) (N : NSet Name) (G G' : L.Know) :
    L.eval G ((wandCode L c).inv N).form = L.eval G' ((wandCode L c).inv N).form :=
  (((wandCode L c).inv N).read G).trans (((wandCode L c).inv N).read G').symm

end AnyLevel

end Limits.Model.NoRewriteUnderHandle
end NoStepIndex

end
