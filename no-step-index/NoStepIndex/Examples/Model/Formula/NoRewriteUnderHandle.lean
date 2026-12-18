module

public import NoStepIndex.Model.Formula.Invariants
public import NoStepIndex.Model.Formula.Connectives

/-! # No rewriting under an operation that observes a formula

The witness of a limit of `docs/two-foundations.md` §5, at every level where the connectives are
installed: a formula is more than its reading. Two formulas that read alike at every knowledge,
the native leaf of `emp` and its separating conjunction with itself, have distinct registry tags
in every cell of their rank (`equal_reading_distinct_tags`), so they are not interchangeable under
an operation
that observes the formulas of its children, as the handles do. The code of a handle reads as the
same handle at every knowledge (`eval_inv_wandCode`), while the code under it, a wand from the ask
of a claim, does not, and allocation owes the meaning of the child (`wandCode_handle_alloc`).
Rewriting a goal by the meaning of a code is sound; replacing a child under such an operation
needs a theorem of its own. The result is about registry tags: it does not say that the handles of
two such formulas differ in every namespace.

Main statements: `equal_reading_distinct_tags`, `eval_inv_wandCode`, `wandCode_handle_alloc`. -/

@[expose] public section

namespace NoStepIndex
namespace Formula.NoRewriteUnderHandle
open Iris Iris.BI ORA

universe u v

section AnyLevel
variable {I : Type u} [Rank I] {S A : Signature.{max u v}} {B : Type v} [UCMRA B]
  {GF : Type (max u v) → Type (max u v)} [∀ X, UCMRA (GF X)] [InvIn GF (Form S A)] {r : I}
  {TyCode : Type (max u v)} {El : Type (max u v) → TyCode → Type (max u v)}

open Formula.Notation

/-! ## Equal readings, distinct tags -/

/-- Equal readings, distinct tags: the native leaf `x` of `emp` and the separating conjunction of
`x` with itself read alike at every knowledge, and their registry tags differ in every cell of the
rank `r`, whatever its name. -/
theorem equal_reading_distinct_tags (L : Level S A B GF r) [Connectives L El] :
    ∃ x y : Fm, (∀ G : Know, L.eval G x = L.eval G y) ∧ x ≠ y ∧
      ∀ i, (tagAt r i x : IProp I B GF) ≠ tagAt r i y := by
  let x : Fm := .native (repr r iprop(emp))
  let y : Fm := Form.put (F := connectives El) .sep fun _ => x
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
def wandCode (c : Cl) : Code L :=
  (Code.ofClaim c).wand (Code.pure False)

omit [InvIn GF (Form S A)] in
theorem eval_wandCode (c : Cl) (G : Know) :
    L.eval G (wandCode L c).form = iprop(G c -∗ False) :=
  (wandCode L c).read G

omit [InvIn GF (Form S A)] in
/-- The reading of the code of the wand changes with the knowledge: `False -∗ False` at the
knowledge where every claim is `False`, `True -∗ False` where every claim is `True`. -/
theorem eval_wandCode_ne (c : Cl) :
    L.eval (fun _ => iprop(False)) (wandCode L c).form ≠
      L.eval (fun _ => iprop(True)) (wandCode L c).form := by
  rw [eval_wandCode, eval_wandCode]
  intro e
  have h : ⊢ (iprop(False -∗ False) : IProp I B GF) := wand_intro emp_sep.1
  rw [e] at h
  exact Pred.consistency ((emp_sep.2.trans (sep_mono_right true_intro)).trans (wand_elim h))

/-- Allocation owes the meaning of the child: the invariant of the code of the wand is allocated
at `G` from `G c -∗ False` (`Code.handle_alloc`). -/
theorem wandCode_handle_alloc (G : Know) (c : Cl) {N : NSet Name} (hN : PredInfinite (· ∈ N))
    {E : NSet Name} :
    iprop(G c -∗ False) ⊢ fupd L.domain (L.dec G) E E ((wandCode L c).handle N) :=
  (wandCode L c).handle_alloc G hN

variable [FragmentIn handles.{max u v} S] [Handles L]

/-- The handle is stable in the knowledge: the code of the handle of the wand reads as the same
handle at every two knowledges (`Code.inv`). -/
theorem eval_inv_wandCode (c : Cl) (N : NSet Name) (G G' : Know) :
    L.eval G ((wandCode L c).inv N).form = L.eval G' ((wandCode L c).inv N).form :=
  (((wandCode L c).inv N).read G).trans (((wandCode L c).inv N).read G').symm

end AnyLevel

end Formula.NoRewriteUnderHandle
end NoStepIndex

end
