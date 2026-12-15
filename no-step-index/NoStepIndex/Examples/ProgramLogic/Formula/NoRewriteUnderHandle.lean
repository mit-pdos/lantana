module

public import NoStepIndex.ProgramLogic.Formula.Invariants
public import NoStepIndex.ProgramLogic.Formula.Logic

/-! # No rewriting under an operation that observes a formula

The witness of a limit of `docs/two-foundations.md` §5, at every level where the connectives are
installed: a formula is more than its reading. Two formulas that read alike at every knowledge,
the native leaf of `emp` and its separating conjunction with itself, have distinct registry tags
at every name (`equal_reading_distinct_tags`), so they are not interchangeable under an operation
that observes the formulas of its children, as the handles do. The code of a handle reads as the
same handle at every knowledge (`eval_inv_wandCode`), while the code under it does not, and
allocation owes the meaning of the child (`wandCode_inv_alloc`). Rewriting a goal by the meaning
of a code is sound; replacing a child under such an operation needs a theorem of its own. The
result is about registry tags: it does not say that every handle distinguishes every two names.

Main statements: `equal_reading_distinct_tags`, `eval_inv_wandCode`, `wandCode_inv_alloc`. -/

@[expose] public noncomputable section

noncomputable section

namespace NoStepIndex
namespace Formula.NoRewriteUnderHandle
open Iris Iris.BI ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language

universe u v l

section AnyLevel
variable {I : Type u} [Rank I] {Mask : Type u} {Expr Val : Type l} {S : Signature.{max u v l}}
  {B : Type (max v l)} [UCMRA B] {GF : Type (max u v l) → Type (max u v l)}
  [∀ X, UCMRA (GF X)] [InvIn GF (Form Mask Expr Val S)] {r : I}
  {Code : Type (max u v l)} {El : Type (max u v l) → Code → Type (max u v l)}

open Formula.Notation

/-! ## Equal readings, distinct tags -/

/-- Equal readings, distinct tags: the native leaf `p` of `emp` and the separating conjunction of
`p` with itself read alike at every knowledge, and their registry tags differ at every name. -/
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

variable (L : Level Mask Expr Val S B GF r) [Connectives L El]

/-- The code of the wand from the claim `c` to `False`. -/
def wandCode (c : Cl) : Encoded L :=
  (Encoded.call c).wand (Encoded.fact False)

omit [InvIn GF (Form Mask Expr Val S)] in
theorem eval_wandCode (c : Cl) (G : Know) :
    L.eval G (wandCode L c).form = iprop(G c -∗ False) :=
  (wandCode L c).read G

omit [InvIn GF (Form Mask Expr Val S)] in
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
at `G` from `G c -∗ False` (`Encoded.inv_alloc`). -/
theorem wandCode_inv_alloc (G : Know) (c : Cl) {N : Name → Prop} (hN : NSet.Infinite N)
    {E : NSet (IName I)} :
    iprop(G c -∗ False) ⊢ fupd L.domain (L.claims.dec G) E E ((wandCode L c).handle N) :=
  (wandCode L c).inv_alloc G hN

variable [Handles L]

/-- The handle is stable in the knowledge: the code of the handle of the wand reads as the same
handle at every two knowledges (`Encoded.inv_pred`). -/
theorem eval_inv_wandCode (c : Cl) (N : Name → Prop) (G G' : Know) :
    L.eval G ((wandCode L c).inv N).form = L.eval G' ((wandCode L c).inv N).form :=
  (((wandCode L c).inv N).read G).trans (((wandCode L c).inv N).read G').symm

end AnyLevel

end Formula.NoRewriteUnderHandle
end NoStepIndex

end

end
