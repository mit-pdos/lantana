module

public import NoStepIndex.ProgramLogic.Formula.Import
public import NoStepIndex.Model.InvTower.Invariants

/-! # The masks above, and exact masks

The mask map above (`MaskMap.above`) reads every code with all the names of the ranks from
`Rank.succ r` to `r'`, among them every namespace of the rank `r'` (`nspace_subset_mask`), so no
code is read inside a mask that leaves out an inhabited namespace of the rank `r'`
(`not_mask_subset_diff`): a call of a claim whose mask must lie there is made after the invariant is
closed. The mask map whose codes are sets of names, each read as its part below `Rank.succ r`
(`project`), reads every mask of its domain exactly (`project_mask`); read in the same way at a
higher rank it reads every code as a larger set (`project_above`), so installed with the calls at
both levels it serves the import at a level made by `Level.above` all the same (`project_import`).
See `docs/two-foundations.md` §5.

Main statements: `not_mask_subset_diff`, `project_mask`, `project_above`. -/

@[expose] public section

namespace NoStepIndex
namespace Formula.ExactMasks
open Iris Iris.BI ORA Iris.ProgramLogic Iris.ProgramLogic.Language

universe u m
variable {I : Type u} [Rank I] {r r' : I}

section Above
variable {M : Type m} (masks : MaskMap r M) (hr : r < r')

/-- Every mask code is read above with every namespace of the rank `r'`. -/
theorem nspace_subset_mask (E : M) (N : Name → Prop) :
    NSet.Subset (nspace r' N) ((masks.above (Std.le_of_lt hr)).read E) :=
  fun a ha => Or.inr (nspace_subset_diff_below (Rank.succ_le_iff.2 hr) (Rank.lt_succ r') a ha)

/-- No mask code is read above inside a mask without an inhabited namespace of the rank `r'`. -/
theorem not_mask_subset_diff (E : M) (E' : NSet (IName I)) {N : Name → Prop} (hN : ∃ i, N i) :
    ¬NSet.Subset ((masks.above (Std.le_of_lt hr)).read E) (NSet.diff E' (nspace r' N)) := fun sub =>
  have ⟨i, hi⟩ := hN
  have h : nspace r' N (r', i) := ⟨rfl, hi⟩
  (sub _ (nspace_subset_mask masks hr E N _ h)).2 h

end Above

section Exact

/-- The mask map of the rank `r` whose codes are the sets of names, each read as its part below
`Rank.succ r`. It is no lifted map (`MaskMap.lift`), which reads a code at a higher rank as the
lower rank reads it: at each rank it reads a code as its part below that rank, so one type of
codes names the masks of every rank. -/
abbrev project (r : I) : MaskMap r (NSet (IName I)) :=
  ⟨fun E a => E a ∧ below (Rank.succ r) a, fun _ _ ha => ha.2⟩

/-- Every mask of the domain is read exactly. -/
theorem project_mask {E : NSet (IName I)} (h : NSet.Subset E (below (Rank.succ r))) :
    (project r).read E = E :=
  NSet.ext fun a => ⟨And.left, fun ha => ⟨ha, h a ha⟩⟩

/-- Read in the same way at a rank above, every code reads as a larger set. -/
theorem project_above (hr : r ≤ r') : (project r).Le (project r') := fun _ a ha =>
  ⟨ha.1, below_mono (Rank.succ_le_succ_iff.2 hr) a ha.2⟩

variable {Expr Val : Type u} {S A : Signature.{u}} {B : Type u} [UCMRA B]
  {GF : Type u → Type u} [∀ X, UCMRA (GF X)] [InvIn GF (Form S A)]
  {State Obs : Type _} [Language Expr State Obs Val] [ProgramG (IProp I B GF) State Val]
  {J J' : CallSpec (IProp I B GF) (IName I) Expr Val}

/-- With the exact masks installed with the calls at the level above what `T` knows
(`Theory.above`), a plain weakest precondition at what is known below gives the known promoted
claim above. -/
theorem project_import {L : Level S A B GF r} (T : Theory L) [T.PreservesFits]
    (algs : (i : S.Slot) → Algebra S A B GF r' (S.part i)) (hr : r < r')
    (T' : Theory (T.above algs)) [FragmentIn (calls (NSet (IName I)) Expr Val) A]
    [Calls T' (project r') J'] (hJ : J ≤ J') (E : NSet (IName I)) (e : Expr) (p : Val → Code L) :
    pwp L.domain (L.dec T.known) J ⊥ ((project r).read E) e (fun w => (p w).pred T.known) ⊢
      T'.known (L.promoteCall T.known r' (Code.callClaim E e p)) :=
  (T.above_above algs hr).import_plain T' (project_above (Std.le_of_lt hr)) hJ E e p

end Exact

end Formula.ExactMasks
end NoStepIndex

end
