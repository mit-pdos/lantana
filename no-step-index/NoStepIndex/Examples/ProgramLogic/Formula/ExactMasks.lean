module

public import NoStepIndex.ProgramLogic.Formula.Import

/-! # The masks of a level above, and a level with exact masks

The level made by `Level.above` reads every mask code with all the names of the ranks from
`Rank.succ r` to `r'` (`nspace_subset_mask`), so no code is read inside a mask that leaves out an
inhabited namespace of the rank `r'` (`not_mask_subset_diff`): a call of a claim whose mask must
lie there is made after the invariant is closed. A level whose mask codes are sets of names, each
read as its part below `Rank.succ r` (`project`), reads every mask of its domain exactly
(`project_mask`), and the level made from it by `Level.above`, read in the same way, is above it
all the same (`project_above`). See `docs/two-foundations.md` §5.

Main statements: `not_mask_subset_diff`, `project_mask`, `project_above` -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Formula.ExactMasks
open Iris Iris.BI ORA Iris.ProgramLogic Iris.ProgramLogic.Language

universe u v l
variable {I : Type u} [Rank I] {Expr Val : Type l} {S : Signature.{max u v l}}
  {B : Type (max v l)} [UCMRA B] {GF : Type (max u v l) → Type (max u v l)}
  [∀ X, UCMRA (GF X)] {r r' : I} {State Obs : Type _} [Language Expr State Obs Val]
  [ProgramG (IProp I B GF) State Val] {k : I} [ProgramRank I B GF State Val k]
  [RankLe k (Rank.succ r)] {J : CallSpec (IProp I B GF) (IName I) Expr Val}
  [J.FitsAt (Rank.succ r)]

section Above
variable {Mask : Type u} [InvIn GF (Form Mask Expr Val S)] (L : Level Mask Expr Val S B GF r)
  (H : (i : S.Slot) → Algebra Mask Expr Val S B GF r' (S.part i)) (hr : r < r')

/-- Every mask code is read above with every namespace of the rank `r'`. -/
theorem nspace_subset_mask (E : Mask) (N : Name → Prop) :
    NSet.Subset (nspace r' N) ((L.above J H hr).mask E) :=
  fun a ha => Or.inr (nspace_subset_diff_below (Rank.succ_le_iff.2 hr) (Rank.lt_succ r') a ha)

/-- No mask code is read above inside a mask without an inhabited namespace of the rank `r'`. -/
theorem not_mask_subset_diff (E : Mask) (F : NSet (IName I)) {N : Name → Prop} (hN : ∃ i, N i) :
    ¬NSet.Subset ((L.above J H hr).mask E) (NSet.diff F (nspace r' N)) := fun sub =>
  have ⟨i, hi⟩ := hN
  have h : nspace r' N (r', i) := ⟨rfl, hi⟩
  (sub _ (nspace_subset_mask L H hr E N _ h)).2 h

end Above

section Exact

/-- The level `L` whose mask codes are sets of names, each read as its part below
`Rank.succ r`. -/
abbrev project (L : Level (NSet (IName I)) Expr Val S B GF r) :
    Level (NSet (IName I)) Expr Val S B GF r :=
  { L with
    mask := fun E a => E a ∧ below (Rank.succ r) a
    mask_subset := fun _ _ ha => ha.2 }

/-- Every mask of the domain is read exactly. -/
theorem project_mask (L : Level (NSet (IName I)) Expr Val S B GF r) {E : NSet (IName I)}
    (h : NSet.Subset E L.domain) : (project L).mask E = E :=
  NSet.ext fun a => ⟨And.left, fun ha => ⟨ha, h a ha⟩⟩

/-- The level made from it by `Level.above`, read in the same way, is above it. -/
theorem project_above [InvIn GF (Form (NSet (IName I)) Expr Val S)]
    (L : Level (NSet (IName I)) Expr Val S B GF r)
    (H : (i : S.Slot) → Algebra (NSet (IName I)) Expr Val S B GF r' (S.part i)) (hr : r < r') :
    (project L).Above J (project ((project L).above J H hr)) where
  lt := hr
  rest := ((project L).above_above J H hr).rest
  mask _ a ha := ⟨ha.1, below_mono (Rank.succ_le_succ_iff.2 (Std.le_of_lt hr)) a ha.2⟩

end Exact

end Formula.ExactMasks
end NoStepIndex

end
