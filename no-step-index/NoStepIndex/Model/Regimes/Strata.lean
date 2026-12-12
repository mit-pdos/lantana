import NoStepIndex.Model.Knowledge.Cut
import NoStepIndex.Model.Regimes.Monotone

/-! # Stratified knowledge

Knowledge for a validity in which a lower stratum does not mention a higher one. For a
triangular validity `tri V₁ V₂ (y₁, y₂) = (V₁ y₁, V₂ y₁ y₂)` the knowledge of the first
component is closed first and the second is taken at it: the pair is consistent
(`tri_consistent`) and contains the greatest robust knowledge of the product (`known_tri_fst`,
`known_tri_snd_le`), strictly in general (`exists_known_tri_snd_ne`); with the generated
classes the two are not comparable (`exists_known_generated_tri_snd_not_le`,
`exists_known_generated_tri_snd_not_ge`). Along a well-founded order this is `knownStrat`
(`knownStrat_eq`, `knownStrat_consistent`, `knownStrat_generated_consistent`); if no stratum
mentions itself it is the unique solution of the recursion on the rank
(`knownStrat_eq_of_const`, `eq_knownStrat_of_const`). With a cut at every rank it is
`knownStratAt` (`knownStratAt_eq`, `knownStratAt_consistent`, `knownStratAt_le`). -/

namespace NoStepIndex
namespace Lattice

/-! ## Strata -/

section Triangular
variable {L M : Type _} [CompleteLattice L] [CompleteLattice M]
variable {A₁ : L → Prop} {A₂ : M → Prop} {V₁ : L → L} {V₂ : L → M → M}

/-- A triangular validity on a product: the first component does not mention the second. -/
def tri (V₁ : L → L) (V₂ : L → M → M) (p : L × M) : L × M := (V₁ p.1, V₂ p.1 p.2)

/-- Admissibility on a product, componentwise. -/
def prodAdm (A₁ : L → Prop) (A₂ : M → Prop) (p : L × M) : Prop := A₁ p.1 ∧ A₂ p.2

/-- The first component of what is known for a triangular validity is what is known for the
first component alone. -/
theorem known_tri_fst (h₂ : A₂ ⊤) :
    (known (prodAdm A₁ A₂) (tri V₁ V₂)).1 = known A₁ V₁ :=
  le_antisymm
    (Robust.le_known fun y hy hxy =>
      (robust_known (A := prodAdm A₁ A₂) (V := tri V₁ V₂) (y, ⊤) ⟨hy, h₂⟩
        (prod_le_iff.2 ⟨hxy, le_top _⟩)).1)
    (Robust.le_known (A := prodAdm A₁ A₂) (V := tri V₁ V₂) (x := (known A₁ V₁, ⊥))
      fun y hy hxy => prod_le_iff.2 ⟨robust_known y.1 hy.1 hxy.1, bot_le _⟩).1

/-- The second component of what is known for a triangular validity is known at the knowledge
of the first component: the stratified knowledge contains the flat one. -/
theorem known_tri_snd_le (h₁ : A₁ (known A₁ V₁)) :
    (known (prodAdm A₁ A₂) (tri V₁ V₂)).2 ≤ known A₂ (V₂ (known A₁ V₁)) :=
  Robust.le_known fun y hy hxy =>
    (robust_known (A := prodAdm A₁ A₂) (V := tri V₁ V₂) (known A₁ V₁, y) ⟨h₁, hy⟩
      (prod_le_iff.2 ⟨(Robust.le_known fun y' hy' hxy' =>
          (robust_known (A := prodAdm A₁ A₂) (V := tri V₁ V₂) (y', y) ⟨hy', hy⟩
            (prod_le_iff.2 ⟨hxy', hxy⟩)).1), hxy⟩)).2

/-- The stratified knowledge is consistent for the triangular validity. -/
theorem tri_consistent (h₁ : A₁ (known A₁ V₁)) (h₂ : A₂ (known A₂ (V₂ (known A₁ V₁)))) :
    Consistent (tri V₁ V₂) (known A₁ V₁, known A₂ (V₂ (known A₁ V₁))) :=
  ⟨known_consistent h₁, known_consistent h₂⟩

/-- The stratified knowledge can be strictly above the flat one: on `Prop × Prop` with the first
component never valid and the second valid when the first is not known, the flat knowledge has
the second component `False` (some knowledge above knows the first) and the stratified one has
`True`. -/
theorem exists_known_tri_snd_ne :
    ∃ (V₁ : Prop → Prop) (V₂ : Prop → Prop → Prop),
      (known (prodAdm (fun _ => True) fun _ => True) (tri V₁ V₂)).2 ≠
        known (fun _ => True) (V₂ (known (fun _ => True) V₁)) := by
  refine ⟨fun _ => False, fun y₁ _ => ¬y₁, fun h => ?_⟩
  have h₁ : known (fun _ : Prop => True) (fun _ => False) = False := known_const False
  have h₂ : known (fun _ : Prop => True) (fun _ : Prop => ¬False) = (¬False) := known_const _
  rw [h₁, h₂] at h
  have hk := (robust_known (A := prodAdm (fun _ : Prop => True) fun _ : Prop => True)
    (V := tri (fun _ : Prop => False) fun y₁ _ => ¬y₁) (True, True) ⟨trivial, trivial⟩
    (prod_le_iff.2 ⟨fun _ => trivial, fun _ => trivial⟩)).2
  exact hk (h ▸ not_false) trivial

/-- With the generated knowledges the comparison `known_tri_snd_le` fails: what is known for the
product is found through approximations of the first component, where the stratified knowledge
sees the first component only as it is in the end, and the product may know more. Both are
consistent. On `Prop × (Bool → Prop)` let `V₁` be `False` and let `V₂ y₁ z` hold of `true` when
`y₁` holds or `false` is not in `z`. The knowledges that the product generates are `(True, ⊤)`
and `(False, {true})`, so `true` is known in the second component. Stratified, the first
component is `False` and `V₂ False ⊤` is empty. -/
theorem exists_known_generated_tri_snd_not_le :
    ∃ (V₁ : Prop → Prop) (V₂ : Prop → (Bool → Prop) → Bool → Prop),
      ¬(known (Generated (tri V₁ V₂)) (tri V₁ V₂)).2 ≤
        known (Generated (V₂ (known (Generated V₁) V₁))) (V₂ (known (Generated V₁) V₁)) := by
  refine ⟨fun _ => False, fun y₁ z b => b = true ∧ (y₁ ∨ ¬z false), fun h => ?_⟩
  have hflat := (generated_known
    (V := tri (fun _ : Prop => False) fun y₁ (z : Bool → Prop) b => b = true ∧ (y₁ ∨ ¬z false))).mem
    (A := fun p => p.2 true ∧ (p.2 false → p.1))
    (fun s hs => ⟨set_sInf_iff.2 fun _ ⟨p, hp, e⟩ => e ▸ (hs p hp).1,
      fun hf _ ⟨p, hp, e⟩ => e ▸ (hs p hp).2 (set_sInf_iff.1 hf p.2 ⟨p, hp, rfl⟩)⟩)
    (fun y hy => ⟨⟨rfl, (Classical.em (y.2 false)).imp hy.2 id⟩,
      fun hf => Bool.noConfusion hf.1⟩)
  have h₁ : ¬known (Generated fun _ : Prop => False) (fun _ => False) :=
    known_generated_consistent (V := fun _ : Prop => False)
  have htop : Generated (fun (z : Bool → Prop) b => b = true ∧
      (known (Generated fun _ : Prop => False) (fun _ => False) ∨ ¬z false)) ⊤ :=
    .sInf (s := fun _ => False) fun _ h => h.elim
  exact (htop.known_le_apply true (h true hflat.1)).2.elim h₁
    fun hn => hn (set_top_iff.2 trivial)

/-- With the generated knowledges the stratified knowledge may also know more than the product
(the example of `exists_known_tri_snd_ne`): the two are not comparable in general. -/
theorem exists_known_generated_tri_snd_not_ge :
    ∃ (V₁ : Prop → Prop) (V₂ : Prop → Prop → Prop),
      ¬known (Generated (V₂ (known (Generated V₁) V₁))) (V₂ (known (Generated V₁) V₁)) ≤
        (known (Generated (tri V₁ V₂)) (tri V₁ V₂)).2 := by
  refine ⟨fun _ => False, fun y₁ _ => ¬y₁, fun h => ?_⟩
  have h₁ : ¬known (Generated fun _ : Prop => False) (fun _ => False) :=
    known_generated_consistent (V := fun _ : Prop => False)
  have h₂ : known
      (Generated fun _ : Prop => ¬known (Generated fun _ : Prop => False) (fun _ => False))
      (fun _ : Prop => ¬known (Generated fun _ : Prop => False) (fun _ => False)) :=
    le_known (z := True) (fun _ _ _ => h₁) trivial
  have htop : Generated (tri (fun _ : Prop => False) fun y₁ (_ : Prop) => ¬y₁) ⊤ :=
    .sInf (s := fun _ => False) fun _ h => h.elim
  exact htop.known_le_apply.2 (h h₂) fun _ ⟨_, hf, _⟩ => hf.elim

end Triangular

section Stratified
variable {I : Type _} {lt : I → I → Prop} {C : I → Type _} [∀ r, CompleteLattice (C r)]

/-- The *stratified knowledge* along a well-founded order: at each rank `r`, what is known for
the validity of rank `r` taken at the stratified knowledge of the ranks below `r`. A rank
mentions the ranks below it exactly and itself robustly. -/
noncomputable def knownStrat (hwf : WellFounded lt)
    (A : ∀ r, (∀ s, lt s r → C s) → C r → Prop)
    (V : ∀ r, (∀ s, lt s r → C s) → C r → C r) : ∀ r, C r :=
  hwf.fix fun r below => known (A r below) (V r below)

variable {hwf : WellFounded lt} {A : ∀ r, (∀ s, lt s r → C s) → C r → Prop}
  {V : ∀ r, (∀ s, lt s r → C s) → C r → C r}

/-- The stratified knowledge of rank `r` is what is known at the stratified knowledge below
`r`. -/
theorem knownStrat_eq (r : I) :
    knownStrat hwf A V r =
      known (A r fun s _ => knownStrat hwf A V s) (V r fun s _ => knownStrat hwf A V s) :=
  hwf.fix_eq _ r

/-- The stratified knowledge is consistent at every rank at which it is admissible. -/
theorem knownStrat_consistent (r : I)
    (h : A r (fun s _ => knownStrat hwf A V s) (knownStrat hwf A V r)) :
    knownStrat hwf A V r ≤ V r (fun s _ => knownStrat hwf A V s) (knownStrat hwf A V r) := by
  have e := knownStrat_eq (hwf := hwf) (A := A) (V := V) r
  rw [e] at h ⊢
  exact known_consistent h

/-- With the generated knowledges at every rank, the stratified knowledge is consistent at every
rank, with no hypothesis. -/
theorem knownStrat_generated_consistent (r : I) :
    knownStrat hwf (fun r below => Generated (V r below)) V r ≤
      V r (fun s _ => knownStrat hwf (fun r below => Generated (V r below)) V s)
        (knownStrat hwf (fun r below => Generated (V r below)) V r) :=
  knownStrat_consistent r (by rw [knownStrat_eq]; exact generated_known)

/-- If no rank mentions itself, the stratified knowledge solves the recursion on the rank. -/
theorem knownStrat_eq_of_const {V₀ : ∀ r, (∀ s, lt s r → C s) → C r} (r : I) :
    knownStrat hwf (fun _ _ _ => True) (fun r below _ => V₀ r below) r =
      V₀ r fun s _ => knownStrat hwf (fun _ _ _ => True) (fun r below _ => V₀ r below) s := by
  rw [knownStrat_eq, known_const]

/-- If no rank mentions itself, the stratified knowledge is the only solution of the recursion
on the rank. -/
theorem eq_knownStrat_of_const {V₀ : ∀ r, (∀ s, lt s r → C s) → C r} {K : ∀ r, C r}
    (h : ∀ r, K r = V₀ r fun s _ => K s) (r : I) :
    K r = knownStrat hwf (fun _ _ _ => True) (fun r below _ => V₀ r below) r := by
  induction r using hwf.induction with
  | _ r ih =>
    rw [h r, knownStrat_eq_of_const]
    exact congrArg (V₀ r) (funext fun s => funext fun hs => ih s hs)

end Stratified

end Lattice
end NoStepIndex

namespace NoStepIndex
namespace Lattice

section Strata
variable {I : Type _} {lt : I → I → Prop} {C : I → Type _} [∀ r, CompleteLattice (C r)]

/-- The stratified knowledge with a cut at every rank: at each rank `r`, what is known for the
validity of rank `r` in the world closed at the cut of rank `r`, both taken at the stratified
knowledge of the ranks below `r`. -/
noncomputable def knownStratAt (hwf : WellFounded lt) (u : ∀ r, (∀ s, lt s r → C s) → C r)
    (V : ∀ r, (∀ s, lt s r → C s) → C r → C r) : ∀ r, C r :=
  knownStrat hwf (fun r below => Generated (cutAt (u r below) (V r below)))
    (fun r below => cutAt (u r below) (V r below))

variable {hwf : WellFounded lt} {u : ∀ r, (∀ s, lt s r → C s) → C r}
  {V : ∀ r, (∀ s, lt s r → C s) → C r → C r}

theorem knownStratAt_eq (r : I) :
    knownStratAt hwf u V r =
      knownAt (u r fun s _ => knownStratAt hwf u V s) (V r fun s _ => knownStratAt hwf u V s) :=
  knownStrat_eq r

/-- The stratified knowledge is consistent at every rank, for any validities and any cuts. -/
theorem knownStratAt_consistent (r : I) :
    knownStratAt hwf u V r ≤
      V r (fun s _ => knownStratAt hwf u V s) (knownStratAt hwf u V r) := by
  have e := knownStratAt_eq (hwf := hwf) (u := u) (V := V) r
  have h : Consistent (V r fun s _ => knownStratAt hwf u V s)
      (knownAt (u r fun s _ => knownStratAt hwf u V s) (V r fun s _ => knownStratAt hwf u V s)) :=
    knownAt_consistent
  rw [← e] at h
  exact h

/-- It is below its cut at every rank. -/
theorem knownStratAt_le (r : I) :
    knownStratAt hwf u V r ≤ u r fun s _ => knownStratAt hwf u V s := by
  rw [knownStratAt_eq]; exact knownAt_le

end Strata

end Lattice
end NoStepIndex
