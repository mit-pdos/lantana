import NoStepIndex.Tower.HasRank
import NoStepIndex.Tower.Registry

/-! # The decoder of the tower

World satisfaction is parameterized by a decoder from labels to propositions
(`NoStepIndex/Inv/WSat.lean`). In the tower a label `⟨r, x⟩` of rank `r` is either a raw
predicate on the world below `r` (native storage,
`docs/ordinal-semantic-levels-for-higher-order-separation-logic.md`, §4) or an application label
in `U (Carrier B U r)` (`docs/positive-recursion-and-wp-inside-invariants.md`, §3), which may
carry raw predicates of rank `r` as lower-level semantic parameters. The decoder `dec D` reads a
native label as the lift of its predicate, and an application label `u` of rank `r` as `D r u`,
for an interpretation `D : (r : I) → U (Carrier B U r) → IProp I B U` of the application labels
supplied by the client (dependent on the rank, as the type of the labels is).

`Stratified D` asks that the interpretation of an application label of rank `r` fit at
`Rank.succ r`: it may observe the registries of rank up to `r` itself (in particular a decoder
defined by a fixed point that reads the tags of rank `r`), but none above. Then every decoded
label fits at the successor of its rank (`fits_dec`), which is what makes world satisfaction over
a cut fit at that cut (`NoStepIndex/Tower/Cut.lean`).

With no application labels (`U := fun _ => PEmpty`) every interpretation is stratified. -/

noncomputable section

namespace NoStepIndex
open Iris Iris.BI

universe u

section
variable {I : Type u} [Rank I] {B : Type u} [UCMRA B] {U : Type u → Type u}

/-- The decoder of the tower: a native label is the lift of its predicate; an application label
is interpreted by `D`. -/
def dec (D : (r : I) → U (Carrier B U r) → IProp I B U) : Label I B U → IProp I B U
  | ⟨r, .inl p⟩ => lift r p
  | ⟨r, .inr u⟩ => D r u

/-- An application label of rank `r` may observe the registries of rank up to `r` itself. -/
class Stratified (D : (r : I) → U (Carrier B U r) → IProp I B U) : Prop where
  /-- The interpretation of an application label of rank `r` fits at `Rank.succ r`. -/
  fits : ∀ r u, Fits (Rank.succ r) (D r u)

variable {D : (r : I) → U (Carrier B U r) → IProp I B U} {r : I} {P : IProp I B U}

/-- A native label decodes to the lift of its predicate. -/
@[simp] theorem dec_inl (p : Carrier B U r) : dec D ⟨r, .inl p⟩ = lift r p := rfl

/-- An application label decodes by `D`. -/
@[simp] theorem dec_inr (u : U (Carrier B U r)) : dec D ⟨r, .inr u⟩ = D r u := rfl

/-- Every decoded label fits at the successor of its rank. -/
theorem fits_dec [Stratified D] (c : Label I B U) : Fits (Rank.succ c.1) (dec D c) := by
  obtain ⟨r, p | u⟩ := c
  · exact (fits_lift r p).mono (Rank.le_succ r)
  · exact Stratified.fits r u

/-- Native storage: the label of the representative of a proposition that fits at `r` decodes
to the proposition itself. -/
theorem dec_native (hP : Fits r P) : dec D ⟨r, .inl (repr r P)⟩ = P := lift_repr hP

/-- With no application labels, every interpretation is stratified. -/
instance stratified_pEmpty
    (D : (r : I) → PEmpty.{u + 1} → IProp I B fun _ => PEmpty.{u + 1}) :
    Stratified (U := fun _ => PEmpty.{u + 1}) D :=
  ⟨fun _ u => u.elim⟩

end

end NoStepIndex

end
