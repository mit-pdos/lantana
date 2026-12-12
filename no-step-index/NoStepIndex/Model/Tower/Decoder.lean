import NoStepIndex.Model.Tower.HasRank
import NoStepIndex.Model.Tower.Registry

/-! # The decoder of the tower

World satisfaction is parameterized by a decoder from labels to propositions
(`NoStepIndex/Model/Inv/WSat.lean`). In the tower a label `⟨r, x⟩` of rank `r` is either a raw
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
a cut fit at that cut (`NoStepIndex/Model/Tower/Cut.lean`).

With no application labels (`U := fun _ => PEmpty`) every interpretation is stratified
(`stratified_pEmpty`); `NoLabels` is that signature, and `noLabelDec` its decoder, for closed
programs whose invariants are all native. -/

noncomputable section

namespace NoStepIndex
open Iris Iris.BI

universe u v

section
variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {U : Type (max u v) → Type (max u v)}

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

/-! ## Decoding at one rank, relative to a candidate interpretation

A recursive block of application labels (`NoStepIndex/Model/Labels/Block.lean`) defines the
interpretation of the labels of rank `r` by an operator on candidate interpretations `X`; the
operator may decode a label of rank `r` relative to `X` (`decAt r X`), which is `dec D` once
`X := D r` (`dec_eq_decAt`). -/

/-- The decoding of a label of rank `r`, with the application labels of rank `r` read by the
candidate interpretation `X`. -/
def decAt (r : I) (X : U (Carrier B U r) → IProp I B U) : LabelAt B U r → IProp I B U
  | .inl p => lift r p
  | .inr u => X u

/-- A native label decodes to the lift of its predicate. -/
@[simp] theorem decAt_inl (X : U (Carrier B U r) → IProp I B U) (p : Carrier B U r) :
    decAt r X (.inl p) = lift r p := rfl

/-- An application label decodes by the candidate. -/
@[simp] theorem decAt_inr (X : U (Carrier B U r) → IProp I B U) (u : U (Carrier B U r)) :
    decAt r X (.inr u) = X u := rfl

/-- The decoder at a label of rank `r` is the decoding relative to the interpretation of rank
`r`. -/
theorem dec_eq_decAt (x : LabelAt B U r) : dec D ⟨r, x⟩ = decAt r (D r) x := by
  cases x <;> rfl

/-- The decoding is monotone in the candidate. -/
theorem decAt_mono {X Y : U (Carrier B U r) → IProp I B U} (h : ∀ u, X u ⊢ Y u)
    (x : LabelAt B U r) : decAt r X x ⊢ decAt r Y x := by
  cases x with
  | inl p => exact .rfl
  | inr u => exact h u

/-- The decoding fits at the successor of the rank if the candidate does. -/
theorem fits_decAt {X : U (Carrier B U r) → IProp I B U} (h : ∀ u, Fits (Rank.succ r) (X u))
    (x : LabelAt B U r) : Fits (Rank.succ r) (decAt r X x) := by
  cases x with
  | inl p => exact (fits_lift r p).mono (Rank.le_succ r)
  | inr u => exact h u

/-- With no application labels, every interpretation is stratified. -/
instance stratified_pEmpty
    (D : (r : I) → PEmpty.{max u v + 1} → IProp I B fun _ => PEmpty.{max u v + 1}) :
    Stratified (U := fun _ => PEmpty.{max u v + 1}) D :=
  ⟨fun _ u => u.elim⟩

end

/-- No application labels: closed programs whose invariants are all native. -/
abbrev NoLabels : Type u → Type u := fun _ => PEmpty

/-- The decoder with no application labels: there is no label to interpret. It is stratified
(`stratified_pEmpty`), so `⟨noLabelDec⟩` is an instance `InvGS I B NoLabels`. -/
def noLabelDec {I : Type u} [Rank I] {B : Type v} [UCMRA B] :
    (r : I) → NoLabels (Carrier B NoLabels r) → IProp I B NoLabels :=
  fun _ u => nomatch u

end NoStepIndex

end
