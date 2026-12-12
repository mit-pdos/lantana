module

public import NoStepIndex.Model.Tower.HasRank

/-! # Labels and decoders

Ghost state of rank `r` is built over the carrier of rank `r`, the propositions that fit at `r`.
A proposition that speaks of the ghost state of rank `r` itself is not among them. Ghost state
holds such a proposition by a *name*: an element of `U (Carrier B GF r)`, for a signature `U` of
names chosen by the client, which may carry propositions of lower rank as parameters.

* `LabelAt B GF U r` is a *label* of rank `r`: a proposition of lower rank (`.inl`, a native
  label) or a name (`.inr`). `Label I B GF U` is a label with its rank.
* A *decoder* gives every label a proposition. `dec D` reads a native label as the lift of its
  predicate, which is fixed by the tower, and a name `u` of rank `r` as `D r u`, for an
  interpretation `D` supplied after the tower is built.
* `Storable D r P`: some label of rank `r` decodes to `P`. What a rank can store is exactly what
  fits at it, a proposition about the world below it, and the meanings of its names
  (`storable_iff`): a proposition that fits at `r` is stored natively, as itself
  (`storable_of_fits`), and a name adds its meaning (`storable_name`) and nothing else. With no
  names it is exactly what fits at `r` (`native_exact`).
* `Stratified D`: the interpretation of a name of rank `r` fits at `Rank.succ r`. It may speak
  of the ghost state of rank `r`, the cell that holds the name included. Then every decoded
  label fits at the successor of its rank (`fits_dec`).
* `Over U F` is the constructor `F` applied to labels: `Over U F (Carrier B GF r)` is
  `F (LabelAt B GF U r)`. A library of ghost state that stores propositions is written for a
  type of labels and placed in the world by `GhostIn (Over U F) GF`.

Nothing here mentions invariants. -/

@[expose] public noncomputable section

noncomputable section

namespace NoStepIndex
open Iris Iris.BI

universe w u v

/-- A constructor over labels: `F` at the sum of the stored propositions and the names over
them. -/
abbrev Over (U F : Type w → Type w) (X : Type w) : Type w := F (X ⊕ U X)

section
variable {I : Type u} [Rank I] (B : Type v) (GF U : Type (max u v) → Type (max u v))

/-- The labels of rank `r`: a native label (a raw predicate on the world below `r`) or a name,
which may carry raw predicates on the world below `r`. -/
abbrev LabelAt (r : I) : Type (max u v) := Carrier B GF r ⊕ U (Carrier B GF r)

variable (I) in
/-- A label: a rank and a label of that rank. -/
abbrev Label : Type (max u v) := (r : I) × LabelAt B GF U r

end

section
variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)] {U : Type (max u v) → Type (max u v)}

/-- The decoder: a native label is the lift of its predicate; a name is interpreted by `D`. -/
def dec (D : (r : I) → U (Carrier B GF r) → IProp I B GF) : Label I B GF U → IProp I B GF
  | ⟨r, .inl p⟩ => lift r p
  | ⟨r, .inr u⟩ => D r u

/-- A name of rank `r` may speak of the ghost state of rank up to `r` itself. -/
class Stratified (D : (r : I) → U (Carrier B GF r) → IProp I B GF) : Prop where
  /-- The interpretation of a name of rank `r` fits at `Rank.succ r`. -/
  fits : ∀ r u, Fits (Rank.succ r) (D r u)

variable {D : (r : I) → U (Carrier B GF r) → IProp I B GF} {r : I} {P : IProp I B GF}

/-- A native label decodes to the lift of its predicate. -/
@[simp] theorem dec_inl (p : Carrier B GF r) : dec D ⟨r, .inl p⟩ = lift r p := rfl

/-- A name decodes by `D`. -/
@[simp] theorem dec_inr (u : U (Carrier B GF r)) : dec D ⟨r, .inr u⟩ = D r u := rfl

/-- Every decoded label fits at the successor of its rank. -/
theorem fits_dec [Stratified D] (c : Label I B GF U) : Fits (Rank.succ c.1) (dec D c) := by
  obtain ⟨r, p | u⟩ := c
  · exact (fits_lift r p).mono (Rank.le_succ r)
  · exact Stratified.fits r u

/-- Native storage: the label of the representative of a proposition that fits at `r` decodes
to the proposition itself. -/
theorem dec_native (hP : Fits r P) : dec D ⟨r, .inl (repr r P)⟩ = P := lift_repr hP

/-- What can be stored at rank `r` under `D`: the propositions that some label of rank `r`
decodes to. -/
def Storable (D : (r : I) → U (Carrier B GF r) → IProp I B GF) (r : I) (P : IProp I B GF) :
    Prop :=
  ∃ c : LabelAt B GF U r, dec D ⟨r, c⟩ = P

/-- A proposition that fits at `r` can be stored at `r`, whatever the decoder. -/
theorem storable_of_fits (hP : Fits r P) : Storable D r P := ⟨_, dec_native hP⟩

/-- The meaning of a name of rank `r` can be stored at `r`. -/
theorem storable_name (u : U (Carrier B GF r)) : Storable D r (D r u) := ⟨.inr u, rfl⟩

/-- **What a rank can store**: exactly the propositions that fit at `r` and the meanings of the
names of rank `r`, whatever the interpretation `D`. -/
theorem storable_iff : Storable D r P ↔ Fits r P ∨ ∃ u, D r u = P := by
  refine ⟨?_, fun h => h.elim storable_of_fits fun ⟨u, hu⟩ => hu ▸ storable_name u⟩
  rintro ⟨p | u, rfl⟩
  · exact .inl (fits_lift r p)
  · exact .inr ⟨u, rfl⟩

/-- What can be stored at `r` fits at the successor of `r`. -/
theorem Storable.fits [Stratified D] (h : Storable D r P) : Fits (Rank.succ r) P := by
  obtain ⟨c, rfl⟩ := h
  exact fits_dec ⟨r, c⟩

/-! ## Decoding at one rank, relative to a candidate interpretation -/

/-- The decoding of a label of rank `r`, with the names of rank `r` read by the candidate
interpretation `X`. -/
def decAt (r : I) (X : U (Carrier B GF r) → IProp I B GF) : LabelAt B GF U r → IProp I B GF
  | .inl p => lift r p
  | .inr u => X u

@[simp] theorem decAt_inl (X : U (Carrier B GF r) → IProp I B GF) (p : Carrier B GF r) :
    decAt r X (.inl p) = lift r p := rfl

@[simp] theorem decAt_inr (X : U (Carrier B GF r) → IProp I B GF) (u : U (Carrier B GF r)) :
    decAt r X (.inr u) = X u := rfl

/-- The decoder at a label of rank `r` is the decoding relative to the interpretation of rank
`r`. -/
theorem dec_eq_decAt (x : LabelAt B GF U r) : dec D ⟨r, x⟩ = decAt r (D r) x := by
  cases x <;> rfl

/-- The decoding is monotone in the candidate. -/
theorem decAt_mono {X Y : U (Carrier B GF r) → IProp I B GF} (h : ∀ u, X u ⊢ Y u)
    (x : LabelAt B GF U r) : decAt r X x ⊢ decAt r Y x := by
  cases x with
  | inl p => exact .rfl
  | inr u => exact h u

/-- The decoding fits at the successor of the rank if the candidate does. -/
theorem fits_decAt {X : U (Carrier B GF r) → IProp I B GF}
    (h : ∀ u, Fits (Rank.succ r) (X u)) (x : LabelAt B GF U r) :
    Fits (Rank.succ r) (decAt r X x) := by
  cases x with
  | inl p => exact (fits_lift r p).mono (Rank.le_succ r)
  | inr u => exact h u

end

/-! ## No names -/

/-- With no names, every interpretation is stratified. -/
instance stratified_pEmpty {I : Type u} [Rank I] {B : Type v} [UCMRA B]
    {GF : Type (max u v) → Type (max u v)} [∀ X, UCMRA (GF X)]
    (D : (r : I) → PEmpty.{max u v + 1} → IProp I B GF) :
    Stratified (U := fun _ => PEmpty.{max u v + 1}) D :=
  ⟨fun _ u => u.elim⟩

/-- No names: closed developments whose stored propositions are all native. -/
abbrev NoLabels : Type u → Type u := fun _ => PEmpty

/-- The interpretation with no names: there is no name to interpret. It is stratified
(`stratified_pEmpty`), so `⟨noLabelDec⟩` is an instance `LabelGS I B GF NoLabels`. -/
def noLabelDec {I : Type u} [Rank I] {B : Type v} [UCMRA B]
    {GF : Type (max u v) → Type (max u v)} [∀ X, UCMRA (GF X)] :
    (r : I) → NoLabels (Carrier B GF r) → IProp I B GF :=
  fun _ u => nomatch u

/-- With no names, what a rank can store is exactly what fits at it. -/
theorem native_exact {I : Type u} [Rank I] {B : Type v} [UCMRA B]
    {GF : Type (max u v) → Type (max u v)} [∀ X, UCMRA (GF X)] {r : I} {P : IProp I B GF} :
    Storable noLabelDec r P ↔ Fits r P :=
  storable_iff.trans (or_iff_left fun ⟨u, _⟩ => nomatch u)

/-! ## The decoder of a development -/

/-- The interpretation of the names of a development: the one decoder that every statement of
the development uses. A development has one signature of names, which the world determines. -/
class LabelGS (I : Type u) [Rank I] (B : Type v) [UCMRA B]
    (GF : Type (max u v) → Type (max u v)) [∀ X, UCMRA (GF X)]
    (U : outParam (Type (max u v) → Type (max u v))) where
  /-- The interpretation of the names. -/
  interp : (r : I) → U (Carrier B GF r) → IProp I B GF
  /-- The interpretation is stratified: a name of rank `r` fits at `Rank.succ r`. -/
  [stratified : Stratified interp]

attribute [instance] LabelGS.stratified

end NoStepIndex

end

end
