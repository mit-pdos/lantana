module

public import NoStepIndex.Model.Tower.Fits

/-! # Labels and decoders

Ghost state of rank `r` is built over the carrier of rank `r`, the propositions that fit at `r`,
so a proposition about the ghost state of rank `r` itself is held by a name: an element of
`U (Carrier B GF r)`, for a signature `U` chosen by the client. A label of rank `r` (`LabelAt`)
is a native label, a raw predicate of rank `r`, or a name. The decoder `dec D` reads a native
label as its lift, fixed by the tower, and a name `u` of rank `r` as `D r u`, for an
interpretation `D` supplied after the tower is built; `Stratified D` asks that the meaning of a
name of rank `r` fit at `Rank.succ r`, so it may speak of the cell that holds the name. A library
of ghost state that stores propositions is written for a type of labels and placed in the world
by `GhostIn (Over U F) GF`. Nothing here mentions invariants (`docs/two-foundations.md` §2).

## Main statements
`dec_native`, `fits_dec`, `storable_iff`, `native_exact` -/

@[expose] public noncomputable section

noncomputable section

namespace NoStepIndex
open Iris Iris.BI

universe w u v

/-- A constructor over labels: `F` at the sum of the stored propositions and the names over
them. -/
abbrev Over (U F : Type w → Type w) (X : Type w) : Type w := F (X ⊕ U X)

section Labels
variable {I : Type u} [Rank I] (B : Type v) (GF U : Type (max u v) → Type (max u v))

/-- The labels of rank `r`: a native label (a raw predicate on the world below `r`) or a name,
which may carry raw predicates on the world below `r` as parameters. -/
abbrev LabelAt (r : I) : Type (max u v) := Carrier B GF r ⊕ U (Carrier B GF r)

variable (I) in
/-- A label: a rank and a label of that rank. -/
abbrev Label : Type (max u v) := (r : I) × LabelAt B GF U r

end Labels

section Decoders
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

/-- Under a stratified interpretation every label fits at the successor of its rank. -/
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

theorem storable_of_fits (hP : Fits r P) : Storable D r P := ⟨_, dec_native hP⟩

theorem storable_name (u : U (Carrier B GF r)) : Storable D r (D r u) := ⟨.inr u, rfl⟩

/-- What a rank can store: exactly the propositions that fit at it and the meanings of its
names, whatever the interpretation `D`. -/
theorem storable_iff : Storable D r P ↔ Fits r P ∨ ∃ u, D r u = P := by
  refine ⟨?_, fun h => h.elim storable_of_fits fun ⟨u, hu⟩ => hu ▸ storable_name u⟩
  rintro ⟨p | u, rfl⟩
  · exact .inl (fits_lift r p)
  · exact .inr ⟨u, rfl⟩

end Decoders

/-! ## No names -/

instance stratified_pEmpty {I : Type u} [Rank I] {B : Type v} [UCMRA B]
    {GF : Type (max u v) → Type (max u v)} [∀ X, UCMRA (GF X)]
    (D : (r : I) → PEmpty.{max u v + 1} → IProp I B GF) :
    Stratified (U := fun _ => PEmpty.{max u v + 1}) D :=
  ⟨fun _ u => u.elim⟩

/-- No names: closed developments whose stored propositions are all native. -/
abbrev NoNames : Type u → Type u := fun _ => PEmpty

/-- The interpretation with no names: there is no name to interpret. It is stratified
(`stratified_pEmpty`). -/
def noNamesDec {I : Type u} [Rank I] {B : Type v} [UCMRA B]
    {GF : Type (max u v) → Type (max u v)} [∀ X, UCMRA (GF X)] :
    (r : I) → NoNames (Carrier B GF r) → IProp I B GF :=
  fun _ u => nomatch u

/-- With no names, what a rank can store is exactly what fits at it. -/
theorem native_exact {I : Type u} [Rank I] {B : Type v} [UCMRA B]
    {GF : Type (max u v) → Type (max u v)} [∀ X, UCMRA (GF X)] {r : I} {P : IProp I B GF} :
    Storable noNamesDec r P ↔ Fits r P :=
  storable_iff.trans (or_iff_left fun ⟨u, _⟩ => nomatch u)

end NoStepIndex

end

end
