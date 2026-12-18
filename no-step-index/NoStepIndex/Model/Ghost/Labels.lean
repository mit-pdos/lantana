module

public import NoStepIndex.Model.Tower.Fits

/-! # Labels and decoders

Ghost state of rank `r` is built over the carrier of rank `r`, the carrier predicates on the world
below `r`, so a proposition about the ghost state of rank `r` itself is held by a label: an element
of `U (Carrier B GF r)` (`LabelAt`), for a family `U` of labels chosen by the client. The decoder
`dec D` reads a label `x` of rank `r` as `D r x`, for an interpretation `D` supplied after the tower
is built; `Stratified D` asks that the meaning of a label of rank `r` fit at `Rank.succ r`, so it
may speak of the cell that holds the label. Its bounded form `DecBelow d b` asks that the meaning
of every label of a rank below `b` fit at `b`: world satisfaction over the names below `b` needs
no more, and a decoder that reads a knowledge has it at every knowledge that fits at `b`. Both are
classes, so that rank inference finds the bounded form for a stratified interpretation
(`DecBelow.of_stratified`). A rank stores the image of `D` at it (`Storable`). A family may have a
native label for each carrier predicate (`NativeLabel`), and an interpretation that reads it as
its lift (`ReadsNative`) stores every proposition that fits at the rank. `NativeOnly` has only
native labels, for a client with no labels of its own, and `WithNative U'` adds them to the
labels `U'` of a client. A library of ghost state that stores propositions is written for
a type of labels and placed in the world by `GhostIn (Over U F) GF`. Nothing here depends on
invariants (`docs/two-foundations.md` §2).

## Main statements
`fits_dec`, `ReadsNative.read_repr`, `storable_of_fits`, `storable_nativeOnlyInterp_iff`,
`WithNative.storable_extend_iff` -/

@[expose] public noncomputable section

namespace NoStepIndex
open Iris Iris.BI

universe w w' u v

/-- A constructor over labels: `F` at the labels `U X` over the carrier `X`. -/
abbrev Over (U F : Type w → Type w) (X : Type w) : Type w := F (U X)

section Labels
variable {I : Type u} [Rank I] (B : Type v) [UCMRA B] (GF U : Type (max u v) → Type (max u v))
  [∀ X, UCMRA (GF X)]

/-- The labels of rank `r`: the family `U` at the carrier predicates on the world below `r`. -/
abbrev LabelAt (r : I) : Type (max u v) := U (Carrier B GF r)

variable (I) in
/-- A label: a rank and a label of that rank. -/
abbrev Label : Type (max u v) := (r : I) × LabelAt B GF U r

end Labels

section Decoders
variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)] {U : Type (max u v) → Type (max u v)}

/-- The decoder: a label of rank `r` is interpreted by `D r`. -/
def dec (D : (r : I) → LabelAt B GF U r → IProp I B GF) : Label I B GF U → IProp I B GF
  | ⟨r, x⟩ => D r x

/-- A label of rank `r` may speak of the ghost state of rank up to `r` itself. -/
class Stratified (D : (r : I) → LabelAt B GF U r → IProp I B GF) : Prop where
  /-- The interpretation of a label of rank `r` fits at `Rank.succ r`. -/
  fits : ∀ r x, Fits (Rank.succ r) (D r x)

variable {D : (r : I) → LabelAt B GF U r → IProp I B GF} {r b : I} {P : IProp I B GF}

@[simp] theorem dec_mk (x : LabelAt B GF U r) : dec D ⟨r, x⟩ = D r x := rfl

/-- Under a stratified interpretation every label fits at the successor of its rank. -/
theorem fits_dec [Stratified D] (c : Label I B GF U) : Fits (Rank.succ c.1) (dec D c) := by
  obtain ⟨r, x⟩ := c
  exact Stratified.fits r x

/-- The decoder `d` fits below `b`: the meaning of every label of a rank below `b` fits at `b`.
It is not monotone in `b`: the labels of the ranks between `b` and a larger rank are not covered.
-/
class DecBelow (d : Label I B GF U → IProp I B GF) (b : I) : Prop where
  /-- The meaning of a label of a rank below `b` fits at `b`. -/
  fits : ∀ c : Label I B GF U, c.1 < b → Fits b (d c)

theorem DecBelow.dec_of_fits (h : ∀ r x, r < b → Fits b (D r x)) : DecBelow (dec D) b :=
  ⟨fun ⟨r, x⟩ hc => h r x hc⟩

instance DecBelow.of_stratified [Stratified D] : DecBelow (dec D) b :=
  ⟨fun c hc => (fits_dec c).mono (Rank.succ_le_of_lt hc)⟩

/-- What can be stored at rank `r` under `D`: the meaning `D r x` of some label `x` of rank `r`.
-/
def Storable (D : (r : I) → LabelAt B GF U r → IProp I B GF) (r : I) (P : IProp I B GF) :
    Prop :=
  ∃ x : LabelAt B GF U r, D r x = P

theorem storable_label (x : LabelAt B GF U r) : Storable D r (D r x) := ⟨x, rfl⟩

theorem fits_of_storable [Stratified D] (h : Storable D r P) : Fits (Rank.succ r) P := by
  obtain ⟨x, rfl⟩ := h
  exact fits_dec ⟨r, x⟩

end Decoders

/-! ## Native labels -/

/-- A family with a native label for every carrier predicate. Two universes, so that an instance
for a family whose result universe is a maximum (`Formula.Form`) is found at concrete universes.
-/
class NativeLabel (U : Type w → Type w') where
  /-- The native label of a carrier predicate. -/
  native : {X : Type w} → X → U X

section Native
variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)] {U : Type (max u v) → Type (max u v)} [NativeLabel U]

/-- The interpretation `D` reads a native label as the lift of its predicate. -/
class ReadsNative (D : (r : I) → LabelAt B GF U r → IProp I B GF) : Prop where
  /-- A native label of rank `r` reads as the lift of its predicate. -/
  read : ∀ r (p : Carrier B GF r), D r (NativeLabel.native p) = lift r p

variable {D : (r : I) → LabelAt B GF U r → IProp I B GF} [ReadsNative D] {r : I}
  {P : IProp I B GF}

/-- Native storage: the native label of the representative of a proposition that fits at `r`
reads as the proposition itself. -/
theorem ReadsNative.read_repr (hP : Fits r P) : D r (NativeLabel.native (repr r P)) = P :=
  (ReadsNative.read r _).trans (lift_repr hP)

theorem storable_of_fits (hP : Fits r P) : Storable D r P := ⟨_, ReadsNative.read_repr hP⟩

end Native

/-! ## Native labels only -/

/-- The family with native labels only: a label of rank `r` is a carrier predicate of rank `r`. -/
abbrev NativeOnly (X : Type w) : Type w := X

instance NativeOnly.nativeLabel : NativeLabel NativeOnly.{w} := ⟨fun p => p⟩

section NativeOnly
variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)] {r : I} {P : IProp I B GF}

/-- The interpretation of the native labels: a carrier predicate is read as its lift. -/
def nativeOnlyInterp (r : I) (p : LabelAt B GF NativeOnly r) : IProp I B GF := lift r p

instance nativeOnlyInterp_readsNative :
    ReadsNative (nativeOnlyInterp (I := I) (B := B) (GF := GF)) :=
  ⟨fun _ _ => rfl⟩

instance nativeOnlyInterp_stratified :
    Stratified (nativeOnlyInterp (I := I) (B := B) (GF := GF)) :=
  ⟨fun r p => (fits_lift r p).mono (Rank.le_succ r)⟩

/-- With native labels only, what a rank can store is exactly what fits at it. -/
theorem storable_nativeOnlyInterp_iff : Storable nativeOnlyInterp r P ↔ Fits r P :=
  ⟨fun ⟨p, hp⟩ => hp ▸ fits_lift r p, storable_of_fits⟩

end NativeOnly

/-! ## Native labels beside the labels of a family -/

/-- The labels of `U'` and a native label for every carrier predicate, on the left. -/
abbrev WithNative (U' : Type w → Type w) (X : Type w) : Type w := X ⊕ U' X

instance WithNative.nativeLabel (U' : Type w → Type w) : NativeLabel (WithNative U') :=
  ⟨Sum.inl⟩

section WithNative
variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)] {U' : Type (max u v) → Type (max u v)}

/-- The interpretation `D` of the labels of `U'`, extended to the native labels, which read as
the lift of their predicate. -/
def WithNative.extend (D : (r : I) → LabelAt B GF U' r → IProp I B GF) :
    (r : I) → LabelAt B GF (WithNative U') r → IProp I B GF
  | r, .inl p => lift r p
  | r, .inr x => D r x

variable {D : (r : I) → LabelAt B GF U' r → IProp I B GF} {r b : I} {P : IProp I B GF}

@[simp] theorem WithNative.extend_inl (p : Carrier B GF r) :
    WithNative.extend D r (.inl p) = lift r p := rfl

@[simp] theorem WithNative.extend_inr (x : LabelAt B GF U' r) :
    WithNative.extend D r (.inr x) = D r x := rfl

instance WithNative.extend_readsNative : ReadsNative (WithNative.extend D) := ⟨fun _ _ => rfl⟩

instance WithNative.extend_stratified [Stratified D] : Stratified (WithNative.extend D) where
  fits r
    | .inl p => (fits_lift r p).mono (Rank.le_succ r)
    | .inr x => Stratified.fits r x

/-- A local bound on the labels of `U'` gives one on their extension by the native labels. -/
theorem DecBelow.extend_of_fits (h : ∀ r x, r < b → Fits b (D r x)) :
    DecBelow (dec (WithNative.extend D)) b :=
  DecBelow.dec_of_fits fun r x hr => match x with
    | .inl p => (fits_lift r p).mono (Std.le_of_lt hr)
    | .inr x => h r x hr

/-- What a rank can store under the extension of `D`: exactly the propositions that fit at it
and the meanings of the labels of `U'`. -/
theorem WithNative.storable_extend_iff :
    Storable (WithNative.extend D) r P ↔ Fits r P ∨ ∃ x, D r x = P := by
  refine ⟨?_, fun h => h.elim storable_of_fits fun ⟨x, hx⟩ => ⟨.inr x, hx⟩⟩
  rintro ⟨p | x, rfl⟩
  · exact .inl (fits_lift r p)
  · exact .inr ⟨x, rfl⟩

end WithNative

end NoStepIndex

end
