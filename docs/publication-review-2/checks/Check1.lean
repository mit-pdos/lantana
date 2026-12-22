import NoStepIndex

/-! Checks for the review (docs/publication-review-2): each `example` below is a claim of the report. -/

open NoStepIndex Iris Iris.BI

section fits
variable {I : Type _} [Rank I] {B : Type _} [UCMRA B] {GF : Type _ → Type _} [∀ X, UCMRA (GF X)]

/-- C1. The hypothesis `✓ w` of `Fits` is redundant: a predicate holds only at valid elements. -/
example (r : I) (P : IProp I B GF) :
    Fits r P ↔ ∀ w w', ✓ w' → proj r w = proj r w' → P.holds w → P.holds w' :=
  ⟨fun h w w' hw' e hP => h w w' (P.holds_valid hP) hw' e hP, fun h w w' _ hw' e hP => h w w' hw' e hP⟩
end fits

section claims
open Ordinals (Ordinal)
open Iris.ProgramLogic
variable {B : Type} [UCMRA B] {GF : Type 1 → Type 1} [∀ X, UCMRA (GF X)]
  {U : Type 1 → Type 1} [InvIn GF U]
variable {Expr State Obs Val : Type _} [Language Expr State Obs Val] [ProgramG B GF State Val]
variable {C : Type _} (A : Claims B GF U Expr Val C)

/-- C2. `Claims.Consistent` is `Lattice.Consistent` of the validity, by definition. -/
example (β : Bound Ordinal.{0}) (J : CallSpec B GF Expr Val) (G : C → iProp B GF) :
    A.Consistent β J G ↔ Lattice.Consistent (A.valid β J) G := Iff.rfl

/-- C2'. And `Claims.TConsistent` is `Lattice.Consistent` of the measured validity. -/
example (lt : C → C → Prop) (β : Bound Ordinal.{0}) (G : C → iProp B GF) :
    A.TConsistent lt β G ↔ Lattice.Consistent (A.tvalid lt β) G := Iff.rfl
end claims
