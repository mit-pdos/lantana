module

public import NoStepIndex.Examples.Model.Order.MixedFixpoint
public import NoStepIndex.ProgramLogic.Level.WeakestPre

/-! # A weakest precondition through a mixed fixed point

The mixed fixed point of `NoStepIndex/Examples/Model/Order/MixedFixpoint.lean` (`mixedFix`,
inductive in its steps and coinductive at named points), with the step functional `wpPre` as its
step operator, is a weakest precondition that is inductive in its steps and coinductive at named
points; linking composes with it (`mixedFix_link`) provided an interface operation ends at a
named point. Over the cut at `b` it fits at `b` when its operator of named points preserves
fitting (`fits_mixedFix_wpPre`, from `fits_mixedFix_of`), so it can be stored in an invariant of
rank `b`. This file is a note: no file of the library imports it. -/

@[expose] public noncomputable section

noncomputable section

namespace NoStepIndex
open Iris Iris.BI
open Iris.ProgramLogic Iris.ProgramLogic.Language

universe u v

section
variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)] {U : Type (max u v) → Type (max u v)} [InvIn GF U]
variable {Expr State Obs Val : Type _} [Language Expr State Obs Val]
  [ProgramG (IProp I B GF) State Val]
variable {D : (r : I) → U (Carrier B GF r) → IProp I B GF} {b : I} {E : NSet (IName I)}
  {e : Expr} {Φ : Val → IProp I B GF}

/-- A weakest precondition that is inductive in its steps and coinductive at named points (the
mixed fixed point with the step functional `wpPre` as its step operator; the operator `C` of
named points may include an interface), over the cut at `b`, with a mask below `b`, a
postcondition that fits at `b` and program parameters that fit at `b`, fits at `b` if `C`
preserves fitting at `b`: it can be stored in an invariant of rank `b`. -/
theorem fits_mixedFix_wpPre [Stratified D]
    {C : (NSet (IName I) × Expr × (Val → IProp I B GF) → IProp I B GF) →
      NSet (IName I) × Expr × (Val → IProp I B GF) → IProp I B GF}
    (hσ : ∀ σ : State, Fits b (stateInterp (PROP := IProp I B GF) σ))
    (hfork : ∀ v : Val, Fits b (forkPost (PROP := IProp I B GF) v)) (hJm : Mono C)
    (hJ : ∀ X, (∀ a, (NSet.Subset a.1 (cut b) ∧ ∀ v, Fits b (a.2.2 v)) → Fits b (X a)) →
      ∀ a, (NSet.Subset a.1 (cut b) ∧ ∀ v, Fits b (a.2.2 v)) → Fits b (C X a))
    (hE : NSet.Subset E (cut b)) (hΦ : ∀ v, Fits b (Φ v)) :
    Fits b (mixedFix (wpPre (cut b) (dec D)) C (E, e, Φ)) :=
  fits_mixedFix_of (fun a => NSet.Subset a.1 (cut b) ∧ ∀ v, Fits b (a.2.2 v)) wpPre_mono hJm
    (fits_wpPre fits_wsat (NSet.Subset.refl _) hσ hfork) hJ (a := (E, e, Φ)) ⟨hE, hΦ⟩

end

end NoStepIndex

end

end
