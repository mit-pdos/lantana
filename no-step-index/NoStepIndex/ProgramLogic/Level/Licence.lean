module

public import NoStepIndex.ProgramLogic.Level.Compose
public import NoStepIndex.ProgramLogic.Judgment.Licence

/-! # The licence of a knowledge in the tower

The licence of a knowledge `tok : H → PROP` over a family of call specifications
(`CallSpec.family tok C`, `NoStepIndex/ProgramLogic/Judgment/Licence.lean`) preserves fitting at
`b` (`CallSpec.FitsAt`, `NoStepIndex/ProgramLogic/Level/Compose.lean`) when every token fits at `b`
and the specification of every instance preserves fitting at `b` (`CallSpec.FitsAt.family`). For
tokens of rank zero (ownership of the base, pure facts) this is an instance
(`CallSpec.FitsAt.family_of_hasRank`), so the interface of a family is found to preserve fitting
like that of a single call specification, and a weakest precondition against a static interface
built from families and unions, which mentions no run-time handle, fits. -/

@[expose] public noncomputable section

noncomputable section

namespace NoStepIndex
open Iris Iris.BI Registry
open Iris.ProgramLogic Iris.ProgramLogic.Language

universe u v

section
variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)] {U : Type (max u v) → Type (max u v)} [InvIn GF U]

/-! ## Families that preserve fitting -/

section family

variable {Expr State Obs Val : Type _} [Language Expr State Obs Val]
variable {b : I}

variable {H : Type _} {tok : H → IProp I B GF}

/-- The call specification of a family over tokens preserves fitting at `b` when every token
fits at `b` and the call specification of every instance preserves fitting at `b`. -/
theorem CallSpec.FitsAt.family {C : H → CallSpec (IProp I B GF) (IName I) Expr Val}
    (htok : ∀ h, Fits b (tok h)) [hC : ∀ h, (C h).FitsAt b] : (CallSpec.family tok C).FitsAt b :=
  ⟨fun X hX E e Q hE hQ => Fits.exists fun h => (htok h).sep ((hC h).fits X hX E e Q hE hQ)⟩

/-- `CallSpec.FitsAt.family` for tokens of rank zero (found by rank inference), the rank of
tokens that are ownership of the base: the family preserves fitting at every rank at which every
instance does. -/
instance CallSpec.FitsAt.family_of_hasRank {C : H → CallSpec (IProp I B GF) (IName I) Expr Val}
    [htok : ∀ h, HasRank (tok h) Rank.zero] [∀ h, (C h).FitsAt b] :
    (CallSpec.family tok C).FitsAt b :=
  CallSpec.FitsAt.family fun h => (htok h).fits.mono (Rank.zero_le b)

/-- Instance search for the interface of a family whose tokens are pure. -/
example {P : H → Prop} {C : H → CallSpec (IProp I B GF) (IName I) Expr Val}
    [∀ h, (C h).FitsAt b] :
    (CallSpec.family (fun h => iprop(⌜P h⌝)) C).iface.FitsAt b :=
  inferInstance

end family

end

end NoStepIndex

end

end
