import NoStepIndex.ProgramLogic.Judgment.World
import NoStepIndex.ProgramLogic.Judgment.CallSpec

/-! # Calls

The rule of a call of a call specification `C` (`CallSpec.gwp_call_le`): a call that satisfies
the specification, with the weakest preconditions it mentions at the guarded hypothesis usable
at once, is an operation of every interface that contains `C.iface`, at all hypotheses. For
`pwp`, `CallSpec.pwp_call_le`; against `C.iface` itself, `CallSpec.gwp_call` and
`CallSpec.pwp_call`. -/

namespace NoStepIndex
open Iris BI Iris.ProofMode Registry BigSepL
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open ToVal (ofVal)

variable {PROP : Type _} [BI PROP] [BIAffine PROP] [BIUpdate PROP] {Nm K : Type _}
  [Registry PROP Nm K]
variable {Expr State Obs Val : Type _} [Language Expr State Obs Val] [ProgramG PROP State Val]

/-! ## The rule of a call -/

namespace CallSpec

section call

variable {S : NSet Nm} {d : K → PROP} {C : CallSpec PROP Nm Expr Val} {E : NSet Nm} {e : Expr}
  {Φ : Val → PROP}

omit [BIAffine PROP] in
/-- **The rule of a call**, against an interface `J` that contains the interface of the call
specification: a call that satisfies the call specification, with the weakest preconditions that
it mentions at the guarded hypothesis usable at once (the call is an operation, after which the
guarded hypothesis is usable), satisfies `gwp` against `J`, at all hypotheses. -/
theorem gwp_call_le {J : Iface PROP Nm Expr Val} {r g : NSet Nm × Expr × (Val → PROP) → PROP}
    (h : C.iface ≤ J) :
    C.spec (fun a => gwp S d J g g a.1 a.2.1 a.2.2) E e Φ ⊢ gwp S d J r g E e Φ :=
  (C.mono_post fun _ => gwp_value).trans <| iface_intro.trans <| (h _ _).trans iface_gwp

omit [BIAffine PROP] in
/-- The rule of a call against the interface of the call specification (`gwp_call_le`). -/
theorem gwp_call {r g : NSet Nm × Expr × (Val → PROP) → PROP} :
    C.spec (fun a => gwp S d C.iface g g a.1 a.2.1 a.2.2) E e Φ ⊢ gwp S d C.iface r g E e Φ :=
  gwp_call_le fun _ _ => .rfl

omit [BIAffine PROP] in
/-- The rule of a call for `pwp`, against an interface that contains the interface of the call
specification: the weakest preconditions that the specification mentions may be the coinduction
hypothesis or `pwp` (`gwp_call_le`). -/
theorem pwp_call_le {J : Iface PROP Nm Expr Val} {X : NSet Nm × Expr × (Val → PROP) → PROP}
    (h : C.iface ≤ J) :
    C.spec (fun a => iprop(X a ∨ pwp S d J X a.1 a.2.1 a.2.2)) E e Φ ⊢ pwp S d J X E e Φ :=
  (C.mono (fun _ => or_elim gwp_base gwp_of_pwp) _ _ _).trans (gwp_call_le h)

omit [BIAffine PROP] in
/-- The rule of a call for `pwp` against the interface of the call specification
(`pwp_call_le`). -/
theorem pwp_call {X : NSet Nm × Expr × (Val → PROP) → PROP} :
    C.spec (fun a => iprop(X a ∨ pwp S d C.iface X a.1 a.2.1 a.2.2)) E e Φ ⊢
      pwp S d C.iface X E e Φ :=
  pwp_call_le fun _ _ => .rfl

end call

end CallSpec

end NoStepIndex
