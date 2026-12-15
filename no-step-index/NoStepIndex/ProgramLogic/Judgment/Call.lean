import NoStepIndex.ProgramLogic.Judgment.World

/-! # Calls

The rule of a call of a call specification `C` (`CallSpec.gwp_call_le`): a call that satisfies
the specification, with the weakest preconditions it mentions at the guarded hypothesis usable
at once, is a call of every interface that contains `C`, at all hypotheses.

The closing of a call specification (`CallSpec.pwp_close`): if each call of `C` takes one step of
the judgment against `J` into the judgment against `C ∪ J`, that judgment is one against `J`
alone. -/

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
/-- **The rule of a call**, against an interface `J` that contains the call specification: a
call that satisfies the call specification, with the weakest preconditions that it mentions at
the guarded hypothesis usable at once (the call is a step, after which the guarded hypothesis is
usable), satisfies `gwp` against `J`, at all hypotheses. -/
theorem gwp_call_le {J : CallSpec PROP Nm Expr Val} {r g : NSet Nm × Expr × (Val → PROP) → PROP}
    (h : C ≤ J) :
    C.spec (fun a => gwp S d J g g a.1 a.2.1 a.2.2) E e Φ ⊢ gwp S d J r g E e Φ :=
  (C.mono_post fun _ => gwp_value).trans <| call_intro.trans <| (call_le h _).trans call_gwp

end call

/-! ## Closing a call specification

A call specification `C` whose calls each take one step of the judgment against `J` into the
judgment against `C ∪ J` is removed from that judgment (`CallSpec.pwp_close`): the closing
theorem of the coinduction (`Lattice.gpaco_bot_le_gpaco_bot_of_apply_le`) at the step against
`C ∪ J`, the step against `J` and the closure of the judgment, whose hypothesis is
`CallSpec.wpStep_close`. The step that the hypothesis asks for before the judgment against
`C ∪ J` is used, a step of the program or a call of `J`, is the guard (without it every call
could run itself: `Claims.pwp_of_claim`). A consistent knowledge closes its licence in this way
(`Claims.Consistent.pwp_close`, `ProgramLogic/Knowledge/Claims.lean`). -/

section close

variable {S : NSet Nm} {d : K → PROP} {C J : CallSpec PROP Nm Expr Val}

/-- One step of the judgment against `C ∪ J`, into that judgment, is a judgment against `J` alone
under every guarded hypothesis `g` that contains the judgment against `C ∪ J`, if each call of
`C` takes one step of the judgment against `J` into the judgment against `C ∪ J` (`hC`). A step of
the program and a call of `J`, into the judgment against `C ∪ J`, are steps into `g`
(`wpPre_gwp`, `call_gwp`). A call of `C` in an evaluation context, which is not a value
(`C.not_value`), takes the step that `hC` gives in the context (`wpStep_bind`): the continuation is
in the judgment against `C ∪ J`, so in `g`, and so is the rest of the context, which is bound to
it after the step (`gwp_bind` at the hypotheses `(g, g)`). -/
theorem wpStep_close
    (hC : ∀ E e Q, C.spec (fun a => pwp S d (C ∪ J) ⊥ a.1 a.2.1 a.2.2) E e Q ⊢
      wpStep S d J (fun a => pwp S d (C ∪ J) ⊥ a.1 a.2.1 a.2.2) (E, e, Q))
    {g : NSet Nm × Expr × (Val → PROP) → PROP}
    (hg : ∀ a, pwp S d (C ∪ J) ⊥ a.1 a.2.1 a.2.2 ⊢ g a) (a : NSet Nm × Expr × (Val → PROP)) :
    wpStep S d (C ∪ J) (fun a => pwp S d (C ∪ J) ⊥ a.1 a.2.1 a.2.2) a ⊢
      gwp S d J ⊥ g a.1 a.2.1 a.2.2 := by
  obtain ⟨E, e, Φ⟩ := a
  -- The judgment against `C ∪ J` is one against `J` at `g`, usable at once.
  have hP : ∀ a : NSet Nm × Expr × (Val → PROP),
      pwp S d (C ∪ J) ⊥ a.1 a.2.1 a.2.2 ⊢ gwp S d J g g a.1 a.2.1 a.2.2 :=
    fun _ => (hg _).trans gwp_base
  refine wpStep_elim.trans ((fupd_mono ?_).trans fupd_gwp)
  refine or_elim ((wpPre_monotone hP _).trans wpPre_gwp)
    ((union_call _).1.trans (or_elim ?_ ((J.call_monotone hP _).trans call_gwp)))
  -- A call of `C` in a context `ctx` is not a value; it takes the step that `hC` gives, in `ctx`.
  rw [call_eq]
  refine exists_elim fun ctx => exists_elim fun e' => pure_elim _ sep_elim_left fun h =>
    sep_elim_right.trans (pure_elim _ (C.not_value _ _ _ _) fun hv => ?_)
  obtain ⟨hctx, rfl⟩ := h
  refine (hC _ _ _).trans <| sep_emp.2.trans <| Entails.trans ?_ gwp_step
  exact wpStep_bind ctx hv (NSet.Subset.refl E)
    (fun _ => sep_emp.1.trans <| (hP _).trans <| (gwp_mono fun _ => hP _).trans (gwp_bind ctx)) hP

/-- **Closing a call specification.** A call specification each of whose calls takes one step of
the judgment against an ambient call specification `J` into the judgment against `C ∪ J` is
removed from that judgment: the judgment against `C ∪ J` is one against `J`. The step may be a
step of the program or a call of `J`: a specification of an operation derived from another
specification of the same operation is closed over the one it is derived from. -/
theorem pwp_close
    (hC : ∀ E e Q, C.spec (fun a => pwp S d (C ∪ J) ⊥ a.1 a.2.1 a.2.2) E e Q ⊢
      wpStep S d J (fun a => pwp S d (C ∪ J) ⊥ a.1 a.2.1 a.2.2) (E, e, Q))
    {E : NSet Nm} {e : Expr} {Φ : Val → PROP} :
    pwp S d (C ∪ J) ⊥ E e Φ ⊢ pwp S d J ⊥ E e Φ := by
  have h := Lattice.gpaco_bot_le_gpaco_bot_of_apply_le (F := wpStep S d (C ∪ J))
    (F₀ := wpStep S d J) (clo := wpClo S d)
    wpStep_monotone wpStep_monotone wpClo_monotone fun g hg => by
      rw [← pwp_bot_eq_gpaco] at hg ⊢
      rw [← noHyp_eq_bot]
      exact wpStep_close hC hg
  rw [← pwp_bot_eq_gpaco, ← pwp_bot_eq_gpaco] at h
  exact h (E, e, Φ)

end close

end CallSpec

end NoStepIndex
