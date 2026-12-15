import NoStepIndex.ProgramLogic.Judgment.Judgment

/-! # Calls

The rule of a call of a call specification `C` (`CallSpec.gwp_call_le`): a call that satisfies
the specification, with the weakest preconditions it mentions at the guarded hypothesis usable
at once, is a call of every interface that contains `C`, at all hypotheses.

The closing of a call specification (`CallSpec.pwp_close`): if each call of `C` takes one step of
the judgment against `J` into the judgment against `C ∪ J`, that judgment is one against `J`
alone. Parts that call each other are closed together, two (`CallSpec.pwp_close_union`) or a
family (`CallSpec.pwp_close_family`). -/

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
`CallSpec.wpStep_close`: one step against `C ∪ J` is one step against `J`
(`CallSpec.wpStep_union`). The step that the hypothesis asks for before the judgment against
`C ∪ J` is used, a step of the program or a call of `J`, is the guard (without it every call
could run itself: `Claims.pwp_of_claim`). A consistent knowledge closes its licence in this way
(`Claims.Consistent.pwp_close`, `ProgramLogic/Knowledge/Claims.lean`). -/

section close

variable {S : NSet Nm} {d : K → PROP} {C J : CallSpec PROP Nm Expr Val}

/-- **One step against a union.** One step against `C ∪ J` into a family `W` is one step against
`J` into `W`, if each call of `C` takes one step against `J` (`hC`) and `W` has the law of
binding (`hW`). A step of the program and a call of `J` stay. A call of `C` in an evaluation
context, which is not a value (`C.not_value`), takes the step that `hC` gives in the context
(`wpStep_bind`), after the masked update of the step against `C ∪ J`. -/
theorem wpStep_union {W : NSet Nm × Expr × (Val → PROP) → PROP}
    (hW : ∀ (ctx : Expr → Expr), Context ctx → ∀ E e Φ,
      W (E, e, fun v => W (E, ctx (ofVal v), Φ)) ⊢ W (E, ctx e, Φ))
    (hC : ∀ E e Q, C.spec W E e Q ⊢ wpStep S d J W (E, e, Q))
    (a : NSet Nm × Expr × (Val → PROP)) : wpStep S d (C ∪ J) W a ⊢ wpStep S d J W a := by
  obtain ⟨E, e, Φ⟩ := a
  refine wpStep_elim.trans ((fupd_mono ?_).trans fupd_trans)
  refine or_elim wpPre_wpStep ((union_call _).1.trans (or_elim ?_ call_wpStep))
  rw [call_eq]
  refine exists_elim fun ctx => exists_elim fun e' => pure_elim _ sep_elim_left fun h =>
    sep_elim_right.trans (pure_elim _ (C.not_value _ _ _ _) fun hv => ?_)
  obtain ⟨hctx, rfl⟩ := h
  exact (hC _ _ _).trans <| sep_emp.2.trans <|
    wpStep_bind ctx hv (NSet.Subset.refl E) (fun _ => sep_emp.1.trans (hW ctx hctx _ _ _))
      fun _ => .rfl

/-- One step of the judgment against `C ∪ J`, into that judgment, is a judgment against `J` alone
under every guarded hypothesis `g` that contains the judgment against `C ∪ J`, if each call of
`C` takes one step of the judgment against `J` into the judgment against `C ∪ J` (`hC`): one step
against `J` (`wpStep_union`, with the law of binding `gwp_bind`) into `g`, after which `g` is
usable (`gwp_step`). -/
theorem wpStep_close
    (hC : ∀ E e Q, C.spec (fun a => pwp S d (C ∪ J) ⊥ a.1 a.2.1 a.2.2) E e Q ⊢
      wpStep S d J (fun a => pwp S d (C ∪ J) ⊥ a.1 a.2.1 a.2.2) (E, e, Q))
    {g : NSet Nm × Expr × (Val → PROP) → PROP}
    (hg : ∀ a, pwp S d (C ∪ J) ⊥ a.1 a.2.1 a.2.2 ⊢ g a) (a : NSet Nm × Expr × (Val → PROP)) :
    wpStep S d (C ∪ J) (fun a => pwp S d (C ∪ J) ⊥ a.1 a.2.1 a.2.2) a ⊢
      gwp S d J ⊥ g a.1 a.2.1 a.2.2 :=
  (wpStep_union (fun ctx _ _ _ _ => gwp_bind ctx) hC a).trans <|
    (wpStep_monotone (fun b => (hg b).trans gwp_base) a).trans gwp_step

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

/-- **Closing two call specifications that call each other.** Each part is verified against the
specifications of both: each call of `C₁` takes one step against `J`, and each call of `C₂` one
step against `C₁ ∪ J`, so a call of `C₂` may begin with a call of `C₁` (`wpStep_union`). Two
parts whose calls each take a step against `J` give `h₂` by `wpStep_mono_iface`. -/
theorem pwp_close_union {C₁ C₂ : CallSpec PROP Nm Expr Val}
    (h₁ : ∀ E e Q, C₁.spec (fun a => pwp S d (C₁ ∪ C₂ ∪ J) ⊥ a.1 a.2.1 a.2.2) E e Q ⊢
      wpStep S d J (fun a => pwp S d (C₁ ∪ C₂ ∪ J) ⊥ a.1 a.2.1 a.2.2) (E, e, Q))
    (h₂ : ∀ E e Q, C₂.spec (fun a => pwp S d (C₁ ∪ C₂ ∪ J) ⊥ a.1 a.2.1 a.2.2) E e Q ⊢
      wpStep S d (C₁ ∪ J) (fun a => pwp S d (C₁ ∪ C₂ ∪ J) ⊥ a.1 a.2.1 a.2.2) (E, e, Q))
    {E : NSet Nm} {e : Expr} {Φ : Val → PROP} :
    pwp S d (C₁ ∪ C₂ ∪ J) ⊥ E e Φ ⊢ pwp S d J ⊥ E e Φ :=
  pwp_close fun E e Q => or_elim (h₁ E e Q)
    ((h₂ E e Q).trans (wpStep_union (fun ctx _ _ _ _ => gwp_bind ctx) h₁ _))

/-- **Closing a family of call specifications that call each other**: each member, from its
token, takes one step against `J` into the judgment against the whole family and `J`. -/
theorem pwp_close_family {H : Type _} {tok : H → PROP} {C : H → CallSpec PROP Nm Expr Val}
    (hC : ∀ h E e Q, tok h ∗ (C h).spec
        (fun a => pwp S d (family tok C ∪ J) ⊥ a.1 a.2.1 a.2.2) E e Q ⊢
      wpStep S d J (fun a => pwp S d (family tok C ∪ J) ⊥ a.1 a.2.1 a.2.2) (E, e, Q))
    {E : NSet Nm} {e : Expr} {Φ : Val → PROP} :
    pwp S d (family tok C ∪ J) ⊥ E e Φ ⊢ pwp S d J ⊥ E e Φ :=
  pwp_close fun E e Q => exists_elim fun h => hC h E e Q

end close

end CallSpec

end NoStepIndex
