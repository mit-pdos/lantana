module

public import NoStepIndex.ProgramLogic.Judgment.Judgment

/-! # Calls

The rule of a call of a call specification `C`, against every call specification that contains it,
at all hypotheses: the call is a step, after which the guarded hypothesis is usable. The closing of
`C` over an ambient call specification `J`: if each call of `C` takes one step against `J` into the
judgment against `C ∪ J`, that judgment is one against `J` alone. It is the closing theorem of the
coinduction (`Lattice.gpaco_bot_le_gpaco_bot_of_apply_le`) at the step against `C ∪ J`, the step
against `J` and the closure of the judgment. The step asked before the judgment against `C ∪ J` is
used, a step of the program or a call of `J`, is the guard. Parts that call each other are closed
together. See `docs/consistent-knowledge.md` §1.6 and §2.2.

## Main statements

`CallSpec.gwp_call_le`, `CallSpec.pwp_close`, `CallSpec.pwp_close_union`,
`CallSpec.pwp_close_family` -/

@[expose] public noncomputable section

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
/-- The rule of a call against a call specification `J` that contains `C`: a call that satisfies
`C`, with the weakest preconditions that it mentions at the guarded hypothesis, satisfies `gwp`
against `J` at all hypotheses. -/
theorem gwp_call_le {J : CallSpec PROP Nm Expr Val} {r g : NSet Nm × Expr × (Val → PROP) → PROP}
    (h : C ≤ J) :
    C.spec (fun a => gwp S d J g g a.1 a.2.1 a.2.2) E e Φ ⊢ gwp S d J r g E e Φ :=
  (C.mono_post fun _ => gwp_value).trans <| call_intro.trans <| (call_le h _).trans call_gwp

end call

/-! ## Closing a call specification -/

section close

variable {S : NSet Nm} {d : K → PROP} {C J : CallSpec PROP Nm Expr Val}

/-- One step against `C ∪ J` into `W` is one step against `J` into `W`, if each call of `C` takes
one step against `J` (`hC`) and `W` has the law of bind (`hW`). -/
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

/-- The hypothesis of the closing theorem: one step against `C ∪ J` into the judgment against
`C ∪ J` is a judgment against `J` under every guarded hypothesis that contains the judgment against
`C ∪ J`, if each call of `C` takes one step against `J` into it (`hC`). -/
theorem wpStep_close
    (hC : ∀ E e Q, C.spec (fun a => pwp S d (C ∪ J) ⊥ a.1 a.2.1 a.2.2) E e Q ⊢
      wpStep S d J (fun a => pwp S d (C ∪ J) ⊥ a.1 a.2.1 a.2.2) (E, e, Q))
    {g : NSet Nm × Expr × (Val → PROP) → PROP}
    (hg : ∀ a, pwp S d (C ∪ J) ⊥ a.1 a.2.1 a.2.2 ⊢ g a) (a : NSet Nm × Expr × (Val → PROP)) :
    wpStep S d (C ∪ J) (fun a => pwp S d (C ∪ J) ⊥ a.1 a.2.1 a.2.2) a ⊢
      gwp S d J ⊥ g a.1 a.2.1 a.2.2 :=
  (wpStep_union (fun ctx _ _ _ _ => gwp_bind ctx) hC a).trans <|
    (wpStep_monotone (fun b => (hg b).trans gwp_base) a).trans gwp_step

/-- Closing a call specification: if each call of `C` takes one step against `J` into the judgment
against `C ∪ J`, that judgment is one against `J`. The step may be a call of `J`, so a specification
derived from another specification of the same operation closes over it. -/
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

/-- Closing two call specifications that call each other: each call of `C₁` takes one step against
`J`, each call of `C₂` one step against `C₁ ∪ J`, into the judgment against both. -/
theorem pwp_close_union {C₁ C₂ : CallSpec PROP Nm Expr Val}
    (h₁ : ∀ E e Q, C₁.spec (fun a => pwp S d (C₁ ∪ C₂ ∪ J) ⊥ a.1 a.2.1 a.2.2) E e Q ⊢
      wpStep S d J (fun a => pwp S d (C₁ ∪ C₂ ∪ J) ⊥ a.1 a.2.1 a.2.2) (E, e, Q))
    (h₂ : ∀ E e Q, C₂.spec (fun a => pwp S d (C₁ ∪ C₂ ∪ J) ⊥ a.1 a.2.1 a.2.2) E e Q ⊢
      wpStep S d (C₁ ∪ J) (fun a => pwp S d (C₁ ∪ C₂ ∪ J) ⊥ a.1 a.2.1 a.2.2) (E, e, Q))
    {E : NSet Nm} {e : Expr} {Φ : Val → PROP} :
    pwp S d (C₁ ∪ C₂ ∪ J) ⊥ E e Φ ⊢ pwp S d J ⊥ E e Φ :=
  pwp_close fun E e Q => or_elim (h₁ E e Q)
    ((h₂ E e Q).trans (wpStep_union (fun ctx _ _ _ _ => gwp_bind ctx) h₁ _))

/-- Closing a family of call specifications that call each other: each member, from its token, takes
one step against `J` into the judgment against the family and `J`. -/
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

end
