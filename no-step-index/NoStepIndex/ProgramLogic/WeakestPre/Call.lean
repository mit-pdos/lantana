module

public import NoStepIndex.ProgramLogic.WeakestPre.WeakestPre

/-! # Calls

The rule of a call of a call specification `J'`, against every call specification `J` that contains
it, at all hypotheses: the call is a step, after which the guarded hypothesis is usable. The closing
of `J'` over an ambient call specification `J`: if each call of `J'` takes one step against `J` into
the weakest precondition against `J' ∪ J`, that weakest precondition is one against `J` alone. It
is the closing theorem of the coinduction (`Lattice.gpaco_bot_le_gpaco_bot_of_apply_le`) at the step
against `J' ∪ J`, the step against `J` and the closure of the weakest precondition. The step asked
before the weakest precondition against `J' ∪ J` is used, a step of the program or a call of `J`, is
the guard. Parts that call each other are closed together. See `docs/consistent-knowledge.md` §1.6
and §2.2.

## Main statements

`CallSpec.gwp_call_le`, `CallSpec.pwp_close`, `CallSpec.pwp_close_union`,
`CallSpec.pwp_close_family` -/

@[expose] public section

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

variable {S : NSet Nm} {d : K → PROP} {J' : CallSpec PROP Nm Expr Val} {E : NSet Nm} {e : Expr}
  {Φ : Val → PROP}

omit [BIAffine PROP] in
/-- The rule of a call against a call specification `J` that contains `J'`: a call that satisfies
`J'`, with the weakest preconditions that it mentions at the guarded hypothesis, satisfies `gwp`
against `J` at all hypotheses. -/
theorem gwp_call_le {J : CallSpec PROP Nm Expr Val} {r g : NSet Nm × Expr × (Val → PROP) → PROP}
    (h : J' ≤ J) :
    J'.spec (fun a => gwp S d J g g a.1 a.2.1 a.2.2) E e Φ ⊢ gwp S d J r g E e Φ :=
  (J'.mono_post fun _ => gwp_value).trans <| call_intro.trans <| (call_le h _).trans call_gwp

end call

/-! ## Closing a call specification -/

section close

variable {S : NSet Nm} {d : K → PROP} {J' J : CallSpec PROP Nm Expr Val}

/-- One step against `J' ∪ J` into `W` is one step against `J` into `W`, if each call of `J'` takes
one step against `J` (`hJ'`) and `W` has the law of bind (`hW`). -/
theorem wpStep_union {W : NSet Nm × Expr × (Val → PROP) → PROP}
    (hW : ∀ (ctx : Expr → Expr), Context ctx → ∀ E e Φ,
      W (E, e, fun v => W (E, ctx (ofVal v), Φ)) ⊢ W (E, ctx e, Φ))
    (hJ' : ∀ E e Q, J'.spec W E e Q ⊢ wpStep S d J W (E, e, Q))
    (a : NSet Nm × Expr × (Val → PROP)) : wpStep S d (J' ∪ J) W a ⊢ wpStep S d J W a := by
  obtain ⟨E, e, Φ⟩ := a
  refine wpStep_elim.trans ((fupd_mono ?_).trans fupd_trans)
  refine or_elim wpPre_wpStep ((call_union _).1.trans (or_elim ?_ call_wpStep))
  rw [call_eq]
  refine exists_elim fun ctx => exists_elim fun e' => pure_elim _ sep_elim_left fun h =>
    sep_elim_right.trans (pure_elim _ (J'.not_value _ _ _ _) fun hv => ?_)
  obtain ⟨hctx, rfl⟩ := h
  exact (hJ' _ _ _).trans <| sep_emp.2.trans <|
    wpStep_bind ctx hv (NSet.Subset.refl E) (fun _ => sep_emp.1.trans (hW ctx hctx _ _ _))
      fun _ => .rfl

/-- The hypothesis of the closing theorem: one step against `J' ∪ J` into the weakest precondition
against `J' ∪ J` is a weakest precondition against `J` at every guarded hypothesis that contains the
weakest precondition against `J' ∪ J`, if each call of `J'` takes one step against `J` into it
(`hJ'`). -/
theorem wpStep_close
    (hJ' : ∀ E e Q, J'.spec (fun a => pwp S d (J' ∪ J) ⊥ a.1 a.2.1 a.2.2) E e Q ⊢
      wpStep S d J (fun a => pwp S d (J' ∪ J) ⊥ a.1 a.2.1 a.2.2) (E, e, Q))
    {g : NSet Nm × Expr × (Val → PROP) → PROP}
    (hg : ∀ a, pwp S d (J' ∪ J) ⊥ a.1 a.2.1 a.2.2 ⊢ g a) (a : NSet Nm × Expr × (Val → PROP)) :
    wpStep S d (J' ∪ J) (fun a => pwp S d (J' ∪ J) ⊥ a.1 a.2.1 a.2.2) a ⊢
      gwp S d J ⊥ g a.1 a.2.1 a.2.2 :=
  (wpStep_union (fun ctx _ _ _ _ => gwp_bind ctx) hJ' a).trans <|
    (wpStep_monotone (fun a' => (hg a').trans gwp_base) a).trans gwp_step

/-- Closing a call specification: if each call of `J'` takes one step against `J` into the weakest
precondition against `J' ∪ J`, that weakest precondition is one against `J`. The step may be a call
of `J`, so a specification derived from another specification of the same operation closes over it.
-/
theorem pwp_close
    (hJ' : ∀ E e Q, J'.spec (fun a => pwp S d (J' ∪ J) ⊥ a.1 a.2.1 a.2.2) E e Q ⊢
      wpStep S d J (fun a => pwp S d (J' ∪ J) ⊥ a.1 a.2.1 a.2.2) (E, e, Q))
    {E : NSet Nm} {e : Expr} {Φ : Val → PROP} :
    pwp S d (J' ∪ J) ⊥ E e Φ ⊢ pwp S d J ⊥ E e Φ := by
  have h := Lattice.gpaco_bot_le_gpaco_bot_of_apply_le (F := wpStep S d (J' ∪ J))
    (F₀ := wpStep S d J) (clo := wpClo S d)
    wpStep_monotone wpStep_monotone wpClo_monotone fun g hg => by
      rw [← pwp_bot_eq_gpaco] at hg ⊢
      rw [← noHyp_eq_bot]
      exact wpStep_close hJ' hg
  rw [← pwp_bot_eq_gpaco, ← pwp_bot_eq_gpaco] at h
  exact h (E, e, Φ)

/-- Closing two call specifications that call each other: each call of `J₁` takes one step against
`J`, each call of `J₂` one step against `J₁ ∪ J`, into the weakest precondition against both. -/
theorem pwp_close_union {J₁ J₂ : CallSpec PROP Nm Expr Val}
    (h₁ : ∀ E e Q, J₁.spec (fun a => pwp S d (J₁ ∪ J₂ ∪ J) ⊥ a.1 a.2.1 a.2.2) E e Q ⊢
      wpStep S d J (fun a => pwp S d (J₁ ∪ J₂ ∪ J) ⊥ a.1 a.2.1 a.2.2) (E, e, Q))
    (h₂ : ∀ E e Q, J₂.spec (fun a => pwp S d (J₁ ∪ J₂ ∪ J) ⊥ a.1 a.2.1 a.2.2) E e Q ⊢
      wpStep S d (J₁ ∪ J) (fun a => pwp S d (J₁ ∪ J₂ ∪ J) ⊥ a.1 a.2.1 a.2.2) (E, e, Q))
    {E : NSet Nm} {e : Expr} {Φ : Val → PROP} :
    pwp S d (J₁ ∪ J₂ ∪ J) ⊥ E e Φ ⊢ pwp S d J ⊥ E e Φ :=
  pwp_close fun E e Q => or_elim (h₁ E e Q)
    ((h₂ E e Q).trans (wpStep_union (fun ctx _ _ _ _ => gwp_bind ctx) h₁ _))

/-- Closing a family of call specifications that call each other: each member, from its token, takes
one step against `J` into the weakest precondition against the family and `J`. -/
theorem pwp_close_family {α : Type _} {tok : α → PROP} {J' : α → CallSpec PROP Nm Expr Val}
    (hJ' : ∀ i E e Q, tok i ∗ (J' i).spec
        (fun a => pwp S d (family tok J' ∪ J) ⊥ a.1 a.2.1 a.2.2) E e Q ⊢
      wpStep S d J (fun a => pwp S d (family tok J' ∪ J) ⊥ a.1 a.2.1 a.2.2) (E, e, Q))
    {E : NSet Nm} {e : Expr} {Φ : Val → PROP} :
    pwp S d (family tok J' ∪ J) ⊥ E e Φ ⊢ pwp S d J ⊥ E e Φ :=
  pwp_close fun E e Q => exists_elim fun i => hJ' i E e Q

end close

end CallSpec

end NoStepIndex

end
