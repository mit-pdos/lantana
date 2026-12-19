module

public import NoStepIndex.ProgramLogic.WeakestPre.WeakestPre

/-! # Calls

The rule of a call (`CallSpec.gwp_call_le`), and the closing of a call specification `J'` over an
ambient one `J`: if each call of `J'` takes one step against `J` into the weakest precondition
against `J' ∪ J`, that weakest precondition is one against `J` alone (`CallSpec.pwp_close`). That
step, a step of the program or a call of `J`, is the guard. Parts that call each other are closed
together (`CallSpec.pwp_close_union`, `CallSpec.pwp_close_family`). See
`docs/consistent-knowledge.md` §1.6 and §2.2. -/

@[expose] public section

namespace NoStepIndex
open Iris BI Iris.Std.LawfulSet
open Iris.ProgramLogic Iris.ProgramLogic.Language
open ToVal (ofVal)
open Ordinals (Ordinal)

variable {B : Type} [UCMRA B] {GF : Type 1 → Type 1} [∀ X, UCMRA (GF X)]
  {U : Type 1 → Type 1} [InvIn GF U]
variable {Expr State Obs Val : Type _} [Language Expr State Obs Val] [ProgramG B GF State Val]

/-! ## The rule of a call -/

namespace CallSpec

section call

variable {β : Bound Ordinal.{0}} {d : Label Ordinal.{0} B GF U → iProp B GF}
  {J' : CallSpec B GF Expr Val} {E : NSet Name} {e : Expr} {Φ : Val → iProp B GF}

/-- A call is a step, so the weakest preconditions it mentions are at the guarded hypothesis. -/
theorem gwp_call_le {J : CallSpec B GF Expr Val}
    {r g : Conf B GF Expr Val → iProp B GF} (h : J' ≤ J) :
    J'.spec (gwpConf β d J g g) E e Φ ⊢ gwp β d J r g E e Φ :=
  (J'.mono_post fun _ => gwp_value).trans <| call_intro.trans <| (call_le h _).trans call_gwp

end call

/-! ## Closing a call specification -/

section close

variable {β : Bound Ordinal.{0}} {d : Label Ordinal.{0} B GF U → iProp B GF}
  {J' J : CallSpec B GF Expr Val}

theorem wpStep_union {W : Conf B GF Expr Val → iProp B GF}
    (hW : ∀ (ctx : Expr → Expr), Context ctx → ∀ E e Φ,
      W (E, e, fun v => W (E, ctx (ofVal v), Φ)) ⊢ W (E, ctx e, Φ))
    (hJ' : ∀ E e Q, J'.spec W E e Q ⊢ wpStep β d J W (E, e, Q))
    (a : Conf B GF Expr Val) : wpStep β d (J' ∪ J) W a ⊢ wpStep β d J W a := by
  obtain ⟨E, e, Φ⟩ := a
  refine wpStep_elim.trans ((fupd_mono ?_).trans fupd_trans)
  refine or_elim wpPre_wpStep ((call_union _).1.trans (or_elim ?_ call_wpStep))
  rw [call_eq]
  refine exists_elim fun ctx => exists_elim fun e' => pure_elim _ sep_elim_left fun h =>
    sep_elim_right.trans (pure_elim _ (J'.not_value _ _ _ _) fun hv => ?_)
  obtain ⟨hctx, rfl⟩ := h
  exact (hJ' _ _ _).trans <| sep_emp.2.trans <|
    wpStep_bind ctx hv subset_refl (fun _ => sep_emp.1.trans (hW ctx hctx _ _ _))
      fun _ => .rfl

theorem wpStep_close
    (hJ' : ∀ E e Q, J'.spec (pwpConf β d (J' ∪ J) ⊥) E e Q ⊢
      wpStep β d J (pwpConf β d (J' ∪ J) ⊥) (E, e, Q))
    {g : Conf B GF Expr Val → iProp B GF}
    (hg : ∀ a, pwpConf β d (J' ∪ J) ⊥ a ⊢ g a) (a : Conf B GF Expr Val) :
    wpStep β d (J' ∪ J) (pwpConf β d (J' ∪ J) ⊥) a ⊢
      gwpConf β d J ⊥ g a :=
  (wpStep_union (fun ctx _ _ _ _ => gwp_bind ctx) hJ' a).trans <|
    (wpStep_monotone (fun a' => (hg a').trans gwp_base) a).trans gwp_step

/-- The step may be a call of `J`, so a specification derived from another specification of the
same operation closes over it. -/
theorem pwp_close
    (hJ' : ∀ E e Q, J'.spec (pwpConf β d (J' ∪ J) ⊥) E e Q ⊢
      wpStep β d J (pwpConf β d (J' ∪ J) ⊥) (E, e, Q))
    {E : NSet Name} {e : Expr} {Φ : Val → iProp B GF} :
    pwp β d (J' ∪ J) ⊥ E e Φ ⊢ pwp β d J ⊥ E e Φ := by
  have h := Lattice.gpaco_bot_le_gpaco_bot_of_apply_le (F := wpStep β d (J' ∪ J))
    (F₀ := wpStep β d J) (clo := wpClo β d)
    wpStep_monotone wpStep_monotone wpClo_monotone fun g hg => by
      rw [← pwp_bot_eq_gpaco] at hg ⊢
      rw [← noHyp_eq_bot]
      exact wpStep_close hJ' hg
  rw [← pwp_bot_eq_gpaco, ← pwp_bot_eq_gpaco] at h
  exact h (E, e, Φ)

theorem pwp_close_union {J₁ J₂ : CallSpec B GF Expr Val}
    (h₁ : ∀ E e Q, J₁.spec (pwpConf β d (J₁ ∪ J₂ ∪ J) ⊥) E e Q ⊢
      wpStep β d J (pwpConf β d (J₁ ∪ J₂ ∪ J) ⊥) (E, e, Q))
    (h₂ : ∀ E e Q, J₂.spec (pwpConf β d (J₁ ∪ J₂ ∪ J) ⊥) E e Q ⊢
      wpStep β d (J₁ ∪ J) (pwpConf β d (J₁ ∪ J₂ ∪ J) ⊥) (E, e, Q))
    {E : NSet Name} {e : Expr} {Φ : Val → iProp B GF} :
    pwp β d (J₁ ∪ J₂ ∪ J) ⊥ E e Φ ⊢ pwp β d J ⊥ E e Φ :=
  pwp_close fun E e Q => or_elim (h₁ E e Q)
    ((h₂ E e Q).trans (wpStep_union (fun ctx _ _ _ _ => gwp_bind ctx) h₁ _))

theorem pwp_close_family {α : Type _} {tok : α → iProp B GF}
    {J' : α → CallSpec B GF Expr Val}
    (hJ' : ∀ i E e Q, tok i ∗ (J' i).spec
        (pwpConf β d (family tok J' ∪ J) ⊥) E e Q ⊢
      wpStep β d J (pwpConf β d (family tok J' ∪ J) ⊥) (E, e, Q))
    {E : NSet Name} {e : Expr} {Φ : Val → iProp B GF} :
    pwp β d (family tok J' ∪ J) ⊥ E e Φ ⊢ pwp β d J ⊥ E e Φ :=
  pwp_close fun E e Q => exists_elim fun i => hJ' i E e Q

end close

end CallSpec

end NoStepIndex

end
