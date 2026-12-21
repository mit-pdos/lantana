/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ProgramLogic.WeakestPre.WeakestPre

/-! # Calls

The rule of a call (`LCallSpec.glwp_call_le`) and of a call of an operation given by triples
(`LCallSpec.glwp_call_triples`), and the closing of a call specification `J'` over an ambient one
`J`: if each call of `J'` takes one step against `J` into the weakest precondition against
`J' ∪ J`, that weakest precondition is one against `J` alone (`LCallSpec.plwp_close`). That step,
a step of the program or a call of `J`, is the guard. Parts that call each other are closed
together (`LCallSpec.plwp_close_union`, `LCallSpec.plwp_close_family`). See
`docs/program-logic.md`, §2.4.

## Main statements
`LCallSpec.glwp_call_le`, `LCallSpec.glwp_call_triples`, `LCallSpec.lwpStep_close`,
`LCallSpec.plwp_close`, `LCallSpec.plwp_close_union`, `LCallSpec.plwp_close_family` -/

@[expose] public noncomputable section

namespace Lantana

open Iris Iris.BI Iris.ProofMode Iris.Std.LawfulSet NoStepIndex
open Iris.ProgramLogic (toVal Language EvContext)
open Iris.ProgramLogic.EvContext (fill)
open Iris.ProgramLogic.ToVal (ofVal)
open Lantana.Model
open Ordinals (Ordinal)

variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)]
  {U : Type 3 → Type 3} [InvIn GF U] {Idx : Type} [ModelIn Idx B]
variable {Expr State Event Val Ectx : Type} [Language Expr State Event Val]
  [EvContext Expr Ectx] [TraceIn Expr State Event B] [LProgramG B GF Expr State Event Val]
  [Crash Expr State Event Val] [Fairness.Assumptions Idx Expr State]

namespace LCallSpec

/-! ## The rule of a call -/

section call

variable {β : Bound Ordinal.{2}} {d : Label Ordinal.{2} B GF U → iProp B GF}
  {J' J : LCallSpec B GF Expr Val} {r g : LConf B GF Expr Val → iProp B GF} {i : ThreadId}
  {E : NSet Name} {e : Expr} {Φ : Val → iProp B GF}

/-- A call is a step, so the weakest preconditions it mentions are at the guarded hypothesis. -/
theorem glwp_call_le (h : J' ≤ J) :
    J'.spec (glwpConf β d J g g) i E e Φ ⊢ glwp β d J r g i E e Φ :=
  (J'.mono_post fun _ => glwp_value).trans <| call_intro.trans <| (call_le h _).trans call_glwp

/-- A call of an operation given by triples: the caller gives the index of the call, its
precondition and the continuation. -/
theorem glwp_call_triples {α : Type _} {P : α → ThreadId → iProp B GF} {op : α → Expr}
    {M : α → NSet Name} {Q : α → ThreadId → Val → iProp B GF} (h : triples P op M Q ≤ J)
    (a : α) (hE : M a ⊆ E) (hv : toVal (op a) = none) :
    P a i ∗ (∀ v, Q a i v -∗ Φ v) ⊢ glwp β d J r g i E (op a) Φ := by
  iintro ⟨HP, HΦ⟩
  iapply glwp_call_le h
  iexists a
  iframe HP HΦ
  ipureintro
  exact ⟨rfl, hE, hv⟩

end call

/-! ## Closing a call specification -/

section close

variable {β : Bound Ordinal.{2}} {d : Label Ordinal.{2} B GF U → iProp B GF}
  {J' J : LCallSpec B GF Expr Val}

/-- One step against `J' ∪ J` into `W` is one step against `J` into `W`, if each call of `J'`
takes one step against `J` (`hJ'`) and `W` has the law of bind (`hW`). -/
theorem lwpStep_union {W : LConf B GF Expr Val → iProp B GF}
    (hW : ∀ K : Ectx, Language.Context (fill (Expr := Expr) K) → ∀ i E e Φ,
      W (i, E, e, fun v => W (i, E, fill K (ofVal v), Φ)) ⊢ W (i, E, fill K e, Φ))
    (hJ' : ∀ i E e Q, J'.spec W i E e Q ⊢ lwpStep β d J W (i, E, e, Q))
    (a : LConf B GF Expr Val) : lwpStep β d (J' ∪ J) W a ⊢ lwpStep β d J W a := by
  obtain ⟨i, E, e, Φ⟩ := a
  cases he : toVal e with
  | some v => rw [lwpStep_of_toVal_some he, lwpStep_of_toVal_some he]
  | none =>
    rw [lwpStep_of_toVal_none he]
    refine (lwp.mupdAt_mono ?_).trans (mupdAt_lwpStep he)
    refine or_elim lwpPre_lwpStep ((call_union _).1.trans (or_elim ?_ call_lwpStep))
    rw [call_eq]
    refine exists_elim fun K => exists_elim fun e' => pure_elim _ sep_elim_left fun h =>
      sep_elim_right.trans (pure_elim _ (J'.not_value _ _ _ _ _) fun hv => ?_)
    obtain ⟨hK, rfl⟩ := h
    exact (hJ' _ _ _ _).trans <| sep_emp.2.trans <|
      lwpStep_bind K hv subset_refl (fun _ => sep_emp.1.trans (hW K hK _ _ _ _)) fun _ => .rfl

/-- The closing theorem at one step: one step against `J' ∪ J` of the weakest precondition against
`J' ∪ J` is a weakest precondition against `J` under every guarded hypothesis that contains it,
if each call of `J'` takes one step against `J` into it (`hJ'`). -/
theorem lwpStep_close
    (hJ' : ∀ i E e Q, J'.spec (plwpConf β d (J' ∪ J) ⊥) i E e Q ⊢
      lwpStep β d J (plwpConf β d (J' ∪ J) ⊥) (i, E, e, Q))
    {g : LConf B GF Expr Val → iProp B GF}
    (hg : ∀ a, plwpConf β d (J' ∪ J) ⊥ a ⊢ g a) (a : LConf B GF Expr Val) :
    lwpStep β d (J' ∪ J) (plwpConf β d (J' ∪ J) ⊥) a ⊢ glwpConf β d J ⊥ g a :=
  (lwpStep_union (fun K _ _ _ _ _ => glwp_bind K) hJ' a).trans <|
    (lwpStep_monotone (fun a' => (hg a').trans glwp_base) a).trans glwp_step

/-- Closing a call specification. The step may be a call of `J`, so a specification derived from
another specification of the same operation closes over it. -/
theorem plwp_close
    (hJ' : ∀ i E e Q, J'.spec (plwpConf β d (J' ∪ J) ⊥) i E e Q ⊢
      lwpStep β d J (plwpConf β d (J' ∪ J) ⊥) (i, E, e, Q))
    {i : ThreadId} {E : NSet Name} {e : Expr} {Φ : Val → iProp B GF} :
    plwp β d (J' ∪ J) ⊥ i E e Φ ⊢ plwp β d J ⊥ i E e Φ := by
  have h := Lattice.gpaco_bot_le_gpaco_bot_of_apply_le (F := lwpStep β d (J' ∪ J))
    (F₀ := lwpStep β d J) (clo := lwpClo (Ectx := Ectx) β d)
    lwpStep_monotone lwpStep_monotone lwpClo_monotone fun g hg => by
      rw [← plwp_bot_eq_gpaco] at hg ⊢
      rw [← noHyp_eq_bot]
      exact lwpStep_close hJ' hg
  rw [← plwp_bot_eq_gpaco, ← plwp_bot_eq_gpaco] at h
  exact h (i, E, e, Φ)

/-- Closing two call specifications that call each other: the calls of `J₁` take one step
against `J`, those of `J₂` against `J₁ ∪ J`. -/
theorem plwp_close_union {J₁ J₂ : LCallSpec B GF Expr Val}
    (h₁ : ∀ i E e Q, J₁.spec (plwpConf β d (J₁ ∪ J₂ ∪ J) ⊥) i E e Q ⊢
      lwpStep β d J (plwpConf β d (J₁ ∪ J₂ ∪ J) ⊥) (i, E, e, Q))
    (h₂ : ∀ i E e Q, J₂.spec (plwpConf β d (J₁ ∪ J₂ ∪ J) ⊥) i E e Q ⊢
      lwpStep β d (J₁ ∪ J) (plwpConf β d (J₁ ∪ J₂ ∪ J) ⊥) (i, E, e, Q))
    {i : ThreadId} {E : NSet Name} {e : Expr} {Φ : Val → iProp B GF} :
    plwp β d (J₁ ∪ J₂ ∪ J) ⊥ i E e Φ ⊢ plwp β d J ⊥ i E e Φ :=
  plwp_close fun i E e Q => or_elim (h₁ i E e Q)
    ((h₂ i E e Q).trans (lwpStep_union (fun K _ _ _ _ _ => glwp_bind K) h₁ _))

/-- Closing a family of call specifications over tokens: each member, with its token, takes one
step against `J`. -/
theorem plwp_close_family {α : Type _} {tok : α → iProp B GF}
    {J' : α → LCallSpec B GF Expr Val}
    (hJ' : ∀ a i E e Q, tok a ∗ (J' a).spec (plwpConf β d (family tok J' ∪ J) ⊥) i E e Q ⊢
      lwpStep β d J (plwpConf β d (family tok J' ∪ J) ⊥) (i, E, e, Q))
    {i : ThreadId} {E : NSet Name} {e : Expr} {Φ : Val → iProp B GF} :
    plwp β d (family tok J' ∪ J) ⊥ i E e Φ ⊢ plwp β d J ⊥ i E e Φ :=
  plwp_close fun i E e Q => exists_elim fun a => hJ' a i E e Q

end close

end LCallSpec

end Lantana

end
