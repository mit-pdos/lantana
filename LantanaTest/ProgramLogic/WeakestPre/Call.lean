/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LantanaTest.ProgramLogic.WeakestPre.Lang
public import Lantana.ProgramLogic.WeakestPre.Call

/-! # Tests of calls and closing

Over any language: a call of a part of a union, a client that calls an operation given by triples
in an evaluation context, two specifications closed together and a family over tokens closed. At
the language of workers (`LantanaTest/ProgramLogic/WeakestPre/Lang.lean`): a higher-order
operation whose caller hands over a callback, client code against the union, implemented by calls
of a primitive and closed by `plwp_close`.
See `Lantana/ProgramLogic/WeakestPre/Call.lean`. -/

@[expose] public noncomputable section

namespace LantanaTest.ProgramLogic.WeakestPre.Call

open Iris Iris.BI Iris.ProofMode Iris.Std.LawfulSet NoStepIndex Lantana Lantana.Model
open Iris.ProgramLogic (toVal Language EvContext)
open Iris.ProgramLogic.EvContext (fill)
open Iris.ProgramLogic.ToVal (ofVal)
open Ordinals (Ordinal)

section General

variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)]
  {U : Type 3 → Type 3} [InvIn GF U] {Idx : Type} [ModelIn Idx B]
variable {Expr State Event Val Ectx : Type} [Language Expr State Event Val]
  [EvContext Expr Ectx] [TraceIn Expr State Event B] [LProgramG B GF Expr State Event Val]
  [Crash Expr State Event Val] [Fairness.Assumptions Idx Expr State]
variable {β : Bound Ordinal.{2}} {d : Label Ordinal.{2} B GF U → iProp B GF}
  {J C₁ C₂ C₃ : LCallSpec B GF Expr Val} {r g : LConf B GF Expr Val → iProp B GF}
  {i : ThreadId} {E : NSet Name} {e : Expr} {Φ : Val → iProp B GF}

/-- A client calls the middle part of a union of three specifications. -/
example :
    C₂.spec (glwpConf (Ectx := Ectx) β d (C₁ ∪ C₂ ∪ C₃) g g) i E e Φ ⊢
      glwp β d (C₁ ∪ C₂ ∪ C₃) r g i E e Φ :=
  LCallSpec.glwp_call_le (LCallSpec.le_trans LCallSpec.le_union_right LCallSpec.le_union_left)

/-! ## An operation given by triples and a client -/

variable {α : Type} {op : α → Expr} {P : α → ThreadId → iProp B GF}
  {Q : α → ThreadId → Val → iProp B GF}

/-- The specification of the operation `op`: from `P a i`, thread `i` gets `v` with `Q a i v`,
at every mask. -/
abbrev opSpec (op : α → Expr) (P : α → ThreadId → iProp B GF)
    (Q : α → ThreadId → Val → iProp B GF) : LCallSpec B GF Expr Val :=
  LCallSpec.triples P op (fun _ => ∅) Q

/-- A client against the specification of `op` and `J`: it calls `op a` in the context `K` and
continues as the wand says. -/
theorem client (K : Ectx) [Language.Context (fill (Expr := Expr) K)] (a : α)
    (hv : toVal (op a) = none) :
    P a i ∗ (∀ v, Q a i v -∗ plwp β d (opSpec op P Q ∪ J) ⊥ i E (fill K (ofVal v)) Φ) ⊢
      plwp β d (opSpec op P Q ∪ J) ⊥ i E (fill K (op a)) Φ := by
  iintro ⟨HP, Hk⟩
  iapply glwp_bind K
  iapply LCallSpec.glwp_call_triples LCallSpec.le_union_left a empty_subset hv
  iframe HP
  iexact Hk

/-! ## Closing -/

/-- Two specifications closed together, each call taking one step against what is left: the calls
of `C₁` against `J`, those of `C₂` against `C₁ ∪ J`. -/
example
    (h₁ : ∀ i E e Q, C₁.spec (plwpConf (Ectx := Ectx) β d (C₁ ∪ C₂ ∪ J) ⊥) i E e Q ⊢
      lwpStep β d J (plwpConf β d (C₁ ∪ C₂ ∪ J) ⊥) (i, E, e, Q))
    (h₂ : ∀ i E e Q, C₂.spec (plwpConf (Ectx := Ectx) β d (C₁ ∪ C₂ ∪ J) ⊥) i E e Q ⊢
      lwpStep β d (C₁ ∪ J) (plwpConf β d (C₁ ∪ C₂ ∪ J) ⊥) (i, E, e, Q)) :
    plwp β d (C₁ ∪ C₂ ∪ J) ⊥ i E e Φ ⊢ plwp β d J ⊥ i E e Φ :=
  LCallSpec.plwp_close_union h₁ h₂

/-- A family over tokens closed: each call of `C a` with the token `tok a` takes one step against
`J`. -/
example {tok : α → iProp B GF} {C : α → LCallSpec B GF Expr Val}
    (hC : ∀ a i E e Q,
      tok a ∗ (C a).spec (plwpConf (Ectx := Ectx) β d (LCallSpec.family tok C ∪ J) ⊥) i E e Q ⊢
        lwpStep β d J (plwpConf β d (LCallSpec.family tok C ∪ J) ⊥) (i, E, e, Q)) :
    plwp β d (LCallSpec.family tok C ∪ J) ⊥ i E e Φ ⊢ plwp β d J ⊥ i E e Φ :=
  LCallSpec.plwp_close_family hC

/-- The client closed by an implementation of each call of `op` that is a call of `J` with the
precondition `R a i` and the same postcondition. -/
example {R : α → ThreadId → iProp B GF} (hJ : opSpec op R Q ≤ J) (K : Ectx)
    [Language.Context (fill (Expr := Expr) K)] (a : α) (hv : toVal (op a) = none)
    (hPR : ∀ a i, P a i ⊢ R a i) :
    P a i ∗ (∀ v, Q a i v -∗ plwp β d (opSpec op P Q ∪ J) ⊥ i E (fill K (ofVal v)) Φ) ⊢
      plwp β d J ⊥ i E (fill K (op a)) Φ := by
  refine (client K a hv).trans (LCallSpec.plwp_close fun i E e Ψ => ?_)
  refine Entails.trans ?_ call_lwpStep
  refine Entails.trans ?_ LCallSpec.call_intro
  iintro ⟨%a, HP, %h, HΨ⟩
  iapply hJ _ i E e _
  iexists a
  iframe %h
  isplitl [HP]
  · iapply hPR $$ HP
  · iintro %v HQ
    iapply glwp_value
    iapply HΨ $$ HQ

end General

/-! ## A callback at the language of workers

The primitive `step` is a call of `work (n + 1)` that continues as `work n`: its caller hands over
the weakest precondition of `work n`, at a smaller mask, in the precondition. The higher-order
operation `skip` is a call of `work (n + 2)` that runs the caller's callback `work n`, client code
against `skip ∪ step`. Each call of `skip` is implemented by a call of `step` whose callback is
another call of `step`, and closed by `plwp_close`. -/

section Workers

open LantanaTest.ProgramLogic.WeakestPre.Lang

variable {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)] {U : Type 3 → Type 3} [InvIn GF U]
  {β : Bound Ordinal.{2}} {d : Label Ordinal.{2} Base GF U → iProp Base GF} {i : ThreadId}
  {E : NSet Name} {Φ : Unit → iProp Base GF}

/-- The calls of `work (n + k)` whose caller hands over the weakest precondition of `work n` at a
smaller mask, at a postcondition that implies that of the call. -/
abbrev skipSpec (k : Nat) : LCallSpec Base GF Exp Unit where
  spec W i E e Q := iprop(∃ (n : Nat) (E₀ : NSet Name) (Ψ : Unit → iProp Base GF),
    ⌜e = .work (n + k) ∧ E₀ ⊆ E⌝ ∗ W (i, E₀, .work n, Ψ) ∗ ∀ v, Ψ v -∗ Q v)
  mono _ _ hW i _ _ _ := exists_mono fun n => exists_mono fun E₀ => exists_mono fun Ψ =>
    sep_mono_right (sep_mono_left (hW (i, E₀, .work n, Ψ)))
  wand _ _ _ _ _ _ := by
    iintro ⟨⟨%n, %E₀, %Ψ, %h, H, HQ⟩, HQ'⟩
    iexists n, E₀, Ψ
    iframe %h H
    iintro %v HΨ
    iapply HQ'
    iapply HQ $$ HΨ
  not_value _ _ _ _ _ := by
    iintro ⟨%n, %E₀, %Ψ, %h, -⟩
    ipureintro
    obtain ⟨rfl, -⟩ := h
    rfl
  mask_mono _ _ _ _ _ _ hE := by
    iintro ⟨%n, %E₀, %Ψ, %h, H⟩
    iexists n, E₀, Ψ
    iframe H
    ipureintro
    exact ⟨h.1, subset_trans h.2 hE⟩

/-- The primitive: a call of `work (n + 1)` continues as `work n`. -/
abbrev step : LCallSpec Base GF Exp Unit := skipSpec 1

/-- The higher-order operation: a call of `work (n + 2)` runs the callback `work n`. -/
abbrev skip : LCallSpec Base GF Exp Unit := skipSpec 2

/-- A call of `skip` is a call of `step` whose callback, `work (n + 1)`, is a call of `step`
whose callback is the caller's. -/
theorem skip_implemented (i : ThreadId) (E : NSet Name) (e : Exp) (Q : Unit → iProp Base GF) :
    (skip (GF := GF)).spec (plwpConf β d (skip ∪ step) ⊥) i E e Q ⊢
      lwpStep β d step (plwpConf β d (skip ∪ step) ⊥) (i, E, e, Q) := by
  refine Entails.trans ?_ (call_lwpStep (Ectx := Unit))
  refine Entails.trans ?_ LCallSpec.call_intro
  iintro ⟨%n, %E₀, %Ψ, %h, H, HΨ⟩
  obtain ⟨rfl, hE⟩ := h
  iexists n + 1, E, Q
  isplitr
  · ipureintro
    exact ⟨rfl, subset_refl⟩
  isplitl
  · iapply LCallSpec.glwp_call_le LCallSpec.le_union_right
    iexists n, E₀, Ψ
    iframe H HΨ
    ipureintro
    exact ⟨rfl, hE⟩
  · iintro %v HQ
    iapply glwp_value
    iexact HQ

/-- A client of `skip` that hands over the callback `work n`, closed at `step`. -/
example (n : Nat) :
    plwp β d (skip ∪ step) ⊥ i E (.work n) Φ ⊢ plwp β d step ⊥ i E (.work (n + 2)) Φ := by
  refine Entails.trans ?_ (LCallSpec.plwp_close skip_implemented)
  iintro H
  iapply LCallSpec.glwp_call_le LCallSpec.le_union_left
  iexists n, E, Φ
  iframe H
  isplitr
  · ipureintro
    exact ⟨rfl, subset_refl⟩
  · iintro %v HΦ
    iexact HΦ

end Workers

end LantanaTest.ProgramLogic.WeakestPre.Call

end
