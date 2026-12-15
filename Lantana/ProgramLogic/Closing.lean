/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ProgramLogic.Call

/-! # Closing a call specification

Client code against `C ∪ J` is client code against `J` when each call of `C` takes one step
against `J` into client code against `C ∪ J` (`lwp.CallSpec_gen.lwp_close`, by
`Lattice.gpaco_bot_le_gpaco_bot_of_apply_le`); the step may be a call of `J`. The form users apply
is `lwp_close_guarded`: the implementation of a call is a judgment against `J` whose guarded
hypothesis is client code against `C ∪ J`, so that after its first step it may run callbacks or
call `C` again. Then two specifications that call each other (`lwp_close_union`), a family over
tokens (`lwp_close_family`), an implementation that holds a persistent frame `R`
(`lwp_close_frame`, by `Lattice.gpaco_bot_sim` along `R ∗ ·`, when the calls of `J` keep `R`:
`lwp.CallSpec_gen.Frames`), and specifications given by triples implemented by plain triples
(`lwp_close_triples`, `lwp_close_triples_frame`).

A library states that it implements its specification `C` by `C.Implemented s` (client code
against `C ∪ J` is client code against `J`, for every `J`), or by `C.ImplementedBy s R` when the
implementation holds a persistent handle `R X` at a family `X` of client code. Both are built from
plain triples (`Implemented.triples`, `ImplementedBy.triples`) and unions, and used through a
`Sub` instance (`Implemented.close`, `Implemented.close_empty`, and the same for `ImplementedBy`).
When an implementation runs client code against `C ∪ J` itself (a callback, a call of `C`), the
lemmas `lwp_close_guarded`, `lwp_close_frame`, `lwp_close_union` and `lwp_close_family` remain the
tools. -/

@[expose] public noncomputable section

namespace Lantana

open Iris Iris.BI Iris.ProofMode NoStepIndex
open Iris.ProgramLogic (ToVal toVal Language EvContext EvContextOps)
open Iris.ProgramLogic.EvContext (fill)
open scoped NoStepIndex.Lattice

/-! ## Specifications that keep a frame -/

namespace lwp.CallSpec_gen

section frames

variable {Expr Val : Type} {PROP : Type _} [BI PROP] [ToVal Expr Val] {R : PROP}

/-- `J` keeps `R`: `R` and a call that satisfies `J` give a call that satisfies `J` whose weakest
preconditions hold `R`. -/
def Frames (R : PROP) (J : CallSpec_gen Expr Val PROP) : Prop :=
  ∀ W i E e Q, R ∗ J.spec W i E e Q ⊢ J.spec (fun a => iprop(R ∗ W a)) i E e Q

/-- A specification that does not use the weakest preconditions it is given keeps every frame. -/
theorem Frames.of_const [BIAffine PROP] {J : CallSpec_gen Expr Val PROP}
    (h : ∀ W W' i E e Q, J.spec W i E e Q ⊢ J.spec W' i E e Q) : J.Frames R :=
  fun _ i E e Q => sep_elim_right.trans (h _ _ i E e Q)

theorem Frames.empty [BIAffine PROP] : (∅ : CallSpec_gen Expr Val PROP).Frames R :=
  Frames.of_const fun _ _ _ _ _ _ => .rfl

theorem Frames.union {C J : CallSpec_gen Expr Val PROP} (hC : C.Frames R) (hJ : J.Frames R) :
    (C ∪ J).Frames R :=
  fun W i E e Q => sep_or_left.1.trans (or_mono (hC W i E e Q) (hJ W i E e Q))

theorem Frames.family {H : Type _} {tok : H → PROP} {C : H → CallSpec_gen Expr Val PROP}
    (h : ∀ x, (C x).Frames R) : (family tok C).Frames R :=
  fun W i E e Q => sep_exists_left.1.trans <| exists_mono fun x =>
    sep_left_comm.1.trans (sep_mono_right (h x W i E e Q))

/-- A specification given by triples keeps every frame that its precondition keeps. -/
theorem Frames.triples [BIAffine PROP] {A : Type _}
    {pre : Hyp_gen Expr Val PROP → A → ThreadId → PROP} {call : A → Expr} {M : A → CoPset}
    {post : A → ThreadId → Val → PROP}
    {hpre : ∀ ⦃W W' : Hyp_gen Expr Val PROP⦄, (∀ a, W a ⊢ W' a) → ∀ a i, pre W a i ⊢ pre W' a i}
    (h : ∀ W a i, R ∗ pre W a i ⊢ pre (fun b => iprop(R ∗ W b)) a i) :
    (triples pre call M post hpre).Frames R :=
  fun W i _ _ _ => sep_exists_left.1.trans <| exists_mono fun a =>
    sep_assoc.2.trans (sep_mono_left (h W a i))

end frames

end lwp.CallSpec_gen

section Lwp

variable {Expr State Event Val Ectx : Type} {PROP : Type _} {G : GSig} {Nm K : Type _}
  [LogicG PROP G Nm K] {Lv : Type _}
variable [Λ : Language Expr State Event Val] [EvContext Expr Ectx] {Idx : Type} [DecGS PROP K]
  [ModelGS_gen Idx G] [Fairness.Assumptions Idx Expr State]
variable [Crash Expr State Event Val] [L : LantanaGS_gen Expr State Event Val Lv PROP]
  [TemporalInterp_gen Expr State Event PROP]

open lwp.Internal

/-! ## `R ∗ ·` on families -/

section sepHyp

variable {s : Stuckness} {R : PROP}

omit [DecGS PROP K] in
private theorem sep_bigSepL_persistent [Persistent R] {l : List Expr}
    {Ψ : Nat → Expr → PROP} :
    R ∗ ([∗list] j ↦ x ∈ l, Ψ j x) ⊢ [∗list] j ↦ x ∈ l, iprop(R ∗ Ψ j x) := by
  iintro ⟨#HR, H⟩
  iapply BigSepL.bigSepL_impl $$ H
  iintro !> %j %x %_ Hx
  isplitr
  · iexact HR
  · iexact Hx

/-- One step of the program with a persistent `R` framed is a step whose continuation and forked
threads carry `R`; at a value, `R` is dropped. -/
theorem lwp.pre_sep_persistent [Persistent R] {i : ThreadId} {E : CoPset} {e : Expr}
    {Φ : Val → PROP} {X : ThreadId → CoPset → Expr → (Val → PROP) → PROP} :
    R ∗ lwp.pre s X i E e Φ ⊢ lwp.pre s (fun i E e Φ => iprop(R ∗ X i E e Φ)) i E e Φ := by
  iintro ⟨#HR, Hpre⟩
  unfold lwp.pre
  cases toVal e with
  | some v => iexact Hpre
  | none =>
    iapply lwp.step_mono $$ [] Hpre
    iintro %e₂ %len %efs ⟨Hx, Hefs⟩
    isplitl [Hx]
    · isplitr
      · iexact HR
      · iexact Hx
    · iapply sep_bigSepL_persistent
      isplitr
      · iexact HR
      · iexact Hefs

/-- `R ∗ ·` on families. -/
abbrev lwp.sepHyp (R : PROP) (X : lwp.Hyp_gen Expr Val PROP) : lwp.Hyp_gen Expr Val PROP :=
  fun a => iprop(R ∗ X a)

/-- `R -∗ ·` on families, the right adjoint of `lwp.sepHyp R`. -/
abbrev lwp.wandHyp (R : PROP) (Y : lwp.Hyp_gen Expr Val PROP) : lwp.Hyp_gen Expr Val PROP :=
  fun a => iprop(R -∗ Y a)

omit [DecGS PROP K] in
theorem lwp.sepHyp_le_iff (X Y : lwp.Hyp_gen Expr Val PROP) :
    lwp.sepHyp R X ≤ Y ↔ X ≤ lwp.wandHyp R Y := by
  rw [Lattice.pi_le_iff_entails, Lattice.pi_le_iff_entails]
  exact ⟨fun h a => wand_intro (sep_comm.1.trans (h a)), fun h a => wand_elim_swap (h a)⟩

omit [Fairness.Assumptions Idx Expr State] [DecGS PROP K]
  [Crash Expr State Event Val] L in
/-- `R ∗ ·` commutes with bind (`R` persistent: it goes to the expression and to the
continuation). -/
theorem lwp.bindClo_sepHyp [Persistent R] (W : lwp.Hyp_gen Expr Val PROP) :
    lwp.sepHyp R (lwp.bindClo W) ≤ lwp.bindClo (lwp.sepHyp R W) :=
  Lattice.pi_le_iff_entails.2 fun ⟨i, E, e', Φ⟩ => by
  dsimp only [lwp.bindClo, lwp.sepHyp]
  iintro ⟨#HR, %K, %E', %e, %Ψ, %h, H, HK⟩
  iexists K, E', e, Ψ
  isplitr
  · ipureintro
    exact h
  isplitl [H]
  · isplitr
    · iexact HR
    · iexact H
  · iintro %v HΨ
    isplitr
    · iexact HR
    · iapply HK $$ HΨ

omit [Fairness.Assumptions Idx Expr State] in
theorem lwp.weakenClo_sepHyp (W : lwp.Hyp_gen Expr Val PROP) :
    lwp.sepHyp R (lwp.weakenClo W) ≤ lwp.weakenClo (lwp.sepHyp R W) :=
  Lattice.pi_le_iff_entails.2 fun ⟨i, E, e, Φ⟩ => by
  dsimp only [lwp.weakenClo, lwp.sepHyp]
  iintro ⟨HR, %E', %Ψ, %h, H, HK⟩
  iexists E', Ψ
  isplitr
  · ipureintro
    exact h
  isplitl [HR H]
  · isplitl [HR]
    · iexact HR
    · iexact H
  · iexact HK

omit [Fairness.Assumptions Idx Expr State] in
theorem lwp.mupdClo_sepHyp (W : lwp.Hyp_gen Expr Val PROP) :
    lwp.sepHyp R (lwp.mupdClo W) ≤ lwp.mupdClo (lwp.sepHyp R W) :=
  Lattice.pi_le_iff_entails.2 fun ⟨_, _, _, _⟩ => mupd_frame_left

omit [Fairness.Assumptions Idx Expr State] in
/-- `R ∗ ·` commutes with the custody of the state interpretation: `R` is carried into the
premise and framed through its updates. -/
theorem lwp.stateInterpClo_sepHyp (W : lwp.Hyp_gen Expr Val PROP) :
    lwp.sepHyp R (lwp.stateInterpClo W) ≤ lwp.stateInterpClo (lwp.sepHyp R W) :=
  Lattice.pi_le_iff_entails.2 fun ⟨i, E, e, Φ⟩ => by
  dsimp only [lwp.stateInterpClo, lwp.sepHyp]
  iintro ⟨HR, %he, %E', H⟩
  isplitr
  · ipureintro
    exact he
  iexists E'
  iintro %K %n %σ %es %tp %hK %hi Hs
  imod H $$ %K %n %σ %es %tp %hK %hi Hs with H
  imodintro
  iapply mupdBase_wand $$ [HR] H
  iintro H
  imod H with ⟨Hs, H⟩
  imodintro
  iframe Hs
  iapply mupd_frame_left
  iframe HR
  iexact H

/-- A left adjoint bounds a binary join by bounding both arguments. -/
private theorem galois_sup_le {L M : Type _} [Lattice.CompleteLattice L]
    [Lattice.CompleteLattice M] {l : L → M} {u : M → L} (h : ∀ x y, l x ≤ y ↔ x ≤ u y)
    {x y : L} {z : M} (hx : l x ≤ z) (hy : l y ≤ z) : l (x ⊔ y) ≤ z :=
  (h _ z).2 (Lattice.sup_le ((h x z).1 hx) ((h y z).1 hy))

omit [Fairness.Assumptions Idx Expr State] in
/-- `R ∗ ·` maps the closure of `lWP` into itself. -/
theorem lwp.clo_sepHyp [Persistent R] (W : lwp.Hyp_gen Expr Val PROP) :
    lwp.sepHyp R (lwp.clo W) ≤ lwp.clo (lwp.sepHyp R W) :=
  galois_sup_le (lwp.sepHyp_le_iff (R := R))
    (galois_sup_le (lwp.sepHyp_le_iff (R := R))
      (galois_sup_le (lwp.sepHyp_le_iff (R := R))
        (Lattice.le_trans (lwp.bindClo_sepHyp W) lwp.bindClo_le_clo)
        (Lattice.le_trans (lwp.weakenClo_sepHyp W) lwp.weakenClo_le_clo))
      (Lattice.le_trans (lwp.mupdClo_sepHyp W) lwp.mupdClo_le_clo))
    (Lattice.le_trans (lwp.stateInterpClo_sepHyp W) lwp.stateInterpClo_le_clo)

/-- The step of the program with `R` on families. -/
theorem lwp.Internal.pre'_sepHyp [Persistent R] (X : lwp.Hyp_gen Expr Val PROP) :
    lwp.sepHyp R (pre' s X) ≤ pre' s (lwp.sepHyp R X) := fun ⟨_, _, _, _⟩ =>
  lwp.pre_sep_persistent

/-- One step against `J` with a persistent `R` is one step into `R ∗ ·`, if the calls of `J` keep
`R`. -/
theorem lwp.stepAt_sepHyp [Persistent R] {J : lwp.CallSpec_gen Expr Val PROP} (hJ : J.Frames R)
    (X : lwp.Hyp_gen Expr Val PROP) (a : Args) :
    R ∗ lwp.stepAt s J X a ⊢ lwp.stepAt s J (lwp.sepHyp R X) a := by
  obtain ⟨i, E, e, Φ⟩ := a
  cases he : toVal e with
  | some v =>
    rw [lwp.stepAt_of_toVal_some he, lwp.stepAt_of_toVal_some he]
    exact sep_elim_right
  | none =>
    rw [lwp.stepAt_of_toVal_none he, lwp.stepAt_of_toVal_none he]
    refine sep_comm.1.trans (lwp.mupdAt_frame_right.trans (lwp.mupdAt_mono ?_))
    refine sep_comm.1.trans (sep_or_left.1.trans (or_mono (lwp.Internal.pre'_sepHyp X _) ?_))
    rw [lwp.CallSpec_gen.call_eq, lwp.CallSpec_gen.call_eq]
    iintro ⟨#HR, %K, %e', %h, H⟩
    iexists K, e'
    isplitr
    · ipureintro
      exact h
    iapply J.wand
    isplitl [H]
    · iapply (hJ _ _ _ _ _)
      isplitr
      · iexact HR
      · iexact H
    · iintro %v Hv
      isplitr
      · iexact HR
      · iexact Hv

end sepHyp

/-! ## Closing -/

namespace lwp.CallSpec_gen

section close

variable {s : Stuckness} {C J : CallSpec_gen Expr Val PROP} {R : PROP} {i : ThreadId}
  {E : CoPset} {e : Expr} {Φ : Val → PROP}

/-- One step against `C ∪ J` into `W` is one step against `J` into `W`, if each call of `C` takes
one step against `J` (`hC`) and `W` has the law of bind (`hW`). -/
theorem stepAt_union {W : Hyp_gen Expr Val PROP}
    (hW : ∀ (K : Ectx), Language.Context (fill (Expr := Expr) K) → ∀ i E e Φ,
      W (i, E, e, fun v => W (i, E, fill K ((v : Val) : Expr), Φ)) ⊢ W (i, E, fill K e, Φ))
    (hC : ∀ i E e Q, C.spec W i E e Q ⊢ stepAt s J W (i, E, e, Q)) (a : Args) :
    stepAt s (C ∪ J) W a ⊢ stepAt s J W a := by
  obtain ⟨i, E, e, Φ⟩ := a
  cases he : toVal e with
  | some v => rw [stepAt_of_toVal_some he, stepAt_of_toVal_some he]
  | none =>
    rw [stepAt_of_toVal_none he]
    refine (lwp.mupdAt_mono ?_).trans (mupdAt_stepAt he)
    refine or_elim (pre_stepAt _) ((union_call _).1.trans (or_elim ?_ (call_stepAt _)))
    rw [call_eq]
    refine exists_elim fun K => exists_elim fun e' => pure_elim _ sep_elim_left fun h =>
      sep_elim_right.trans (pure_elim _ (C.not_value _ _ _ _ _) fun hv => ?_)
    obtain ⟨hK, rfl⟩ := h
    haveI := hK
    exact (hC _ _ _ _).trans <| sep_emp.2.trans <|
      stepAt_bind K hv Std.LawfulSet.subset_refl (fun _ => sep_emp.1.trans (hW K hK _ _ _ _))
        fun _ => .rfl

/-- Client code has the law of bind. -/
theorem client_bind (s : Stuckness) (J : CallSpec_gen Expr Val PROP) (K : Ectx)
    (hK : Language.Context (fill (Expr := Expr) K)) (i : ThreadId) (E : CoPset) (e : Expr)
    (Φ : Val → PROP) :
    lwp.client s J (i, E, e, fun v => lwp.client s J (i, E, fill K ((v : Val) : Expr), Φ)) ⊢
      lwp.client s J (i, E, fill K e, Φ) :=
  lwp_bind K

/-- The hypothesis of the closing theorem: one step against `C ∪ J` of client code against
`C ∪ J` is a judgment against `J` under every guarded hypothesis that contains that client code,
if each call of `C` takes one step against `J` into it (`hC`). -/
theorem stepAt_close
    (hC : ∀ i E e Q, C.spec (lwp.client s (C ∪ J)) i E e Q ⊢
      stepAt s J (lwp.client s (C ∪ J)) (i, E, e, Q))
    {g : Hyp_gen Expr Val PROP} (hg : ∀ a, lwp.client s (C ∪ J) a ⊢ g a) (a : Args) :
    stepAt s (C ∪ J) (lwp.client s (C ∪ J)) a ⊢ lwp.judgment s J ⊥ g a := by
  obtain ⟨i, E, e, Φ⟩ := a
  exact (stepAt_union (client_bind s (C ∪ J)) hC _).trans <|
    (stepAt_monotone s J (Lattice.pi_le_iff_entails.2 fun b => (hg b).trans lwp_base)
      (i, E, e, Φ)).trans stepAt_lwp

/-- **Closing a call specification**: if each call of `C` takes one step against `J` into client
code against `C ∪ J`, client code against `C ∪ J` is client code against `J`. The step may be a
call of `J`, so a specification derived from another specification of the same operation closes
over it. -/
theorem lwp_close
    (hC : ∀ i E e Q, C.spec (lwp.client s (C ∪ J)) i E e Q ⊢
      lwp.stepAt s J (lwp.client s (C ∪ J)) (i, E, e, Q)) :
    lWP[C ∪ J] e @ s; i; E {{ Φ }} ⊢ lWP[J] e @ s; i; E {{ Φ }} :=
  Lattice.pi_le_iff_entails.1 (Lattice.gpaco_bot_le_gpaco_bot_of_apply_le
    (F := stepAt s (C ∪ J)) (F₀ := stepAt s J) (clo := clo)
    (stepAt_monotone s (C ∪ J)) (stepAt_monotone s J) clo_monotone
    fun _ hg => Lattice.pi_le_iff_entails.2
      (stepAt_close hC (Lattice.pi_le_iff_entails.1 hg))) (i, E, e, Φ)

/-- A judgment against `J` whose guarded hypothesis is client code against `C ∪ J` is one step
against `J` into that client code. -/
theorem stepAt_of_guarded {Q : Val → PROP} :
    lWP[J]⟨⊥, lwp.client s (C ∪ J)⟩ e @ s; i; E {{ Q }} ⊢
      stepAt s J (lwp.client s (C ∪ J)) (i, E, e, Q) :=
  lwp_unfold_at.1.trans <| stepAt_monotone s J (Lattice.pi_le_iff_entails.2 fun _ =>
    (lwp_mono_iface le_union_right).trans lwp_hyp_self) (i, E, e, Q)

/-- **Closing a call specification by guarded implementations**: each call of `C` is implemented
against `J` by a judgment whose guarded hypothesis is client code against `C ∪ J` (after its first
step, the implementation may run callbacks or call `C` again). -/
theorem lwp_close_guarded
    (hC : ∀ i E e Q, C.spec (lwp.client s (C ∪ J)) i E e Q ⊢
      lWP[J]⟨⊥, lwp.client s (C ∪ J)⟩ e @ s ; i ; E {{ Q }}) :
    lWP[C ∪ J] e @ s; i; E {{ Φ }} ⊢ lWP[J] e @ s; i; E {{ Φ }} :=
  lwp_close fun i E e Q => (hC i E e Q).trans stepAt_of_guarded

/-- Closing two call specifications that call each other: each call of `C₁` takes one step
against `J`, each call of `C₂` one step against `C₁ ∪ J`, into client code against both. -/
theorem lwp_close_union {C₁ C₂ : CallSpec_gen Expr Val PROP}
    (h₁ : ∀ i E e Q, C₁.spec (lwp.client s (C₁ ∪ C₂ ∪ J)) i E e Q ⊢
      stepAt s J (lwp.client s (C₁ ∪ C₂ ∪ J)) (i, E, e, Q))
    (h₂ : ∀ i E e Q, C₂.spec (lwp.client s (C₁ ∪ C₂ ∪ J)) i E e Q ⊢
      stepAt s (C₁ ∪ J) (lwp.client s (C₁ ∪ C₂ ∪ J)) (i, E, e, Q)) :
    lWP[C₁ ∪ C₂ ∪ J] e @ s; i; E {{ Φ }} ⊢ lWP[J] e @ s; i; E {{ Φ }} :=
  lwp_close fun i E e Q => or_elim (h₁ i E e Q)
    ((h₂ i E e Q).trans (stepAt_union (client_bind s (C₁ ∪ C₂ ∪ J)) h₁ _))

/-- Closing a family of call specifications over tokens that call each other: each member, from
its token, takes one step against `J` into client code against the family and `J`. -/
theorem lwp_close_family {H : Type _} {tok : H → PROP} {D : H → CallSpec_gen Expr Val PROP}
    (hD : ∀ x i E e Q, tok x ∗ (D x).spec (lwp.client s (family tok D ∪ J)) i E e Q ⊢
      stepAt s J (lwp.client s (family tok D ∪ J)) (i, E, e, Q)) :
    lWP[family tok D ∪ J] e @ s; i; E {{ Φ }} ⊢ lWP[J] e @ s; i; E {{ Φ }} :=
  lwp_close fun i E e Q => exists_elim fun x => hD x i E e Q

/-- One step against `C ∪ J` with the persistent `R` is one step against `J` into `R ∗ ·`, if each
call of `C` with `R` takes one step against `J` (`hC`), `W` has the law of bind (`hW`), and the
calls of `J` keep `R` (`hJ`). -/
theorem stepAt_link [Persistent R] (hJ : J.Frames R) {W : Hyp_gen Expr Val PROP}
    (hW : ∀ (K : Ectx), Language.Context (fill (Expr := Expr) K) → ∀ i E e Φ,
      W (i, E, e, fun v => W (i, E, fill K ((v : Val) : Expr), Φ)) ⊢ W (i, E, fill K e, Φ))
    (hC : ∀ i E e Q, R ∗ C.spec W i E e Q ⊢ stepAt s J W (i, E, e, Q)) (a : Args) :
    R ∗ stepAt s (C ∪ J) W a ⊢ stepAt s J (lwp.sepHyp R W) a := by
  obtain ⟨i, E, e, Φ⟩ := a
  cases he : toVal e with
  | some v =>
    rw [stepAt_of_toVal_some he, stepAt_of_toVal_some he]
    exact sep_elim_right
  | none =>
    have hR : R ∗ stepAt s J W (i, E, e, Φ) ⊢ stepAt s J (lwp.sepHyp R W) (i, E, e, Φ) :=
      lwp.stepAt_sepHyp hJ W _
    have hcall : R ∗ C.call W (i, E, e, Φ) ⊢ stepAt s J W (i, E, e, Φ) := by
      rw [call_eq]
      iintro ⟨#HR, %K, %e', %h, H⟩
      obtain ⟨hK, rfl⟩ := h
      haveI := hK
      icases persistent_entails_right (C.not_value _ _ _ _ _) $$ H with ⟨%hv, H⟩
      iapply stepAt_bind K hv Std.LawfulSet.subset_refl (F := iprop(emp))
        (fun _ => sep_emp.1.trans (hW K hK _ _ _ _)) fun _ => .rfl
      isplitl [H]
      · iapply hC
        isplitr
        · iexact HR
        · iexact H
      · iempintro
    rw [stepAt_of_toVal_none he]
    refine sep_comm.1.trans (lwp.mupdAt_frame_right.trans ((lwp.mupdAt_mono ?_).trans
      (mupdAt_stepAt he)))
    iintro ⟨H, #HR⟩
    icases H with (H | H)
    · iapply hR
      isplitr
      · iexact HR
      · iapply pre_stepAt
        iexact H
    ihave H := (union_call _).1 $$ H
    icases H with (H | H)
    · iapply hR
      isplitr
      · iexact HR
      · iapply hcall
        isplitr
        · iexact HR
        · iexact H
    · iapply hR
      isplitr
      · iexact HR
      · iapply call_stepAt
        iexact H

/-- **Closing a call specification whose implementation holds the persistent `R`**: `R` and client
code against `C ∪ J` give client code against `J`, if each call of `C` with `R` takes one step
against `J` into client code against `C ∪ J` (`hC`), and the calls of `J` keep `R` (`hJ`). -/
theorem lwp_close_frame [Persistent R] (hJ : J.Frames R)
    (hC : ∀ i E e Q, R ∗ C.spec (lwp.client s (C ∪ J)) i E e Q ⊢
      lwp.stepAt s J (lwp.client s (C ∪ J)) (i, E, e, Q)) :
    R ∗ lWP[C ∪ J] e @ s; i; E {{ Φ }} ⊢ lWP[J] e @ s; i; E {{ Φ }} := by
  have key := Lattice.gpaco_bot_sim (F₁ := stepAt s (C ∪ J)) (clo₁ := clo) (F₂ := stepAt s J)
    (clo₂ := clo) (r₂ := ⊥) (g₂ := ⊥) (ρ := lwp.sepHyp R) (ρ' := lwp.wandHyp R)
    (stepAt_monotone s (C ∪ J)) (stepAt_monotone s J) clo_monotone lwp.sepHyp_le_iff
    lwp.clo_sepHyp fun g _ hl => Lattice.pi_le_iff_entails.2 fun ⟨i, E, e, Φ⟩ =>
      (stepAt_link hJ (client_bind s (C ∪ J)) hC (i, E, e, Φ)).trans <|
        (stepAt_monotone s J (Lattice.le_trans hl Lattice.gpaco_base) (i, E, e, Φ)).trans
          stepAt_lwp
  exact Lattice.pi_le_iff_entails.1 key (i, E, e, Φ)

/-- **Closing a specification given by triples by plain triples**: each call, at the mask of its
triple, from its precondition with its callbacks at client code against `triples … ∪ J`, is proved
by the plain judgment against `J`. -/
theorem lwp_close_triples {A : Type _} {pre : Hyp_gen Expr Val PROP → A → ThreadId → PROP}
    {call : A → Expr} {M : A → CoPset} {post : A → ThreadId → Val → PROP}
    {hpre : ∀ ⦃W W' : Hyp_gen Expr Val PROP⦄, (∀ a, W a ⊢ W' a) → ∀ a i, pre W a i ⊢ pre W' a i}
    (himpl : ∀ a i, pre (lwp.client s (triples pre call M post hpre ∪ J)) a i ⊢
      lWP[J] (call a) @ s ; i ; (M a) {{ v, post a i v }}) :
    lWP[triples pre call M post hpre ∪ J] e @ s; i; E {{ Φ }} ⊢ lWP[J] e @ s; i; E {{ Φ }} :=
  lwp_close_guarded fun i E e Q => by
    iintro ⟨%a, Hpre, %h, HQ⟩
    obtain ⟨rfl, hE, -⟩ := h
    iapply lwp_plain
    iapply lwp_mask_mono hE
    iapply lwp_wand $$ [Hpre] HQ
    iapply himpl $$ Hpre

/-- `lwp_close_triples` for an implementation that holds the persistent `R`, when the calls of `J`
keep `R`. -/
theorem lwp_close_triples_frame [Persistent R] (hJ : J.Frames R) {A : Type _}
    {pre : Hyp_gen Expr Val PROP → A → ThreadId → PROP} {call : A → Expr} {M : A → CoPset}
    {post : A → ThreadId → Val → PROP}
    {hpre : ∀ ⦃W W' : Hyp_gen Expr Val PROP⦄, (∀ a, W a ⊢ W' a) → ∀ a i, pre W a i ⊢ pre W' a i}
    (himpl : ∀ a i, R ∗ pre (lwp.client s (triples pre call M post hpre ∪ J)) a i ⊢
      lWP[J] (call a) @ s ; i ; (M a) {{ v, post a i v }}) :
    R ∗ lWP[triples pre call M post hpre ∪ J] e @ s; i; E {{ Φ }} ⊢ lWP[J] e @ s; i; E {{ Φ }} :=
  lwp_close_frame hJ fun i E e Q => by
    iintro ⟨#HR, %a, Hpre, %h, HQ⟩
    obtain ⟨rfl, hE, -⟩ := h
    iapply stepAt_of_guarded (C := triples pre call M post hpre)
    iapply lwp_plain
    iapply lwp_mask_mono hE
    iapply lwp_wand $$ [HR Hpre] HQ
    iapply himpl
    isplitr
    · iexact HR
    · iexact Hpre

end close

/-! ## Implemented specifications -/

section implemented

variable {s : Stuckness} {C C₁ C₂ J J' : CallSpec_gen Expr Val PROP} {i : ThreadId} {E : CoPset}
  {e : Expr} {Φ : Val → PROP}

/-- `C` is implemented: client code against `C` and any `J` is client code against `J`. Reducible,
so that `iapply h` closes a goal at `J` into client code against `C ∪ J`. -/
@[reducible] def Implemented (s : Stuckness) (C : CallSpec_gen Expr Val PROP) : Prop :=
  ∀ (J : CallSpec_gen Expr Val PROP) (i : ThreadId) (E : CoPset) (e : Expr) (Φ : Val → PROP),
    lWP[C ∪ J] e @ s; i; E {{ Φ }} ⊢ lWP[J] e @ s; i; E {{ Φ }}

namespace Implemented

/-- Client code against any `J'` contained in `C ∪ J` is client code against `J`. -/
theorem close (h : C.Implemented s) [hJ' : J'.Sub (C ∪ J)] :
    lWP[J'] e @ s; i; E {{ Φ }} ⊢ lWP[J] e @ s; i; E {{ Φ }} :=
  (lwp_mono_iface hJ'.le).trans (h J i E e Φ)

/-- Client code against any `J'` contained in `C` is a plain `lWP`. -/
theorem close_empty (h : C.Implemented s) [hJ' : J'.Sub C] :
    lWP[J'] e @ s; i; E {{ Φ }} ⊢ lWP e @ s; i; E {{ Φ }} :=
  (lwp_mono_iface (le_trans hJ'.le le_union_left)).trans (h ∅ i E e Φ)

theorem empty : (∅ : CallSpec_gen Expr Val PROP).Implemented s :=
  fun J _ _ _ _ => lwp_mono_iface (union_le (empty_le J) (le_refl J))

theorem union (h₁ : C₁.Implemented s) (h₂ : C₂.Implemented s) : (C₁ ∪ C₂).Implemented s :=
  fun J i E e Φ => (h₁.close (J := C₂ ∪ J)).trans (h₂ J i E e Φ)

/-- A specification given by triples, each implemented by a plain triple for every family of
weakest preconditions. -/
theorem triples {A : Type _} {pre : Hyp_gen Expr Val PROP → A → ThreadId → PROP}
    {call : A → Expr} {M : A → CoPset} {post : A → ThreadId → Val → PROP}
    {hpre : ∀ ⦃W W' : Hyp_gen Expr Val PROP⦄, (∀ a, W a ⊢ W' a) → ∀ a i, pre W a i ⊢ pre W' a i}
    (himpl : ∀ W a i, pre W a i ⊢ lWP (call a) @ s ; i ; (M a) {{ v, post a i v }}) :
    (CallSpec_gen.triples pre call M post hpre).Implemented s :=
  fun _ _ _ _ _ => lwp_close_triples fun a i => (himpl _ a i).trans lwp_of_empty

end Implemented

/-- `C` is implemented by code that holds `R X`, for every family `X` that contains the client
code: client code against `C` and any `J` that keeps `R X` is client code against `J`. `R X` is the
persistent handle of the implementation, at the family of the code it stores (a constant when it
stores none). -/
def ImplementedBy (s : Stuckness) (R : Hyp_gen Expr Val PROP → PROP)
    (C : CallSpec_gen Expr Val PROP) : Prop :=
  ∀ (J : CallSpec_gen Expr Val PROP) (X : Hyp_gen Expr Val PROP), lwp.client s (C ∪ J) ≤ X →
    J.Frames (R X) → ∀ (i : ThreadId) (E : CoPset) (e : Expr) (Φ : Val → PROP),
      R X ∗ lWP[C ∪ J] e @ s; i; E {{ Φ }} ⊢ lWP[J] e @ s; i; E {{ Φ }}

namespace ImplementedBy

variable {R : Hyp_gen Expr Val PROP → PROP}

/-- With the handle at client code against `C ∪ J`, client code against any `J'` contained in
`C ∪ J` is client code against `J`, if `J` keeps the handle. -/
theorem close (h : C.ImplementedBy s R) (hJ : J.Frames (R (lwp.client s (C ∪ J))))
    [hJ' : J'.Sub (C ∪ J)] :
    R (lwp.client s (C ∪ J)) ∗ lWP[J'] e @ s; i; E {{ Φ }} ⊢ lWP[J] e @ s; i; E {{ Φ }} :=
  (sep_mono_right (lwp_mono_iface hJ'.le)).trans (h J _ (Lattice.le_refl _) hJ i E e Φ)

/-- With the handle at client code against `C`, client code against any `J'` contained in `C` is
a plain `lWP`. -/
theorem close_empty [BIAffine PROP] (h : C.ImplementedBy s R) [hJ' : J'.Sub C] :
    R (lwp.client s C) ∗ lWP[J'] e @ s; i; E {{ Φ }} ⊢ lWP e @ s; i; E {{ Φ }} :=
  (sep_mono_right (lwp_mono_iface (le_trans hJ'.le le_union_left))).trans
    (h ∅ _ (fun _ => lwp_mono_iface (union_le (le_refl C) (empty_le C))) Frames.empty i E e Φ)

/-- The union of two specifications implemented with the same handle, if the second keeps it. -/
theorem union [∀ X, Persistent (R X)] (h₁ : C₁.ImplementedBy s R) (h₂ : C₂.ImplementedBy s R)
    (hC₂ : ∀ X, C₂.Frames (R X)) : (C₁ ∪ C₂).ImplementedBy s R := by
  intro J X hX hJ i E e Φ
  have h₁₂ : C₁ ∪ C₂ ∪ J ≤ C₁ ∪ (C₂ ∪ J) := Sub.le
  have hX₁ : lwp.client s (C₁ ∪ (C₂ ∪ J)) ≤ X :=
    Lattice.le_trans (fun _ => lwp_mono_iface (Sub.le : C₁ ∪ (C₂ ∪ J) ≤ C₁ ∪ C₂ ∪ J)) hX
  have hX₂ : lwp.client s (C₂ ∪ J) ≤ X :=
    Lattice.le_trans (fun _ => lwp_mono_iface (Sub.le : C₂ ∪ J ≤ C₁ ∪ C₂ ∪ J)) hX
  iintro ⟨#HR, H⟩
  iapply h₂ J X hX₂ hJ
  iframe HR
  iapply h₁ (C₂ ∪ J) X hX₁ ((hC₂ X).union hJ)
  iframe HR
  iapply lwp_mono_iface h₁₂ $$ H

/-- A specification given by triples, each implemented with the handle by a plain triple for
every family of weakest preconditions. -/
theorem triples [∀ X, Persistent (R X)] {A : Type _}
    {pre : Hyp_gen Expr Val PROP → A → ThreadId → PROP} {call : A → Expr} {M : A → CoPset}
    {post : A → ThreadId → Val → PROP}
    {hpre : ∀ ⦃W W' : Hyp_gen Expr Val PROP⦄, (∀ a, W a ⊢ W' a) → ∀ a i, pre W a i ⊢ pre W' a i}
    (himpl : ∀ W a i, R W ∗ pre W a i ⊢ lWP (call a) @ s ; i ; (M a) {{ v, post a i v }}) :
    (CallSpec_gen.triples pre call M post hpre).ImplementedBy s R :=
  fun _ X hX hJ _ _ _ _ => lwp_close_triples_frame hJ fun a i =>
    (sep_mono_right (hpre hX a i)).trans ((himpl X a i).trans lwp_of_empty)

end ImplementedBy

/-- An implemented specification is implemented with any handle. -/
theorem Implemented.implementedBy [BIAffine PROP] {R : Hyp_gen Expr Val PROP → PROP}
    (h : C.Implemented s) : C.ImplementedBy s R :=
  fun J _ _ _ i E e Φ => sep_elim_right.trans (h J i E e Φ)

end implemented

end lwp.CallSpec_gen

end Lwp

end Lantana
