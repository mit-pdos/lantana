/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ProgramLogic.Closing
public import Lantana.ProgramLogic.Coind

/-! Tests for `lWP` against a call specification (`Lantana.ProgramLogic.CallSpec`, `Call` and
`Closing`), over an arbitrary language: `lwp.CallSpec_gen.Sub` found in a tree of unions, the
specification of a higher-order operation by triples, a call of a part of a union
(`lwp_call_of_sub`), a client proved against the specification of an operation and closed by its
implementation (`lwp_close_triples`, with a persistent frame `lwp_close_triples_frame`), two
specifications closed together (`lwp_close_union`), a loop that calls the operation under a
bind, proved by `lwp_coind` at `lWP[J]` and then closed, and the axioms of the closing, call and
coinduction lemmas. -/

namespace LantanaTest.Interface

open Iris Iris.BI Iris.ProofMode Lantana
open Iris.ProgramLogic (Language EvContext ToVal toVal)
open Iris.ProgramLogic.EvContext (fill)
open lwp.CallSpec_gen (triples)
open scoped NoStepIndex.Lattice

section Order

variable {Expr Val : Type} {PROP : Type _} [BI PROP] [ToVal Expr Val]
  {C₁ C₂ C₃ : lwp.CallSpec_gen Expr Val PROP}

/-- Instance search in a tree of unions: a leaf, a union of leaves in another order, and the
empty specification. -/
example : C₂.Sub (C₁ ∪ (C₂ ∪ C₃)) ∧ (C₃ ∪ C₁).Sub ((C₁ ∪ C₂) ∪ C₃) ∧
    (∅ : lwp.CallSpec_gen Expr Val PROP).Sub C₁ :=
  ⟨inferInstance, inferInstance, inferInstance⟩

/-- A higher-order operation: the caller hands over the callback `f` as client code (the family
occurs in the precondition), so the specification proves its monotonicity in the family. -/
noncomputable example (call : Expr → Expr) : lwp.CallSpec_gen Expr Val PROP :=
  triples (A := Expr × (Val → PROP)) (fun W a i => W (i, ⊤, a.1, a.2)) (fun a => call a.1)
    (fun _ => ∅) (fun _ _ _ => iprop(True)) (fun _ _ h a i => h (i, ⊤, a.1, a.2))

end Order

section Lwp

variable {Expr State Event Val Ectx : Type} {PROP : Type _} {G : GSig} {Nm D : Type _}
  [LogicG PROP G Nm D] {Lv : Type _}
variable [Λ : Language Expr State Event Val] [EvContext Expr Ectx] {Idx : Type} [DecGS PROP D]
  [ModelGS_gen Idx G] [Fairness.Assumptions Idx Expr State]
variable [Crash Expr State Event Val] [L : LantanaGS_gen Expr State Event Val Lv PROP]
  [TemporalInterp_gen Expr State Event PROP]
variable {s : Stuckness} {i : ThreadId} {E : CoPset} {e : Expr} {Φ : Val → PROP}
  {C₁ C₂ C₃ J : lwp.CallSpec_gen Expr Val PROP}

/-- A client calls the middle part of a union of three specifications. -/
example {g : lwp.Hyp_gen Expr Val PROP} :
    C₂.spec (lwp.judgment s (C₁ ∪ C₂ ∪ C₃) g g) i E e Φ ⊢
      lWP[C₁ ∪ C₂ ∪ C₃]⟨⊥, g⟩ e @ s; i; E {{ Φ }} := by
  iintro H
  iapply lwp.CallSpec_gen.lwp_call_of_sub C₂ $$ H

/-- Two specifications closed together, each call implemented in one step against what is left:
the calls of `C₁` against `J`, those of `C₂` against `C₁ ∪ J`. -/
example
    (h₁ : ∀ i E e Q, C₁.spec (lwp.client s (C₁ ∪ C₂ ∪ J)) i E e Q ⊢
      lwp.stepAt s J (lwp.client s (C₁ ∪ C₂ ∪ J)) (i, E, e, Q))
    (h₂ : ∀ i E e Q, C₂.spec (lwp.client s (C₁ ∪ C₂ ∪ J)) i E e Q ⊢
      lwp.stepAt s (C₁ ∪ J) (lwp.client s (C₁ ∪ C₂ ∪ J)) (i, E, e, Q)) :
    lWP[C₁ ∪ C₂ ∪ J] e @ s; i; E {{ Φ }} ⊢ lWP[J] e @ s; i; E {{ Φ }} :=
  lwp.CallSpec_gen.lwp_close_union h₁ h₂

/-! ## Custody at a call specification -/

/-- The state interpretation is opened in front of a call of `J`: a resource `P` that it gives
pays for the call (`lwp_stateInterp_mupd` and `lwp_call` at `lWP[J]`). -/
example (he : toVal e = none) {P : PROP}
    (hsi : ∀ σ es tp, stateInterp (Expr := Expr) (State := State) (Event := Event) σ es tp ⊢
      |==> (stateInterp σ es tp ∗ P)) :
    (P -∗ J.call (lwp.client s J) (i, E, e, Φ)) ⊢ lWP[J] e @ s; i; E {{ Φ }} := by
  iintro Hcall
  iapply lwp_stateInterp_mupd he
  iintro %K %n %σ %es %tp %_ %_ Hs
  imod hsi $$ Hs with ⟨Hs, HP⟩
  iapply Lantana.fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  imodintro
  imod Hclose
  imodintro
  iframe Hs
  iapply lwp_call
  iapply Hcall $$ HP

/-! ## An operation, a client and an implementation -/

variable {A : Type} {op : A → Expr} {P : A → PROP} {Q : A → Val → PROP}

/-- The specification of the operation `op`: from `P a`, it returns `v` with `Q a v`. -/
noncomputable abbrev opSpec (op : A → Expr) (P : A → PROP) (Q : A → Val → PROP) :
    lwp.CallSpec_gen Expr Val PROP :=
  triples (fun _ a _ => P a) op (fun _ => ∅) (fun a _ v => Q a v)

/-- A client against the specification of `op` and `J`: it calls `op a` in the context `K` and
continues as the wand says. -/
theorem client (K : Ectx) [Language.Context (fill (Expr := Expr) K)] (a : A)
    (hv : toVal (op a) = none) :
    P a ∗
        (∀ v, Q a v -∗ lWP[opSpec op P Q ∪ J] (fill K ((v : Val) : Expr)) @ s; i; E {{ Φ }}) ⊢
      lWP[opSpec op P Q ∪ J] (fill K (op a)) @ s; i; E {{ Φ }} := by
  iintro ⟨HP, Hk⟩
  iapply lwp_bind K
  iapply lwp.CallSpec_gen.lwp_call_triples lwp.CallSpec_gen.le_union_left a
    Std.LawfulSet.empty_subset hv
  iframe HP
  iexact Hk

/-- The client closed by an implementation of `op` by plain triples against `J`. -/
example (K : Ectx) [Language.Context (fill (Expr := Expr) K)] (a : A) (hv : toVal (op a) = none)
    (himpl : ∀ a (i : ThreadId), P a ⊢ lWP[J] (op a) @ s ; i ; ∅ {{ v, Q a v }}) :
    P a ∗
        (∀ v, Q a v -∗ lWP[opSpec op P Q ∪ J] (fill K ((v : Val) : Expr)) @ s; i; E {{ Φ }}) ⊢
      lWP[J] (fill K (op a)) @ s; i; E {{ Φ }} :=
  (client K a hv).trans (lwp.CallSpec_gen.lwp_close_triples fun a i => himpl a i)

/-- The same with an implementation that holds a persistent `R` (a lock's invariant, say), when
the calls of `J` keep `R`. -/
example {R : PROP} [Persistent R] (hJ : J.Frames R) (K : Ectx)
    [Language.Context (fill (Expr := Expr) K)] (a : A) (hv : toVal (op a) = none)
    (himpl : ∀ a (i : ThreadId), R ∗ P a ⊢ lWP[J] (op a) @ s ; i ; ∅ {{ v, Q a v }}) :
    R ∗ P a ∗
        (∀ v, Q a v -∗ lWP[opSpec op P Q ∪ J] (fill K ((v : Val) : Expr)) @ s; i; E {{ Φ }}) ⊢
      lWP[J] (fill K (op a)) @ s; i; E {{ Φ }} :=
  (sep_mono_right (client K a hv)).trans
    (lwp.CallSpec_gen.lwp_close_triples_frame hJ fun a i => himpl a i)

/-! ## A loop that calls the operation -/

section Loop

variable {I : A → PROP} {f : A → A}

/-- A loop against the specification of `op`, by `lwp_coind` directly at `lWP[J]`: each round
calls `op x` in the context `K`, whose result steps to the next round. -/
theorem loop (K : Ectx) [Language.Context (fill (Expr := Expr) K)]
    (hv : ∀ x, toVal (op x) = none) (hP : ∀ x, I x ⊢ P x)
    (hstep : ∀ (X : ThreadId → CoPset → Expr → (Val → PROP) → PROP) x (v : Val),
      Q x v ∗ (I (f x) -∗ X i E (fill K (op (f x))) Φ) ⊢
        lwp.pre s X i E (fill K ((v : Val) : Expr)) Φ) (x : A) :
    I x ⊢ lWP[opSpec op P Q] (fill K (op x)) @ s; i; E {{ Φ }} := by
  iintro HI
  lwp_coind as IH generalizing %x
  iapply lwp_bind K
  iapply lwp.CallSpec_gen.lwp_call_triples (lwp.CallSpec_gen.le_refl _) x
    Std.LawfulSet.empty_subset (hv x)
  isplitl [HI]
  · iapply hP $$ HI
  iintro %v HQ
  iapply lwp_step_intro
  iapply hstep
  iframe HQ
  iintro HI
  iapply IH $$ %(f x) HI

/-- The loop closed by an implementation of `op` by plain triples. -/
example (K : Ectx) [Language.Context (fill (Expr := Expr) K)]
    (hv : ∀ x, toVal (op x) = none) (hP : ∀ x, I x ⊢ P x)
    (hstep : ∀ (X : ThreadId → CoPset → Expr → (Val → PROP) → PROP) x (v : Val),
      Q x v ∗ (I (f x) -∗ X i E (fill K (op (f x))) Φ) ⊢
        lwp.pre s X i E (fill K ((v : Val) : Expr)) Φ)
    (himpl : ∀ a (i : ThreadId), P a ⊢ lWP (op a) @ s ; i ; ∅ {{ v, Q a v }}) (x : A) :
    I x ⊢ lWP (fill K (op x)) @ s; i; E {{ Φ }} :=
  (loop K hv hP hstep x).trans <| (lwp_mono_iface lwp.CallSpec_gen.le_union_left).trans
    (lwp.CallSpec_gen.lwp_close_triples (J := ∅) fun a i => himpl a i)

end Loop

end Lwp

/-! The closing, call and coinduction lemmas depend only on the standard axioms. -/

/--
info: 'Lantana.lwp.CallSpec_gen.lwp_close' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lwp.CallSpec_gen.lwp_close

/--
info: 'Lantana.lwp.CallSpec_gen.lwp_close_frame' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lwp.CallSpec_gen.lwp_close_frame

/--
info: 'Lantana.lwp.CallSpec_gen.lwp_close_triples' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lwp.CallSpec_gen.lwp_close_triples

/--
info: 'Lantana.lwp.CallSpec_gen.lwp_call_triples' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lwp.CallSpec_gen.lwp_call_triples

/--
info: 'Lantana.lwp.clo_wcompatible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lwp.clo_wcompatible

/--
info: 'Lantana.lwp_cofix_indexed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lwp_cofix_indexed

end LantanaTest.Interface
