/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ProgramLogic.Closing
public import Lantana.ProgramLogic.Coind
public import Lantana.ProgramLogic.Ranks

/-! Tests for `lWP` against a call specification (`Lantana.ProgramLogic.CallSpec`, `Call` and
`Closing`), over an arbitrary language at a world: `lwp.CallSpec_gen.Sub` found in a tree of
unions, the specification of a higher-order operation by triples, a call of a part of a union
(`lwp_call_of_sub`), a client proved against the specification of an operation and closed by its
implementation (`lwp_close_triples`, with a persistent frame `lwp_close_triples_frame`), two
specifications closed together (`lwp_close_union`), the guarded and framed closings
(`lwp_close_guarded`, `lwp_close_frame`), implemented specifications (`Implemented`: `.triples`,
`.union`, `.close` through `Sub`, `iapply`; `ImplementedBy` with a handle, constant or at the
family of client code), a loop that calls the operation under a bind, proved by `lwp_coind` at
`lWP[J]` and then closed, and the axioms of the closing, call and coinduction lemmas. -/

namespace LantanaTest.Interface

open Iris Iris.BI Iris.ProofMode Lantana
open Iris.ProgramLogic (Language EvContext ToVal toVal)
open Iris.ProgramLogic.EvContext (fill)
open lwp.CallSpec_gen (triples)
open scoped NoStepIndex.Lattice

section Order

variable {Expr Val : Type} {GF : WorldSig} [ToVal Expr Val] {C₁ C₂ C₃ : lwp.CallSpec Expr Val GF}

/-- Instance search in a tree of unions: a leaf, a union of leaves in another order, and the
empty specification. -/
example : C₂.Sub (C₁ ∪ (C₂ ∪ C₃)) ∧ (C₃ ∪ C₁).Sub ((C₁ ∪ C₂) ∪ C₃) ∧
    (∅ : lwp.CallSpec Expr Val GF).Sub C₁ :=
  ⟨inferInstance, inferInstance, inferInstance⟩

/-- A higher-order operation: the caller hands over the callback `f` as client code (the family
occurs in the precondition), so the specification proves its monotonicity in the family. -/
noncomputable example (call : Expr → Expr) : lwp.CallSpec Expr Val GF :=
  triples (A := Expr × (Val → IProp GF)) (fun W a i => W (i, ⊤, a.1, a.2)) (fun a => call a.1)
    (fun _ => ∅) (fun _ _ _ => iprop(True)) (fun _ _ h a i => h (i, ⊤, a.1, a.2))

end Order

section Lwp

variable {Expr State Event Val Ectx : Type} {GF : WorldSig}
variable [Λ : Language Expr State Event Val] [EvContext Expr Ectx] [Crash Expr State Event Val]
variable {Idx : Type} [InvGS GF] [ModelGS Idx GF] [LantanaGS Expr State Event Val GF]
  [TemporalInterp Expr State Event GF] [Fairness.Assumptions Idx Expr State]
variable {s : Stuckness} {i : ThreadId} {E : CoPset} {e : Expr} {Φ : Val → IProp GF}
  {C₁ C₂ C₃ J : lwp.CallSpec Expr Val GF}

/-- A client calls the middle part of a union of three specifications. -/
example {g : lwp.Hyp Expr Val GF} :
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
example (he : toVal e = none) {P : IProp GF}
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

variable {A : Type} {op : A → Expr} {P : A → IProp GF} {Q : A → Val → IProp GF}

/-- The specification of the operation `op`: from `P a`, it returns `v` with `Q a v`. -/
noncomputable abbrev opSpec (op : A → Expr) (P : A → IProp GF) (Q : A → Val → IProp GF) :
    lwp.CallSpec Expr Val GF :=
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
example {R : IProp GF} [Persistent R] (hJ : J.Frames R) (K : Ectx)
    [Language.Context (fill (Expr := Expr) K)] (a : A) (hv : toVal (op a) = none)
    (himpl : ∀ a (i : ThreadId), R ∗ P a ⊢ lWP[J] (op a) @ s ; i ; ∅ {{ v, Q a v }}) :
    R ∗ P a ∗
        (∀ v, Q a v -∗ lWP[opSpec op P Q ∪ J] (fill K ((v : Val) : Expr)) @ s; i; E {{ Φ }}) ⊢
      lWP[J] (fill K (op a)) @ s; i; E {{ Φ }} :=
  (sep_mono_right (client K a hv)).trans
    (lwp.CallSpec_gen.lwp_close_triples_frame hJ fun a i => himpl a i)

/-- Each call of `C₁` implemented by a judgment against `J` whose guarded hypothesis is client
code against `C₁ ∪ J` (`lwp_close_guarded`). -/
example (hC : ∀ i E e Q, C₁.spec (lwp.client s (C₁ ∪ J)) i E e Q ⊢
      lWP[J]⟨⊥, lwp.client s (C₁ ∪ J)⟩ e @ s ; i ; E {{ Q }}) :
    lWP[C₁ ∪ J] e @ s; i; E {{ Φ }} ⊢ lWP[J] e @ s; i; E {{ Φ }} :=
  lwp.CallSpec_gen.lwp_close_guarded hC

/-- Each call of `C₁` with a persistent `R` takes one step against `J`, which keeps `R`
(`lwp_close_frame`). -/
example {R : IProp GF} [Persistent R] (hJ : J.Frames R)
    (hC : ∀ i E e Q, R ∗ C₁.spec (lwp.client s (C₁ ∪ J)) i E e Q ⊢
      lwp.stepAt s J (lwp.client s (C₁ ∪ J)) (i, E, e, Q)) :
    R ∗ lWP[C₁ ∪ J] e @ s; i; E {{ Φ }} ⊢ lWP[J] e @ s; i; E {{ Φ }} :=
  lwp.CallSpec_gen.lwp_close_frame hJ hC

/-! ## Implemented specifications -/

/-- An operation implemented by a plain triple at every family of weakest preconditions. -/
theorem opSpec_implemented
    (himpl : ∀ a (i : ThreadId), P a ⊢ lWP (op a) @ s ; i ; ∅ {{ v, Q a v }}) :
    (opSpec op P Q).Implemented s :=
  .triples fun _ a i => himpl a i

/-- The empty specification is implemented; `iapply` closes a goal at `J` into client code
against `C ∪ J`. -/
example (h : C₁.Implemented s) :
    lWP[C₁ ∪ J] e @ s; i; E {{ Φ }} ⊢ lWP[J] e @ s; i; E {{ Φ }} := by
  have : (∅ : lwp.CallSpec Expr Val GF).Implemented s := .empty
  iintro H
  iapply h
  iexact H

/-- Two operations implemented separately are implemented together; a client against them in
another association, with `J` in the middle, is closed at `J` (`Implemented.union`,
`Implemented.close` through `Sub`). -/
example {op₁ op₂ : A → Expr} {P₁ P₂ : A → IProp GF} {Q₁ Q₂ : A → Val → IProp GF}
    (h₁ : ∀ a (i : ThreadId), P₁ a ⊢ lWP (op₁ a) @ s ; i ; ∅ {{ v, Q₁ a v }})
    (h₂ : ∀ a (i : ThreadId), P₂ a ⊢ lWP (op₂ a) @ s ; i ; ∅ {{ v, Q₂ a v }}) :
    lWP[opSpec op₂ P₂ Q₂ ∪ (J ∪ opSpec op₁ P₁ Q₁)] e @ s; i; E {{ Φ }} ⊢
      lWP[J] e @ s; i; E {{ Φ }} :=
  ((opSpec_implemented h₁).union (opSpec_implemented h₂)).close

/-- An operation implemented with a persistent handle `R` that names no code, closed at a `J`
that keeps `R` (`ImplementedBy.triples`, `ImplementedBy.close`). -/
example {R : IProp GF} [Persistent R] (hJ : J.Frames R)
    (himpl : ∀ a (i : ThreadId), R ∗ P a ⊢ lWP (op a) @ s ; i ; ∅ {{ v, Q a v }}) :
    R ∗ lWP[opSpec op P Q ∪ J] e @ s; i; E {{ Φ }} ⊢ lWP[J] e @ s; i; E {{ Φ }} := by
  have h : (opSpec op P Q).ImplementedBy s (fun _ => R) := .triples fun _ a i => himpl a i
  exact h.close hJ

/-- Two operations implemented with a handle `R X` at the family `X` of client code, the second
keeping it, closed together at the empty specification with the handle at client code against
both (`ImplementedBy.union`, `ImplementedBy.close_empty`). -/
example {R : lwp.Hyp Expr Val GF → IProp GF} [∀ X, Persistent (R X)]
    {op₁ op₂ : A → Expr} {P₁ P₂ : A → IProp GF} {Q₁ Q₂ : A → Val → IProp GF}
    (h₁ : ∀ X a (i : ThreadId), R X ∗ P₁ a ⊢ lWP (op₁ a) @ s ; i ; ∅ {{ v, Q₁ a v }})
    (h₂ : ∀ X a (i : ThreadId), R X ∗ P₂ a ⊢ lWP (op₂ a) @ s ; i ; ∅ {{ v, Q₂ a v }}) :
    R (lwp.client s (opSpec op₁ P₁ Q₁ ∪ opSpec op₂ P₂ Q₂)) ∗
        lWP[opSpec op₂ P₂ Q₂ ∪ opSpec op₁ P₁ Q₁] e @ s; i; E {{ Φ }} ⊢
      lWP e @ s; i; E {{ Φ }} := by
  have hI₁ : (opSpec op₁ P₁ Q₁).ImplementedBy s R := .triples fun X a i => h₁ X a i
  have hI₂ : (opSpec op₂ P₂ Q₂).ImplementedBy s R := .triples fun X a i => h₂ X a i
  exact (hI₁.union hI₂ fun _ => .triples fun _ _ _ => sep_elim_right).close_empty

/-- An implemented specification is implemented with any handle. -/
example {R : lwp.Hyp Expr Val GF → IProp GF} (h : C₁.Implemented s) : C₁.ImplementedBy s R :=
  h.implementedBy

/-! ## A loop that calls the operation -/

section Loop

variable {I : A → IProp GF} {f : A → A}

/-- A loop against the specification of `op`, by `lwp_coind` directly at `lWP[J]`: each round
calls `op x` in the context `K`, whose result steps to the next round. -/
theorem loop (K : Ectx) [Language.Context (fill (Expr := Expr) K)]
    (hv : ∀ x, toVal (op x) = none) (hP : ∀ x, I x ⊢ P x)
    (hstep : ∀ (X : ThreadId → CoPset → Expr → (Val → IProp GF) → IProp GF) x (v : Val),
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
    (hstep : ∀ (X : ThreadId → CoPset → Expr → (Val → IProp GF) → IProp GF) x (v : Val),
      Q x v ∗ (I (f x) -∗ X i E (fill K (op (f x))) Φ) ⊢
        lwp.pre s X i E (fill K ((v : Val) : Expr)) Φ)
    (himpl : ∀ a (i : ThreadId), P a ⊢ lWP (op a) @ s ; i ; ∅ {{ v, Q a v }}) (x : A) :
    I x ⊢ lWP (fill K (op x)) @ s; i; E {{ Φ }} :=
  (loop K hv hP hstep x).trans (opSpec_implemented himpl).close_empty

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
info: 'Lantana.lwp.CallSpec_gen.ImplementedBy.union' depends on axioms:
  [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lwp.CallSpec_gen.ImplementedBy.union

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
