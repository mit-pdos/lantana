/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LantanaTest.ProgramLogic.WeakestPre.Call
public import Lantana.Extensions.ProgramLogic.WeakestPre.Link
public import Lantana.ProofMode.Cofix

/-! # Tests of linking

Over any language: specifications that keep a frame; the client of
`LantanaTest/ProgramLogic/WeakestPre/Call.lean` closed by an implementation by weakest
preconditions, also one that holds a persistent handle at the names of a library; a client
linked with a library at an enlarged mask; and a loop that calls the operation, by `lwp_cofix`,
then closed.
See `Lantana/Extensions/ProgramLogic/WeakestPre/Link.lean`. -/

@[expose] public noncomputable section

namespace LantanaTest.Extensions.ProgramLogic.WeakestPre.Link

open Iris Iris.BI Iris.ProofMode Iris.Std.LawfulSet NoStepIndex Lantana Lantana.Model
open LantanaTest.ProgramLogic.WeakestPre.Call (opSpec client)
open Iris.ProgramLogic (toVal Language EvContext)
open Iris.ProgramLogic.EvContext (fill)
open Iris.ProgramLogic.ToVal (ofVal)
open Ordinals (Ordinal)

variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)]
  {U : Type 3 → Type 3} [InvIn GF U] {Idx : Type} [ModelIn Idx B]
variable {Expr State Event Val Ectx : Type} [Language Expr State Event Val]
  [EvContext Expr Ectx] [TraceIn Expr State Event B] [LProgramG B GF Expr State Event Val]
  [Crash Expr State Event Val] [Fairness.Assumptions Idx Expr State]
variable {β : Bound Ordinal.{2}} {d : Label Ordinal.{2} B GF U → iProp B GF}
  {J J' : LCallSpec B GF Expr Val} {i : ThreadId} {E T : NSet Name} {e : Expr}
  {Φ : Val → iProp B GF} {R : iProp B GF} [Persistent R]
variable {α : Type} {op : α → Expr} {P : α → ThreadId → iProp B GF}
  {Q : α → ThreadId → Val → iProp B GF}

/-! ## Specifications that keep a frame -/

/-- An operation given by triples and the empty specification keep every frame. -/
example : (opSpec op P Q ∪ ∅ : LCallSpec B GF Expr Val).Frames R T :=
  LCallSpec.Frames.union LCallSpec.Frames.triples LCallSpec.Frames.empty

/-! ## Closing by weakest preconditions -/

/-- The client closed by an implementation of `op` by weakest preconditions against `J`. -/
example (K : Ectx) [Language.Context (fill (Expr := Expr) K)] (a : α) (hv : toVal (op a) = none)
    (himpl : ∀ a i, P a i ⊢ plwp β d J ⊥ i ∅ (op a) (Q a i)) :
    P a i ∗ (∀ v, Q a i v -∗ plwp β d (opSpec op P Q ∪ J) ⊥ i E (fill K (ofVal v)) Φ) ⊢
      plwp β d J ⊥ i E (fill K (op a)) Φ :=
  (client K a hv).trans (LCallSpec.plwp_close_triples himpl)

/-- The same with an implementation that holds a persistent handle `R` at the names `T` of a
library, when the calls of `J` keep `R` above `T`. -/
example (hJ : J.Frames R T) (hT : T ⊆ E) (K : Ectx) [Language.Context (fill (Expr := Expr) K)]
    (a : α) (hv : toVal (op a) = none)
    (himpl : ∀ a i, R ∗ P a i ⊢ plwp β d J ⊥ i (∅ ∪ T) (op a) (Q a i)) :
    R ∗ P a i ∗ (∀ v, Q a i v -∗ plwp β d (opSpec op P Q ∪ J) ⊥ i E (fill K (ofVal v)) Φ) ⊢
      plwp β d J ⊥ i E (fill K (op a)) Φ :=
  (sep_mono_right (client K a hv)).trans (LCallSpec.plwp_close_triples_frame hJ himpl hT)

/-! ## Linking -/

/-- A client against `J' ∪ J`, with the handle of the library that implements `J'` at the names
`T`, is a weakest precondition against `J` at its mask enlarged by `T`. -/
example (hJ : J.Frames R T)
    (hJ' : ∀ i E e Q, T ⊆ E →
      R ∗ J'.spec (plwpConf (Ectx := Ectx) β d (J' ∪ J) ⊥) i E e Q ⊢
        lwpStep β d J (plwpConf β d (J' ∪ J) ⊥) (i, E, e, Q)) :
    R ∗ plwp β d (J' ∪ J) ⊥ i E e Φ ⊢ plwp β d J ⊥ i (E ∪ T) e Φ :=
  LCallSpec.plwp_link hJ hJ'

/-- The hypothesis of `glwp_mono_callSpec_persistent` from a specification that keeps `R`. -/
example (hJ : J.Frames R ∅) (W : LConf B GF Expr Val → iProp B GF) (Ψ : Val → iProp B GF) :
    R ∗ J.spec W i E e Ψ ⊢ J.spec (fun a => iprop(R ∗ W a)) i E e Ψ :=
  LCallSpec.Frames.sep_spec hJ (fun _ _ _ _ _ => sep_elim_right) W i E e Ψ

/-! ## A loop that calls the operation -/

section Loop

variable {I : α → iProp B GF} {f : α → α}

/-- A loop against the specification of `op`, by `lwp_cofix`: each round calls `op x` in the
context `K`, whose result steps to the next round. -/
theorem loop (K : Ectx) [Language.Context (fill (Expr := Expr) K)]
    (hv : ∀ x, toVal (op x) = none) (hP : ∀ x, I x ⊢ P x i)
    (hstep : ∀ (W : LConf B GF Expr Val → iProp B GF) x v,
      Q x i v ∗ (I (f x) -∗ W (i, E, fill K (op (f x)), Φ)) ⊢
        lwpPre β d W (i, E, fill K (ofVal v), Φ)) (x : α) :
    I x ⊢ plwp β d (opSpec op P Q ∪ J) ⊥ i E (fill K (op x)) Φ := by
  iintro HI
  lwp_cofix as IH generalizing %x
  iapply glwp_bind K
  iapply LCallSpec.glwp_call_triples LCallSpec.le_union_left x empty_subset (hv x)
  isplitl [HI]
  · iapply hP $$ HI
  iintro %v HQ
  iapply lwpPre_glwp
  iapply hstep
  iframe HQ
  iintro HI
  iapply IH $$ %(f x) HI

/-- The loop closed by an implementation of `op` by weakest preconditions against `J`. -/
example (K : Ectx) [Language.Context (fill (Expr := Expr) K)]
    (hv : ∀ x, toVal (op x) = none) (hP : ∀ x, I x ⊢ P x i)
    (hstep : ∀ (W : LConf B GF Expr Val → iProp B GF) x v,
      Q x i v ∗ (I (f x) -∗ W (i, E, fill K (op (f x)), Φ)) ⊢
        lwpPre β d W (i, E, fill K (ofVal v), Φ))
    (himpl : ∀ a i, P a i ⊢ plwp β d J ⊥ i ∅ (op a) (Q a i)) (x : α) :
    I x ⊢ plwp β d J ⊥ i E (fill K (op x)) Φ :=
  (loop K hv hP hstep x).trans (LCallSpec.plwp_close_triples himpl)

end Loop

end LantanaTest.Extensions.ProgramLogic.WeakestPre.Link

end
