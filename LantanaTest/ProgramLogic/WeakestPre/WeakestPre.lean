/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LantanaTest.ProgramLogic.WeakestPre.Lang
public import NoStepIndex.ProofMode.Invariants

/-! # Tests of the weakest precondition

At the language of workers and its closed base (`LantanaTest/ProgramLogic/WeakestPre/Lang.lean`),
under any bound at any decoder: the judgment elaborates with no annotation of the language, which
the base gives, and its parts unfold as stated; the proof-mode instances eliminate updates into
the judgment, also around an atomic expression; framing, values, masks and bind. At any base that
holds the cells of the language, an invariant is opened around an atomic expression.
See `Lantana/ProgramLogic/WeakestPre/WeakestPre.lean`. -/

@[expose] public noncomputable section

namespace LantanaTest.ProgramLogic.WeakestPre

open Iris Iris.BI Iris.ProofMode Iris.Std.LawfulSet NoStepIndex Lantana Lantana.Model
open LantanaTest.ProgramLogic.WeakestPre.Lang
open Iris.ProgramLogic (EvContext EvContextOps Language)
open Iris.ProgramLogic.EvContext (fill)
open Iris.ProgramLogic.ToVal (ofVal)
open Iris.ProgramLogic.Language (Atomic)
open Ordinals (Ordinal)

variable {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)] {U : Type 3 → Type 3} [InvIn GF U]
  {β : Bound Ordinal.{2}} {d : Label Ordinal.{2} Base GF U → iProp Base GF}
  {J : LCallSpec Base GF Exp Unit} {r g : LConf Base GF Exp Unit → iProp Base GF} {i : ThreadId}
  {E E₂ : NSet Name} {e : Exp} {Φ : Unit → iProp Base GF} {P Q : iProp Base GF}

/-! ## The definitions -/

/-- The judgment elaborates at the base with no annotation: the base gives the language. -/
example : iProp Base GF :=
  glwp β d J r g i E e Φ

/-- `plwp` is `glwp` with no hypothesis usable at once. -/
example :
    plwp β d J g i E e Φ = glwp β d J ⊥ g i E e Φ :=
  rfl

/-- The judgment is the coinduction of the step up to the closure. -/
example :
    glwp β d J r g i E e Φ = Lattice.gpaco (lwpStep β d J) (lwpClo β d) r g (i, E, e, Φ) :=
  rfl

/-- At a value, one step is the model update into the postcondition. -/
example (W : LConf Base GF Exp Unit → iProp Base GF) :
    lwpStep β d J W (i, E, .ret, Φ) = mupd β d E E (Φ ()) :=
  rfl

/-- At a worker, one step is an update of the thread before a step of the program or a call. -/
example (W : LConf Base GF Exp Unit → iProp Base GF) (n : Nat) :
    lwpStep β d J W (i, E, .work n, Φ) = lwp.mupdAt β d i E (.work n)
      iprop(lwpPre β d W (i, E, .work n, Φ) ∨ J.call W (i, E, .work n, Φ)) :=
  rfl

/-- A forked thread terminates with the postcondition of forked threads. -/
example (j : ThreadId) (v : Unit) :
    lwp.liftTerm j (forkPost Exp St) v ⊣⊢@{iProp Base GF} Th.done j ∗ True :=
  .rfl

/-- The last step of a worker reaches a value: `work 0` is atomic. -/
instance atomic_work_zero : Atomic (State := St) .WeaklyAtomic (Exp.work 0) where
  atomic h := by
    rcases primStep_iff.mp h with _ | _
    intro _ _ _ _ h
    cases h

/-! ## Updates in front of the judgment at its mask -/

example : fupd β d E E P ∗ (P -∗ glwp β d J r g i E e Φ) ⊢ glwp β d J r g i E e Φ := by
  iintro ⟨HP, H⟩
  imod HP
  iapply H $$ HP

example : iprop(|==> P) ∗ (P -∗ glwp β d J r g i E e Φ) ⊢ glwp β d J r g i E e Φ := by
  iintro ⟨HP, H⟩
  imod HP
  iapply H $$ HP

example : mupd β d E E P ∗ (P -∗ glwp β d J r g i E e Φ) ⊢ glwp β d J r g i E e Φ := by
  iintro ⟨HP, H⟩
  imod HP
  iapply H $$ HP

/-- `ihave` with a `>` pattern: the model update is added in front of the goal. -/
example : mupd β d E E P ∗ (P -∗ glwp β d J r g i E e Φ) ⊢ glwp β d J r g i E e Φ := by
  iintro ⟨HP, H⟩
  ihave >HP := HP
  iapply H $$ HP

/-! ## Mask-changing updates in front of an atomic expression -/

example :
    fupd β d E E₂ P ∗ (P -∗ plwp β d ∅ ⊥ i E₂ (.work 0) (fun v => fupd β d E₂ E (Φ v))) ⊢
      glwp β d J r g i E (.work 0) Φ := by
  iintro ⟨HP, H⟩
  imod HP
  iapply H $$ HP

example :
    mupd β d E E₂ P ∗ (P -∗ plwp β d ∅ ⊥ i E₂ (.work 0) (fun v => mupd β d E₂ E (Φ v))) ⊢
      glwp β d J r g i E (.work 0) Φ := by
  iintro ⟨HP, H⟩
  imod HP
  iapply H $$ HP

/-! ## Framing, wands, values, masks -/

example : P ∗ glwp β d J r g i E e (fun _ => Q) ⊢ glwp β d J r g i E e (fun _ => iprop(P ∗ Q)) := by
  iintro ⟨HP, H⟩
  iframe HP
  iexact H

example : Φ () ⊢ glwp β d J r g i E Exp.ret Φ := glwp_value

example (h : E ⊆ E₂) : glwp β d J r g i E e Φ ⊢ glwp β d J r g i E₂ e Φ := glwp_mask_mono h

/-- A plain judgment against the empty call specification is one against `J` with hypotheses. -/
example : plwp β d ∅ ⊥ i E e Φ ⊢ glwp β d J r g i E e Φ := by
  iintro H
  iexact H

/-- A value of the plain judgment gives its postcondition after a model update. -/
example : plwp β d J g i E Exp.ret Φ ⊢ mupd β d E E (Φ ()) := plwp_value_inv

/-! ## Bind: a context around an expression -/

example (K₁ K₂ : Unit) [Language.Context (fill (Expr := Exp) K₁)]
    [Language.Context (fill (Expr := Exp) K₂)] :
    glwp β d J r g i E e (fun v => glwp β d J r g i E (fill K₁ (fill K₂ (ofVal v))) Φ) ⊢
      glwp β d J r g i E (fill K₁ (fill K₂ e)) Φ := by
  iintro H
  rw [EvContext.fill_comp]
  iapply glwp_bind (EvContextOps.comp K₁ K₂)
  isimp only [← EvContext.fill_comp]
  iexact H

/-! ## The empty context -/

example : glwp β d J r g i E e Φ ⊢ glwp β d J r g i E (fill (EvContextOps.empty : Unit) e) Φ := by
  rw [EvContext.fill_empty]

/-! ## An invariant opened around an atomic expression, at any base

At the closed base, instance search for `iinv` exceeds the default `synthInstance.maxSize`, as in
`LantanaTest/Lib/Libraries.lean`; the rules of the invariants do not depend on the base. -/

section General

variable {B : Type 2} [UCMRA B] [ModelIn Empty B] [TraceIn Exp St Unit B]
  [LProgramG B GF Exp St Unit Unit] [NativeLabel U]
  {D : (r : Ordinal.{2}) → LabelAt B GF U r → iProp B GF} [ReadsNative D]

/-- `iinv` around the atomic `work 0`: the goal at the inner mask is plain, against `∅`. -/
example (N : Namespace) {J : LCallSpec B GF Exp Unit} {r g : LConf B GF Exp Unit → iProp B GF}
    {Φ : Unit → iProp B GF} (P : iProp B GF) {t : Ordinal.{2}} [HasRank P t] [RankIn t β]
    (hN : ↑N ⊆ E) :
    invP ↑N P ∗ (P -∗ plwp β (dec D) ∅ ⊥ i (E \ ↑N) (.work 0)
        (fun v => fupd β (dec D) (E \ ↑N) (E \ ↑N) iprop(P ∗ Φ v))) ⊢
      glwp β (dec D) J r g i E (.work 0) Φ := by
  iintro ⟨#Hinv, H⟩
  iinv Hinv with HP
  iapply H $$ HP

end General

end LantanaTest.ProgramLogic.WeakestPre
