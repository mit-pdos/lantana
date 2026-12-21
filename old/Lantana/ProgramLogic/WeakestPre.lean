-- Ported (lane F1): the step, the closure, compatibility and the judgment went to
-- `Lantana/ProgramLogic/WeakestPre/{Step,WeakestPre}.lean`. Left here: `lwp_coind`, the premise of
-- the tactic `lwp_coind` (`old/Lantana/ProgramLogic/Coind.lean`, lane F2); the package's tactic
-- uses `gwp_cofix` directly, whose twin is `glwp_cofix`.
/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.

Based on Iris-Lean's `Iris.ProgramLogic.TotalWeakestPre` and `Iris.ProgramLogic.WeakestPre`,
whose headers read:
  Copyright (c) The Iris-Lean Contributors
  Released under Apache 2.0 license as described in the file LICENSE.
  Authors: Marcelo Fornet, Zongyuan Liu (`TotalWeakestPre`); Fernando Leal (`WeakestPre`)
Modified by the Lantana-Lean Contributors; the module documentation describes the changes.
-/
module

public import NoStepIndex.ProgramLogic.Coinduction.GPaco
public import Lantana.ProgramLogic.WeakestPreStep
public import Lantana.ProgramLogic.CallSpec

/-! # The liveness weakest precondition `lWP`

`lWP[J]⟨r, g⟩ e @ s; i; E {{ Φ }}` is generalized parameterized coinduction (`gpaco`,
`NoStepIndex/ProgramLogic/Coinduction/GPaco.lean`) over one step against `J`, up to a closure
(bind, weakening, model updates, custody of the state interpretation) that is weakly compatible
with the step at every `J`. A step is the postcondition of a value, or an update of the thread
before a step of the program or a call of `J`. The hypothesis `r` is usable at once, `g` after a
step; loops are proved by coinduction (`lwp_cofix`; in the proof mode, `lwp_coind`). `lWP[J]`
is the greatest fixed point of `lwp.stepAt s J` (`lwp_eq_gfp`); the plain judgment, at `J = ∅`,
that of `lwp.pre`. See `docs/program-logic.md`, §2.
-/

@[expose] public noncomputable section

namespace Lantana

open Iris Iris.BI Iris.ProofMode NoStepIndex
open Iris.ProgramLogic (toVal Language PrimStep EvContext EvContextOps)
open Iris.ProgramLogic.PrimStep (primStep)
open Iris.ProgramLogic.EvContext (fill)
open scoped NoStepIndex.Lattice

/-- `Lattice.gpaco_cofix` for the candidate family that is `I x` at `a x`: the form of the loops
of `lWP` (`lwp_cofix_indexed`, its one user). A fact about the package's `Lattice.gpaco`, private
here until the package states it. -/
private theorem Lattice.gpaco_cofix_indexed {PROP Arg A : Type _} [BI PROP]
    {F clo : (Arg → PROP) → Arg → PROP} (hF : Lattice.Monotone F) (hclo : Lattice.Monotone clo)
    {r g : Arg → PROP} {I : A → PROP} {a : A → Arg}
    (h : ∀ g', g ≤ g' → (∀ x, I x ⊢ g' (a x)) → ∀ x, I x ⊢ Lattice.gpaco F clo r g' (a x))
    (x : A) : I x ⊢ Lattice.gpaco F clo r g (a x) := by
  have hl : ∀ y, I y ⊢ iprop(∃ z, ⌜a y = a z⌝ ∧ I z) := fun y =>
    (and_intro (pure_intro rfl) .rfl).trans
      (exists_intro (Ψ := fun z => iprop(⌜a y = a z⌝ ∧ I z)) y)
  refine (hl x).trans (Lattice.pi_le_iff_entails.1
    (Lattice.gpaco_cofix (l := fun b => iprop(∃ z, ⌜b = a z⌝ ∧ I z)) hF hclo
      fun g' hg hl' => Lattice.pi_le_iff_entails.2 fun b => ?_) (a x))
  refine exists_elim fun y => pure_elim_left fun hb => ?_
  subst hb
  exact h g' hg (fun z => (hl z).trans (hl' _)) y

section Lwp

variable {Expr State Event Val Ectx : Type} {PROP : Type _} {G : GSig} {Nm K : Type _}
  [LogicG PROP G Nm K] {Lv : Type _}
variable [Λ : Language Expr State Event Val] [EvContext Expr Ectx] {Idx : Type} [DecGS PROP K]
  [ModelGS_gen Idx G]
variable [Crash Expr State Event Val] [L : LantanaGS_gen Expr State Event Val Lv PROP]
  [TemporalInterp_gen Expr State Event PROP]

variable [Fairness.Assumptions Idx Expr State]

/-- Coinduction in the proof mode (`lwp_cofix_indexed` with the persistent context added to
`I x`): `g ≤ g'` is a fact, with which `lwp_hyp_mono` restates the judgments of the context at
`g'`. -/
theorem lwp_coind {A : Type _} {I : A → PROP} {i : A → ThreadId} {E : A → CoPset} {e : A → Expr}
    {Φ : A → Val → PROP} :
    □ (∀ g' : lwp.Hyp_gen Expr Val PROP, ⌜g ≤ g'⌝ -∗
        □ (∀ x, I x -∗ g' (i x, E x, e x, Φ x)) -∗
        ∀ x, I x -∗ lWP[J]⟨r, g'⟩ (e x) @ s; (i x); (E x) {{ Φ x }}) ⊢
      ∀ x, I x -∗ lWP[J]⟨r, g⟩ (e x) @ s; (i x); (E x) {{ Φ x }} := by
  suffices h : ∀ P : PROP, (P ⊢ ∀ g' : lwp.Hyp_gen Expr Val PROP, ⌜g ≤ g'⌝ -∗
      □ (∀ x, I x -∗ g' (i x, E x, e x, Φ x)) -∗
        ∀ x, I x -∗ lWP[J]⟨r, g'⟩ (e x) @ s; (i x); (E x) {{ Φ x }}) →
      □ P ⊢ ∀ x, I x -∗ lWP[J]⟨r, g⟩ (e x) @ s; (i x); (E x) {{ Φ x }} from h _ .rfl
  intro P hP
  have key := lwp_cofix_indexed (s := s) (J := J) (r := r) (g := g)
    (I := fun x => iprop(□ P ∗ I x)) (i := i) (E := E) (e := e) (Φ := Φ) fun g' hg hl x => by
      iintro ⟨#HP, HI⟩
      iapply hP $$ HP %g' [] [] %x HI
      · ipureintro
        exact hg
      · iintro !> %z HI
        iapply hl z
        isplitl []
        · iexact HP
        · iexact HI
  iintro #HP %x HI
  iapply key x
  isplitl []
  · iexact HP
  · iexact HI

end Lwp

end Lantana
