/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LantanaTest.ProgramLogic.WeakestPre.Lang

/-! # Tests of the weakest precondition

At the language of workers and its closed base (`LantanaTest/ProgramLogic/WeakestPre/Lang.lean`),
under any bound at any decoder: the judgment elaborates with no annotation of the language, which
the base gives, and its parts unfold as stated.
See `Lantana/ProgramLogic/WeakestPre/WeakestPre.lean`. -/

@[expose] public noncomputable section

namespace LantanaTest.ProgramLogic.WeakestPre

open Iris Iris.BI Iris.ProofMode NoStepIndex Lantana Lantana.Model
open LantanaTest.ProgramLogic.WeakestPre.Lang
open Ordinals (Ordinal)

variable {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)] {U : Type 3 → Type 3} [InvIn GF U]
  {β : Bound Ordinal.{2}} {d : Label Ordinal.{2} Base GF U → iProp Base GF}
  {J : LCallSpec Base GF Exp Unit} {i : ThreadId} {E : NSet Name} {Φ : Unit → iProp Base GF}

/-! ## The definitions -/

/-- The judgment elaborates at the base with no annotation: the base gives the language. -/
example (r g : LConf Base GF Exp Unit → iProp Base GF) (e : Exp) : iProp Base GF :=
  glwp β d J r g i E e Φ

/-- `plwp` is `glwp` with no hypothesis usable at once. -/
example (g : LConf Base GF Exp Unit → iProp Base GF) (e : Exp) :
    plwp β d J g i E e Φ = glwp β d J ⊥ g i E e Φ :=
  rfl

/-- The judgment is the coinduction of the step up to the closure. -/
example (r g : LConf Base GF Exp Unit → iProp Base GF) (e : Exp) :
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

end LantanaTest.ProgramLogic.WeakestPre
