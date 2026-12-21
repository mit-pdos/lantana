/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ProgramLogic.WeakestPre.Simulation

/-! # Tests of a persistent frame

Over any language: under a persistent handle `R`, a client against an operation that does not
mention `R` is a client against the same operation that requires `R`
(`glwp_mono_callSpec_persistent`), and one step keeps `R` (`lwpStep_sep_persistent`).
See `Lantana/ProgramLogic/WeakestPre/Simulation.lean`. -/

@[expose] public noncomputable section

namespace LantanaTest.ProgramLogic.WeakestPre.Simulation

open Iris Iris.BI Iris.ProofMode NoStepIndex Lantana Lantana.Model
open Iris.ProgramLogic (Language EvContext)
open Ordinals (Ordinal)

variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)]
  {U : Type 3 → Type 3} [InvIn GF U] {Idx : Type} [ModelIn Idx B]
variable {Expr State Event Val Ectx : Type} [Language Expr State Event Val]
  [EvContext Expr Ectx] [TraceIn Expr State Event B] [LProgramG B GF Expr State Event Val]
  [Crash Expr State Event Val] [Fairness.Assumptions Idx Expr State]
variable {β : Bound Ordinal.{2}} {d : Label Ordinal.{2} B GF U → iProp B GF}
  {r g : LConf B GF Expr Val → iProp B GF} {i : ThreadId} {E : NSet Name} {e : Expr}
  {Φ : Val → iProp B GF}
variable {α : Type} {op : α → Expr} {P : α → ThreadId → iProp B GF} {M : α → NSet Name}
  {Q : α → ThreadId → Val → iProp B GF} {R : iProp B GF} [Persistent R]

omit [TraceIn Expr State Event B] [LProgramG B GF Expr State Event Val]
  [Crash Expr State Event Val] in
/-- Each call of the operation without the handle, with the handle, is a call of the operation
that requires it. -/
theorem sep_handle (W : LConf B GF Expr Val → iProp B GF) (i : ThreadId) (E : NSet Name)
    (e : Expr) (Ψ : Val → iProp B GF) :
    R ∗ (LCallSpec.triples P op M Q).spec W i E e Ψ ⊢
      (LCallSpec.triples (fun a i => iprop(R ∗ P a i)) op M Q).spec
        (fun a => iprop(R ∗ W a)) i E e Ψ := by
  dsimp only
  iintro ⟨#HR, %a, HP, %h, HQ⟩
  iexists a
  iframe %h HR HP HQ

/-- A client against the operation without the handle, under the handle, is a client against
the operation that requires it. -/
example :
    R ∗ glwp (Ectx := Ectx) β d (LCallSpec.triples P op M Q) r g i E e Φ ⊢
      glwp β d (LCallSpec.triples (fun a i => iprop(R ∗ P a i)) op M Q) r g i E e Φ :=
  glwp_mono_callSpec_persistent sep_handle

/-- One step keeps the handle, into the family with the handle. -/
example (W : LConf B GF Expr Val → iProp B GF) :
    R ∗ lwpStep (Ectx := Ectx) β d (LCallSpec.triples P op M Q) W (i, E, e, Φ) ⊢
      lwpStep β d (LCallSpec.triples (fun a i => iprop(R ∗ P a i)) op M Q)
        (fun a => iprop(R ∗ W a)) (i, E, e, Φ) :=
  lwpStep_sep_persistent sep_handle _

end LantanaTest.ProgramLogic.WeakestPre.Simulation

end
