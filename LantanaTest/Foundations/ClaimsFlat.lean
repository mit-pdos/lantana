/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LantanaTest.Foundations.Claims
public import Lantana.BaseLogic.Flat

/-! # Claims at the flat model

The claims of `LantanaTest/Foundations/Claims.lean` at the flat model of the logic
(`Lantana/BaseLogic/Flat.lean`), which has no rank: the propositions of a flat world over the
cameras `GS` whose registry has one label. The decoder at a knowledge `G` reads that label as
`□ G ()` by definition (`flatDec`), so the equation that the abstract test asks of the decoder
holds by `rfl` at every knowledge (`flatDec_read`). The knowledge that holds the handle of the
invariant is consistent (`flat_consistent`), and a thread runs the loop at the decoder at what is
known (`flat_loop_lwp`).

The statements are closed in the model: no hypothesis about the propositions or the decoder
remains. The language, its pure step and the ghost state of the program logic stay parameters:
the language rules that are common are those of an abstract language, and the adequacy of `lWP`
is stated over the tower. -/

@[expose] public noncomputable section

namespace LantanaTest.Foundations.ClaimsFlat

open Iris Iris.BI Lantana NoStepIndex NoStepIndex.Flat
open Iris.ProgramLogic (toVal Language EvContext)
open LantanaTest.Foundations.Claims (loopClaims loop_consistent loop_lwp)

universe u

/-- The propositions: the flat world over the cameras `GS`, with one label. -/
abbrev Logic (GS : GSig.{u}) : Type u := FlatProp (GRes GS) Unit

/-- The decoder at a knowledge reads the one label as the claim of the knowledge. -/
abbrev flatDec {GS : GSig.{u}} (G : Unit → Logic GS) : DecGS (Logic GS) Unit :=
  ⟨fun _ => iprop(□ G ())⟩

/-- The decoder reads the label as the claim, by definition. -/
theorem flatDec_read {GS : GSig.{u}} (G : Unit → Logic GS) :
    (flatDec G).dec () = iprop(□ G ()) :=
  rfl

variable {Expr State Event Val Ectx : Type} {GS : GSig.{u}} {Lv : Type _}
variable [Λ : Language Expr State Event Val] [EvContext Expr Ectx] {Idx : Type}
  [ModelGS_gen Idx GS] [Fairness.Assumptions Idx Expr State]
variable [Crash Expr State Event Val] [L : LantanaGS_gen Expr State Event Val Lv (Logic GS)]
  [TemporalInterpDec Expr State Event (Logic GS) Unit]
variable [Inhabited State] (ς : ThreadId → Expr → Logic GS) [∀ i, PureExecSI (Ectx := Ectx) ς i]
  (loop : Expr) [Language.PureExec True 1 loop loop] (hloop : toVal loop = none)
  (hkeep : ∀ i (e e' : Expr), Language.PurePrimStep e e' → KeepsCrashed (Ectx := Ectx) i e)
  (hng : ∀ i (e e' : Expr), Language.PurePrimStep e e' →
    NeverGranted (Ectx := Ectx) (Idx := Idx) i e)
  (N : Namespace) {s : Stuckness}

include hkeep hng in
/-- The knowledge that holds the handle of the invariant is consistent, at the flat model. -/
theorem flat_consistent :
    (loopClaims flatDec ς loop hloop).Consistent s ∅ fun _ => Mask.invL N () :=
  loop_consistent flatDec () (fun G => iprop(□ G ())) flatDec_read
    (fun _ => intuitionistically_elim) ς loop hloop hkeep hng N

include hkeep hng N in
/-- **The loop runs at the flat model**, at the decoder at what is known. -/
theorem flat_loop_lwp (i : ThreadId) :
    letI := flatDec ((loopClaims flatDec ς loop hloop).known s ∅)
    ς i loop ∗ thCarriers i ∅ ⊢ lWP loop @ s; i; ⊤ {{ (fun _ => iprop(True)) }} :=
  loop_lwp flatDec () (fun G => iprop(□ G ())) flatDec_read
    (fun _ => intuitionistically_elim) ς loop hloop hkeep hng N (fun _ => .rfl) i

end LantanaTest.Foundations.ClaimsFlat
