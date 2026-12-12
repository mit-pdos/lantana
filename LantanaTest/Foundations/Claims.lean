/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ProgramLogic.Knowledge.Claims
public import Lantana.ProgramLogic.Lifting
public import Lantana.BaseLogic.Mask.Invariants

/-! # Claims over an abstract model, on the side of knowledge

A family of claims (`lwp.Claims`) over any model of the common interface and any language: one
claim, the loop `loop` (a pure step to itself), run by a thread from its token `ς i loop` and
its empty set of carriers. The claim is stored in an invariant under the label `code`, which the
decoder at a knowledge `G` reads as `□ G ()` (`hdec`). Each round of the loop takes its step,
opens the invariant, reads the claim at `G`, closes the invariant and runs the claim under the
licence (`loop_valid`). So the knowledge that holds the handle of the invariant is consistent
(`loop_consistent`), the claim is known from the handle (`loop_known`), and a thread that
allocates the invariant with what is known runs the loop by the plain judgment (`loop_lwp`).
No rank is mentioned. -/

@[expose] public noncomputable section

namespace LantanaTest.Foundations.Claims

open Iris Iris.BI Iris.ProofMode Lantana NoStepIndex
open Iris.ProgramLogic (toVal Language EvContext)

variable {Expr State Event Val Ectx : Type} {PROP : Type _} {GS : GSig} {Nm K : Type _}
  [LogicG PROP GS Nm K] {Lv : Type _}
variable [Λ : Language Expr State Event Val] [EvContext Expr Ectx] {Idx : Type}
  [ModelGS Idx GS] [Fairness.Assumptions Idx Expr State]
variable [Crash Expr State Event Val] [L : LantanaGS Expr State Event Val Lv PROP]
  [TemporalInterp Expr State Event PROP]

/-- The family of one claim: the loop `loop`, at the full mask, run by the thread `i` from the
token `ς i loop` and its empty set of carriers, with no postcondition. -/
abbrev loopClaims (dec : (Unit → PROP) → DecGS PROP K) (ς : ThreadId → Expr → PROP)
    (loop : Expr) (hloop : toVal loop = none) : lwp.Claims Expr Val PROP K Unit where
  dec := dec
  mask _ := ⊤
  expr _ := loop
  expr_not_value _ := hloop
  pre _ _ i := iprop(ς i loop ∗ thCarriers i ∅)
  post _ _ _ _ := iprop(True)

variable [Inhabited State] (dec : (Unit → PROP) → DecGS PROP K) (code : K)
  (hdec : ∀ G, (dec G).dec code = iprop(□ G ()))
  (ς : ThreadId → Expr → PROP) [∀ i, PureExecSI (Ectx := Ectx) ς i]
  (loop : Expr) [Language.PureExec True 1 loop loop] (hloop : toVal loop = none)
  (hkeep : ∀ i (e e' : Expr), Language.PurePrimStep e e' → KeepsCrashed (Ectx := Ectx) i e)
  (hng : ∀ i (e e' : Expr), Language.PurePrimStep e e' →
    NeverGranted (Ectx := Ectx) (Idx := Idx) i e)
  (N : Namespace) {s : Stuckness}

include hdec hkeep hng in
/-- **The claim is valid at every knowledge**, from the handle of the invariant: after its step,
a round opens the invariant, reads the claim at the knowledge, closes the invariant and runs the
claim under the licence. -/
theorem loop_valid (G : Unit → PROP) :
    Mask.invL N code ⊢ (loopClaims dec ς loop hloop).valid s ∅ G () := by
  letI D := dec G
  haveI hS : Stored iprop(□ G ()) code := ⟨hdec G⟩
  rw [show Mask.invL N code = Mask.inv N iprop(□ G ()) from rfl]
  unfold lwp.Claims.valid
  iintro #Hinv %i ⟨Hς, Hc⟩
  iapply lwp_pure_step_simple (ς := ς) (φ := True) (e₂ := loop) 1 (by omega) ∅ ∅ trivial
    (hkeep i) (hng i)
  isplitl [Hς]
  · iexact Hς
  isplitl [Hc]
  · iexact Hc
  isplitr
  · iapply Obl.fuels_empty
  isplitr
  · iapply Wit.layers_empty
  iintro Hς Hc -
  iapply fupd_mupd
  imod Mask.inv_acc CoPset.subseteq_top $$ Hinv with ⟨HG, Hclose⟩
  icases HG with #HG
  imod Hclose $$ [] with -
  · imodintro
    iexact HG
  imodintro
  iapply (loopClaims dec ς loop hloop).lwp_run (G := G) (c := ()) Std.LawfulSet.subset_refl
    $$ [Hς Hc]
  · isplitr
    · iexact HG
    isplitl [Hς]
    · iexact Hς
    · iexact Hc
  · iintro %v Hv
    iexact Hv

include hdec hkeep hng in
/-- **A knowledge that is consistent**: the one that holds the handle of the invariant. -/
theorem loop_consistent :
    (loopClaims dec ς loop hloop).Consistent s ∅ fun _ => Mask.invL N code :=
  fun _ => loop_valid dec code hdec ς loop hloop hkeep hng N _

include hdec hkeep hng in
/-- **The claim is known** from the handle of the invariant. -/
theorem loop_known :
    Mask.invL N code ⊢ (loopClaims dec ς loop hloop).known s ∅ () :=
  lwp.Claims.known_intro fun G _ => loop_valid dec code hdec ς loop hloop hkeep hng N G

include hdec hkeep hng N in
/-- **The claim is run.** At the decoder at what is known, a thread allocates the invariant with
the claim that is known, which it knows from the handle, and runs the loop by the plain
judgment. -/
theorem loop_lwp (i : ThreadId) :
    letI := dec ((loopClaims dec ς loop hloop).known s ∅)
    ς i loop ∗ thCarriers i ∅ ⊢ lWP loop @ s; i; ⊤ {{ (fun _ => iprop(True)) }} := by
  letI D := dec ((loopClaims dec ς loop hloop).known s ∅)
  haveI hS : Stored iprop(□ (loopClaims dec ς loop hloop).known s ∅ ()) code := ⟨hdec _⟩
  iintro H
  iapply fupd_lwp
  imod Mask.inv_alloc_open N ⊤ iprop(□ (loopClaims dec ς loop hloop).known s ∅ ())
    CoPset.subseteq_top with ⟨#Hinv, Hclose⟩
  ihave #HK := (intuitionistically_mono
    (P := Mask.inv N iprop(□ (loopClaims dec ς loop hloop).known s ∅ ()))
    (loop_known (s := s) dec code hdec ς loop hloop hkeep hng N)) $$ Hinv
  imod Hclose $$ [] with -
  · imodintro
    iexact HK
  imodintro
  iapply (BIBase.BiEntails.of_eq lwpI_empty).1
  iapply lwp.Claims.known_lwp (A := loopClaims dec ς loop hloop) () i
  isplitr
  · iexact HK
  · iexact H

end LantanaTest.Foundations.Claims
