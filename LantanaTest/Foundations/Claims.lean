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
decoder at a knowledge `G` reads as a persistent `content G` that holds the claim of `G`
(`hdec`, `hcontent`). Each round of the loop takes its step, opens the invariant, reads the claim
at `G`, closes the invariant and runs the claim as a call of the runs of `G` (`loop_valid`). So
the knowledge that holds the handle of the invariant is consistent (`loop_consistent`), the claim
is known from the handle (`loop_known`, and along a map of claims `loop_known_map`), and a thread
that allocates the invariant with the claim of a consistent knowledge runs the loop by the plain
judgment (`loop_lwp_of`), with what is known when the content holds every claim (`loop_lwp`). A
client against the runs of a consistent knowledge is closed (`loop_client_close`), and a known
claim gives its consequences (`known_weaken`). No rank is mentioned. -/

@[expose] public noncomputable section

namespace LantanaTest.Foundations.Claims

open Iris Iris.BI Iris.ProofMode Lantana NoStepIndex
open Iris.ProgramLogic (toVal Language EvContext)

variable {Expr State Event Val Ectx : Type} {PROP : Type _} {GS : GSig} {Nm K : Type _}
  [LogicG PROP GS Nm K] {Lv : Type _}
variable [Λ : Language Expr State Event Val] [EvContext Expr Ectx] {Idx : Type}
  [ModelGS_gen Idx GS] [Fairness.Assumptions Idx Expr State]
variable [Crash Expr State Event Val] [L : LantanaGS_gen Expr State Event Val Lv PROP]
  [TemporalInterpDec Expr State Event PROP K]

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

/-- **Consequence**: a claim that is known gives every claim about the same expression at a larger
mask, with a stronger precondition and a weaker postcondition. -/
theorem known_weaken {C : Type _} {A : lwp.Claims Expr Val PROP K C} {s : Stuckness} {c c' : C}
    (he : A.expr c' = A.expr c) (hE : A.mask c ⊆ A.mask c')
    (hpre : ∀ G i, A.pre G c' i ⊢ A.pre G c i) (hpost : ∀ G i v, A.post G c i v ⊢ A.post G c' i v) :
    A.known s ∅ c ⊢ A.known s ∅ c' :=
  emp_sep.2.trans <| lwp.Claims.known_consequence he hE fun G _ i => by
    letI := A.dec G
    iintro ⟨-, H⟩
    isplitl [H]
    · iapply hpre $$ H
    · iintro %v Hv
      imodintro
      iapply hpost $$ Hv

variable [Inhabited State] (dec : (Unit → PROP) → DecGS PROP K) (code : K)
  (content : (Unit → PROP) → PROP) [∀ G, Persistent (content G)]
  (hdec : ∀ G, (dec G).dec code = content G) (hcontent : ∀ G, content G ⊢ G ())
  (ς : ThreadId → Expr → PROP) [∀ i, PureExecSI (Ectx := Ectx) ς i]
  (loop : Expr) [Language.PureExec True 1 loop loop] (hloop : toVal loop = none)
  (hkeep : ∀ i (e e' : Expr), Language.PurePrimStep e e' → KeepsCrashed (Ectx := Ectx) i e)
  (hng : ∀ i (e e' : Expr), Language.PurePrimStep e e' →
    NeverGranted (Ectx := Ectx) (Idx := Idx) i e)
  (N : Namespace) {s : Stuckness}

include hdec hcontent hkeep hng in
/-- **The claim is valid at every knowledge**, from the handle of the invariant: after its step,
a round opens the invariant, reads the claim at the knowledge, closes the invariant and runs the
claim as a call of the runs of the knowledge. -/
theorem loop_valid (G : Unit → PROP) :
    Mask.invL N code ⊢ (loopClaims dec ς loop hloop).valid s ∅ G () := by
  letI D := dec G
  haveI hS : Stored (content G) code := ⟨hdec G⟩
  rw [show Mask.invL N code = Mask.inv N (content G) from rfl]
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
  imod Mask.inv_acc CoPset.subseteq_top $$ Hinv with ⟨#HC, Hclose⟩
  imod Hclose $$ [] with -
  · iexact HC
  imodintro
  ihave HG := hcontent G $$ HC
  iapply lwp_base
  iapply (loopClaims dec ς loop hloop).lwp_run (G := G) (c := ()) Std.LawfulSet.subset_refl
    $$ [HG Hς Hc]
  · isplitl [HG]
    · iexact HG
    isplitl [Hς]
    · iexact Hς
    · iexact Hc
  · iintro %v Hv
    iexact Hv

include hdec hcontent hkeep hng in
/-- **A knowledge that is consistent**: the one that holds the handle of the invariant. -/
theorem loop_consistent :
    (loopClaims dec ς loop hloop).Consistent s ∅ fun _ => Mask.invL N code :=
  fun _ => loop_valid dec code content hdec hcontent ς loop hloop hkeep hng N _

include hdec hcontent hkeep hng in
/-- **The claim is known** from the handle of the invariant. -/
theorem loop_known :
    Mask.invL N code ⊢ (loopClaims dec ς loop hloop).known s ∅ () :=
  lwp.Claims.known_intro fun G _ =>
    loop_valid dec code content hdec hcontent ς loop hloop hkeep hng N G

omit [Inhabited State] [∀ G, Persistent (content G)] [∀ i, PureExecSI (Ectx := Ectx) ς i]
  [Language.PureExec True 1 loop loop] in
include hdec in
/-- **The claim is run** at a consistent knowledge `G` whose claim is known from the handle and
is stored by the content of the invariant at `G`: a thread allocates the invariant, closes it
with the claim, and runs the loop by the plain judgment, at the decoder at `G`. -/
theorem loop_lwp_of (G : Unit → PROP) (hG : (loopClaims dec ς loop hloop).Consistent s ∅ G)
    (hknow : Mask.invL N code ⊢ G ()) (hstore : □ G () ⊢ content G) (i : ThreadId) :
    letI := dec G
    ς i loop ∗ thCarriers i ∅ ⊢ lWP loop @ s; i; ⊤ {{ (fun _ => iprop(True)) }} := by
  letI D := dec G
  haveI hS : Stored (content G) code := ⟨hdec G⟩
  iintro H
  iapply fupd_lwp
  imod Mask.inv_alloc_open N ⊤ (content G) CoPset.subseteq_top with ⟨#Hinv, Hclose⟩
  ihave #HK := (intuitionistically_mono (P := Mask.inv N (content G)) hknow) $$ Hinv
  imod Hclose $$ [] with -
  · iapply hstore
    imodintro
    iexact HK
  imodintro
  iapply hG.client () i
  isplitr
  · iexact HK
  · iexact H

include hdec hcontent hkeep hng N in
/-- **The claim that is known is run**, when the content of the invariant at every knowledge
holds the claim. -/
theorem loop_lwp (hstore : ∀ G, □ G () ⊢ content G) (i : ThreadId) :
    letI := dec ((loopClaims dec ς loop hloop).known s ∅)
    ς i loop ∗ thCarriers i ∅ ⊢ lWP loop @ s; i; ⊤ {{ (fun _ => iprop(True)) }} :=
  loop_lwp_of dec code content hdec ς loop hloop N _ lwp.Claims.known_consistent
    (loop_known dec code content hdec hcontent ς loop hloop hkeep hng N) (hstore _) i

include hkeep hng in
/-- **A client against the runs of a knowledge, closed.** A thread that holds the claim at a
consistent knowledge `G` takes a step of the loop and runs the claim as a call of the runs of `G`
(`lwp.Claims.lwp_run`), against `A.iface ∅ G`; the consistency of `G` closes the runs
(`lwp.Claims.Consistent.lwp_close`). -/
theorem loop_client_close (G : Unit → PROP) (hG : (loopClaims dec ς loop hloop).Consistent s ∅ G)
    (i : ThreadId) :
    letI := dec G
    G () ∗ ς i loop ∗ thCarriers i ∅ ⊢ lWP loop @ s; i; ⊤ {{ (fun _ => iprop(True)) }} := by
  letI := dec G
  have hclient : G () ∗ ς i loop ∗ thCarriers i ∅ ⊢
      lWP[(loopClaims dec ς loop hloop).runSpec G ∪ ∅] loop @ s; i; ⊤
        {{ (fun _ => iprop(True)) }} := by
    iintro ⟨HG, Hς, Hc⟩
    iapply lwp_hyp_self_of_empty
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
    imodintro
    iapply lwp_base
    iapply (loopClaims dec ς loop hloop).lwp_run (G := G) (c := ()) Std.LawfulSet.subset_refl
      $$ [HG Hς Hc]
    · isplitl [HG]
      · iexact HG
      isplitl [Hς]
      · iexact Hς
      · iexact Hc
    · iintro %v Hv
      iexact Hv
  exact hclient.trans hG.lwp_close

include hdec hcontent hkeep hng in
/-- **Coinduction along a map of claims**: the handles of the invariants of the namespaces `N` and
`N'`, mapped to the one claim of the loop, give it together. -/
theorem loop_known_map (N' : Namespace) (b : Bool) :
    Mask.invL (if b then N else N') code ⊢ (loopClaims dec ς loop hloop).known s ∅ () :=
  lwp.Claims.known_coind_map (X := fun b => Mask.invL (if b then N else N') code)
    (fun _ : Bool => ()) (fun G _ _ _ =>
      loop_valid dec code content hdec hcontent ς loop hloop hkeep hng _ G) b

end LantanaTest.Foundations.Claims
