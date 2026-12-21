/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LantanaTest.ProgramLogic.Knowledge.Lang
public import Lantana.ProgramLogic.Knowledge.AtRank
public import Lantana.ProgramLogic.Knowledge.Positions
public import Lantana.ProofMode.Cofix

/-! # Tests of claims: a loop stored in the invariant it opens

A family of one claim (`LClaims`) at the language of a loop: the loop `loop`, a pure step to
itself, run by a thread from its empty bill. The claim is stored in an invariant under a label
that the decoder at a knowledge reads as the claim of the knowledge, persistently. Each round of
the loop pays its step, opens the invariant, reads the claim and runs it as a call of the licence
of the knowledge; so the knowledge that holds the handle of the invariant is consistent, the
claim is known from the handle, and a thread that allocates the invariant runs the loop by the
plain weakest precondition. Then: a client of the licence closed by consistency, coinduction
along a map of claims, the claim known by coinduction for one claim with no invariant and from
its plain weakest precondition, the fitting of what is known at a rank, and a second claim from
the first, by consequence and in a mixed position. -/

@[expose] public noncomputable section

namespace LantanaTest.ProgramLogic.Knowledge.Claims

open Iris Iris.BI Iris.ProofMode Iris.Std.LawfulSet NoStepIndex Lantana Lantana.Model
open LantanaTest.ProgramLogic.Knowledge.Lang
open Ordinals (Ordinal)

/-! ## The setting: an invariant that holds the claim of a knowledge -/

/-- The labels: the one label, at every rank, of the invariant that stores the claim. -/
inductive LoopU (_ : Type 3) : Type 3 where
  /-- The label of the invariant of the claim. -/
  | claim

variable {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)] [InvIn GF LoopU]

/-- At the knowledge `G`: the label holds the claim of `G`, persistently. -/
abbrev loopInterp (G : Unit → iProp Base GF) :
    (r : Ordinal.{2}) → LabelAt Base GF LoopU r → iProp Base GF
  | _, .claim => iprop(□ G ())

/-- The invariant that stores the claim, at the rank `r`. -/
abbrev loopInv (N : NSet Name) (r : Ordinal.{2}) : iProp Base GF :=
  invAt N r (LoopU.claim : LabelAt Base GF LoopU r)

/-- The family of one claim: the loop, at the full mask, run by the thread `i` from its empty
bill, with no postcondition. An `abbrev`, for the proof mode. -/
abbrev loopClaims : LClaims Base GF LoopU Exp Unit Unit where
  dec G := dec (loopInterp G)
  mask _ := ⊤
  expr _ := .loop
  pre _ _ i := thCarriers i ∅
  post _ _ _ _ := iprop(True)

variable {N : NSet Name} {r : Ordinal.{2}} {β : Bound Ordinal.{2}}

/-! ## The claim from the invariant -/

/-- The claim is valid at every knowledge, from the handle of the invariant: the thread pays the
step with its empty bill, then opens the invariant, reads the claim at the knowledge, closes the
invariant and runs the claim as a call of the licence of the knowledge. -/
theorem loop_valid [RankIn r β] (G : Unit → iProp Base GF) :
    loopInv N r ⊢ loopClaims.valid β ∅ G () := by
  refine .trans ?_ (LClaims.valid_of_pure_step (ς := token) purePrimStep_loop
    (fun i => keepsCrashed i _) fun i => neverGranted i _)
  iintro #Hinv %i Hc
  isplitr
  · itrivial
  iexists ∅
  iframe Hc
  isplitr
  · iapply Obl.fuels_empty
  iexists ∅
  isplitr
  · iapply Wit.layers_empty
  iintro - Hc -
  iapply fupd_glwp
  imod invAt_acc (D := loopInterp G) (r := r) LoopU.claim (NSet.subset_univ N) $$ Hinv
    with ⟨#HG, Hclose⟩
  imod Hclose $$ [] with -
  · iexact HG
  imodintro
  iapply loopClaims.glwp_run (G := G) (c := ()) LCallSpec.le_union_left subset_refl rfl
  iframe HG Hc
  iintro %v Hv
  iexact Hv

/-- The knowledge that holds the handle of the invariant is consistent. -/
theorem loop_consistent [RankIn r β] :
    loopClaims.Consistent β ∅ fun _ => loopInv (GF := GF) N r :=
  fun _ => loop_valid _

/-- The claim is known from the handle of the invariant. -/
theorem loop_known [RankIn r β] : loopInv N r ⊢ loopClaims (GF := GF).known β ∅ () :=
  LClaims.known_intro fun G _ => loop_valid G

/-- The claim is run at a consistent knowledge `G` whose claim is known from the handle: a thread
allocates the invariant, closes it with the claim, and runs the loop by the plain weakest
precondition, at the decoder at `G`. -/
theorem loop_plwp_of [RankIn r β] [InfiniteNames N] (G : Unit → iProp Base GF)
    (hG : loopClaims.Consistent β ∅ G) (hknow : loopInv N r ⊢ G ()) (i : ThreadId) :
    thCarriers i ∅ ⊢ plwp β (dec (loopInterp G)) ∅ ⊥ i ⊤ .loop fun _ => iprop(True) := by
  iintro Hc
  iapply fupd_glwp
  imod invAt_alloc_open (D := loopInterp G) (β := β) (r := r) LoopU.claim N
    (NSet.subset_univ N) with ⟨#Hinv, Hclose⟩
  ihave #HG := intuitionistically_mono hknow $$ Hinv
  imod Hclose $$ [] with -
  · iexact HG
  imodintro
  iapply hG.plain () $$ HG %i Hc

/-- The claim that is known is run, at the decoder at what is known. -/
theorem loop_plwp [RankIn r β] [InfiniteNames N] (i : ThreadId) :
    thCarriers i ∅ ⊢
      plwp β (dec (loopInterp ((loopClaims (GF := GF)).known β ∅))) ∅ ⊥ i ⊤ .loop
        fun _ => iprop(True) :=
  loop_plwp_of (N := N) (r := r) _ (Lattice.known_consistent (V := loopClaims.valid β ∅))
    loop_known i

/-- A client against the licence of a knowledge, closed: a thread that holds the claim at a
consistent knowledge `G` takes a step of the loop, paid with its empty bill, and runs the claim
as a call of the licence of `G`; the consistency of `G` closes the licence. -/
theorem loop_client_close (G : Unit → iProp Base GF) (hG : loopClaims.Consistent β ∅ G)
    (i : ThreadId) :
    G () ∗ thCarriers i ∅ ⊢ plwp β (dec (loopInterp G)) ∅ ⊥ i ⊤ .loop fun _ => iprop(True) := by
  refine .trans ?_ hG.plwp_close
  iintro ⟨HG, Hc⟩
  iapply glwp_pure_step_simple (ς := token) 1 (by omega) ∅ ∅ trivial
    (fun e _ _ => keepsCrashed i e) fun e _ _ => neverGranted i e
  isplitr
  · itrivial
  iframe Hc
  isplitr
  · iapply Obl.fuels_empty
  isplitr
  · iapply Wit.layers_empty
  iintro - Hc -
  imodintro
  iapply loopClaims.glwp_run (G := G) (c := ()) LCallSpec.le_union_left subset_refl rfl
  iframe HG Hc
  iintro %v Hv
  iexact Hv

/-- Coinduction along a map of claims: the handles of the invariants in the namespaces `N` and
`N'`, mapped to the one claim of the loop, give it together. -/
theorem loop_known_map [RankIn r β] (N' : NSet Name) (b : Bool) :
    loopInv (if b then N else N') r ⊢ loopClaims (GF := GF).known β ∅ () :=
  LClaims.known_cofix_map (P := fun b => loopInv (if b then N else N') r) (fun _ : Bool => ())
    (fun G _ _ _ => loop_valid G) b

/-- Relative to `G`, the claim of `G` gives the weakest precondition of the loop by running
itself: what the guard of validity rules out. -/
example (G : Unit → iProp Base GF) :
    G () ⊢ ∀ i, thCarriers i ∅ -∗
      plwp β (dec (loopInterp G)) (loopClaims.relative ∅ G) ⊥ i ⊤ .loop fun _ => iprop(True) :=
  LClaims.plwp_of_claim (A := loopClaims) rfl

/-! ## The claim with no invariant -/

/-- Coinduction for one claim: the claim being proved is run after the paid step, so the loop is
known outright. -/
theorem loop_known_cofix : ⊢ loopClaims (GF := GF).known β ∅ () :=
  loopClaims.known_cofix_pure_step (ς := token) purePrimStep_loop (fun i => keepsCrashed i _)
    (fun i => neverGranted i _) fun G _ hP => by
      iintro H %i Hc
      isplitr
      · itrivial
      iexists ∅
      iframe Hc
      isplitr
      · iapply Obl.fuels_empty
      iexists ∅
      isplitr
      · iapply Wit.layers_empty
      iintro - Hc -
      iapply loopClaims.glwp_run (G := G) (c := ()) LCallSpec.le_union_left subset_refl rfl
      iframe Hc
      isplitl [H]
      · iapply hP $$ H
      iintro %v Hv
      iexact Hv

/-- The plain weakest precondition of the loop, at any knowledge, by coinduction: each round pays
its step with the empty bill and runs no claim. -/
theorem loop_plain (G : Unit → iProp Base GF) : ⊢ loopClaims.plain β ∅ G () := by
  iintro %i Hc
  lwp_cofix as IH
  iapply glwp_pure_step_simple (ς := token) 1 (by omega) ∅ ∅ trivial
    (fun e _ _ => keepsCrashed i e) fun e _ _ => neverGranted i e
  isplitr
  · itrivial
  iframe Hc
  isplitr
  · iapply Obl.fuels_empty
  isplitr
  · iapply Wit.layers_empty
  iintro - Hc -
  imodintro
  iapply IH $$ Hc

/-- The claim is known from its plain weakest precondition. -/
theorem loop_known_of_plain : ⊢ loopClaims (GF := GF).known β ∅ () :=
  LClaims.known_of_plain fun G _ => loop_plain G

/-! ## At a rank -/

omit [InvIn GF LoopU] in
/-- The family is at every rank: at a knowledge that fits, its label holds what fits; the empty
bill of the precondition has the rank zero, and so have the program parameters. -/
theorem loopClaims_atRank (b : Ordinal.{2}) : (loopClaims (GF := GF)).AtRank b where
  toLProgramRank := programRank.mono (Rank.zero_le b)
  decBelow G hG := show DecBelow (dec (loopInterp G)) b from
    DecBelow.dec_of_fits fun _ x _ => by
      cases x with
      | claim => exact (hG ()).intuitionistically
  fits_pre _ _ _ _ := HasRank.fits_of_le (Rank.zero_le b)
  fits_post _ _ _ _ _ := fits_true b

/-- What is known under `.rank (Rank.succ r)` fits at `Rank.succ r`, so that a label of rank `r`
can store it. -/
example : Fits (Rank.succ r) (loopClaims (GF := GF).known (.rank (Rank.succ r)) ∅ ()) :=
  (loopClaims_atRank (Rank.succ r)).fits_known ()

/-! ## A second claim from the first -/

/-- The precondition of the two claims: `true` asks for the empty bill, `false` also for `P`. -/
abbrev pairPre (P : iProp Base GF) : Bool → ThreadId → iProp Base GF
  | true, i => thCarriers i ∅
  | false, i => iprop(thCarriers i ∅ ∗ P)

/-- Two claims about the loop at any decoder, which differ in their preconditions. -/
abbrev pairClaims (d : Label Ordinal.{2} Base GF LoopU → iProp Base GF) (P : iProp Base GF) :
    LClaims Base GF LoopU Exp Unit Bool where
  dec _ := d
  mask _ := ⊤
  expr _ := .loop
  pre _ b i := pairPre P b i
  post _ _ _ _ := iprop(True)

variable {d : Label Ordinal.{2} Base GF LoopU → iProp Base GF} {P : iProp Base GF}

/-- The second claim by consequence, with no resource: its precondition gives that of the first,
and the postconditions are the same. -/
example : (pairClaims d P).known β ∅ true ⊢ (pairClaims d P).known β ∅ false :=
  emp_sep.2.trans <| LClaims.known_consequence rfl subset_refl fun _ _ i => by
    iintro ⟨-, Hc, -⟩
    imodintro
    iframe Hc
    iintro %v Hv
    imodintro
    iexact Hv

/-- The second claim in a mixed position: its round pays the step and runs the first claim, whose
token the knowledge gives. -/
example : ⊢ (pairClaims d P).known β ∅ true -∗ (pairClaims d P).known β ∅ false :=
  LClaims.mixed_intro fun G _ => by
    refine .trans ?_ (LClaims.valid_of_pure_step (ς := token) purePrimStep_loop
      (fun i => keepsCrashed i _) fun i => neverGranted i _)
    iintro ⟨-, HG⟩ %i ⟨Hc, -⟩
    isplitr
    · itrivial
    iexists ∅
    iframe Hc
    isplitr
    · iapply Obl.fuels_empty
    iexists ∅
    isplitr
    · iapply Wit.layers_empty
    iintro - Hc -
    iapply (pairClaims d P).glwp_run (G := G) (c := true) LCallSpec.le_union_left subset_refl rfl
    iframe HG Hc
    iintro %v Hv
    iexact Hv

end LantanaTest.ProgramLogic.Knowledge.Claims
