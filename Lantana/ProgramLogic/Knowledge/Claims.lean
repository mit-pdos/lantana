/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ProgramLogic.Closing
public import NoStepIndex.Model.Knowledge.BIKnowledge

/-! # Claims: code stored at a knowledge

A family of claims (`lwp.Claims`) takes the decoder of world satisfaction as a function of a
*knowledge* `G : C → PROP`, what the holders of the claims hold (Hur, Dreyer, Neis, Vafeiadis,
POPL 2012; `docs/consistent-knowledge.md`). Running a claim held at `G` is a call of the family
of single runs `lwp.Claims.runSpec G` (`lwp.Claims.lwp_run`). A claim is valid at `G`
(`lwp.Claims.valid`) when its expression takes one step against an ambient call specification `J`
into the judgment against `lwp.Claims.iface J G`, the runs of `G` joined with `J` (a body that is a
plain `lWP[J]` is valid, `lwp.Claims.valid_of_lwp`); a consistent
knowledge closes its runs (`lwp.Claims.Consistent.lwp_close`), so its claims run against `J` alone
(`lwp.Claims.Consistent.client`). What is known (`lwp.Claims.known`) is consistent
(`lwp.Claims.known_consistent`); claims are made known by `lwp.Claims.known_intro`,
`lwp.Claims.known_coind_map` and `lwp.Claims.known_consequence`, and run by
`lwp.Claims.known_lwp` and `lwp.Claims.known_lwp_run`. The temporal interpretation is taken at
the decoder of each knowledge (`TemporalInterpDec`). -/

@[expose] public noncomputable section

namespace Lantana

open Iris Iris.BI Iris.ProofMode NoStepIndex
open Iris.ProgramLogic (ToVal toVal Language EvContext)
open scoped NoStepIndex.Lattice

/-- A family of claims about code, indexed by `C`. The claim `c` is about the expression
`expr c`, which is not a value, at the mask `mask c`; a run by the thread `i` gives the
precondition `pre G c i` and returns values that satisfy the postcondition `post G c i`. The
decoder `dec G` of world satisfaction, the precondition and the postcondition depend on the
knowledge `G`, the family of what the holders of the claims hold. -/
structure lwp.Claims (Expr Val : Type) (PROP : Type _) (K : Type _) (C : Type _)
    [ToVal Expr Val] where
  /-- The decoder at a knowledge. -/
  dec : (C → PROP) → DecGS PROP K
  /-- The mask of a claim. -/
  mask : C → CoPset
  /-- The expression of a claim. -/
  expr : C → Expr
  /-- The expression of a claim is not a value. -/
  expr_not_value : ∀ c, toVal (expr c) = none := by intro _; rfl
  /-- The precondition of a run by a thread, at a knowledge: what the runner gives. -/
  pre : (C → PROP) → C → ThreadId → PROP
  /-- The postcondition of a run by a thread, at a knowledge. -/
  post : (C → PROP) → C → ThreadId → Val → PROP

namespace lwp.Claims

section RunSpec

variable {Expr Val : Type} {PROP : Type _} [BI PROP] [ToVal Expr Val] {K C : Type _}
  (A : lwp.Claims Expr Val PROP K C)

/-! ## The runs of a knowledge -/

/-- One run of the claim `c` at the knowledge `G`: its expression, at a mask that contains the
mask of `c`, from the precondition of `c`, returns values that satisfy its postcondition. It does
not ask for `G c`: `runSpec` adds it, as the token of `c`. -/
def runOne (G : C → PROP) (c : C) : lwp.CallSpec_gen Expr Val PROP where
  spec _ i E e Q :=
    iprop(⌜e = A.expr c ∧ A.mask c ⊆ E⌝ ∗ A.pre G c i ∗ ∀ v, A.post G c i v -∗ Q v)
  mono _ _ _ _ _ _ _ := .rfl
  wand _ _ _ _ _ _ := sep_assoc.1.trans <| sep_mono_right <| sep_assoc.1.trans <| sep_mono_right <|
    forall_intro fun v => (sep_mono (forall_elim v) (forall_elim v)).trans wand_trans
  not_value _ _ _ _ _ := sep_elim_left.trans (pure_mono fun h => h.1 ▸ A.expr_not_value c)
  mask_mono _ _ _ _ _ _ hE :=
    sep_mono_left (pure_mono fun h => ⟨h.1, Iris.Std.LawfulSet.subset_trans h.2 hE⟩)

/-- The runs of the claims held at the knowledge `G`: the family over the tokens `G` of the
single runs. -/
abbrev runSpec (G : C → PROP) : lwp.CallSpec_gen Expr Val PROP :=
  .family G (A.runOne G)

/-- The call specification of the judgment relative to the knowledge `G`: the runs of `G`
joined with the ambient call specification `J`. -/
abbrev iface (J : lwp.CallSpec_gen Expr Val PROP) (G : C → PROP) :
    lwp.CallSpec_gen Expr Val PROP :=
  A.runSpec G ∪ J

theorem runSpec_spec {G : C → PROP} {W : lwp.Hyp_gen Expr Val PROP} {i : ThreadId} {E : CoPset}
    {e : Expr} {Q : Val → PROP} :
    (A.runSpec G).spec W i E e Q = iprop(∃ c, G c ∗ ⌜e = A.expr c ∧ A.mask c ⊆ E⌝ ∗
      A.pre G c i ∗ ∀ v, A.post G c i v -∗ Q v) :=
  rfl

end RunSpec

section Lwp

variable {Expr State Event Val Ectx : Type} {PROP : Type _} {GS : GSig} {Nm K : Type _}
  [LogicG PROP GS Nm K] {Lv : Type _}
variable [Λ : Language Expr State Event Val] [EvContext Expr Ectx] {Idx : Type}
  [ModelGS_gen Idx GS] [Fairness.Assumptions Idx Expr State]
variable [Crash Expr State Event Val] [L : LantanaGS_gen Expr State Event Val Lv PROP]
  [TemporalInterpDec Expr State Event PROP K]
variable {C : Type _} (A : lwp.Claims Expr Val PROP K C)

/-! ## Validity and consistency -/

/-- The claim `c` is valid at the knowledge `G`, for the stuckness `s` and against the ambient
call specification `J`: from its precondition, its expression takes one step against `J` into
client code against `A.iface J G`, at the decoder at `G`. -/
def valid (s : Stuckness) (J : lwp.CallSpec_gen Expr Val PROP) (G : C → PROP) (c : C) : PROP :=
  letI := A.dec G
  iprop(∀ i, A.pre G c i -∗
    lWP[J]⟨⊥, lwp.client s (A.iface J G)⟩ (A.expr c) @ s; i; (A.mask c) {{ A.post G c i }})

theorem valid_eq (s : Stuckness) (J : lwp.CallSpec_gen Expr Val PROP) (G : C → PROP) (c : C) :
    A.valid s J G c = letI := A.dec G
      iprop(∀ i, A.pre G c i -∗
        lWP[J]⟨⊥, lwp.client s (A.iface J G)⟩ (A.expr c) @ s; i; (A.mask c) {{ A.post G c i }}) :=
  rfl

/-- The knowledge `G` is consistent: each of its claims is valid at it. -/
def Consistent (s : Stuckness) (J : lwp.CallSpec_gen Expr Val PROP) (G : C → PROP) : Prop :=
  ∀ c, G c ⊢ A.valid s J G c

variable {A} {s : Stuckness} {J J' : lwp.CallSpec_gen Expr Val PROP} {G : C → PROP} {c : C}
  {r g : lwp.Hyp_gen Expr Val PROP} {i : ThreadId} {E : CoPset} {Φ : Val → PROP}

theorem valid_elim (i : ThreadId) :
    letI := A.dec G
    A.valid s J G c ⊢ A.pre G c i -∗
      lWP[J]⟨⊥, lwp.client s (A.iface J G)⟩ (A.expr c) @ s; i; (A.mask c) {{ A.post G c i }} :=
  letI := A.dec G
  forall_elim (Ψ := fun i => iprop(A.pre G c i -∗
    lWP[J]⟨⊥, lwp.client s (A.iface J G)⟩ (A.expr c) @ s; i; (A.mask c) {{ A.post G c i }})) i

/-- A valid claim, from its precondition, is client code against `A.iface J G`. -/
theorem valid_lwp (i : ThreadId) :
    letI := A.dec G
    A.valid s J G c ∗ A.pre G c i ⊢
      lwp.client s (A.iface J G) (i, A.mask c, A.expr c, A.post G c i) :=
  letI := A.dec G
  (wand_elim (valid_elim i)).trans <|
    (lwp_mono_iface lwp.CallSpec_gen.le_union_right).trans <|
      (lwp_hyp_mono (fun a => Lattice.pi_le_iff_entails.1 (Lattice.bot_le _) a)
        fun _ => .rfl).trans (lwp_hyp_self (r := ⊥) (g := ⊥))

/-- **A claim that runs no claim** is valid when its body is a plain `lWP[J]` from its
precondition (`lwp_plain`). -/
theorem valid_of_lwp {P : PROP}
    (h : ∀ i : ThreadId, letI := A.dec G;
      P ∗ A.pre G c i ⊢ lWP[J] (A.expr c) @ s; i; (A.mask c) {{ A.post G c i }}) :
    P ⊢ A.valid s J G c :=
  letI := A.dec G
  forall_intro fun i => wand_intro ((h i).trans lwp_plain)

variable (A) in
/-- **Running a claim** held at `G`, against a call specification `J'` that contains the runs of
`G`, at all hypotheses: from the token `G c` and the precondition of `c`, the expression of `c`
returns values that satisfy its postcondition. -/
theorem lwp_run_le (hJ : A.runSpec G ≤ J') (hE : A.mask c ⊆ E) :
    letI := A.dec G
    G c ∗ A.pre G c i ⊢ (∀ v, A.post G c i v -∗ Φ v) -∗
      lWP[J']⟨r, g⟩ (A.expr c) @ s; i; E {{ Φ }} := by
  letI := A.dec G
  refine wand_intro (BIBase.Entails.trans ?_ (lwp.CallSpec_gen.lwp_call_le hJ))
  rw [runSpec_spec]
  iintro ⟨⟨HG, Hpre⟩, HΦ⟩
  iexists c
  iframe HG Hpre HΦ
  ipureintro
  exact ⟨rfl, hE⟩

variable (A) in
/-- `lwp_run_le` for a call specification that contains the runs of `G` by instance search. -/
theorem lwp_run [h : (A.runSpec G).Sub J'] (hE : A.mask c ⊆ E) :
    letI := A.dec G
    G c ∗ A.pre G c i ⊢ (∀ v, A.post G c i v -∗ Φ v) -∗
      lWP[J']⟨r, g⟩ (A.expr c) @ s; i; E {{ Φ }} :=
  A.lwp_run_le h.le hE

/-- **Why validity has a guard.** Against `A.iface J G`, a claim of `G` runs itself: without the
step of `lwp.Claims.valid`, every knowledge would be consistent, a knowledge that holds a claim
about a stuck expression included. -/
theorem lwp_of_claim :
    letI := A.dec G
    G c ∗ A.pre G c i ⊢ lwp.client s (A.iface J G) (i, A.mask c, A.expr c, A.post G c i) := by
  letI := A.dec G
  iintro H
  iapply A.lwp_run Std.LawfulSet.subset_refl $$ H
  iintro %v Hv
  iexact Hv

/-! ## Closing -/

/-- **A consistent knowledge closes its runs**: client code against `A.iface J G` is client code
against `J` alone (`lwp.CallSpec_gen.lwp_close_guarded`: a run of a claim is the guarded
judgment of its validity). -/
theorem Consistent.lwp_close (hG : A.Consistent s J G) {e : Expr} :
    letI := A.dec G
    lWP[A.iface J G] e @ s; i; E {{ Φ }} ⊢ lWP[J] e @ s; i; E {{ Φ }} := by
  letI := A.dec G
  refine lwp.CallSpec_gen.lwp_close_guarded fun i E e Q => ?_
  rw [runSpec_spec]
  iintro ⟨%c, HG, %h, Hpre, HQ⟩
  obtain ⟨rfl, hE⟩ := h
  ihave H := (hG c).trans (valid_elim i) $$ HG
  iapply lwp_mask_mono hE
  iapply lwp_wand $$ [H Hpre] HQ
  iapply H $$ Hpre

/-- A claim of a consistent knowledge, from its precondition, is client code against `J`. -/
theorem Consistent.client (hG : A.Consistent s J G) (c : C) (i : ThreadId) :
    letI := A.dec G
    G c ∗ A.pre G c i ⊢ lwp.client s J (i, A.mask c, A.expr c, A.post G c i) :=
  letI := A.dec G
  (sep_mono_left (hG c)).trans <| (valid_lwp i).trans hG.lwp_close

/-- **Running a claim of a consistent knowledge**, against a call specification that contains
`J`, at all hypotheses, at a mask that contains the mask of the claim: no run of `G` is called. -/
theorem Consistent.lwp_run (hG : A.Consistent s J G) [J.Sub J'] (hE : A.mask c ⊆ E) :
    letI := A.dec G
    G c ∗ A.pre G c i ⊢ (∀ v, A.post G c i v -∗ Φ v) -∗
      lWP[J']⟨r, g⟩ (A.expr c) @ s; i; E {{ Φ }} := by
  letI := A.dec G
  iintro H HΦ
  iapply lwp_mask_mono hE
  iapply lwp_wand $$ [H] HΦ
  iapply lwp_plain
  iapply lwp_mono_iface (lwp.CallSpec_gen.Sub.le (C := J) (J := J'))
  iapply hG.client c i $$ H

/-! ## What is known -/

variable (A) in
/-- The *global knowledges*: the knowledges that the validity of the claims generates
(`Lattice.Generated`). A claim is proved against an arbitrary one. -/
abbrev Global (s : Stuckness) (J : lwp.CallSpec_gen Expr Val PROP) (G : C → PROP) : Prop :=
  Lattice.Generated (A.valid s J) G

variable (A) in
/-- What is known: the greatest knowledge whose claims are valid at every global knowledge
above it. -/
def known (s : Stuckness) (J : lwp.CallSpec_gen Expr Val PROP) : C → PROP :=
  Lattice.known (A.valid s J)

/-- A global knowledge contains what is known. -/
theorem Global.le (hG : A.Global s J G) (c : C) : A.known s J c ⊢ G c :=
  hG.known_le c

/-- **Elimination.** A claim that is known is valid at every global knowledge. -/
theorem Global.known_valid (hG : A.Global s J G) (c : C) : A.known s J c ⊢ A.valid s J G c :=
  hG.known_le_apply c

/-- What is valid at a global knowledge is a global knowledge. -/
theorem Global.valid (hG : A.Global s J G) : A.Global s J (A.valid s J G) := .apply hG

/-- What is known is a global knowledge: the least one. -/
theorem Global.known : A.Global s J (A.known s J) := Lattice.generated_known

/-- **Introduction.** A claim that is valid at every global knowledge is known. -/
theorem known_intro {P : PROP} (h : ∀ G, A.Global s J G → P ⊢ A.valid s J G c) :
    P ⊢ A.known s J c :=
  NoStepIndex.known_intro h

/-- **Coinduction.** A family `X` of claims is known if each of them is valid at every global
knowledge that contains `X`. -/
theorem known_coind {X : C → PROP}
    (h : ∀ G, A.Global s J G → (∀ c, X c ⊢ G c) → ∀ c, X c ⊢ A.valid s J G c) (c : C) :
    X c ⊢ A.known s J c :=
  Lattice.known_coind (x := X) h c

/-- **Coinduction along a map of claims** `ι`: a family `X` over `C'` is known at the claims
`ι c'` if each `ι c'` is valid from `X c'` at every global knowledge that holds them from `X`. -/
theorem known_coind_map {C' : Type _} (ι : C' → C) {X : C' → PROP}
    (h : ∀ G, A.Global s J G → (∀ c', X c' ⊢ G (ι c')) → ∀ c', X c' ⊢ A.valid s J G (ι c'))
    (c' : C') : X c' ⊢ A.known s J (ι c') :=
  NoStepIndex.known_coind_map ι h c'

/-- Coinduction for one claim: a proposition entails a claim if it entails its validity at every
global knowledge of which it entails that claim. -/
theorem known_fix {P : PROP} (h : ∀ G, A.Global s J G → (P ⊢ G c) → P ⊢ A.valid s J G c) :
    P ⊢ A.known s J c :=
  NoStepIndex.known_fix h

/-- **Consequence.** A known claim and a resource `F` give the known claim `c'` about the same
expression at a larger mask (`hE`), if at every global knowledge `F` and the precondition of `c'`
give that of `c` and turn the postcondition of `c` into that of `c'` (`hq`). -/
theorem known_consequence {c' : C} {F : PROP} (he : A.expr c' = A.expr c)
    (hE : A.mask c ⊆ A.mask c')
    (hq : ∀ G, A.Global s J G → ∀ i, letI := A.dec G
      F ∗ A.pre G c' i ⊢ A.pre G c i ∗ ∀ v, A.post G c i v ={A.mask c'}=∗m A.post G c' i v) :
    F ∗ A.known s J c ⊢ A.known s J c' := by
  refine known_intro fun G hG => (sep_mono_right (hG.known_le_apply c)).trans ?_
  unfold valid
  rw [he]
  letI := A.dec G
  refine forall_intro fun i => wand_intro ?_
  iintro ⟨⟨HF, H⟩, Hpre⟩
  icases hq G hG i $$ [HF Hpre] with ⟨Hpre, Hpost⟩
  · iframe
  iapply lwp_strong_mono_mupd (Std.IsPreorder.le_refl _) hE $$ [H Hpre] Hpost
  iapply H $$ Hpre

/-- **What is known is consistent.** -/
theorem known_consistent : A.Consistent s J (A.known s J) := fun c =>
  Lattice.known_consistent (V := A.valid s J) c

/-- **A family inside a larger knowledge.** What is known for a validity `V` is consistent for the
family `A` when `V` at it entails the validity of `A`. -/
theorem consistent_known_of {V : (C → PROP) → C → PROP}
    (h : ∀ c, V (Lattice.known V) c ⊢ A.valid s J (Lattice.known V) c) :
    A.Consistent s J (Lattice.known V) :=
  fun c => (Lattice.known_consistent (V := V) c).trans (h c)

/-- **Use.** A claim that is known, from its precondition, is client code against `J`, at the
decoder at what is known. -/
theorem known_lwp (c : C) (i : ThreadId) :
    letI := A.dec (A.known s J)
    A.known s J c ∗ A.pre (A.known s J) c i ⊢
      lwp.client s J (i, A.mask c, A.expr c, A.post (A.known s J) c i) :=
  letI := A.dec (A.known s J)
  known_consistent.client c i

/-- **Running a claim that is known**, against a call specification that contains `J`, at all
hypotheses, at a mask that contains the mask of the claim. -/
theorem known_lwp_run [J.Sub J'] (hE : A.mask c ⊆ E) :
    letI := A.dec (A.known s J)
    A.known s J c ∗ A.pre (A.known s J) c i ⊢ (∀ v, A.post (A.known s J) c i v -∗ Φ v) -∗
      lWP[J']⟨r, g⟩ (A.expr c) @ s; i; E {{ Φ }} :=
  letI := A.dec (A.known s J)
  known_consistent.lwp_run hE

end Lwp

end lwp.Claims

end Lantana
