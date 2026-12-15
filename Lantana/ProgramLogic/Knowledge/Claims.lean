/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ProgramLogic.Licence
public import NoStepIndex.Model.Knowledge.BIKnowledge
public import NoStepIndex.ProgramLogic.Coinduction.GPaco

/-! # Claims: code stored at a knowledge

Code that is stored in an invariant and opens that invariant mentions the decoder of world
satisfaction on both sides of every masked update. A family of claims (`lwp.Claims`) takes the
decoder as a function of a *knowledge* `G : C → PROP`, the family of what the holders of the
claims hold, after the global knowledge of relation transition systems (Hur, Dreyer, Neis,
Vafeiadis, POPL 2012; `docs/consistent-knowledge.md`).

* **The licence of a knowledge.** Running the claim `c` from `G c` is an operation of the
  interface `(A.runSpec G).iface`, the family over the tokens `G` of the specifications of single
  runs (`lwp.CallSpec_gen.family`, `Lantana/ProgramLogic/Licence.lean`); a run is paid by the runner
  with the precondition of the claim (`lwp.Claims.lwp_run`). The judgment relative to `G` is
  client code against `A.iface J G`, the licence joined with an ambient interface `J`.
* **Validity.** The claim `c` is valid at `G` (`lwp.Claims.valid`) when its expression, from the
  precondition, takes a step of the program into the judgment relative to `G`, at the decoder at
  `G`. The step is the guard (`lwp.Claims.lwp_of_claim`).
* **Closing.** Over a consistent knowledge (`lwp.Claims.Consistent`) a run of a claim takes the
  step of its validity (the licence law, `lwp.Claims.Consistent.preI_iface_le`), so the closing
  theorem `Lattice.gpaco_bot_le_gpaco_bot_of_apply_le` removes the licence
  (`lwp.Claims.Consistent.lwp_close`): a claim is client code against the ambient interface alone
  (`lwp.Claims.Consistent.client`), and a consistent knowledge implements its licence
  (`lwp.Claims.Consistent.implements`).
* **What is known** (`lwp.Claims.known`) is consistent (`lwp.Claims.known_consistent`), so its
  claims run with no licence (`lwp.Claims.known_lwp`, `lwp.Claims.known_lwp_run`); a claim is
  made known by `lwp.Claims.known_intro`, `lwp.Claims.known_coind` or `lwp.Claims.known_fix`,
  against an arbitrary global knowledge. What is known for a larger validity is consistent for
  a family whose validity it entails (`lwp.Claims.consistent_known_of`).
* **The temporal interpretation** is taken at the decoder of each knowledge
  (`TemporalInterpDec`): validity runs the judgment at `A.dec G` with the interpretation there. -/

@[expose] public noncomputable section

namespace Lantana

open Iris Iris.BI Iris.ProofMode NoStepIndex
open Iris.ProgramLogic (ToVal toVal Language EvContext EvContextOps)
open Iris.ProgramLogic.EvContext (fill)
open scoped NoStepIndex.Lattice
open lwp.Internal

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

section Licence

variable {Expr Val : Type} {PROP : Type _} [BI PROP] [ToVal Expr Val] {K C : Type _}
  (A : lwp.Claims Expr Val PROP K C)

/-! ## The licence of a knowledge -/

/-- The specification of one run of the claim `c` at the knowledge `G`: its expression, at a
mask that contains the mask of `c`, from the precondition of `c`, returns values that satisfy
its postcondition. It does not ask for `G c`: the licence adds it, as the token of `c`. -/
def runOne (G : C → PROP) (c : C) : lwp.CallSpec_gen.{0} Expr Val PROP where
  Arg := Unit
  call _ := A.expr c
  call_not_value _ := A.expr_not_value c
  mask _ E := A.mask c ⊆ E
  pre _ _ i := A.pre G c i
  post _ i v := A.post G c i v

/-- The licence of the knowledge `G`, "run a claim": the family over the tokens `G` of the
specifications of single runs. -/
abbrev runSpec (G : C → PROP) : lwp.CallSpec_gen Expr Val PROP :=
  lwp.CallSpec_gen.family G (A.runOne G)

/-- The interface of the judgment relative to the knowledge `G`: the licence of `G` joined with
the ambient interface `J`. -/
abbrev iface (J : lwp.Iface_gen Expr Val PROP) (G : C → PROP) : lwp.Iface_gen Expr Val PROP :=
  (A.runSpec G).iface ∪ J

variable {A} {G : C → PROP} {X : lwp.Hyp_gen Expr Val PROP} {i : ThreadId} {E : CoPset} {e : Expr}
  {Φ : Val → PROP}

/-- A run of a claim, unfolded: a call of the licence from the token `G c` of some claim `c` is
a run of `c`. -/
theorem runSpec_op :
    (A.runSpec G).iface.op X (i, E, e, Φ) ⊣⊢
      iprop(∃ c, ⌜e = A.expr c ∧ A.mask c ⊆ E⌝ ∗ G c ∗ A.pre G c i ∗
        ∀ v, A.post G c i v -∗ X (i, E, ((v : Val) : Expr), Φ)) := by
  rw [lwp.CallSpec_gen.iface_op]
  simp only [lwp.CallSpec_gen.family_call, lwp.CallSpec_gen.family_mask,
    lwp.CallSpec_gen.family_pre, lwp.CallSpec_gen.family_post, runOne]
  constructor
  · iintro ⟨%a, Hp, ⟨HG, Hpre⟩, HK⟩
    iexists a.1
    isplitl [Hp]
    · iexact Hp
    isplitl [HG]
    · iexact HG
    isplitl [Hpre]
    · iexact Hpre
    · iexact HK
  · iintro ⟨%c, Hp, HG, Hpre, HK⟩
    iexists ⟨c, ()⟩
    isplitl [Hp]
    · iexact Hp
    isplitl [HG Hpre]
    · isplitl [HG]
      · iexact HG
      · iexact Hpre
    · iexact HK

end Licence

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
interface `J`: from its precondition, its expression takes a step of the program into client
code against the interface `A.iface J G`, at the decoder at `G`. -/
def valid (s : Stuckness) (J : lwp.Iface_gen Expr Val PROP) (G : C → PROP) (c : C) : PROP :=
  letI := A.dec G
  iprop(∀ i, A.pre G c i -∗
    lWP⟨⊥, lwp.client s (A.iface J G)⟩ (A.expr c) @ s; i; (A.mask c) {{ A.post G c i }})

/-- The knowledge `G` is consistent: each of its claims is valid at it. -/
def Consistent (s : Stuckness) (J : lwp.Iface_gen Expr Val PROP) (G : C → PROP) : Prop :=
  ∀ c, G c ⊢ A.valid s J G c

variable {A} {s : Stuckness} {J J' : lwp.Iface_gen Expr Val PROP} {G : C → PROP} {c : C}
  {r g : lwp.Hyp_gen Expr Val PROP} {i : ThreadId} {E : CoPset} {Φ : Val → PROP}

/-- A valid claim, from its precondition, takes a step into client code against the interface
of its knowledge. -/
theorem valid_elim (i : ThreadId) :
    letI := A.dec G
    A.valid s J G c ⊢ A.pre G c i -∗
      lWP⟨⊥, lwp.client s (A.iface J G)⟩ (A.expr c) @ s; i; (A.mask c) {{ A.post G c i }} :=
  letI := A.dec G
  forall_elim (Ψ := fun i => iprop(A.pre G c i -∗
    lWP⟨⊥, lwp.client s (A.iface J G)⟩ (A.expr c) @ s; i; (A.mask c) {{ A.post G c i }})) i

variable (A) in
/-- **Running a claim** under the licence, at an interface that contains the licence of `G`
(by instance search), at the judgment `lWP⟨X, X⟩` where clients are proved,
`X = lwpI s J' r g` (`lwp_call_family`): from the token `G c` and the precondition of `c`, the
expression of `c` returns values that satisfy its postcondition. -/
theorem lwp_run [(A.runSpec G).iface.Sub J'] (hE : A.mask c ⊆ E) :
    letI := A.dec G
    G c ∗ A.pre G c i ⊢ (∀ v, A.post G c i v -∗ Φ v) -∗
      lWP⟨lwpI s J' r g, lwpI s J' r g⟩ (A.expr c) @ s; i; E {{ Φ }} :=
  letI := A.dec G
  lwp_call_family (C := A.runOne G) c () hE

/-- **Why validity has a guard.** Against the interface of the knowledge `G`, a claim of `G`
runs itself: without the step of `lwp.Claims.valid`, every knowledge would be consistent, a
knowledge that holds a claim about a stuck expression included. -/
theorem lwp_of_claim :
    letI := A.dec G
    G c ∗ A.pre G c i ⊢ lwp.client s (A.iface J G) (i, A.mask c, A.expr c, A.post G c i) := by
  letI := A.dec G
  iintro H
  iapply lwp_lwpI_self_apply
  iapply A.lwp_run Std.LawfulSet.subset_refl $$ H
  iintro %v Hv
  iexact Hv

/-! ## Closing -/

/-- **The licence law.** Over a consistent knowledge, one step against the interface of the
knowledge, into client code against it, is a plain judgment against the ambient interface under
every guarded hypothesis `g` that contains that client code. A step of the program and an
operation of the ambient interface go to `g`; a run of a claim `c` takes the step of the
validity of `c` at a smaller mask (`lwp.step_mask_mono`), and the reduct and the caller's
continuation are bound into `g` after it. -/
theorem Consistent.preI_iface_le (hG : A.Consistent s J G)
    (hg : (letI := A.dec G; lwp.client s (A.iface J G)) ≤ g) :
    letI := A.dec G
    preI s (A.iface J G) (lwp.client s (A.iface J G)) ≤ lwpI s J ⊥ g := by
  letI := A.dec G
  have hw : ∀ a, lwp.client s (A.iface J G) a ⊢ g a := Lattice.pi_le_iff_entails.1 hg
  have hgg : lwp.client s (A.iface J G) ≤ lwpI s J g g :=
    Lattice.le_trans hg Lattice.gpaco_base
  refine Lattice.sup_le ?_ (Lattice.sup_le ?_ ?_)
  · exact Lattice.le_trans (pre'_mono s hgg)
      (Lattice.le_trans (pre'_le_preI s J _) (Lattice.gpaco_step (preI_mono s J)))
  · refine Lattice.pi_le_iff_entails.2 fun ⟨i, E, e, Φ⟩ => ?_
    refine runSpec_op.1.trans ?_
    iintro ⟨%c, %⟨he, hE⟩, HG, Hpre, HK⟩
    subst he
    iapply lwpI_step_apply
    rw [lwp.pre_of_toVal_none (A.expr_not_value c)]
    iapply lwp.step_mask_mono hE
    ihave H := (hG c).trans (valid_elim i) $$ HG
    ihave H := H $$ Hpre
    icases lwp_bot_unfold.1 $$ H with H
    rw [lwp.pre_of_toVal_none (A.expr_not_value c)]
    iapply lwp.step_mono $$ [HK] H
    iintro %e₂ %len %efs ⟨H, Hefs⟩
    isplitl [H HK]
    · rw [← EvContext.fill_empty (Ectx := Ectx) e₂]
      iapply lwpI_bind_wand (EvContextOps.empty : Ectx) (Ψ := A.post G c i) hE
      isplitl [H]
      · rw [EvContext.fill_empty]
        iapply lwp_lwpI
        iapply lwp_hyp_mono hw hw $$ H
      · iintro %v Hv
        rw [EvContext.fill_empty]
        iapply lwpI_base_apply
        iapply hw
        iapply HK $$ Hv
    · iapply BigSepL.bigSepL_impl $$ Hefs
      iintro !> %j %ef %_ Hef
      iapply lwp_lwpI
      iapply lwp_hyp_mono hw hw $$ Hef
  · exact Lattice.le_trans (J.mono hgg)
      (Lattice.le_trans (op_le_preI s J _) (Lattice.gpaco_step (preI_mono s J)))

/-- The closing theorem for a consistent knowledge: the judgment relative to a consistent
knowledge `x` whose licence law holds is a plain judgment, and every claim of `x` takes a plain
step into it (`docs/consistent-knowledge.md`, §1.7, Theorem 8). -/
private theorem consistent_sound {L P : Type _} [Lattice.CompleteLattice L]
    [Lattice.CompleteLattice P] {St St₀ clo : L → P → P} {val : L → P → L} {x : L}
    (hSt : Lattice.Monotone (St x)) (hSt₀ : Lattice.Monotone (St₀ x))
    (hclo : Lattice.Monotone (clo x)) (hval : Lattice.Monotone (val x))
    (hlic : x ≤ val x (Lattice.gpaco (St x) (clo x) ⊥ ⊥) → ∀ g,
      Lattice.gpaco (St x) (clo x) ⊥ ⊥ ≤ g →
        St x (Lattice.gpaco (St x) (clo x) ⊥ ⊥) ≤ Lattice.gpaco (St₀ x) (clo x) ⊥ g)
    (hx : Lattice.Consistent (fun y => val y (Lattice.gpaco (St y) (clo y) ⊥ ⊥)) x) :
    Lattice.gpaco (St x) (clo x) ⊥ ⊥ ≤ Lattice.gpaco (St₀ x) (clo x) ⊥ ⊥ ∧
      x ≤ val x (Lattice.gpaco (St₀ x) (clo x) ⊥ ⊥) :=
  have h := Lattice.gpaco_bot_le_gpaco_bot_of_apply_le hSt hSt₀ hclo (hlic hx)
  ⟨h, Lattice.le_trans hx (hval h)⟩

/-- **A consistent knowledge closes its own licence**: client code against the interface of the
knowledge is client code against the ambient interface alone. This is the closing theorem
(`consistent_sound`) at the step against the interface of a knowledge, the step against
the ambient interface and the closure of `lWP`, with the validity of a claim as a family of
steps into a family; its hypothesis is the licence law
(`lwp.Claims.Consistent.preI_iface_le`). -/
theorem Consistent.lwp_close (hG : A.Consistent s J G) :
    letI := A.dec G
    lwp.client s (A.iface J G) ≤ lwp.client s J :=
  (consistent_sound (L := C → PROP) (P := lwp.Hyp_gen Expr Val PROP) (x := G)
    (St := fun G' => letI := A.dec G'; preI s (A.iface J G'))
    (St₀ := fun G' => letI := A.dec G'; preI s J)
    (clo := fun G' => letI := A.dec G'; lwp.clo)
    (val := fun G' w c => letI := A.dec G'; iprop(∀ i, A.pre G' c i -∗
      lWP⟨⊥, w⟩ (A.expr c) @ s; i; (A.mask c) {{ A.post G' c i }}))
    (letI := A.dec G; preI_mono s _) (letI := A.dec G; preI_mono s J)
    (letI := A.dec G; lwp.clo_monotone)
    (fun _ _ h => Lattice.pi_le_iff_entails.2 fun _ => forall_mono fun _ => wand_mono_right <|
      letI := A.dec G; lwp_hyp_mono (fun _ => .rfl) (Lattice.pi_le_iff_entails.1 h))
    (fun _ _ hg => hG.preI_iface_le hg)
    (Lattice.pi_le_iff_entails.2 hG)).1

/-- A claim of a consistent knowledge, from its precondition, is client code against the
ambient interface. -/
theorem Consistent.client (hG : A.Consistent s J G) (c : C) (i : ThreadId) :
    letI := A.dec G
    G c ∗ A.pre G c i ⊢ lwp.client s J (i, A.mask c, A.expr c, A.post G c i) := by
  letI := A.dec G
  have hle : lwp.client s (A.iface J G) ≤ lwpI s J (⊥ ⊔ ⊥) (⊥ ⊔ ⊥) :=
    Lattice.le_trans hG.lwp_close (lwpI_hyp_mono (Lattice.bot_le _) (Lattice.bot_le _))
  iintro ⟨HG, Hpre⟩
  ihave H := (hG c).trans (valid_elim i) $$ HG
  ihave H := H $$ Hpre
  iapply lwp_lwpI_gen_apply
  iapply lwp_hyp_mono (fun a => Lattice.pi_le_iff_entails.1 (Lattice.bot_le _) a)
    (Lattice.pi_le_iff_entails.1 hle) $$ H

/-- **Running a claim of a consistent knowledge**, at the judgment `lWP⟨X, X⟩` where clients
are proved, `X = lwpI s J' r g`, against an interface that contains the ambient one, at a mask
that contains the mask of the claim: no licence is needed. -/
theorem Consistent.lwp_run (hG : A.Consistent s J G) [J.Sub J'] (hE : A.mask c ⊆ E) :
    letI := A.dec G
    G c ∗ A.pre G c i ⊢ (∀ v, A.post G c i v -∗ Φ v) -∗
      lWP⟨lwpI s J' r g, lwpI s J' r g⟩ (A.expr c) @ s; i; E {{ Φ }} := by
  letI := A.dec G
  iintro H HΦ
  iapply lwp_base
  iapply lwpI_strong_mono (Std.IsPreorder.le_refl _) hE (Φ := A.post G c i) $$ [H]
  · iapply Lattice.pi_le_iff_entails.1 (lwpI_hyp_mono (s := s) (J := J')
      (Lattice.bot_le r) (Lattice.bot_le g)) _
    iapply Lattice.pi_le_iff_entails.1 (lwpI_mono_iface (s := s) (r := ⊥) (g := ⊥)
      (lwp.Iface_gen.Sub.le (J := J) (J' := J'))) _
    iapply hG.client c i $$ H
  · iintro %v Hv
    imodintro
    iapply HΦ $$ Hv

/-- **Consistency is an implementation.** A consistent knowledge against the empty interface
implements its own licence, with no handle: a run of a claim takes the step of its validity,
and its plain judgment is client code against the empty interface. -/
theorem Consistent.implements (hG : A.Consistent s ∅ G) {X : lwp.Hyp_gen Expr Val PROP} :
    letI := A.dec G
    (A.runSpec G).Implements s iprop(emp) X := by
  letI := A.dec G
  rintro ⟨c, ⟨⟩⟩ i E hE
  change iprop(emp) ∗ iprop(G c ∗ A.pre G c i) ⊢
    lWP (A.expr c) @ s; i; E {{ v, A.post G c i v }}
  have h := (hG.client c i).trans (BIBase.BiEntails.of_eq lwpI_empty).1
  iintro ⟨-, H⟩
  iapply lwp_mask_mono (hE : A.mask c ⊆ E)
  iapply h $$ H

/-! ## What is known -/

variable (A) in
/-- The *global knowledges*: the knowledges that the validity of the claims generates
(`Lattice.Generated`). A claim is proved against an arbitrary one. -/
abbrev Global (s : Stuckness) (J : lwp.Iface_gen Expr Val PROP) (G : C → PROP) : Prop :=
  Lattice.Generated (A.valid s J) G

variable (A) in
/-- What is known: the greatest knowledge whose claims are valid at every global knowledge
above it. -/
def known (s : Stuckness) (J : lwp.Iface_gen Expr Val PROP) : C → PROP :=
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

/-- Coinduction for one claim: a proposition entails a claim if it entails its validity at every
global knowledge of which it entails that claim. -/
theorem known_fix {P : PROP} (h : ∀ G, A.Global s J G → (P ⊢ G c) → P ⊢ A.valid s J G c) :
    P ⊢ A.known s J c :=
  NoStepIndex.known_fix h

/-- **What is known is consistent.** -/
theorem known_consistent : A.Consistent s J (A.known s J) := fun c =>
  Lattice.known_consistent (V := A.valid s J) c

/-- **A family inside a larger knowledge.** What is known for a validity `V` is consistent for the
family `A` when `V` at it entails the validity of `A`. -/
theorem consistent_known_of {V : (C → PROP) → C → PROP}
    (h : ∀ c, V (Lattice.known V) c ⊢ A.valid s J (Lattice.known V) c) :
    A.Consistent s J (Lattice.known V) :=
  fun c => (Lattice.known_consistent (V := V) c).trans (h c)

/-- **Use.** A claim that is known, from its precondition, is client code against the ambient
interface, at the decoder at what is known. -/
theorem known_lwp (c : C) (i : ThreadId) :
    letI := A.dec (A.known s J)
    A.known s J c ∗ A.pre (A.known s J) c i ⊢
      lwp.client s J (i, A.mask c, A.expr c, A.post (A.known s J) c i) :=
  letI := A.dec (A.known s J)
  known_consistent.client c i

/-- **Running a claim that is known**, at the judgment `lWP⟨X, X⟩` where clients are proved,
`X = lwpI s J' r g`, against an interface that contains the ambient one, at a mask that contains
the mask of the claim. -/
theorem known_lwp_run [J.Sub J'] (hE : A.mask c ⊆ E) :
    letI := A.dec (A.known s J)
    A.known s J c ∗ A.pre (A.known s J) c i ⊢ (∀ v, A.post (A.known s J) c i v -∗ Φ v) -∗
      lWP⟨lwpI s J' r g, lwpI s J' r g⟩ (A.expr c) @ s; i; E {{ Φ }} :=
  letI := A.dec (A.known s J)
  known_consistent.lwp_run hE

end Lwp

end lwp.Claims

end Lantana
