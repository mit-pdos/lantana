import NoStepIndex.Program.Call
import NoStepIndex.Program.Link
import NoStepIndex.Fixpoint.Robust

/-! # Claims: weakest preconditions against a knowledge that is fixed afterwards

A weakest precondition that is to be stored in an invariant and that opens that invariant
mentions the decoder of world satisfaction on both sides of every masked update, so "the body of
the invariant is the weakest precondition at the decoder that this body defines" is an equation
of mixed variance (`pwp` is neither monotone nor antitone in the decoder,
`NoStepIndex/Examples/Blocks/SameInvariantWP.lean`). This file sets up the construction of
relation transition systems (Hur, Dreyer, Neis, Vafeiadis, POPL 2012) for it, on the judgment of
`NoStepIndex/Program/Judgment.lean`.

* A family of *claims* (`Claims`) is indexed by a type `C`: the claim `c` is about the
  expression `A.expr c` at the mask `A.mask c`, with the postcondition `A.post G c`. A
  *knowledge* is a family `G : C → PROP`; `G c` is what a holder of the claim `c` holds. The
  decoder is a function `A.dec G` of the knowledge: invariant bodies mention `G c` where they
  would mention a weakest precondition (the heap relation `H(G)` of the paper).
* *Running a claim* is an operation of an interface (`A.runSpec G`, the "external call" of the
  paper): from `G c`, the expression of `c` returns values that satisfy its postcondition
  (`Claims.gwp_run`). The holder knows nothing else of `G c`.
* The claim `c` is *valid at* `G` (`A.valid S G c`) when its expression takes a step of the
  program into weakest preconditions against that interface, over the decoder `A.dec G`. The
  step is the guard of the paper's consistency ("the functions beta-reduce to related
  expressions"): without it every claim would be valid by running itself. A pure step gives it
  (`Claims.valid_of_pure_step`).
* A knowledge is *consistent* (`A.Consistent S G`) when its claims are valid at it. This is the
  inclusion `G ≤ V(G)` only; the knowledge need not be a solution of `G = V(G)`. A consistent
  knowledge closes its own interface (`Claims.Consistent.pwp_close`, the paper's Lemma 3 with no
  external knowledge left): a weakest precondition against "run a claim" is one against any
  interface, in particular the empty one, to which adequacy applies. It is `CallSpec.pwp_link_call`
  with no handle and no new name: a call of a claim takes the step of its validity and continues
  as client code.
* `A.known S adm` is the greatest knowledge whose claims are robustly valid
  (`robustGfp`, `NoStepIndex/Fixpoint/Robust.lean`): valid at every admissible knowledge above
  it. It is a fixed point of a monotone operator, so it exists whatever the claims are. If it is
  admissible it is consistent (`Claims.known_consistent`), so a claim of it is a closed weakest
  precondition (`Claims.known_pwp`). A claim is established by a proof that is parametric in the
  knowledge (`Claims.known_intro`, `Claims.known_coind`).

Total correctness is outside this file: closing the interface is a coinduction on the calls of
claims, and a claim that runs itself through an invariant (Landin's knot) is consistent. The
claims of total correctness carry a well-founded order instead of the guard
(`NoStepIndex/Program/Total/Claims.lean`). -/

namespace NoStepIndex
open Iris BI Iris.ProofMode Registry
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open ToVal (ofVal)

/-- A family of claims indexed by `C`. The claim `c` is about the expression `expr c` at the mask
`mask c`; its postcondition `post G c` and the decoder `dec G` of world satisfaction depend on
the knowledge `G`, the family of what the holders of the claims hold. -/
structure Claims (PROP : Type _) (Nm K Expr Val C : Type _) where
  /-- The decoder at a knowledge. -/
  dec : (C → PROP) → K → PROP
  /-- The mask of a claim. -/
  mask : C → NSet Nm
  /-- The expression of a claim. -/
  expr : C → Expr
  /-- The postcondition of a claim, at a knowledge. -/
  post : (C → PROP) → C → Val → PROP

namespace Claims

variable {PROP : Type _} [BI PROP] [BIAffine PROP] [BIUpdate PROP] {Nm K : Type _}
  [Registry PROP Nm K]
variable {Expr State Obs Val : Type _} [Language Expr State Obs Val] [ProgramG PROP State Val]
variable {C : Type _} (A : Claims PROP Nm K Expr Val C)

/-- The call specification "run a claim" at the knowledge `G`: the expression of a claim `c`,
which is not a value, at a mask that contains the mask of `c`, from `G c`, returns values that
satisfy the postcondition of `c`. -/
def runSpec (G : C → PROP) : CallSpec PROP Nm Expr Val where
  spec _ E e Q := iprop(∃ c, ⌜A.expr c = e ∧ NSet.Subset (A.mask c) E ∧ toVal e = none⌝ ∗
    G c ∗ ∀ v, A.post G c v -∗ Q v)
  mono _ _ _ _ _ _ := .rfl
  wand _ E e Q Q' := by
    iintro ⟨⟨%c, %h, HG, HQ⟩, HQ'⟩
    iexists c
    isplitr
    · ipureintro; exact h
    isplitl [HG]
    · iexact HG
    · iintro %v Hv
      iapply HQ'
      iapply HQ
      iexact Hv
  not_value _ E e Q := by
    iintro ⟨%c, %h, -⟩
    ipureintro; exact h.2.2
  mask_mono _ E E' e Q hE :=
    exists_mono fun _ => sep_mono_left
      (pure_mono fun h => ⟨h.1, fun k hk => hE k (h.2.1 k hk), h.2.2⟩)

omit [BIUpdate PROP] [Registry PROP Nm K] [ProgramG PROP State Val] in
/-- The call specification "run a claim", unfolded. -/
theorem runSpec_spec {G : C → PROP} {W : NSet Nm × Expr × (Val → PROP) → PROP} {E : NSet Nm}
    {e : Expr} {Q : Val → PROP} :
    (A.runSpec G).spec W E e Q = iprop(∃ c, ⌜A.expr c = e ∧ NSet.Subset (A.mask c) E ∧
      toVal e = none⌝ ∗ G c ∗ ∀ v, A.post G c v -∗ Q v) :=
  rfl

/-- The claim `c` is valid at the knowledge `G` over the domain `S`: its expression takes a step
of the program into weakest preconditions against the interface "run a claim" at `G`, over the
decoder at `G`. -/
def valid (S : NSet Nm) (G : C → PROP) (c : C) : PROP :=
  fupd S (A.dec G) (A.mask c) (A.mask c)
    (wpPre S (A.dec G) (fun a => pwp S (A.dec G) (A.runSpec G).iface ⊥ a.1 a.2.1 a.2.2)
      (A.mask c, A.expr c, A.post G c))

/-- The knowledge `G` is consistent over `S`: each of its claims is valid at it. -/
def Consistent (S : NSet Nm) (G : C → PROP) : Prop := ∀ c, G c ⊢ A.valid S G c

variable {A} {S : NSet Nm} {G : C → PROP} {c : C}

/-- A valid claim is a weakest precondition against the interface "run a claim". -/
theorem valid_pwp :
    A.valid S G c ⊢ pwp S (A.dec G) (A.runSpec G).iface ⊥ (A.mask c) (A.expr c) (A.post G c) :=
  (fupd_mono (wpPre_gwp_fold (r := ⊥) (g := ⊥) (A.mask c, A.expr c, A.post G c))).trans fupd_gwp

/-- A claim whose expression takes a pure step is valid if the reduct satisfies the weakest
precondition against the interface "run a claim". -/
theorem valid_of_pure_step [Inhabited State] {e' : Expr} (h : A.expr c -ᵖ-> e') :
    pwp S (A.dec G) (A.runSpec G).iface ⊥ (A.mask c) e' (A.post G c) ⊢ A.valid S G c :=
  (wpPre_pure_step (W := fun a => pwp S (A.dec G) (A.runSpec G).iface ⊥ a.1 a.2.1 a.2.2)
    h).trans fupd_intro

/-- **Running a claim**, against an interface that contains "run a claim" at `G`, at all
hypotheses: from `G c`, the expression of `c` returns values that satisfy its postcondition. -/
theorem gwp_run {J : Iface PROP Nm Expr Val} {r g : NSet Nm × Expr × (Val → PROP) → PROP}
    {E : NSet Nm} {Φ : Val → PROP} (hJ : (A.runSpec G).iface ≤ J)
    (hE : NSet.Subset (A.mask c) E) (hv : toVal (A.expr c) = none) :
    G c ∗ (∀ v, A.post G c v -∗ Φ v) ⊢ gwp S (A.dec G) J r g E (A.expr c) Φ := by
  refine .trans ?_ (CallSpec.gwp_call_le hJ)
  rw [runSpec_spec]
  iintro ⟨HG, HΦ⟩
  iexists c
  isplitr
  · ipureintro; exact ⟨rfl, hE, hv⟩
  isplitl [HG]
  · iexact HG
  · iexact HΦ

/-- **Why validity has a guard.** Against the interface "run a claim" at `G`, a claim of `G`
whose expression is not a value satisfies the weakest precondition of its own expression, by
running itself: without the step of `Claims.valid`, every knowledge would be consistent, a
knowledge that holds a claim about a stuck expression included, and no interface could be
closed. (The paper's consistency asks that related functions *beta-reduce* to related
expressions for the same reason.) -/
theorem pwp_of_claim (hv : toVal (A.expr c) = none) :
    G c ⊢ pwp S (A.dec G) (A.runSpec G).iface ⊥ (A.mask c) (A.expr c) (A.post G c) :=
  (sep_emp.2.trans (sep_mono_right (forall_intro fun _ => wand_intro emp_sep.1))).trans
    (gwp_run (fun _ _ => .rfl) (NSet.Subset.refl _) hv)

/-- **A consistent knowledge closes its own interface.** Over a consistent knowledge, a weakest
precondition against the interface "run a claim" is one against any composable interface, in
particular the empty one: a call of a claim takes the step of the validity of the claim and
continues as client code. -/
theorem Consistent.pwp_close (hG : A.Consistent S G) {J' : Iface PROP Nm Expr Val}
    [J'.Composable] {E : NSet Nm} {e : Expr} {Φ : Val → PROP} :
    pwp S (A.dec G) (A.runSpec G).iface ⊥ E e Φ ⊢ pwp S (A.dec G) J' ⊥ E e Φ := by
  have h := CallSpec.pwp_link_call (S := S) (d := A.dec G) (J' := J') (T := NSet.empty)
    (R := iprop(emp)) (C := A.runSpec G) (E := E) (e := e) (Φ := Φ) (fun E e Q _ => by
      rw [runSpec_spec]
      iintro ⟨-, %c, %h, HG, HQ⟩
      obtain ⟨rfl, hE, -⟩ := h
      iapply gwp_strong_mono hE (Φ := A.post G c)
      isplitl [HG]
      · iapply fupd_gwp
        have hc : G c ⊢ fupd (NSet.union S NSet.empty) (A.dec G) (A.mask c) (A.mask c)
            (wpPre S (A.dec G) (fun a => pwp S (A.dec G) (A.runSpec G).iface ⊥ a.1 a.2.1 a.2.2)
              (A.mask c, A.expr c, A.post G c)) :=
          (hG c).trans (fupd_mono_domain (NSet.subset_union_left S NSet.empty))
        imod hc $$ HG with H
        imodintro
        iapply wpPre_linked (R := iprop(emp)) (NSet.empty_subset _)
        isplitr
        · iempintro
        · iexact H
      · iintro %v Hv
        imodintro
        iapply HQ
        iexact Hv) (NSet.empty_subset E)
  rw [NSet.union_empty] at h
  exact emp_sep.2.trans h

variable {adm : (C → PROP) → Prop}

variable (A) in
/-- The greatest knowledge whose claims are robustly valid over `S`: valid at every admissible
knowledge above it. -/
def known (S : NSet Nm) (adm : (C → PROP) → Prop) : C → PROP := robustGfp adm (A.valid S)

/-- If the greatest robust knowledge is admissible, it is consistent. -/
theorem known_consistent (h : adm (A.known S adm)) : A.Consistent S (A.known S adm) :=
  fun c => robustGfp_elim h c

/-- **Use.** If the greatest robust knowledge is admissible, a claim of it is a weakest
precondition for its expression against any composable interface, in particular the empty one,
over the decoder at that knowledge. -/
theorem known_pwp (h : adm (A.known S adm)) {J' : Iface PROP Nm Expr Val} [J'.Composable] :
    A.known S adm c ⊢ pwp S (A.dec (A.known S adm)) J' ⊥ (A.mask c) (A.expr c)
      (A.post (A.known S adm) c) :=
  (known_consistent h c).trans <| valid_pwp.trans (known_consistent h).pwp_close

/-- **Introduction.** A claim that is valid at every admissible knowledge above the greatest
robust knowledge is in it. -/
theorem known_intro {P : PROP}
    (h : ∀ G, adm G → (∀ c, A.known S adm c ⊢ G c) → P ⊢ A.valid S G c) : P ⊢ A.known S adm c :=
  robustGfp_intro h

/-- **Coinduction.** A family `X` of claims is in the greatest robust knowledge if each of them
is valid at every admissible knowledge above `X` and above the greatest robust knowledge. -/
theorem known_coind {X : C → PROP}
    (h : ∀ G, adm G → (∀ c, X c ⊢ G c) → (∀ c, A.known S adm c ⊢ G c) → ∀ c, X c ⊢ A.valid S G c)
    (c : C) : X c ⊢ A.known S adm c :=
  robustGfp_coind h c

end Claims

end NoStepIndex
