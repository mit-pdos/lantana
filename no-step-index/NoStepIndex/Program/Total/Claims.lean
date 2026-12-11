import NoStepIndex.Program.Total.Judgment
import NoStepIndex.Program.Claims

/-! # Claims of total correctness: a claim runs smaller claims

The claims of `NoStepIndex/Program/Claims.lean` are closed by a coinduction on the calls of
claims, which the total weakest precondition does not have: a claim that runs itself through an
invariant (Landin's knot) diverges. For total correctness the guard (a step of the program) is
replaced by a *measure*: the claims carry a well-founded order `lt`, and a claim runs only the
claims below it.

* The claim `c` is *totally valid at* `G` (`A.tvalid lt S G c`) when its expression satisfies the
  total weakest precondition over the decoder `A.dec G`, under the hypothesis that the claims of
  `G` below `c` are runnable (`A.RunsBelow lt S G c`: each of them entails the total weakest
  precondition of its expression). No interface is needed: the hypothesis is a fact about
  entailments, used with the rules of `twp` (bind, consequence).
* A knowledge is *totally consistent* (`A.TConsistent lt S G`) when its claims are totally valid
  at it. If `lt` is well founded, the claims of a totally consistent knowledge are total weakest
  preconditions (`Claims.TConsistent.twp`), by induction on `lt`.
* `A.tknown lt S adm` is the greatest knowledge whose claims are robustly totally valid
  (`robustGfp`). If it is admissible, a claim of it is a total weakest precondition over the
  decoder at that knowledge (`Claims.tknown_twp`).

The measure constrains which claims a claim *runs*. It does not constrain which invariants the
expression of a claim *opens*: the decoder `A.dec G` is the same for all claims, so a claim that
is stored in an invariant opens that invariant, reads what it holds and replaces it. What the
rank of an invariant stratifies in the tower (which invariants a stored weakest precondition
opens) and what termination needs (which stored code a stored weakest precondition runs) are
separated here. -/

namespace NoStepIndex
open Iris BI Iris.ProofMode Registry
open Iris.ProgramLogic Iris.ProgramLogic.Language

namespace Claims

variable {PROP : Type _} [BI PROP] [BIAffine PROP] [BIUpdate PROP] {Nm K : Type _}
  [Registry PROP Nm K]
variable {Expr State Obs Val : Type _} [Language Expr State Obs Val] [ProgramG PROP State Val]
variable {C : Type _} (A : Claims PROP Nm K Expr Val C)

/-- The claims of `G` below `c` are runnable over `S`: each of them entails the total weakest
precondition of its expression, over the decoder at `G`. -/
def RunsBelow (lt : C → C → Prop) (S : NSet Nm) (G : C → PROP) (c : C) : Prop :=
  ∀ c', lt c' c → G c' ⊢ twp S (A.dec G) (A.mask c') (A.expr c') (A.post G c')

/-- The claim `c` is totally valid at the knowledge `G` over the domain `S`: if the claims of `G`
below `c` are runnable, its expression satisfies the total weakest precondition over the decoder
at `G`. -/
def tvalid (lt : C → C → Prop) (S : NSet Nm) (G : C → PROP) (c : C) : PROP :=
  iprop(⌜A.RunsBelow lt S G c⌝ → twp S (A.dec G) (A.mask c) (A.expr c) (A.post G c))

/-- The knowledge `G` is totally consistent over `S`: each of its claims is totally valid at
it. -/
def TConsistent (lt : C → C → Prop) (S : NSet Nm) (G : C → PROP) : Prop :=
  ∀ c, G c ⊢ A.tvalid lt S G c

variable {A} {lt : C → C → Prop} {S : NSet Nm} {G : C → PROP} {c : C}

omit [BIAffine PROP] in
/-- A claim is totally valid if its expression satisfies the total weakest precondition whenever
the claims below it are runnable. -/
theorem tvalid_intro {P : PROP}
    (h : A.RunsBelow lt S G c → P ⊢ twp S (A.dec G) (A.mask c) (A.expr c) (A.post G c)) :
    P ⊢ A.tvalid lt S G c :=
  imp_intro <| pure_elim_right h

omit [BIAffine PROP] in
/-- A totally valid claim is a total weakest precondition where the claims below it are
runnable. -/
theorem tvalid_elim (h : A.RunsBelow lt S G c) :
    A.tvalid lt S G c ⊢ twp S (A.dec G) (A.mask c) (A.expr c) (A.post G c) :=
  pure_imp_elim h

omit [BIAffine PROP] in
/-- **A totally consistent knowledge runs.** If the order of the claims is well founded, a claim
of a totally consistent knowledge is a total weakest precondition for its expression, over the
decoder at that knowledge: by induction on the order, the claims below a claim are runnable. -/
theorem TConsistent.twp (hwf : WellFounded lt) (hG : A.TConsistent lt S G) (c : C) :
    G c ⊢ twp S (A.dec G) (A.mask c) (A.expr c) (A.post G c) :=
  hwf.induction
    (C := fun c => G c ⊢ NoStepIndex.twp S (A.dec G) (A.mask c) (A.expr c) (A.post G c)) c
    fun c ih => (hG c).trans (tvalid_elim fun c' h => ih c' h)

variable {adm : (C → PROP) → Prop}

variable (A) in
/-- The greatest knowledge whose claims are robustly totally valid over `S`: totally valid at
every admissible knowledge above it. -/
def tknown (lt : C → C → Prop) (S : NSet Nm) (adm : (C → PROP) → Prop) : C → PROP :=
  robustGfp adm (A.tvalid lt S)

omit [BIAffine PROP] in
/-- If the greatest robust knowledge of total correctness is admissible, it is totally
consistent. -/
theorem tknown_consistent (h : adm (A.tknown lt S adm)) :
    A.TConsistent lt S (A.tknown lt S adm) :=
  fun c => robustGfp_elim h c

omit [BIAffine PROP] in
/-- **Use.** If the order of the claims is well founded and the greatest robust knowledge of
total correctness is admissible, a claim of it is a total weakest precondition for its
expression, over the decoder at that knowledge. -/
theorem tknown_twp (hwf : WellFounded lt) (h : adm (A.tknown lt S adm)) (c : C) :
    A.tknown lt S adm c ⊢ twp S (A.dec (A.tknown lt S adm)) (A.mask c) (A.expr c)
      (A.post (A.tknown lt S adm) c) :=
  (tknown_consistent h).twp hwf c

omit [BIAffine PROP] in
/-- **Introduction.** A claim is in the greatest robust knowledge of total correctness if, at
every admissible knowledge above that knowledge at which the claims below it are runnable, its
expression satisfies the total weakest precondition. -/
theorem tknown_intro {P : PROP}
    (h : ∀ G, adm G → (∀ c, A.tknown lt S adm c ⊢ G c) → A.RunsBelow lt S G c →
      P ⊢ twp S (A.dec G) (A.mask c) (A.expr c) (A.post G c)) : P ⊢ A.tknown lt S adm c :=
  robustGfp_intro fun G hG hle => tvalid_intro (h G hG hle)

omit [BIAffine PROP] in
/-- **Coinduction on the knowledge.** A family `X` of claims is in the greatest robust knowledge
of total correctness if each of them satisfies the total weakest precondition at every
admissible knowledge above `X` and above that knowledge at which the claims below it are
runnable. The coinduction is on the knowledge (a claim of `X` may be deposited as a claim of
`G`), not on the program: a claim of `X` is run only if it is below. -/
theorem tknown_coind {X : C → PROP}
    (h : ∀ G, adm G → (∀ c, X c ⊢ G c) → (∀ c, A.tknown lt S adm c ⊢ G c) →
      ∀ c, A.RunsBelow lt S G c → X c ⊢ twp S (A.dec G) (A.mask c) (A.expr c) (A.post G c))
    (c : C) : X c ⊢ A.tknown lt S adm c :=
  robustGfp_coind (fun G hG hX hle c => tvalid_intro (h G hG hX hle c)) c

end Claims

end NoStepIndex
