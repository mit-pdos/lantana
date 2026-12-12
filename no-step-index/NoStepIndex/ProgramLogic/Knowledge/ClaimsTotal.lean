module

public import NoStepIndex.ProgramLogic.Judgment.Total.Judgment
public import NoStepIndex.ProgramLogic.Knowledge.Claims
public import NoStepIndex.Model.Regimes.Measure

/-! # Claims of total correctness: a claim runs smaller claims

The claims of `NoStepIndex/ProgramLogic/Knowledge/Claims.lean` are closed by a coinduction on the calls of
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
* `A.tknown lt S` is what is known for this validity (`known`). A claim of it is a total
  weakest precondition over the decoder at that knowledge (`Claims.tknown_twp`).

The validity is the *measured* validity of `NoStepIndex/Model/Regimes/Measure.lean`
(`Lattice.measured`) for the total judgment, and the closing is its induction
(`Lattice.le_of_le_measured`): `docs/consistent-knowledge.md`, §1.7, Theorem 7.

The measure constrains which claims a claim *runs*. It does not constrain which invariants the
expression of a claim *opens*: the decoder `A.dec G` is the same for all claims, so a claim that
is stored in an invariant opens that invariant, reads what it holds and replaces it. What the
rank of an invariant stratifies in the tower (which invariants a stored weakest precondition
opens) and what termination needs (which stored code a stored weakest precondition runs) are
separated here. -/

@[expose] public noncomputable section

namespace NoStepIndex
open Iris BI Iris.ProofMode Registry
open Iris.ProgramLogic Iris.ProgramLogic.Language

namespace Claims

variable {PROP : Type _} [BI PROP] [BIAffine PROP] [BIUpdate PROP] {Nm K : Type _}
  [Registry PROP Nm K]
variable {Expr State Obs Val : Type _} [Language Expr State Obs Val] [ProgramG PROP State Val]
variable {C : Type _} (A : Claims PROP Nm K Expr Val C)

/-- The total judgment of the claim `c` in the world of the knowledge `G`: the total weakest
precondition of its expression over the decoder at `G`. -/
abbrev total (S : NSet Nm) (G : C → PROP) (c : C) : PROP :=
  twp S (A.dec G) (A.mask c) (A.expr c) (A.post G c)

/-- The claims of `G` below `c` are runnable over `S`: each of them entails the total weakest
precondition of its expression, over the decoder at `G`. -/
def RunsBelow (lt : C → C → Prop) (S : NSet Nm) (G : C → PROP) (c : C) : Prop :=
  ∀ c', lt c' c → G c' ⊢ twp S (A.dec G) (A.mask c') (A.expr c') (A.post G c')

/-- The claim `c` is totally valid at the knowledge `G` over the domain `S`: if the claims of `G`
below `c` are runnable, its expression satisfies the total weakest precondition over the decoder
at `G` (the measured validity of the total judgment, `Lattice.measured`). -/
def tvalid (lt : C → C → Prop) (S : NSet Nm) (G : C → PROP) (c : C) : PROP :=
  Lattice.measured lt (A.total S) G c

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
  Lattice.le_guard (M := PROP) h

omit [BIAffine PROP] in
/-- A totally valid claim is a total weakest precondition where the claims below it are
runnable. -/
theorem tvalid_elim (h : A.RunsBelow lt S G c) :
    A.tvalid lt S G c ⊢ twp S (A.dec G) (A.mask c) (A.expr c) (A.post G c) :=
  Lattice.guard_le (M := PROP) h _

omit [BIAffine PROP] in
/-- Total validity is the total weakest precondition under the hypothesis that the claims below
are runnable. -/
theorem tvalid_iff :
    A.tvalid lt S G c ⊣⊢
      iprop(⌜A.RunsBelow lt S G c⌝ → twp S (A.dec G) (A.mask c) (A.expr c) (A.post G c)) :=
  ⟨imp_intro <| pure_elim_right fun h => tvalid_elim h,
    tvalid_intro fun h => pure_imp_elim h⟩

omit [BIAffine PROP] in
/-- **A totally consistent knowledge runs.** If the order of the claims is well founded, a claim
of a totally consistent knowledge is a total weakest precondition for its expression, over the
decoder at that knowledge: by induction on the order, the claims below a claim are runnable
(`Lattice.le_of_le_measured`). -/
theorem TConsistent.twp (hwf : WellFounded lt) (hG : A.TConsistent lt S G) (c : C) :
    G c ⊢ twp S (A.dec G) (A.mask c) (A.expr c) (A.post G c) :=
  Lattice.le_of_le_measured hwf (T := A.total S) (y := G) hG c

variable (A) in
/-- The *global knowledges* of total correctness over `S`, for the order `lt`: the knowledges
that the total validity of the claims generates (`Lattice.Generated`). -/
abbrev TGlobal (lt : C → C → Prop) (S : NSet Nm) (G : C → PROP) : Prop :=
  Generated (A.tvalid lt S) G

variable (A) in
/-- What is known of total correctness over `S`, for the order `lt`: the greatest knowledge
whose claims are totally valid at every global knowledge above it. -/
def tknown (lt : C → C → Prop) (S : NSet Nm) : C → PROP := NoStepIndex.known (A.tvalid lt S)

omit [BIAffine PROP] in
/-- A global knowledge of total correctness contains what is known. -/
theorem TGlobal.le (hG : A.TGlobal lt S G) (c : C) : A.tknown lt S c ⊢ G c :=
  Lattice.Generated.le hG c

omit [BIAffine PROP] in
/-- What is known of total correctness is a global knowledge: the least one. -/
theorem tglobal_tknown : A.TGlobal lt S (A.tknown lt S) := generated_known

omit [BIAffine PROP] in
/-- What is known of total correctness is totally consistent. -/
theorem tknown_consistent : A.TConsistent lt S (A.tknown lt S) :=
  fun c => NoStepIndex.known_elim c

omit [BIAffine PROP] in
/-- **Use.** If the order of the claims is well founded, a claim that is known of total
correctness is a total weakest precondition for its expression, over the decoder at that
knowledge. -/
theorem tknown_twp (hwf : WellFounded lt) (c : C) :
    A.tknown lt S c ⊢ twp S (A.dec (A.tknown lt S)) (A.mask c) (A.expr c)
      (A.post (A.tknown lt S) c) :=
  tknown_consistent.twp hwf c

omit [BIAffine PROP] in
/-- **Elimination at a global knowledge.** A known claim is a total weakest precondition at
every global knowledge at which the claims below it are runnable. -/
theorem TGlobal.tknown_twp (hG : A.TGlobal lt S G) (h : A.RunsBelow lt S G c) :
    A.tknown lt S c ⊢ twp S (A.dec G) (A.mask c) (A.expr c) (A.post G c) :=
  (Lattice.Generated.known_elim hG c).trans (tvalid_elim h)

omit [BIAffine PROP] in
/-- **Introduction.** A claim is known if, at every global knowledge at which the claims below
it are runnable, its expression satisfies the total weakest precondition. -/
theorem tknown_intro {P : PROP}
    (h : ∀ G, A.TGlobal lt S G → A.RunsBelow lt S G c →
      P ⊢ twp S (A.dec G) (A.mask c) (A.expr c) (A.post G c)) : P ⊢ A.tknown lt S c :=
  NoStepIndex.known_intro fun G hG => tvalid_intro (h G hG)

omit [BIAffine PROP] in
/-- **Coinduction on the knowledge.** A family `X` of claims is known if each of them satisfies
the total weakest precondition at every global knowledge that contains `X` and at which the
claims below it are runnable. The coinduction is on the knowledge (a claim of `X` may be
deposited as a claim of `G`), not on the program: a claim of `X` is run only if it is below. -/
theorem tknown_coind {X : C → PROP}
    (h : ∀ G, A.TGlobal lt S G → (∀ c, X c ⊢ G c) →
      ∀ c, A.RunsBelow lt S G c → X c ⊢ twp S (A.dec G) (A.mask c) (A.expr c) (A.post G c))
    (c : C) : X c ⊢ A.tknown lt S c :=
  NoStepIndex.known_coind (fun G hG hX c => tvalid_intro (h G hG hX c)) c

omit [BIAffine PROP] in
/-- Coinduction on the knowledge for one claim. -/
theorem tknown_fix {P : PROP}
    (h : ∀ G, A.TGlobal lt S G → (P ⊢ G c) → A.RunsBelow lt S G c →
      P ⊢ twp S (A.dec G) (A.mask c) (A.expr c) (A.post G c)) : P ⊢ A.tknown lt S c :=
  NoStepIndex.known_fix fun G hG hP => tvalid_intro (h G hG hP)

end Claims

end NoStepIndex

end
