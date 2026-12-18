module

public import NoStepIndex.ProgramLogic.WeakestPre.TotalWeakestPre
public import NoStepIndex.ProgramLogic.Knowledge.Claims
public import NoStepIndex.Model.Knowledge.Measure

/-! # Claims of total correctness: a claim runs smaller claims

The total weakest precondition has no coinduction on the calls of claims: a claim that runs itself
through an invariant diverges. For total correctness the guard is replaced by a measure: the claims
carry a well-founded order `lt`, and a claim runs only the claims below it, as a hypothesis about
entailments used with the rules of `twp`. The validity is the measured validity of
`Model/Knowledge/Measure.lean` for the total weakest precondition, and closing is its induction. The
measure constrains which claims a claim runs, not which invariants it opens. See
`docs/consistent-knowledge.md` §1.6, Theorem 5. -/

@[expose] public section

namespace NoStepIndex
open Iris BI Iris.ProofMode Registry
open Iris.ProgramLogic Iris.ProgramLogic.Language

namespace Claims

variable {PROP : Type _} [BI PROP] [BIUpdate PROP] {Ce Nm K : Type _}
  [Registry PROP Ce Nm K]
variable {Expr State Obs Val : Type _} [Language Expr State Obs Val] [ProgramG PROP State Val]
variable {C : Type _} (A : Claims PROP Nm K Expr Val C)

/-- The total weakest precondition of `c` at `G`: that of its expression at its mask and
postcondition, at the decoder at `G`. -/
abbrev total (S : NSet Ce) (G : C → PROP) (c : C) : PROP :=
  twp S (A.dec G) (A.mask c) (A.expr c) (A.post G c)

/-- The claims of `G` below `c` are runnable: each entails its total weakest precondition. -/
def RunsBelow (lt : C → C → Prop) (S : NSet Ce) (G : C → PROP) (c : C) : Prop :=
  ∀ c', lt c' c → G c' ⊢ A.total S G c'

/-- The claim `c` is totally valid at `G`: if the claims of `G` below `c` are runnable, it gives its
total weakest precondition. -/
def tvalid (lt : C → C → Prop) (S : NSet Ce) (G : C → PROP) (c : C) : PROP :=
  Lattice.measured lt (A.total S) G c

/-- The knowledge `G` is totally consistent: each of its claims is totally valid at it. -/
def TConsistent (lt : C → C → Prop) (S : NSet Ce) (G : C → PROP) : Prop :=
  ∀ c, G c ⊢ A.tvalid lt S G c

variable {A} {lt : C → C → Prop} {S : NSet Ce} {G : C → PROP} {c : C}

theorem tvalid_intro {P : PROP}
    (h : A.RunsBelow lt S G c → P ⊢ A.total S G c) :
    P ⊢ A.tvalid lt S G c :=
  Lattice.le_pureImp (L := PROP) h

theorem tvalid_elim (h : A.RunsBelow lt S G c) :
    A.tvalid lt S G c ⊢ A.total S G c :=
  Lattice.pureImp_le (L := PROP) h _

/-- For a well-founded order, a claim of a totally consistent knowledge gives its total weakest
precondition, by induction on the order. -/
theorem TConsistent.total (hwf : WellFounded lt) (hG : A.TConsistent lt S G) (c : C) :
    G c ⊢ A.total S G c :=
  Lattice.le_of_le_measured hwf (V := A.total S) (G := G) hG c

variable (A) in
/-- The generated knowledges of total correctness: those that total validity generates. -/
abbrev TGenerated (lt : C → C → Prop) (S : NSet Ce) (G : C → PROP) : Prop :=
  Lattice.Generated (A.tvalid lt S) G

variable (A) in
/-- What is known of total correctness for the order `lt`. It says something about termination only
for a well-founded `lt` (`tknown_total`): with `lt c c` the claim `c` is known from anything
(`tknown_cofix` with the hypothesis itself). -/
def tknown (lt : C → C → Prop) (S : NSet Ce) : C → PROP := Lattice.known (A.tvalid lt S)

/-- Use: for a well-founded order, a known claim gives its total weakest precondition at what is
known. -/
theorem tknown_total (hwf : WellFounded lt) (c : C) :
    A.tknown lt S c ⊢ A.total S (A.tknown lt S) c :=
  TConsistent.total hwf (Lattice.known_consistent (V := A.tvalid lt S)) c

/-- Introduction: a claim is known if it gives its total weakest precondition at every generated
knowledge at which the claims below it are runnable. -/
theorem tknown_intro {P : PROP}
    (h : ∀ G, A.TGenerated lt S G → A.RunsBelow lt S G c →
      P ⊢ A.total S G c) : P ⊢ A.tknown lt S c :=
  NoStepIndex.Lattice.known_intro fun G hG => tvalid_intro (h G hG)

/-- Coinduction for one claim: `P` entails `c` if it entails its total weakest precondition at every
generated knowledge of which it entails `c` and at which the claims below `c` are runnable. -/
theorem tknown_cofix {P : PROP}
    (h : ∀ G, A.TGenerated lt S G → (P ⊢ G c) → A.RunsBelow lt S G c →
      P ⊢ A.total S G c) : P ⊢ A.tknown lt S c :=
  NoStepIndex.Lattice.known_cofix fun G hG hP => tvalid_intro (h G hG hP)

end Claims

end NoStepIndex

end
