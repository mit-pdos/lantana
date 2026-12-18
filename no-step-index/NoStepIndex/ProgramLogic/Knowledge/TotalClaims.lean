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

@[expose] public noncomputable section

namespace NoStepIndex
open Iris
open Iris.ProgramLogic
open Ordinals (Ordinal)

namespace Claims

variable {B : Type} [UCMRA B] {GF : Type 1 → Type 1} [∀ X, UCMRA (GF X)]
  {U : Type 1 → Type 1} [InvIn GF U]
variable {Expr State Obs Val : Type _} [Language Expr State Obs Val] [ProgramG B GF State Val]
variable {C : Type _} (A : Claims B GF U Expr Val C)

/-- The total weakest precondition of `c` at `G` under `β`, under its precondition: that of its
expression at its mask and postcondition, under `β` at the decoder at `G`. -/
abbrev total (β : Bound Ordinal.{0}) (G : C → iProp B GF) (c : C) : iProp B GF :=
  iprop(A.pre G c -∗ twp β (A.dec G) (A.mask c) (A.expr c) (A.post G c))

/-- The claims of `G` below `c` are runnable: each entails its total weakest precondition. -/
def RunsBelow (lt : C → C → Prop) (β : Bound Ordinal.{0}) (G : C → iProp B GF) (c : C) : Prop :=
  ∀ c', lt c' c → G c' ⊢ A.total β G c'

/-- The claim `c` is totally valid at `G`: if the claims of `G` below `c` are runnable, it gives its
total weakest precondition under its precondition. -/
def tvalid (lt : C → C → Prop) (β : Bound Ordinal.{0}) (G : C → iProp B GF) (c : C) : iProp B GF :=
  Lattice.measured lt (A.total β) G c

/-- The knowledge `G` is totally consistent: each of its claims is totally valid at it. -/
def TConsistent (lt : C → C → Prop) (β : Bound Ordinal.{0}) (G : C → iProp B GF) : Prop :=
  ∀ c, G c ⊢ A.tvalid lt β G c

variable {A} {lt : C → C → Prop} {β : Bound Ordinal.{0}} {G : C → iProp B GF} {c : C}

theorem tvalid_intro {P : iProp B GF}
    (h : A.RunsBelow lt β G c → P ⊢ A.total β G c) :
    P ⊢ A.tvalid lt β G c :=
  Lattice.le_pureImp (L := iProp B GF) h

theorem tvalid_elim (h : A.RunsBelow lt β G c) :
    A.tvalid lt β G c ⊢ A.total β G c :=
  Lattice.pureImp_le (L := iProp B GF) h _

/-- For a well-founded order, a claim of a totally consistent knowledge gives its total weakest
precondition under its precondition, by induction on the order. -/
theorem TConsistent.total (hwf : WellFounded lt) (hG : A.TConsistent lt β G) (c : C) :
    G c ⊢ A.total β G c :=
  Lattice.le_of_le_measured hwf (V := A.total β) (G := G) hG c

variable (A) in
/-- The generated knowledges of total correctness: those that total validity generates. -/
abbrev TGenerated (lt : C → C → Prop) (β : Bound Ordinal.{0}) (G : C → iProp B GF) : Prop :=
  Lattice.Generated (A.tvalid lt β) G

variable (A) in
/-- What is known of total correctness for the order `lt`. It says something about termination only
for a well-founded `lt` (`tknown_total`): with `lt c c` the claim `c` is known from anything
(`tknown_cofix` with the hypothesis itself). -/
def tknown (lt : C → C → Prop) (β : Bound Ordinal.{0}) : C → iProp B GF :=
  Lattice.known (A.tvalid lt β)

/-- Use: for a well-founded order, a known claim gives its total weakest precondition under its
precondition at what is known. -/
theorem tknown_total (hwf : WellFounded lt) (c : C) :
    A.tknown lt β c ⊢ A.total β (A.tknown lt β) c :=
  TConsistent.total hwf (Lattice.known_consistent (V := A.tvalid lt β)) c

/-- Introduction: a claim is known if it gives its total weakest precondition under its precondition
at every generated knowledge at which the claims below it are runnable. -/
theorem tknown_intro {P : iProp B GF}
    (h : ∀ G, A.TGenerated lt β G → A.RunsBelow lt β G c →
      P ⊢ A.total β G c) : P ⊢ A.tknown lt β c :=
  NoStepIndex.Lattice.known_intro fun G hG => tvalid_intro (h G hG)

/-- Coinduction for one claim: `P` entails `c` if it entails its total weakest precondition under
its precondition at every generated knowledge of which it entails `c` and at which the claims below
`c` are runnable. -/
theorem tknown_cofix {P : iProp B GF}
    (h : ∀ G, A.TGenerated lt β G → (P ⊢ G c) → A.RunsBelow lt β G c →
      P ⊢ A.total β G c) : P ⊢ A.tknown lt β c :=
  NoStepIndex.Lattice.known_cofix fun G hG hP => tvalid_intro (h G hG hP)

end Claims

end NoStepIndex

end
