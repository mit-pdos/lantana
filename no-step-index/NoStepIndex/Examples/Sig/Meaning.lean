module

public import NoStepIndex.HeapLang.Sig.Triple
public import NoStepIndex.HeapLang.Tactics

/-! # What a code means, pinned

Each instance of the meaning of a code (`Code.Means`, `Model/Formula/Meaning.lean`) at a variable
signature, by an example that states the proposition it shows: an instance that fell back to the
default would show the code's predicate, and the example would fail. The binders' instances solve
the meaning of the body as a function of the bound variable.

The coercion of a proposition to a code (`Code.coeDep_ofProp`) takes a proposition whose rank
the bound of the signature contains; its refusals are pinned by their messages: a handle, whose
rank is above the signature's, a proposition of no known rank, and a proposition whose type is
not yet that of the signature.

## Main statements
None: the file is a test. -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Examples.Interface.Meaning
open Iris Iris.BI Iris.ProofMode
open Iris.ProgramLogic Iris.ProgramLogic.Language
open Iris.HeapLang (Loc Exp Val State)
open HeapLangNotation
open Formula
open scoped Sig

variable {S : Sig} (l : Loc) (N : Namespace) (c : S.Claim) (φ : Prop)
  {p q : S.Code} {P Q : S.Know → S.iProp}

/-! ## The instances, at the propositions they show -/

/-- The default: a code with no other instance means its predicate. -/
example (x : S.level.Fm) : (Code.ofForm x).Means (Code.ofForm x).pred := inferInstance

/-- A proposition, as a code, means itself. -/
example : (↑(l ↦ hl_val(#0)) : S.Code).Means fun _ => iprop(l ↦ hl_val(#0)) := inferInstance

/-- The code of a claim means what the knowledge holds of it. -/
example : (known(c) : S.Code).Means fun G => G c := inferInstance

/-- The code of the invariant of a code means its handle. -/
example : (inv N p : S.Code).Means fun _ => (inv N p : S.iProp) := inferInstance

/-- A pure proposition. -/
example : (Code.pure φ : S.Code).Means fun _ => iprop(⌜φ⌝) := inferInstance

/-- The separating conjunction. -/
example [p.Means P] [q.Means Q] : (p.sep q).Means fun G => iprop(P G ∗ Q G) := inferInstance

/-- The magic wand. -/
example [p.Means P] [q.Means Q] : (p.wand q).Means fun G => iprop(P G -∗ Q G) := inferInstance

/-- The disjunction. -/
example [p.Means P] [q.Means Q] : (p.or q).Means fun G => iprop(P G ∨ Q G) := inferInstance

/-- The intuitionistic modality. -/
example [p.Means P] : p.box.Means fun G => iprop(□ P G) := inferInstance

/-- A native code, of a proposition that fits at the rank of the signature, means it. -/
example (x : Carrier S.Base S.GF S.rank) :
    (Code.native (L := S.level) (lift S.rank x) (fits_lift S.rank x)).Means
      fun _ => lift S.rank x := inferInstance

/-- The universal quantifier over the carrier: the body means a family of propositions. -/
example : (Code.forall (L := S.level) .carrier fun x =>
      Code.native (lift S.rank x) (fits_lift S.rank x)).Means
    fun _ => iprop(∀ x, lift S.rank x) := inferInstance

/-- The existential quantifier over the carrier. -/
example : (Code.exists (L := S.level) .carrier fun x =>
      Code.native (lift S.rank x) (fits_lift S.rank x)).Means
    fun _ => iprop(∃ x, lift S.rank x) := inferInstance

/-- The finite separating conjunction, over a list of locations. -/
example (ls : List Loc) :
    (Code.bigSepL (fun l => (↑(l ↦ hl_val(#0)) : S.Code)) ls).Means
      fun _ => iprop([∗list] l ∈ ls, l ↦ hl_val(#0)) := inferInstance

/-- The existential quantifier over a type of data. -/
example : (Code.existsData.{0} fun n : Int => (↑(l ↦ hl_val(#n)) : S.Code)).Means
    fun _ => iprop(∃ n : Int, l ↦ hl_val(#n)) := inferInstance

/-- The universal quantifier over a type of data. -/
example : (Code.forallData.{0} fun n : Int => (known(S.callClaim ⊤ hl(#n) fun v =>
      ↑iprop(⌜v = hl_val(#n)⌝)) : S.Code)).Means
    fun G => iprop(∀ n : Int, G (S.callClaim ⊤ hl(#n) fun v => ↑iprop(⌜v = hl_val(#n)⌝))) :=
  inferInstance

/-- A body built from them, with a binder: the cell holds a number and the claim of it. -/
example : (Code.existsData.{0} fun n : Int =>
      Code.sep ↑(l ↦ hl_val(#n)) (Code.box known(S.callClaim ⊤ hl(#n) fun v =>
        ↑iprop(⌜v = hl_val(#n)⌝)))).Means
    fun G => iprop(∃ n : Int, l ↦ hl_val(#n) ∗
      □ G (S.callClaim ⊤ hl(#n) fun v => ↑iprop(⌜v = hl_val(#n)⌝))) :=
  inferInstance

/-! ## The refusals of the coercion -/

-- A handle has the rank above the signature's, which its bound does not contain.
/--
error: failed to synthesize instance of type class
  RankIn (Rank.succ S.rank) S.bound

Hint: Type class instance resolution failures can be inspected with the `set_option
trace.Meta.synthInstance true` command.
-/
#guard_msgs (whitespace := lax) in
example (p : S.Code) : S.Code := ↑(inv N p : S.iProp)

-- A proposition of no known rank.
/--
error: failed to synthesize instance of type class
  HasRank P ?m.11

Hint: Type class instance resolution failures can be inspected with the `set_option
trace.Meta.synthInstance true` command.
-/
#guard_msgs (whitespace := lax) in
example (P : S.iProp) : S.Code := ↑P

-- A proposition whose type is not yet the signature's: the coercion is not tried, and the
-- proposition is given its type first, `(iprop(…) : S.iProp)`.
/--
error: Type mismatch
  l ↦ hl_val(#0)
has type
  iProp ?m.1 ?m.3
but is expected to have type
  S.Code
-/
#guard_msgs in
example : S.Code := iprop(l ↦ hl_val(#0))

/-- With its type given, it is coerced. -/
example : S.Code := (iprop(l ↦ hl_val(#0)) : S.iProp)

end Examples.Interface.Meaning
end NoStepIndex

end
