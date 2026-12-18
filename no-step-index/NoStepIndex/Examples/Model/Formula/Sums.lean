module

public import NoStepIndex.Model.Formula.Binders
public import NoStepIndex.Model.Formula.Invariants
public import NoStepIndex.Model.Formula.Above

/-! # Levels and theories from sums of signatures

Tests of `Model/Formula/Sum.lean`, with no program. Two small libraries are written once, at
every signature and level that contains their fragments: a node that guards a formula by a pure
fact (`guard`), and the claims that a fact holds and that it does not (`facts`, `refutations`).
A world puts them beside the handles and the connectives of the model, at the rank `0` of the
ordinals: its signatures are sums of signatures of one fragment, with no slot type, no
`FragmentIn` instance and no proof of fitting of its own. Instance search finds every membership,
every installed algebra and validity, the handles, the fitting of the theory, the stratification
of its interpretation at what is known, and the algebras of the level above what it knows; the
connectives take one line. The
reduction and dispatch laws hold by `rfl`, and a lemma of the libraries, proved at every level and
theory that installs them (`guard_fact`), applies. The same world is built again from its
signatures alone, from the algebras and validities that the libraries declare. A fragment in both
parts of a sum is found in the right one, so each library has an operation type of its own. -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Formula.Sums
open Iris Iris.BI ORA
open Ordinals

universe u v x

/-! ## Two libraries -/

/-- The operation of a guard: its fact. -/
structure GuardOp : Type x where
  /-- The fact. -/
  fact : Prop

/-- The operation of the claim of a fact. -/
structure FactOp : Type x where
  /-- The fact. -/
  fact : Prop

/-- The operation of the claim of a refuted fact. -/
structure RefutationOp : Type x where
  /-- The fact. -/
  fact : Prop

/-- The node of a guard: a fact, with one child. -/
abbrev guard : Fragment.{x} := ⟨GuardOp, fun _ _ => PUnit⟩

/-- The claims of facts: a fact, no child. -/
abbrev facts : Fragment.{x} := ⟨FactOp, fun _ _ => PEmpty⟩

/-- The claims of refuted facts: a fact, no child. -/
abbrev refutations : Fragment.{x} := ⟨RefutationOp, fun _ _ => PEmpty⟩

section Libraries
variable {I : Type u} [Rank I] {S A : Signature.{max u v}} {B : Type v} [UCMRA B]
  {GF : Type (max u v) → Type (max u v)} [∀ X, UCMRA (GF X)] {r : I}

/-- The algebra of a guard: the meaning of the child under the fact. -/
def guardAlgebra : Algebra S A B GF r guard.{max u v} where
  eval o _ vs := iprop(⌜o.fact⌝ → vs ⟨⟩)
  fits o _ _ h := (fits_pure _ o.fact).imp (h ⟨⟩)

/-- The validity of the claims of facts: a claim is valid when its fact holds. -/
def factsValidity (L : Level S A B GF r) : Validity L facts.{max u v} where
  valid _ _ a := iprop(⌜a.op.fact⌝)

/-- The validity of the claims of refuted facts: a claim is valid when its fact does not hold. -/
def refutationsValidity (L : Level S A B GF r) : Validity L refutations.{max u v} where
  valid _ _ a := iprop(⌜¬a.op.fact⌝)

/-! ### What the libraries declare -/

/-- The library of the guards declares their algebra. -/
instance guard_algebraFor : AlgebraFor guard.{max u v} S A B GF r guardAlgebra :=
  ⟨⟩

/-- The library of the facts declares their validity. -/
instance facts_validityFor (L : Level S A B GF r) : ValidityFor facts L (factsValidity L) :=
  ⟨⟩

/-- The library of the refutations declares their validity. -/
instance refutations_validityFor (L : Level S A B GF r) :
    ValidityFor refutations L (refutationsValidity L) :=
  ⟨⟩

/-- A claim of a fact is valid at a pure proposition, which fits at every rank. -/
instance factsValidity_preservesFitsAll (L : Level S A B GF r) :
    (factsValidity L).PreservesFitsAll :=
  ⟨fun _ _ _ a => fits_pure _ a.op.fact⟩

/-- So is a claim of a refuted fact. -/
instance refutationsValidity_preservesFitsAll (L : Level S A B GF r) :
    (refutationsValidity L).PreservesFitsAll :=
  ⟨fun _ _ _ a => fits_pure _ (¬a.op.fact)⟩

/-! ### Codes and a lemma at every level and theory -/

variable (L : Level S A B GF r)

/-- The code of a guard by the fact `φ` over the code `p`. -/
abbrev guardCode [FragmentIn guard.{max u v} S] [AlgebraIn L guardAlgebra] (φ : Prop)
    (p : Code L) : Code L :=
  Code.node guardAlgebra ⟨φ⟩ fun _ => p

/-- The code of the claim of the fact `φ`. -/
abbrev factCode [FragmentIn facts.{max u v} A] (φ : Prop) : Code L :=
  Code.ask (F := facts) ⟨φ⟩ nofun

variable {L}

/-- A known fact opens its guard, at what is known. -/
theorem guard_fact [FragmentIn guard.{max u v} S] [AlgebraIn L guardAlgebra]
    [FragmentIn facts.{max u v} A] (T : Theory L) [ValidityIn T (factsValidity L)] (φ : Prop)
    (p : Code L) :
    (factCode L φ).pred T.known ∗ (guardCode L φ p).pred T.known ⊢ p.pred T.known :=
  (sep_mono_left (T.known_inject_elim (factsValidity L) _)).trans <|
    pure_elim φ sep_elim_left fun h => sep_elim_right.trans <|
      (and_intro (pure_intro h) .rfl).trans imp_elim_right

end Libraries

/-! ## A world of sums -/

/-- The type codes of the connectives, with no added type constructor. -/
abbrev El : Type 1 → Ty TyOps.none.{0} → Type 1 := Ty.El

/-- The nodes: the handles, the connectives and the guards. -/
abbrev nodes : Signature.{1} :=
  Signature.single handles ⊕ₛ Signature.single (connectives El) ⊕ₛ Signature.single guard

/-- The asks: the facts and the refutations. -/
abbrev asks : Signature.{1} := Signature.single facts ⊕ₛ Signature.single refutations

/-- The ghost state of the invariants whose labels are the formulas over `nodes` and `asks`. -/
abbrev GF : Type 1 → Type 1 := Over (Form nodes asks) RegF

/-- The algebras of the nodes at the rank `r`: the sum of the algebras of the parts. -/
abbrev algebras (r : Ordinal.{0}) : Algebras nodes asks Unit GF r nodes :=
  (Algebras.single handlesAlgebra).sum
    ((Algebras.single (connectivesAlgebra El)).sum (.single guardAlgebra))

/-- The level of the rank `0`. -/
abbrev level : Level nodes asks Unit GF (0 : Ordinal.{0}) :=
  Level.ground (algebras 0)

/-- The theory: the sum of the validities of the parts. -/
abbrev theory : Theory level :=
  ((Validities.single (factsValidity level)).sum (.single (refutationsValidity level))).theory

/-! ### What instance search finds -/

/-- Each fragment at its slot. -/
example : (inferInstance : FragmentIn handles nodes).slot = .inl () := rfl
example : (inferInstance : FragmentIn (connectives El) nodes).slot = .inr (.inl ()) := rfl
example : (inferInstance : FragmentIn guard nodes).slot = .inr (.inr ()) := rfl
example : (inferInstance : FragmentIn refutations asks).slot = .inr () := rfl

/-- The algebras at the level, and the handles from the membership of their algebra. -/
example : AlgebraIn level handlesAlgebra := inferInstance
example : AlgebraIn level (connectivesAlgebra El) := inferInstance
example : AlgebraIn level guardAlgebra := inferInstance
example : Handles level := inferInstance

/-- The connectives take one line: their type codes are an `outParam`. -/
instance : Connectives level El := ⟨inferInstance⟩

/-- The validities in the theory, its fitting, and the stratification at what is known. -/
example : ValidityIn theory (factsValidity level) := inferInstance
example : ValidityIn theory (refutationsValidity level) := inferInstance
example : theory.PreservesFits := inferInstance
example : Stratified (level.interp theory.known) := inferInstance
example : DecBelow (level.dec theory.known) (Rank.succ 0) := inferInstance

/-- The level of the rank `1` above what the theory knows, from the algebras of that rank,
installs them too. -/
example : AlgebraIn (theory.above (algebras 1)) guardAlgebra := inferInstance
example : Handles (theory.above (algebras 1)) := inferInstance

/-! ### The laws by `rfl`, and the lemma of the libraries -/

section Laws
variable (G : Claim nodes asks (Carrier Unit GF (0 : Ordinal.{0})) → IProp Ordinal.{0} Unit GF)
  (φ : Prop)

/-- The reduction law of a guard. -/
example (x : Form nodes asks (Carrier Unit GF (0 : Ordinal.{0}))) :
    level.eval G (Form.put (F := guard) ⟨φ⟩ fun _ => x) = iprop(⌜φ⌝ → level.eval G x) :=
  rfl

/-- The dispatch laws of the two slots of the asks. -/
example : theory.valid G (Claim.inject (F := facts) ⟨⟨φ⟩, nofun⟩) = iprop(⌜φ⌝) :=
  rfl

example : theory.valid G (Claim.inject (F := refutations) ⟨⟨φ⟩, nofun⟩) = iprop(⌜¬φ⌝) :=
  rfl

/-- A true fact is known, from nothing, by the rule of an installed validity. -/
example : ⊢ (factCode level True).pred theory.known :=
  theory.known_inject_intro (factsValidity level) fun _ _ => pure_intro trivial

/-- The lemma of the libraries at this world, over the code of the handle of a code. -/
example (p : Code level) (N : NSet Name) :
    (factCode level φ).pred theory.known ∗ (guardCode level φ (p.inv N)).pred theory.known ⊢
      p.handle N :=
  guard_fact theory φ (p.inv N)

end Laws

/-! ## The same world from its signatures alone -/

/-- The level of the algebras that the libraries declare. -/
abbrev declaredLevel : Level nodes asks Unit GF (0 : Ordinal.{0}) :=
  Level.declared nodes asks Unit GF 0

/-- The theory of the validities that the libraries declare. -/
abbrev declaredTheory : Theory declaredLevel := Theory.declared declaredLevel

/-- The level is the one of the world, written with its algebras. -/
example : declaredLevel = level := rfl

example : AlgebraIn declaredLevel guardAlgebra := inferInstance
example : Handles declaredLevel := inferInstance
instance : Connectives declaredLevel El := ⟨inferInstance⟩
example : ValidityIn declaredTheory (refutationsValidity declaredLevel) := inferInstance
example : declaredTheory.PreservesFits := inferInstance
example : Stratified (declaredLevel.interp declaredTheory.known) := inferInstance

/-! ## One part, no part, and a fragment in both parts -/

/-- The theory of one validity is the theory of the family of one fragment: instance search finds
that it installs the validity and preserves fitting. -/
example (L : Level nodes (Signature.single facts) Unit GF (0 : Ordinal.{0})) :
    ValidityIn (Validities.single (factsValidity L)).theory (factsValidity L) :=
  inferInstance

example (L : Level nodes (Signature.single facts) Unit GF (0 : Ordinal.{0})) :
    (Validities.single (factsValidity L)).theory.PreservesFits :=
  inferInstance

/-- A part with no fragment adds none, and a theory of no ask preserves fitting. -/
example : AlgebrasFor (Signature.none ⊕ₛ Signature.single guard) nodes asks Unit GF
    (0 : Ordinal.{0}) (Algebras.none.sum (.single guardAlgebra)) :=
  inferInstance

example (L : Level nodes Signature.none Unit GF (0 : Ordinal.{0})) :
    (Theory.declared L).PreservesFits :=
  inferInstance

/-- One operation with one child. -/
abbrev flag : Fragment.{x} := ⟨PUnit, fun _ _ => PUnit⟩

/-- A fragment in both parts of a sum is found in the right one. -/
example :
    (inferInstance : FragmentIn flag (Signature.single flag ⊕ₛ Signature.single flag)).slot =
      .inr () :=
  rfl

end Formula.Sums
end NoStepIndex

end
