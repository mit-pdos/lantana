module

public import NoStepIndex.Model.Formula.Theory
public import NoStepIndex.Model.Formula.Masks
public import NoStepIndex.Model.Formula.Binders
public import NoStepIndex.Examples.Model.Formula.TruthLibrary

/-! # The formula layer at small worlds

Tests of `Model/Formula/`, with no program. Instance search finds the native label and the
registry of a formula world at small signatures. The injections of a fragment compute, are
injective and separate two installations of one fragment. A toy theory installs the third party's
library of `TruthLibrary.lean` beside a fragment of pure facts: its dispatch law holds by `rfl`,
its claims nest, and its interpretation at what is known is stratified by instance search. A code
quantifies over data in `Type` at a level whose data are in any universe. -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Formula.SmallWorlds
open Iris Iris.BI ORA
open Ordinals

universe u v x

/-! ## Instances -/

/-- The signature with no slot. -/
abbrev noSlots : Signature.{x} := ⟨Empty, nofun⟩

example (S : Signature.{x}) : NativeLabel (Form S noSlots) := inferInstance

example (S : Signature.{x}) : InvIn (Over (Form S noSlots) RegF) (Form S noSlots) :=
  inferInstance

/-- A fragment whose operations hold a mask code of the rank `0` of the ordinals, in `Type 1`,
and a number, and whose positions are numbers lifted from `Type`. -/
abbrev bigFrag : Fragment.{1} :=
  ⟨ULift.{1} (MaskAt (0 : Ordinal.{0}) × Nat), fun _ _ => ULift.{1} Nat⟩

/-- An ask signature with `bigFrag` at its one slot. -/
abbrev bigAsks : Signature.{1} := ⟨Unit, fun _ => bigFrag⟩

/-- The ghost state of invariants over the formulas with no node and the asks of `bigAsks`. -/
abbrev BigGF : Type 1 → Type 1 := Over (Form noSlots bigAsks) RegF

example : NativeLabel (Form noSlots bigAsks) := inferInstance

example : InvIn BigGF (Form noSlots bigAsks) := inferInstance

example : Level noSlots bigAsks Unit BigGF (0 : Ordinal.{0}) := Level.ground nofun

/-! ## Injections -/

section Injections

/-- One operation with one child. -/
abbrev flag : Fragment.{x} := ⟨PUnit, fun _ _ => PUnit⟩

/-- A signature with the fragment `flag` at two slots. -/
abbrev twice : Signature.{x} := ⟨Bool, fun _ => flag⟩

/-- The installation of `flag` at the slot `b`, passed explicitly. -/
abbrev flagAt (b : Bool) : FragmentIn flag.{x} twice.{x} := ⟨b, rfl⟩

variable {S : Signature.{x}} {X : Type x}

example (b : Bool) (a : Args flag X (Form S twice X)) : Claim.inject (h := flagAt b) a = ⟨b, a⟩ :=
  rfl

example (b : Bool) (kids : PUnit → Form twice noSlots X) :
    Form.put (h := flagAt b) ⟨⟩ kids = .node b ⟨⟩ kids :=
  rfl

example (a a' : Args flag X (Form S twice X))
    (e : Claim.inject (h := flagAt true) a = Claim.inject (h := flagAt true) a') :
    a.kids ⟨⟩ = a'.kids ⟨⟩ :=
  congrArg (fun a => a.kids ⟨⟩) (Claim.inject_injective (h := flagAt true) e)

/-- The two installations of one fragment give distinct claims. -/
example (a : Args flag X (Form S twice X)) :
    Claim.inject (h := flagAt true) a ≠ Claim.inject (h := flagAt false) a :=
  Claim.inject_ne (h := flagAt true) (h' := flagAt false) nofun a a

end Injections

/-! ## A toy theory -/

section Toy
open Formula.TruthLibrary

/-- The claims of pure facts: a proposition, no child. -/
abbrev factFrag : Fragment.{x} := ⟨ULift.{x} Prop, fun _ _ => PEmpty⟩

/-- The slots of the toy theory. -/
inductive ToySlot where
  /-- The claims that a formula is true. -/
  | truth
  /-- The claims of pure facts. -/
  | fact

/-- The ask signature of the toy theory. -/
abbrev toyAsks : Signature.{x} := ⟨ToySlot, fun | .truth => truth | .fact => factFrag⟩

instance : FragmentIn truth.{x} toyAsks.{x} := ⟨.truth, rfl⟩

instance : FragmentIn factFrag.{x} toyAsks.{x} := ⟨.fact, rfl⟩

variable {I : Type u} [Rank I] {S : Signature.{max u v}} {B : Type v} [UCMRA B]
  {GF : Type (max u v) → Type (max u v)} [∀ X, UCMRA (GF X)] {r : I}
  (L : Level S toyAsks B GF r)

/-- A claim of a pure fact is valid when the fact holds. -/
def factValidity : Validity L factFrag where
  valid _ _ a := iprop(⌜a.op.down⌝)

/-- The toy theory: each validity at its slot. -/
def toyTheory : Theory L where
  validity
    | .truth => truthValidity L
    | .fact => factValidity L

instance : Truth (toyTheory L) := ⟨⟨rfl⟩⟩

instance : ValidityIn (toyTheory L) (factValidity L) := ⟨rfl⟩

instance : (toyTheory L).PreservesFits where
  validity_preservesFits
    | .truth => truthValidity_preservesFits L _
    | .fact => fun _ _ a => fits_pure _ a.op.down

/-- The claim of the fact `φ`. -/
abbrev factCode (φ : Prop) : Code L := Code.ask (F := factFrag) ⟨φ⟩ nofun

variable {L}

/-- The dispatch law at the slot of the claims that a formula is true, by `rfl`. -/
example (G : Claim S toyAsks (Carrier B GF r) → IProp I B GF)
    (x : Form S toyAsks (Carrier B GF r)) :
    (toyTheory L).valid G (Claim.inject (F := truth) ⟨.truth, fun _ => x⟩) = L.eval G x :=
  rfl

example (G : Claim S toyAsks (Carrier B GF r) → IProp I B GF)
    (a : Args factFrag (Carrier B GF r) (Form S toyAsks (Carrier B GF r))) :
    (toyTheory L).valid G a = iprop(⌜a.op.down⌝) :=
  rfl

/-- A true fact is known, from nothing. -/
example : ⊢ (factCode L True).pred (toyTheory L).known :=
  (toyTheory L).known_inject_intro (factValidity L) fun _ _ => pure_intro trivial

/-- The uses nest: a known claim that the claim of a fact is true gives the fact. -/
example (φ : Prop) : (truthCode (factCode L φ)).pred (toyTheory L).known ⊢ ⌜φ⌝ :=
  (truth_elim _ _).trans ((toyTheory L).known_inject_elim (factValidity L) _)

example : Stratified (L.interp (toyTheory L).known) := inferInstance

/-- Rank inference sees through the decoder of what is known. -/
example : DecBelow (L.dec (toyTheory L).known) (Rank.succ r) := inferInstance

end Toy

/-- The toy theory at the rank `0` of the ordinals: rank inference finds that the interpretation at
what is known is stratified, at concrete universes. -/
example (L : Level noSlots toyAsks Unit (Over (Form noSlots toyAsks) RegF) (0 : Ordinal.{0})) :
    Stratified (L.interp (toyTheory L).known) :=
  inferInstance

/-! ## Data in `Type` at a level of any universe -/

section Data
variable {I : Type (u + 1)} [Rank I] {S A : Signature.{u + 1}} {B : Type u} [UCMRA B]
  {GF : Type (u + 1) → Type (u + 1)} [∀ X, UCMRA (GF X)] {r : I} {Ops : TyOps.{u}}
  {L : Level.{u + 1, u} S A B GF r} [Connectives L (Ty.El (Ops := Ops))]

/-- Quantifiers over the numbers, in `Type`, at a level whose data are in `Type u`. -/
example (G : Claim S A (Carrier B GF r) → IProp I B GF) :
    (Code.forallData fun n : Nat => Code.existsData fun m : Nat =>
      Code.pure (L := L) (n < m)).pred G = iprop(∀ n : Nat, ∃ m : Nat, ⌜n < m⌝) :=
  rfl

end Data

end Formula.SmallWorlds
end NoStepIndex

end
