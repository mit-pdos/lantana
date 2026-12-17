import NoStepIndex.Model.Formula.Theory

/-! # One fragment alone

The signature of one fragment (`Signature.single`) and the theory of one validity
(`Theory.single`). In a signature with one slot a family on the claims and a family on the local
claims of its fragment are the same: the restriction along the injection (`restrictLocal`) and
the extension along its inverse (`extendLocal`) are inverse to each other. So the validity of a
theory restricts to that of its installed validity on the local claims (`Validity.onLocal`), and
what is known restricts to what that validity knows (`Theory.restrictLocal_known`, by
`Lattice.known_comp`). The calls alone (`callsTheory`) and the stored updates alone
(`Examples/Model/Formula/UpdateAssembly.lean`) are instances. See `docs/two-foundations.md` §5.

## Main statements

`Theory.restrictLocal_known` -/

noncomputable section

namespace NoStepIndex
namespace Formula
open Iris Iris.BI ORA

universe u v w x

/-! ## The signature of one fragment -/

/-- The signature whose one slot holds the fragment `F`. -/
abbrev Signature.single (F : Fragment.{x}) : Signature.{x} :=
  ⟨Unit, fun _ => F⟩

instance fragmentIn_single {F : Fragment.{x}} : FragmentIn F (Signature.single F) :=
  ⟨(), rfl⟩

/-! ## Restriction and extension at one slot -/

section OneSlot
variable {S A : Signature.{x}} {X : Type x} {F : Fragment.{x}} [h : FragmentIn F A]
  [Subsingleton A.Slot] {Y : Sort w}

/-- In a signature with one slot, the local claim of a claim: the inverse of `Claim.inject`. -/
def Claim.project (k : Claim S A X) : Args F X (Form S A X) := by
  obtain ⟨i, hi⟩ := h
  subst hi
  exact Subsingleton.elim k.1 i ▸ k.2

theorem Claim.project_inject (a : Args F X (Form S A X)) : Claim.project (Claim.inject a) = a := by
  obtain ⟨i, hi⟩ := h
  subst hi
  rfl

theorem Claim.inject_project (k : Claim S A X) :
    Claim.inject (Claim.project k : Args F X (Form S A X)) = k := by
  obtain ⟨i, hi⟩ := h
  subst hi
  obtain ⟨j, b⟩ := k
  obtain rfl := Subsingleton.elim j i
  rfl

/-- In a signature with one slot, the extension of a family on the local claims of the fragment
to the claims. -/
abbrev extendLocal (H : Args F X (Form S A X) → Y) : Claim S A X → Y :=
  fun k => H (Claim.project k)

theorem extendLocal_inject (H : Args F X (Form S A X) → Y) (a : Args F X (Form S A X)) :
    extendLocal H (Claim.inject a) = H a :=
  congrArg H (Claim.project_inject a)

theorem restrictLocal_extendLocal (H : Args F X (Form S A X) → Y) :
    restrictLocal (extendLocal H) = H :=
  funext (extendLocal_inject H)

theorem extendLocal_restrictLocal (G : Claim S A X → Y) :
    extendLocal (restrictLocal G : Args F X (Form S A X) → Y) = G :=
  funext fun k => congrArg G (Claim.inject_project k)

end OneSlot

/-! ## The theory of one validity -/

variable {I : Type u} [Rank I] {S A : Signature.{max u v}} {B : Type v} [UCMRA B]
  {GF : Type (max u v) → Type (max u v)} [∀ X, UCMRA (GF X)] {r : I} {F : Fragment.{max u v}}

open Formula.Notation

section Single
variable {L : Level S (Signature.single F) B GF r} (V : Validity L F)

/-- The theory whose one validity is `V`. -/
def Theory.single : Theory L :=
  ⟨fun _ => V⟩

instance Theory.validityIn_single : ValidityIn (Theory.single V) V :=
  ⟨rfl⟩

variable {V} in
theorem Theory.single_preservesFits (hV : V.PreservesFits Claim.inject) :
    (Theory.single V).PreservesFits :=
  ⟨fun _ => hV⟩

end Single

/-! ## What is known at the local claims -/

section OnLocal
variable {L : Level S A B GF r} [FragmentIn F A] [Subsingleton A.Slot]

/-- In a signature with one slot, the validity `V` on the local claims: at a family `H` on the
local claims, the validity of `V` at the extension of `H`. -/
def Validity.onLocal (V : Validity L F) (H : Local F → IProp I B GF) : Local F → IProp I B GF :=
  V.valid Claim.inject (extendLocal H)

variable (T : Theory L) (V : Validity L F) [ValidityIn T V]

theorem Theory.restrictLocal_valid (G : Know) :
    restrictLocal (T.valid G) = V.onLocal (restrictLocal G) :=
  funext fun a => by
    rw [Validity.onLocal, extendLocal_restrictLocal]
    exact T.valid_inject V G a

theorem Theory.generated_restrictLocal {G : Know} (hG : T.Generated G) :
    Lattice.Generated V.onLocal (restrictLocal G) :=
  Lattice.Generated.comp Claim.inject (T.restrictLocal_valid V) hG

theorem Theory.generated_extendLocal {H : Local F → IProp I B GF}
    (hH : Lattice.Generated V.onLocal H) : T.Generated (extendLocal H) :=
  Lattice.Generated.comp Claim.project (fun H' => by
    have e := congrArg extendLocal (T.restrictLocal_valid V (extendLocal H'))
    rw [restrictLocal_extendLocal, extendLocal_restrictLocal] at e
    exact e.symm) hH

/-- In a signature with one slot, what is known, restricted to the local claims, is what the
installed validity knows on the local claims. -/
theorem Theory.restrictLocal_known : restrictLocal T.known = Lattice.known V.onLocal :=
  Lattice.known_comp Claim.project_inject Claim.inject_project (T.restrictLocal_valid V)

end OnLocal

end Formula
end NoStepIndex

end
