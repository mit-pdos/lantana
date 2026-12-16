import NoStepIndex.ProgramLogic.Formula.Calls

/-! # The calls alone: the family of claims of the call claims

In an assembly whose ask signature has one slot, holding the calls, a knowledge on the keys and a
family on the local call claims are the same: the restriction along the injection
(`restrictLocal`) and the extension along its inverse (`extendLocal`) are inverse to each other.
The local call claims then carry a family of claims of `ProgramLogic/Knowledge/Claims.lean`
(`callsView`) whose decoder and postconditions are read at the extension of its knowledge. The
two maps carry the validity of the theory to that of the family and back, so they carry the
global knowledges, and what the family knows is the restriction of what the theory knows. The
family is a view of the theory, with no formula, reading or weakest precondition of its own: a
library over a family of claims runs on it, and what the library proves at what the family knows
holds at what the theory knows (`Theory.extendLocal_known`). See `docs/two-foundations.md` §5.

## Main statements

`Theory.restrictLocal_valid`, `Theory.global_restrictLocal`, `Theory.global_extendLocal`,
`Theory.restrictLocal_known`, `Theory.extendLocal_known` -/

noncomputable section

namespace NoStepIndex
namespace Formula
open Iris Iris.BI ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language

universe u v l x w

/-! ## Restriction and extension -/

section Restrict
variable {S A : Signature.{x}} {X : Type x} {F : Fragment.{x}} [FragmentIn F A] {Y : Sort w}

/-- The restriction of a family on the claims to the local claims of a fragment in `A`. -/
abbrev restrictLocal (G : Claim S A X → Y) : Args F X (Form S A X) → Y :=
  fun a => G (Claim.inject a)

end Restrict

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

/-! ## Families along a map of claims -/

section Transport
variable {L : Type _} [Lattice.CompleteLattice L] {C C' : Type _}

private theorem sInf_comp (ι : C' → C) (s : (C → L) → Prop) :
    (fun c => Lattice.sInf s (ι c)) =
      Lattice.sInf fun H => ∃ G, s G ∧ (fun c => G (ι c)) = H := by
  refine Lattice.le_antisymm (Lattice.le_sInf ?_) fun c => Lattice.le_sInf ?_
  · rintro _ ⟨G, hG, rfl⟩ c
    exact Lattice.sInf_le hG (ι c)
  · rintro _ ⟨G, hG, rfl⟩
    exact Lattice.sInf_le (s := fun H => ∃ G, s G ∧ (fun c => G (ι c)) = H) ⟨G, hG, rfl⟩ c

/-- Generation along a map of claims: the precomposition of a generated family is generated, when
the precomposition commutes with the validities. -/
private theorem generated_comp {V : (C → L) → C → L} {W : (C' → L) → C' → L} (ι : C' → C)
    (hV : ∀ G, (fun c => V G (ι c)) = W fun c => G (ι c)) {G : C → L}
    (hG : Lattice.Generated V G) : Lattice.Generated W fun c => G (ι c) := by
  induction hG with
  | apply _ ih => rw [hV]; exact .apply ih
  | sInf _ ih =>
    rw [sInf_comp]
    exact .sInf fun _ ⟨G, hG, e⟩ => e ▸ ih G hG

end Transport

/-! ## The view -/

section View
variable {I : Type u} [Rank I] {M : Type (max u v)} {Expr Val : Type l}
  {S A : Signature.{max u v l}}
  {B : Type (max v l)} [UCMRA B] {GF : Type (max u v l) → Type (max u v l)}
  [∀ X, UCMRA (GF X)] {r : I}

open Formula.Notation

section Family
variable (L : Level S A B GF r) (masks : MaskMap r M) [FragmentIn (calls M Expr Val) A]
  [Subsingleton A.Slot]

/-- The call claims of an assembly whose asks are the calls alone, as a family of claims over the
local call claims: the decoder and the postconditions at the extension of its knowledge, the
masks and the expressions of `callsClaims`. Reducible, as `callsClaims`. -/
abbrev callsView : Claims (IProp I B GF) (IName I) (Label I B GF (Form S A)) Expr Val
    (Local (calls M Expr Val)) where
  dec H := L.dec (extendLocal H)
  mask a := masks.read (callMask a)
  expr a := callExpr a
  post H a w := L.eval (extendLocal H) (callPost a w)

theorem callsView_dec (H : Local (calls M Expr Val) → IProp I B GF) :
    (callsView (Expr := Expr) (Val := Val) L masks).dec H = L.dec (extendLocal H) :=
  rfl

variable {State Obs : Type _} [Language Expr State Obs Val] [ProgramG (IProp I B GF) State Val]
  [InvIn GF (Form S A)]

/-- The validity of the view at `H` is the validity of the call claims frozen at the extension of
`H`, with `H` as their knowledge. -/
theorem callsView_valid (J : CallSpec (IProp I B GF) (IName I) Expr Val)
    (H : Local (calls M Expr Val) → IProp I B GF) (a : Local (calls M Expr Val)) :
    (callsView L masks).valid L.domain J H a =
      (callsClaims L masks (extendLocal H)).valid L.domain J H a :=
  rfl

end Family

/-! ## The view of a theory -/

section Installed
variable {State Obs : Type _} [Language Expr State Obs Val] [ProgramG (IProp I B GF) State Val]
  [InvIn GF (Form S A)] [Subsingleton A.Slot] {L : Level S A B GF r} (masks : MaskMap r M)
  (T : Theory L) (J : CallSpec (IProp I B GF) (IName I) Expr Val) [Calls T masks J]

/-- The restriction of the validity of the theory at `G` is the validity of the view at the
restriction of `G`. -/
theorem Theory.restrictLocal_valid (G : Know) :
    restrictLocal (T.valid G) = (callsView L masks).valid L.domain J (restrictLocal G) :=
  funext fun a => by
    show T.valid G (Claim.inject a) = _
    rw [T.valid_call masks J, callsView_valid, extendLocal_restrictLocal]

theorem Theory.extendLocal_valid (H : Local (calls M Expr Val) → IProp I B GF) :
    extendLocal ((callsView L masks).valid L.domain J H) = T.valid (extendLocal H) := by
  have e := congrArg extendLocal (T.restrictLocal_valid masks J (extendLocal H))
  rw [restrictLocal_extendLocal, extendLocal_restrictLocal] at e
  exact e.symm

/-- The restriction of a global knowledge of the theory is a global knowledge of the view. -/
theorem Theory.global_restrictLocal {G : Know} (hG : T.Global G) :
    (callsView L masks).Global L.domain J (restrictLocal G) :=
  generated_comp Claim.inject (T.restrictLocal_valid masks J) hG

/-- The extension of a global knowledge of the view is a global knowledge of the theory. -/
theorem Theory.global_extendLocal {H : Local (calls M Expr Val) → IProp I B GF}
    (hH : (callsView L masks).Global L.domain J H) : T.Global (extendLocal H) :=
  generated_comp Claim.project (T.extendLocal_valid masks J) hH

/-- What the view knows is the restriction of what the theory knows. -/
theorem Theory.restrictLocal_known :
    restrictLocal T.known = (callsView L masks).known L.domain J :=
  Lattice.le_antisymm
    (Lattice.le_trans
      (fun a => (T.global_extendLocal masks J Claims.global_known).known_le (Claim.inject a))
      (Lattice.le_of_eq (restrictLocal_extendLocal _)))
    (Lattice.Generated.known_le (T.global_restrictLocal masks J T.global_known))

/-- The extension of what the view knows is what the theory knows. -/
theorem Theory.extendLocal_known :
    extendLocal ((callsView L masks).known L.domain J) = T.known := by
  rw [← T.restrictLocal_known masks J, extendLocal_restrictLocal]

end Installed

end View

end Formula
end NoStepIndex

end
