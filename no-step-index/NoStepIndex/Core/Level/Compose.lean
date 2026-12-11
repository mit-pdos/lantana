import NoStepIndex.Core.Tower.WorldOrder
import NoStepIndex.Core.Level.WeakestPre
import NoStepIndex.Core.Program.Compose

/-! # Composition in the tower

The composition rules of `NoStepIndex/Core/Program/Compose.lean` instantiated in the tower, where
the three parameters of `pwp S d J X E e Φ` are a domain built from cuts (`cut b`, the names of rank
below `b`), the decoder `dec D` of an interpretation `D` of the application labels, and an
interface.

## Interfaces that preserve fitting

A weakest precondition at the empty hypothesis over the cut at `b` fits at `b`, so it can be
stored in an invariant of rank `b`, when its interface preserves fitting at `b`
(`Iface.FitsAt J b`, `fits_pwp_iface`, `HasRank.pwp_iface`, in
`NoStepIndex/Core/Level/WeakestPre.lean`, which also gives the empty interface and unions). Here:
the interface of every call specification whose specification preserves fitting (`CallSpec.FitsAt`,
itself closed under `∅` and `∪`) preserves fitting (`Iface.FitsAt.callSpec_iface`); other
interfaces can be composable and preserve fitting (the context store of the kernel,
`Examples/Kernel/Store.lean`:
`composable_storeIface`, `fits_storeIface`). Instance search then finds that an interface built
from call specifications by `∅` and `∪` preserves fitting, and the weakest precondition against
it has a rank found by rank inference (for families over tokens,
`NoStepIndex/Lib/Knowledge/LicenceTower.lean`).

## Monotonicity in the tower

The one monotonicity theorem (`pwp_weaken`) at the extensions of worlds of the tower
(`NoStepIndex/Core/Tower/WorldOrder.lean`), against any interface, to any larger interface, at any
larger mask and at any hypothesis: from a cut to a larger cut (`pwp_weaken_cut`), also to the
decoder of an interpretation that agrees on the application labels below the smaller cut
(`pwp_weaken_cut_dec`; the equivalence over one cut is `gwp_congr_dec` with `decAgree_dec`).
The names of two namespaces of rank `r` are those of one namespace of rank `r`
(`nspace_union`), which the linking of two libraries of rank `r` at once uses
(`CallSpec.pwpAt_link_union`).

## The form clients use

The level layer (`NoStepIndex/Core/Level/Level.lean`) states these rules with the decoder of the
development fixed (`InvGS`) and the domain a cut: the judgment `pwpAt b J X E e Φ` at a level `b`,
its monotonicity (`pwpAt_mono`), fitting (`fits_pwpAt`), linking into a level above the
library's rank (`CallSpec.pwpAt_link`, `CallSpec.pwpAt_link_union`) or at the same level
(`CallSpec.pwpAt_link_same_level`), and adequacy (`pwpAt_adequacy`). Clients use that form; the
cuts and decoders of this file are its metatheory. -/

noncomputable section

namespace NoStepIndex
open Iris Iris.BI Registry
open Iris.ProgramLogic Iris.ProgramLogic.Language

universe u v

section
variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {U : Type (max u v) → Type (max u v)}

/-! ## Interfaces that preserve fitting -/

section fitsAt

variable {Expr State Obs Val : Type _} [Language Expr State Obs Val]
variable {b : I}

/-- The call specification `C` preserves fitting at `b`: for a family that fits at `b`, a mask
below `b` and a postcondition that fits at `b`, the specification fits at `b`. This is the
hypothesis of `fits_callSpec_iface`. -/
class CallSpec.FitsAt (C : CallSpec (IProp I B U) (IName I) Expr Val) (b : I) : Prop where
  /-- The specification preserves fitting at `b`. -/
  fits : ∀ X : NSet (IName I) × Expr × (Val → IProp I B U) → IProp I B U,
    (∀ a, (NSet.Subset a.1 (cut b) ∧ ∀ v, Fits b (a.2.2 v)) → Fits b (X a)) →
      ∀ E e Q, NSet.Subset E (cut b) → (∀ v, Fits b (Q v)) → Fits b (C.spec X E e Q)

variable {C C₁ C₂ : CallSpec (IProp I B U) (IName I) Expr Val}

/-- The empty call specification preserves fitting at every rank. -/
instance CallSpec.FitsAt.empty (b : I) :
    (∅ : CallSpec (IProp I B U) (IName I) Expr Val).FitsAt b :=
  ⟨fun _ _ _ _ _ _ _ => fits_false b⟩

/-- The union of two call specifications that preserve fitting at `b` preserves fitting at
`b`. -/
instance CallSpec.FitsAt.union [h₁ : C₁.FitsAt b] [h₂ : C₂.FitsAt b] : (C₁ ∪ C₂).FitsAt b :=
  ⟨fun X hX E e Q hE hQ => (h₁.fits X hX E e Q hE hQ).or (h₂.fits X hX E e Q hE hQ)⟩

/-- The interface of a call specification that preserves fitting at `b` preserves fitting at
`b`. -/
instance Iface.FitsAt.callSpec_iface [h : C.FitsAt b] : C.iface.FitsAt b where
  fits := fits_callSpec_iface C h.fits

/-- Instance search for interfaces built from call specifications. -/
example [C₁.FitsAt b] [C₂.FitsAt b] :
    (C₁ ∪ C₂).iface.FitsAt b ∧ (C₁.iface ∪ (∅ ∪ C₂.iface)).FitsAt b :=
  ⟨inferInstance, inferInstance⟩

end fitsAt

/-! ## Weakest preconditions against interfaces that preserve fitting -/

section fitsPwp

variable {Expr State Obs Val : Type _} [Language Expr State Obs Val]
  [ProgramG (IProp I B U) State Val]
variable {D : (r : I) → U (Carrier B U r) → IProp I B U}
  {J : Iface (IProp I B U) (IName I) Expr Val} {a b r s t t' : I} {E : NSet (IName I)}
  {e : Expr} {Φ : Val → IProp I B U}

/-- Rank inference for a weakest precondition against the interface of a union of call
specifications that preserve fitting at every rank. -/
example [Stratified D] [ProgramRank I B U State Val s] [∀ v, HasRank (Φ v) r]
    {C₁ C₂ : CallSpec (IProp I B U) (IName I) Expr Val} [∀ b, C₁.FitsAt b] [∀ b, C₂.FitsAt b] :
    HasRank (pwp (cut a) (dec D) (C₁ ∪ C₂).iface ⊥ (cut a) e Φ) (Rank.max a (Rank.max s r)) ∧
      HasRank (pwp (cut a) (dec D) ∅ ⊥ NSet.empty e Φ) (Rank.max a (Rank.max s r)) :=
  ⟨inferInstance, inferInstance⟩

end fitsPwp

/-! ## Monotonicity in the tower -/

section weaken

variable {Expr State Obs Val : Type _} [Language Expr State Obs Val]
  [ProgramG (IProp I B U) State Val]
variable {D D' : (r : I) → U (Carrier B U r) → IProp I B U} {d : Label I B U → IProp I B U}
  {J J' : Iface (IProp I B U) (IName I) Expr Val}
  {X : NSet (IName I) × Expr × (Val → IProp I B U) → IProp I B U} {b b' : I}
  {E E' : NSet (IName I)} {e : Expr} {Φ : Val → IProp I B U}

/-- A weakest precondition over a cut is one over any larger cut, against any larger interface,
at any larger mask and at any hypothesis. -/
theorem pwp_weaken_cut (h : b ≤ b') (hJ : J ≤ J') (hE : NSet.Subset E E') :
    pwp (cut b) d J ⊥ E e Φ ⊢ pwp (cut b') d J' X E' e Φ :=
  pwp_weaken (subWorld_cut h) hJ hE

/-- `pwp_weaken_cut` with the decoder of an interpretation that agrees on the application labels
of the ranks below the smaller cut. -/
theorem pwp_weaken_cut_dec (h : b ≤ b') (hD : ∀ r, r < b → ∀ u, D r u ⊣⊢ D' r u)
    (hJ : J ≤ J') (hE : NSet.Subset E E') :
    pwp (cut b) (dec D) J ⊥ E e Φ ⊢ pwp (cut b') (dec D') J' X E' e Φ :=
  pwp_weaken (subWorld_cut_dec h hD) hJ hE

end weaken

/-! ## Namespaces of one rank -/

section nspace

omit [Rank I] in
/-- The names of two namespaces of rank `r` are the names of one namespace of rank `r`, whose
local names are those of either. -/
theorem nspace_union (r : I) (N₁ N₂ : Name → Prop) :
    NSet.union (nspace r N₁) (nspace r N₂) = nspace r (fun i => N₁ i ∨ N₂ i) := by
  funext k
  exact propext ⟨fun h => h.elim (fun h => ⟨h.1, .inl h.2⟩) (fun h => ⟨h.1, .inr h.2⟩),
    fun h => h.2.elim (fun h' => .inl ⟨h.1, h'⟩) (fun h' => .inr ⟨h.1, h'⟩)⟩

end nspace

end

end NoStepIndex

end
