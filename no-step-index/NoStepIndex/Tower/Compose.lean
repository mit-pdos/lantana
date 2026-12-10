import NoStepIndex.Tower.WorldOrder
import NoStepIndex.Program.Compose

/-! # Composition in the tower

The composition rules of `NoStepIndex/Program/Compose.lean` instantiated in the tower, where the
three parameters of `pwp S d J X E e Φ` are a domain built from cuts (`cut b`, the names of rank
below `b`), the decoder `dec D` of an interpretation `D` of the application labels, and an
interface.

## Interfaces that preserve fitting

A weakest precondition at the empty hypothesis over the cut at `b` fits at `b`, so it can be
stored in an invariant of rank `b`, when its interface is composable and preserves fitting at `b`
(`fits_pwp_bot`, in `NoStepIndex/Tower/Cut.lean`). `Iface.FitsAt J b` is that property, as a
class that extends `Iface.Composable`. It holds of the empty interface and of unions, and of the
interface of every call specification whose specification preserves fitting (`CallSpec.FitsAt`,
itself closed under `∅` and `∪`); other interfaces can be composable and preserve fitting (the
context store of the kernel, `Examples/Kernel/Store.lean`: `composable_storeIface`,
`fits_storeIface`). Instance
search then finds that an interface built from call specifications by `∅` and `∪` preserves
fitting, and the weakest precondition against it fits (`fits_pwp_iface`) and has a rank found by
rank inference (`HasRank.pwp_iface`).

The call specification of a family over tokens (`CallSpec.family tok C`,
`NoStepIndex/Program/Compose.lean`) preserves fitting at `b` when every token fits at `b` and
the specification of every instance preserves fitting at `b` (`CallSpec.FitsAt.family`). For
tokens of rank zero (ownership of the base, pure facts) this is an instance
(`CallSpec.FitsAt.family_of_hasRank`), so the interface of a family is found to preserve fitting
like that of a single call specification, and a weakest precondition against a static interface
built from families and unions, which mentions no run-time handle, fits.

## Monotonicity in the tower

The one monotonicity theorem (`pwp_weaken`) at the extensions of worlds of the tower
(`NoStepIndex/Tower/WorldOrder.lean`), each against any interface, to any larger interface, at
any larger mask and at any hypothesis: from a cut to a larger cut
(`pwp_weaken_cut`), from the host domain `cut r ∪ nspace r N` of an invariant of rank `r` to a
cut above `r` (`pwp_weaken_host`), and in both cases to the decoder of an interpretation that
agrees on the application labels below the smaller domain (`pwp_weaken_cut_dec`,
`pwp_weaken_host_dec`, and the equivalences `pwp_congr_dec_cut`, `pwp_congr_dec_host`).

## Host domains of two invariants

Two components of rank `r` linked simultaneously (`CallSpec.pwp_link_union`) add the names of
two invariants of rank `r` to the cut at `r`: the host domain is
`cut r ∪ (nspace r N₁ ∪ nspace r N₂)`. The names of two namespaces of rank `r` are those of one
namespace of rank `r` (`nspace_union`), so this domain is a host domain of one invariant and the
lemmas above apply to it: a cut above `r` extends it (`subWorld_host_union`,
`subWorld_host_union_dec`, so `pwp_weaken_host_union`, `pwp_weaken_host_union_dec`), and over it
the weakest precondition reads the interpretation only at the ranks up to `r`
(`pwp_congr_dec_host_union`).

## The form clients use

The level layer (`NoStepIndex/Tower/Level.lean`) states these rules with the decoder of the
development fixed (`InvGS`) and the domain a cut: the judgment `pwpAt b J X E e Φ` at a level `b`,
its monotonicity (`pwpAt_mono`), fitting (`fits_pwpAt`), linking into a level above the
library's rank (`CallSpec.pwpAt_link`, `CallSpec.pwpAt_link_union`) or at the same level
(`CallSpec.pwpAt_link_same_level`), and adequacy (`pwpAt_adequacy`). Clients use that form; the
host domains and decoders of this file are its metatheory. -/

noncomputable section

namespace NoStepIndex
open Iris Iris.BI Registry
open Iris.ProgramLogic Iris.ProgramLogic.Language

universe u

section
variable {I : Type u} [Rank I] {B : Type u} [UCMRA B] {U : Type u → Type u}

/-! ## Interfaces that preserve fitting -/

section fitsAt

variable {Expr State Obs Val : Type _} [Language Expr State Obs Val]

/-- The interface `J` is composable and preserves fitting at `b`: for a family of continuations
that fits at `b` on the configurations with a mask below `b` and a postcondition that fits at `b`,
the operations of `J` at such a configuration fit at `b`. This is the hypothesis on the interface
of `fits_pwp_bot` (composability makes the weakest precondition at the empty hypothesis the
greatest fixed point of its step). -/
class Iface.FitsAt (J : Iface (IProp I B U) (IName I) Expr Val) (b : I) : Prop
    extends Iface.Composable (State := State) (Obs := Obs) J where
  /-- The interface preserves fitting at `b`. -/
  fits : ∀ X : NSet (IName I) × Expr × (Val → IProp I B U) → IProp I B U,
    (∀ a, (NSet.Subset a.1 (cut b) ∧ ∀ v, Fits b (a.2.2 v)) → Fits b (X a)) →
      ∀ a, (NSet.Subset a.1 (cut b) ∧ ∀ v, Fits b (a.2.2 v)) → Fits b (J X a)

variable {J₁ J₂ : Iface (IProp I B U) (IName I) Expr Val} {b : I}

/-- The empty interface preserves fitting at every rank. -/
instance Iface.FitsAt.empty (b : I) :
    (∅ : Iface (IProp I B U) (IName I) Expr Val).FitsAt (State := State) (Obs := Obs) b where
  fits _ _ _ _ := fits_false b

/-- The union of two interfaces that preserve fitting at `b` preserves fitting at `b`. -/
instance Iface.FitsAt.union [h₁ : J₁.FitsAt (State := State) (Obs := Obs) b]
    [h₂ : J₂.FitsAt (State := State) (Obs := Obs) b] :
    (J₁ ∪ J₂).FitsAt (State := State) (Obs := Obs) b where
  fits X hX a ha := (h₁.fits X hX a ha).or (h₂.fits X hX a ha)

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

section family

variable {H : Type _} {tok : H → IProp I B U}

/-- The call specification of a family over tokens preserves fitting at `b` when every token
fits at `b` and the call specification of every instance preserves fitting at `b`. -/
theorem CallSpec.FitsAt.family {C : H → CallSpec (IProp I B U) (IName I) Expr Val}
    (htok : ∀ h, Fits b (tok h)) [hC : ∀ h, (C h).FitsAt b] : (CallSpec.family tok C).FitsAt b :=
  ⟨fun X hX E e Q hE hQ => Fits.exists fun h => (htok h).sep ((hC h).fits X hX E e Q hE hQ)⟩

/-- `CallSpec.FitsAt.family` for tokens of rank zero (found by rank inference), the rank of
tokens that are ownership of the base: the family preserves fitting at every rank at which every
instance does. -/
instance CallSpec.FitsAt.family_of_hasRank {C : H → CallSpec (IProp I B U) (IName I) Expr Val}
    [htok : ∀ h, HasRank (tok h) Rank.zero] [∀ h, (C h).FitsAt b] :
    (CallSpec.family tok C).FitsAt b :=
  CallSpec.FitsAt.family fun h => (htok h).fits.mono (Rank.zero_le b)

/-- Instance search for the interface of a family whose tokens are pure. -/
example {P : H → Prop} {C : H → CallSpec (IProp I B U) (IName I) Expr Val}
    [∀ h, (C h).FitsAt b] :
    (CallSpec.family (fun h => iprop(⌜P h⌝)) C).iface.FitsAt b :=
  inferInstance

end family

end fitsAt

/-! ## Weakest preconditions against interfaces that preserve fitting -/

section fitsPwp

variable {Expr State Obs Val : Type _} [Language Expr State Obs Val]
  [ProgramG (IProp I B U) State Val]
variable {D : (r : I) → U (Carrier B U r) → IProp I B U}
  {J : Iface (IProp I B U) (IName I) Expr Val} {a b r s t t' : I} {E : NSet (IName I)}
  {e : Expr} {Φ : Val → IProp I B U}

/-- A weakest precondition at the empty hypothesis over the cut at `b`, against a composable
interface that preserves fitting at `b`, with a mask below `b`, a postcondition that fits at `b`
and program parameters that fit at `b`, fits at `b`. -/
theorem fits_pwp_iface [Stratified D] [J.FitsAt b]
    (hσ : ∀ σ : State, Fits b (stateInterp (PROP := IProp I B U) σ))
    (hfork : ∀ v : Val, Fits b (forkPost (PROP := IProp I B U) v))
    (hE : NSet.Subset E (cut b)) (hΦ : ∀ v, Fits b (Φ v)) :
    Fits b (pwp (cut b) (dec D) J ⊥ E e Φ) :=
  fits_pwp_bot hσ hfork (Iface.FitsAt.fits State Obs) hE hΦ

/-- The rank of a weakest precondition at the empty hypothesis over the cut at `a`, against an
interface that preserves fitting at the rank found, as a fitting statement: the maximum of `a`,
the rank of the program parameters and the rank of the postcondition. -/
theorem HasRank.fits_pwp_iface_max [Stratified D] [ProgramRank I B U State Val s]
    [∀ v, HasRank (Φ v) r] [MaskBelow E a] [J.FitsAt (Rank.max a (Rank.max s r))] :
    Fits (Rank.max a (Rank.max s r)) (NoStepIndex.pwp (cut a) (dec D) J ⊥ E e Φ) := by
  have ha := Rank.le_max_left a (Rank.max s r)
  have hs := Rank.le_trans (Rank.le_max_left s r) (Rank.le_max_right a (Rank.max s r))
  have hr := Rank.le_trans (Rank.le_max_right s r) (Rank.le_max_right a (Rank.max s r))
  exact fits_pwp_of (fits_wsat_of (cut_mono ha)) (cut_mono ha)
    (fun σ => (ProgramRank.fits_stateInterp σ).mono hs)
    (fun v => (ProgramRank.fits_forkPost v).mono hs) (Iface.FitsAt.fits State Obs)
    (MaskBelow.mono ha) (fun v => fits_of_le hr)

/-- A weakest precondition at the empty hypothesis over the cut at `a` with a mask below `a`,
against an interface that preserves fitting at the rank found, has the rank of the maximum of
`a`, the rank of the program parameters and the rank of the postcondition. It is below
`HasRank.pwp`, which serves the empty interface. -/
instance (priority := low) HasRank.pwp_iface [Stratified D] [ProgramRank I B U State Val s]
    [∀ v, HasRank (Φ v) r] [MaskBelow E a] [e₁ : RankEq (Rank.max s r) t']
    [e₂ : RankEq (Rank.max a t') t] [J.FitsAt t] :
    HasRank (NoStepIndex.pwp (cut a) (dec D) J ⊥ E e Φ) t := by
  obtain ⟨h₁⟩ := e₁
  obtain ⟨h₂⟩ := e₂
  subst h₁ h₂
  exact ⟨fits_pwp_iface_max⟩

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
  {X : NSet (IName I) × Expr × (Val → IProp I B U) → IProp I B U} {r b b' : I}
  {N : Name → Prop} {E E' : NSet (IName I)} {e : Expr} {Φ : Val → IProp I B U}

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

/-- Over the cut at `b`, the weakest precondition depends on the interpretation only at the
application labels of the ranks below `b`. -/
theorem pwp_congr_dec_cut (hD : ∀ r, r < b → ∀ u, D r u ⊣⊢ D' r u) :
    pwp (cut b) (dec D) J ⊥ E e Φ ⊣⊢ pwp (cut b) (dec D') J ⊥ E e Φ :=
  pwp_congr_dec (decAgree_dec hD)

/-- A weakest precondition over the host domain of an invariant of rank `r` is one over any cut
above `r`, against any larger interface, at any larger mask and at any hypothesis. -/
theorem pwp_weaken_host (h : r < b) (hJ : J ≤ J') (hE : NSet.Subset E E') :
    pwp (NSet.union (cut r) (nspace r N)) d J ⊥ E e Φ ⊢ pwp (cut b) d J' X E' e Φ :=
  pwp_weaken (subWorld_host h) hJ hE

/-- `pwp_weaken_host` with the decoder of an interpretation that agrees on the application labels
of the ranks up to `r`. -/
theorem pwp_weaken_host_dec (h : r < b) (hD : ∀ s, s ≤ r → ∀ u, D s u ⊣⊢ D' s u)
    (hJ : J ≤ J') (hE : NSet.Subset E E') :
    pwp (NSet.union (cut r) (nspace r N)) (dec D) J ⊥ E e Φ ⊢ pwp (cut b) (dec D') J' X E' e Φ :=
  pwp_weaken (subWorld_host_dec h hD) hJ hE

/-- Over the host domain of an invariant of rank `r`, the weakest precondition depends on the
interpretation only at the application labels of the ranks up to `r`. -/
theorem pwp_congr_dec_host (hD : ∀ s, s ≤ r → ∀ u, D s u ⊣⊢ D' s u) :
    pwp (NSet.union (cut r) (nspace r N)) (dec D) J ⊥ E e Φ ⊣⊢
      pwp (NSet.union (cut r) (nspace r N)) (dec D') J ⊥ E e Φ :=
  pwp_congr_dec (decAgree_dec_of_subset (union_cut_nspace_subset_cut (Rank.lt_succ r))
    fun s hs => hD s (Rank.lt_succ_iff.mp hs))

end weaken

/-! ## Host domains of two invariants -/

section hostUnion

omit [Rank I] in
/-- The names of two namespaces of rank `r` are the names of one namespace of rank `r`, whose
local names are those of either. -/
theorem nspace_union (r : I) (N₁ N₂ : Name → Prop) :
    NSet.union (nspace r N₁) (nspace r N₂) = nspace r (fun i => N₁ i ∨ N₂ i) := by
  funext k
  exact propext ⟨fun h => h.elim (fun h => ⟨h.1, .inl h.2⟩) (fun h => ⟨h.1, .inr h.2⟩),
    fun h => h.2.elim (fun h' => .inl ⟨h.1, h'⟩) (fun h' => .inr ⟨h.1, h'⟩)⟩

variable {D D' : (r : I) → U (Carrier B U r) → IProp I B U} {d : Label I B U → IProp I B U}
  {r b : I} {N₁ N₂ : Name → Prop}

/-- A cut above `r`, at the same decoder, extends the host domain of two invariants of rank
`r`. -/
theorem subWorld_host_union (h : r < b) :
    SubWorld (NSet.union (cut r) (NSet.union (nspace r N₁) (nspace r N₂))) d (cut b) d := by
  rw [nspace_union]
  exact subWorld_host h

/-- A cut above `r`, at the decoder of an interpretation that agrees on the application labels
of the ranks up to `r`, extends the host domain of two invariants of rank `r`. -/
theorem subWorld_host_union_dec (h : r < b) (hD : ∀ s, s ≤ r → ∀ u, D s u ⊣⊢ D' s u) :
    SubWorld (NSet.union (cut r) (NSet.union (nspace r N₁) (nspace r N₂))) (dec D) (cut b)
      (dec D') := by
  rw [nspace_union]
  exact subWorld_host_dec h hD

variable {Expr State Obs Val : Type _} [Language Expr State Obs Val]
  [ProgramG (IProp I B U) State Val]
  {J J' : Iface (IProp I B U) (IName I) Expr Val}
  {X : NSet (IName I) × Expr × (Val → IProp I B U) → IProp I B U}
  {E E' : NSet (IName I)} {e : Expr} {Φ : Val → IProp I B U}

/-- A weakest precondition over the host domain of two invariants of rank `r` is one over any
cut above `r`, against any larger interface, at any larger mask and at any hypothesis. -/
theorem pwp_weaken_host_union (h : r < b) (hJ : J ≤ J') (hE : NSet.Subset E E') :
    pwp (NSet.union (cut r) (NSet.union (nspace r N₁) (nspace r N₂))) d J ⊥ E e Φ ⊢
      pwp (cut b) d J' X E' e Φ :=
  pwp_weaken (subWorld_host_union h) hJ hE

/-- `pwp_weaken_host_union` with the decoder of an interpretation that agrees on the application
labels of the ranks up to `r`. -/
theorem pwp_weaken_host_union_dec (h : r < b) (hD : ∀ s, s ≤ r → ∀ u, D s u ⊣⊢ D' s u)
    (hJ : J ≤ J') (hE : NSet.Subset E E') :
    pwp (NSet.union (cut r) (NSet.union (nspace r N₁) (nspace r N₂))) (dec D) J ⊥ E e Φ ⊢
      pwp (cut b) (dec D') J' X E' e Φ :=
  pwp_weaken (subWorld_host_union_dec h hD) hJ hE

/-- Over the host domain of two invariants of rank `r`, the weakest precondition depends on the
interpretation only at the application labels of the ranks up to `r`. -/
theorem pwp_congr_dec_host_union (hD : ∀ s, s ≤ r → ∀ u, D s u ⊣⊢ D' s u) :
    pwp (NSet.union (cut r) (NSet.union (nspace r N₁) (nspace r N₂))) (dec D) J ⊥ E e Φ ⊣⊢
      pwp (NSet.union (cut r) (NSet.union (nspace r N₁) (nspace r N₂))) (dec D') J ⊥ E e Φ := by
  rw [nspace_union]
  exact pwp_congr_dec_host hD

end hostUnion

end

end NoStepIndex

end
