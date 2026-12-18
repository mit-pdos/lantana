module

public import NoStepIndex.Model.Ghost.Base
public import NoStepIndex.Model.Ghost.In

/-! # Ghost state with names

Ownership under a name, `ownNamed c γ a` (`Model/Logic/Own.lean`), at a rank and in the base:
`own r γ a` owns `a` under the name `γ` in the component `GNamed F` of the ghost state of rank
`r`, and `ownBaseNamed γ a` in the component `GenMap A` of the base, where it fits at every
rank. Both are ownership under a name in a component, so the laws of `ownNamed` are theirs:
allocation at a fresh name that satisfies an infinite predicate (`ownNamed_alloc_strong`) or is
outside a list (`ownNamed_alloc_cofinite`), updates (`ownNamed_update`, `ownNamed_updateP`), and
big operations (`ownNamed_bigOpM`, `bigSepM_ownNamed`); the ghost-state libraries of `Lib/` apply
them to `ownBaseNamed`. -/

@[expose] public noncomputable section

namespace NoStepIndex
open Iris Iris.BI ORA Pred

universe w u v

/-! ## Names at a rank -/

/-- Ghost state with names: finite maps from names to elements of `F`. -/
abbrev GNamed (F : Type w → Type w) (X : Type w) : Type w := GenMap (F X)

section GNamed
variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)] {F : Type (max u v) → Type (max u v)} [∀ X, CMRA (F X)]
  [GhostIn (GNamed F) GF]

/-- Ownership of the element `a` of `F` under the ghost name `γ`, at rank `r`. -/
abbrev own (r : I) (γ : GName) (a : F (Carrier B GF r)) : IProp I B GF :=
  ownIn (F := GNamed F) r (GenMap.singleton γ a)

variable {r s t : I} {γ : GName} {a : F (Carrier B GF r)}

theorem fits_own (hs : s < r) (γ : GName) (a : F (Carrier B GF s)) :
    Fits r (own s γ a : IProp I B GF) :=
  fits_ownIn hs _

theorem not_fits_own (ha : ✓ a) : ¬Fits r (own r γ a : IProp I B GF) :=
  not_fits_ownIn (F := GNamed F) (GenMap.singleton_valid_iff.2 ha)
    (GenMap.not_singleton_ord_unit γ a)

instance HasRank.own (s : I) (γ : GName) (a : F (Carrier B GF s))
    [e : RankEq (Rank.succ s) t] : HasRank (own s γ a : IProp I B GF) t :=
  HasRank.ownIn (F := GNamed F) s _

end GNamed

/-! ## Names in the base -/

section BaseNamed
variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)] {A : Type w} [CMRA A] [Component (GenMap A) B]

/-- Ownership of the element `a` of `A` under the ghost name `γ`, in the base. -/
abbrev ownBaseNamed (γ : GName) (a : A) : IProp I B GF :=
  ownBaseIn (A := GenMap A) (GenMap.singleton γ a)

theorem fits_ownBaseNamed (r : I) (γ : GName) (a : A) :
    Fits r (ownBaseNamed γ a : IProp I B GF) :=
  fits_ownBaseIn (A := GenMap A) r _

instance HasRank.ownBaseNamed (γ : GName) (a : A) :
    HasRank (ownBaseNamed γ a : IProp I B GF) Rank.zero :=
  HasRank.ownBaseIn (A := GenMap A) _

end BaseNamed

end NoStepIndex

end
