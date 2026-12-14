import NoStepIndex.Model.Ghost.Base
import NoStepIndex.Model.Ghost.In

/-! # Ghost state with names

Ownership under a name is `ownNamed c γ a` in a component `c` of finite maps from ghost names to
elements of an algebra (`Model/Logic/Own.lean`), with its laws (`ownNamed_op`, `ownNamed_valid`,
`ownNamed_update`, `ownNamed_alloc`). The tower has it at a rank and in the base.

* At a rank: `GNamed F` is the constructor of finite maps from names to `F`, a component of the
  ghost state (`Model/Ghost/In.lean`). `own r γ a` owns the element `a` of `F` under the name
  `γ`, at rank `r`.
* In the base: `BNamed A` is the algebra of finite maps from names to `A`, a component of the
  base (`Model/Ghost/Base.lean`). `ownBaseNamed γ a` owns `a` under the name `γ`, and it fits at
  every rank. -/

noncomputable section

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

/-- Named ghost state of rank `s` fits at every rank above `s`. -/
theorem fits_own (hs : s < r) (γ : GName) (a : F (Carrier B GF s)) :
    Fits r (own s γ a : IProp I B GF) :=
  fits_ownIn hs _

/-- Named ghost state of rank `r` does not fit at `r`. -/
theorem not_fits_own (ha : ✓ a) : ¬Fits r (own r γ a : IProp I B GF) :=
  not_fits_ownIn (F := GNamed F) (GenMap.singleton_valid_iff.2 ha)
    (GenMap.not_singleton_ord_unit γ a)

/-- Named ghost state of rank `s` is observed first at its successor. -/
instance HasRank.own (s : I) (γ : GName) (a : F (Carrier B GF s))
    [e : RankEq (Rank.succ s) t] : HasRank (own s γ a : IProp I B GF) t :=
  HasRank.ownIn (F := GNamed F) s _

end GNamed

/-! ## Names in the base -/

/-- First-order ghost state with names: finite maps from names to elements of `A`. -/
abbrev BNamed (A : Type w) : Type w := GenMap A

section BNamed
variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)] {A : Type w} [CMRA A] [Component (BNamed A) B]

/-- Ownership of the element `a` of `A` under the ghost name `γ`, in the base. -/
abbrev ownBaseNamed (γ : GName) (a : A) : IProp I B GF :=
  ownBaseIn (A := BNamed A) (GenMap.singleton γ a)

/-- Named first-order ghost state fits at every rank. -/
theorem fits_ownBaseNamed (r : I) (γ : GName) (a : A) :
    Fits r (ownBaseNamed γ a : IProp I B GF) :=
  fits_ownBaseIn (A := BNamed A) r _

/-- Named first-order ghost state is observed at the least rank. -/
instance HasRank.ownBaseNamed (γ : GName) (a : A) :
    HasRank (ownBaseNamed γ a : IProp I B GF) Rank.zero :=
  HasRank.ownBaseIn (A := BNamed A) _

end BNamed

end NoStepIndex

end
