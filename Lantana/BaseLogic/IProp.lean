/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.BaseLogic.Ghost.Own
public import NoStepIndex.Model.Tower.Floor
public import NoStepIndex.Model.InvTower.Registry

/-! # The propositions of Lantana

A world signature `GF` fixes the rank order, the cameras of the first-order ghost state, the
ghost state at the ranks with the registry of invariants among its components, and the
application labels. `IProp GF` is the type of propositions of
the tower of worlds at that signature (`no-step-index/README.md`), whose base is the ghost
resource of the cameras `GF.G` and whose ghost state at each rank is `GF.F`; `ElemG GF A` places
the camera `A` in the base, so that `iOwn γ a : IProp GF` owns `a : A` at the ghost name `γ`.
`IPropAt GF r` are the propositions that fit at the rank `r`. The ranks (`Rank`, `HasRank`,
`Fits`, `RankEq`, `RankLe`, `FitsBelow`) and the floor of a proposition at a rank (`floor`, its
laws and its proof-mode instances) are exported from `NoStepIndex`, the ownership of ghost state
from `Lantana.Ghost`, with the lemmas of their namespaces. -/

@[expose] public section

namespace Lantana
open Iris NoStepIndex

universe u v

/-- A world signature: the rank order, the cameras of the first-order ghost state, the ghost
state at the ranks, the application labels, and the registry of invariants in the ghost state. -/
structure WorldSig where
  /-- The rank order. -/
  I : Type u
  [rank : Rank I]
  /-- The cameras of the first-order ghost state, in the base of the tower. -/
  G : Ghost.GSig.{u}
  /-- The ghost state at each rank, over the propositions of lower rank. -/
  F : Type u → Type u
  [ucmra : ∀ X, UCMRA (F X)]
  /-- The application labels, over the raw predicates of a rank. -/
  U : Type u → Type u
  /-- The registry of invariants, over the labels `U`, is a component of the ghost state. -/
  [invIn : InvIn F U]

attribute [instance] WorldSig.rank WorldSig.ucmra WorldSig.invIn

/-- The propositions at a world signature. -/
abbrev IProp (GF : WorldSig.{u}) : Type u := NoStepIndex.IProp GF.I (Ghost.GRes GF.G) GF.F

/-- The camera `A` is in the first-order ghost state of `GF`. -/
abbrev ElemG (GF : WorldSig.{u}) (A : Type v) [ORA A] :=
  Ghost.ElemG GF.G A

/-- The propositions that fit at the rank `r`. The world comes first, so that a numeral `r` is
elaborated at its rank order. -/
abbrev IPropAt (GF : WorldSig.{u}) (r : GF.I) : Type u := {P : IProp GF // Fits r P}

/-! ## The vocabulary of ranks, of the floor and of ghost ownership -/

export Iris (GName)

export NoStepIndex (Rank HasRank Fits RankEq RankLe FitsBelow)

export Ghost (GSig GRes iOwn iOwn_op iOwn_ord_mono iOwn_mono iOwn_valid iOwn_valid_op
  iOwn_valid_r iOwn_valid_l iOwn_alloc_strong_dep iOwn_alloc_cofinite_dep iOwn_alloc_strong
  iOwn_alloc_cofinite iOwn_alloc_dep iOwn_alloc iOwn_updateP iOwn_update iOwn_update_op iOwn_unit
  bigOpM_iOwn_entail)

namespace ElemG

export Ghost.ElemG (ofEq ofLift ofEqLift)

end ElemG

export NoStepIndex (floor fits_floor floor_elim floor_intro floor_of_fits floor_of_fitsBelow
  floor_mono floor_congr floor_le floor_idem floor_emp floor_pure floor_true floor_and floor_or
  floor_forall floor_exists floor_sep floor_persistently floor_affinely floor_intuitionistically
  floor_wand floor_imp floor_iff_exists)

namespace Rank

export NoStepIndex.Rank (lt_wf lt_trans lt_trichotomy le_iff_lt_or_eq succ lt_succ succ_le_of_lt
  zero zero_le lt_irrefl ne_of_lt lt_asymm le_of_lt le_of_eq le_refl le_rfl lt_or_eq_of_le
  lt_of_lt_of_le lt_of_le_of_lt le_trans le_antisymm not_lt_of_le not_le_of_lt le_or_lt lt_or_le
  le_total not_lt not_le le_succ lt_succ_iff succ_le_iff max max_of_lt max_of_not_lt max_of_le
  le_max_left le_max_right max_eq_or max_lt max_le max_lt_iff max_le_iff lt_max_iff
  max_zero_left max_zero_right max_self max_eq_nat_max)

end Rank

namespace HasRank

export NoStepIndex.HasRank (fits fits_of_le mono of_eq lift_repr_of_le fits_max)

end HasRank

namespace Fits

export NoStepIndex.Fits (mono holds_iff and or imp iff «forall» «exists» sForall sExists sep wand
  wandIff persistently affinely intuitionistically intuitionisticallyIf bupd bigSepL bigSepM
  bigSepS bigSepL_mem iff_floor_eq)

end Fits

namespace RankEq

export NoStepIndex.RankEq (eq)

end RankEq

namespace RankLe

export NoStepIndex.RankLe (le of_lt)

end RankLe

namespace FitsBelow

export NoStepIndex.FitsBelow (fits of_hasRank)

end FitsBelow

end Lantana
