/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.BaseLogic.Ranks.Ghost.Own
public import NoStepIndex.Model.InvTower.Registry
public import Lantana.BaseLogic.Ranks.Floor
public import Lantana.BaseLogic.Ranks.OrdinalRank

/-! # The propositions of Lantana

A world signature `GF` fixes the cameras of the first-order ghost state, the ghost state at the
ranks with the registry of invariants among its components, and the labels of the registry, with
a native label for every raw predicate; its
ranks `GF.I` are the ordinals, one universe below the cameras
(`Lantana/BaseLogic/Ranks/OrdinalRank.lean`). `IProp GF` is the type of propositions of the
tower of worlds at that signature (`no-step-index/README.md`), whose base is the ghost resource
of the cameras `GF.G` and whose ghost state at each rank is `GF.F`; `ElemG GF A` places
the camera `A` in the base, so that `iOwn γ a : IProp GF` owns `a : A` at the ghost name `γ`.
`IPropAt GF r` are the propositions that fit at the rank `r`. The ranks (`Rank`, `HasRank`,
`Fits`, `RankEq`, `RankLe`) and the floor of a proposition at a rank (`floor` and its laws) are
exported from `NoStepIndex`, with the lemmas of their namespaces; the order lemmas of `Rank`
that the package leaves to core are restated here. `FitsBelow` and the proof-mode instances of
the floor are in `Lantana/BaseLogic/Ranks/Floor.lean`. `IProp GF` is a model of the logic
(`Lantana/BaseLogic/Ranks/Logic.lean`). -/

@[expose] public section

namespace Lantana
open Iris NoStepIndex

universe u v

/-- A world signature: the cameras of the first-order ghost state, the ghost state at the ranks,
the labels, with a native label for every raw predicate, and the registry of invariants in the
ghost state. Its ranks are the ordinals `Ordinals.Ordinal.{u}` (`WorldSig.I`), and the rest is
one universe above them. -/
structure WorldSig where
  /-- The cameras of the first-order ghost state, in the base of the tower. -/
  G : Ghost.GSig.{u + 1}
  /-- The ghost state at each rank, over the propositions of lower rank. -/
  F : Type (u + 1) → Type (u + 1)
  [ucmra : ∀ X, UCMRA (F X)]
  /-- The labels, over the raw predicates of a rank. -/
  U : Type (u + 1) → Type (u + 1)
  /-- A native label for every raw predicate. -/
  [nativeLabel : NativeLabel U]
  /-- The registry of invariants, over the labels `U`, is a component of the ghost state. -/
  [invIn : InvIn F U]

attribute [instance] WorldSig.ucmra WorldSig.nativeLabel WorldSig.invIn

/-- The ranks of a world: the ordinals. -/
abbrev WorldSig.I (_GF : WorldSig.{u}) : Type (u + 1) := Ordinals.Ordinal.{u}

/-- The propositions at a world signature. -/
abbrev IProp (GF : WorldSig.{u}) : Type (u + 1) :=
  NoStepIndex.IProp GF.I (Ghost.GRes GF.G) GF.F

/-- The camera `A` is in the first-order ghost state of `GF`. -/
abbrev ElemG (GF : WorldSig.{u}) (A : Type v) [ORA A] :=
  Ghost.ElemG GF.G A

/-- The propositions that fit at the rank `r`. The world comes first, so that a numeral `r` is
elaborated at its rank order. -/
abbrev IPropAt (GF : WorldSig.{u}) (r : GF.I) : Type (u + 1) := {P : IProp GF // Fits r P}

/-! ## The vocabulary of ranks and of the floor -/

export NoStepIndex (Rank HasRank Fits RankEq RankLe)

namespace ElemG

export Ghost.ElemG (ofEq ofLift ofEqLift)

end ElemG

export NoStepIndex (floor fits_floor floor_elim floor_intro floor_of_fits floor_mono)

namespace Rank

export NoStepIndex.Rank (lt_wf succ lt_succ succ_le_of_lt zero zero_le le_succ lt_succ_iff
  succ_le_iff succ_le_succ_iff max_zero_left max_zero_right)

export Std (le_refl)

variable {I : Type _} [NoStepIndex.Rank I] {a b c : I}

theorem le_rfl : a ≤ a := Std.le_refl a

theorem lt_or_eq_of_le (h : a ≤ b) : a < b ∨ a = b := Std.le_iff_lt_or_eq.mp h

theorem lt_of_le_of_lt (h₁ : a ≤ b) (h₂ : b < c) : a < c := Std.lt_of_le_of_lt h₁ h₂

theorem succ_lt_succ_iff : succ a < succ b ↔ a < b := lt_succ_iff.trans succ_le_iff

theorem max_of_lt (h : a < b) : max a b = b :=
  Std.LawfulOrderLeftLeaningMax.max_eq_right _ _ (Std.not_le.2 h)

theorem max_of_le (h : b ≤ a) : max a b = a := Std.LawfulOrderLeftLeaningMax.max_eq_left _ _ h

theorem le_max_left (a b : I) : a ≤ max a b := Std.left_le_max

theorem le_max_right (a b : I) : b ≤ max a b := Std.right_le_max

theorem max_lt (ha : a < c) (hb : b < c) : max a b < c :=
  (Std.max_eq_or (a := a) (b := b)).elim (fun e => by rw [e]; exact ha)
    (fun e => by rw [e]; exact hb)

theorem max_succ_succ (a b : I) : max (succ a) (succ b) = succ (max a b) := by
  rcases Std.le_total (a := a) (b := b) with h | h
  · rcases lt_or_eq_of_le h with h | rfl
    · rw [max_of_lt h, max_of_lt (succ_lt_succ_iff.mpr h)]
    · rw [Std.max_self, Std.max_self]
  · rw [max_of_le h, max_of_le (succ_le_succ_iff.mpr h)]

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

/-- A maximum of successors is the successor of the maximum: a proposition of rank one beside an
invariant has the invariant's rank. Below `RankEq.max_numeral`, which computes numerals. -/
instance max_succ_succ {I : Type _} [NoStepIndex.Rank I] {a b c : I} [h : RankEq (max a b) c] :
    RankEq (max (Rank.succ a) (Rank.succ b)) (Rank.succ c) :=
  ⟨by rw [Rank.max_succ_succ, h.eq]⟩

end RankEq

namespace RankLe

export NoStepIndex.RankLe (le)

end RankLe

end Lantana
