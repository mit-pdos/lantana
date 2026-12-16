/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.BaseLogic.Ranks.Mask.FUpd
public import Lantana.BaseLogic.Ranks.Names

/-! # Closed worlds

`WorldSig.withLabels G U`, the world signature of the cameras `G` whose labels over a carrier
are those of a family `U` with native labels; `WorldSig.closed G`, the closed world with native
labels only (`NativeOnly`), at the interpretation that reads them as their lift
(`WorldSig.closed.invGS`); and `WorldSig.closedWith G N`, the closed world with the names `N`
beside the native labels, where a name `n : N` is a label by coercion and an interpretation of
the names is one of the labels (`WorldSig.closedWith.interp`). -/

@[expose] public noncomputable section

namespace Lantana

open Iris NoStepIndex

universe u v

/-! ## The world signatures -/

/-- The closed world signature of the cameras `G` whose labels over a carrier are those of the
family `U`, which has a native label for every raw predicate: the registry of invariants over
`U`. A `def`, so that the instances stated over a world signature are found at it. -/
def WorldSig.withLabels (G : GSig.{u + 1}) (U : Type (u + 1) → Type (u + 1)) [NativeLabel U] :
    WorldSig.{u} where
  G := G
  F := Over U RegF
  U := U

/-- The closed world signature of the cameras `G` with the names `N` at every rank beside the
native labels, lifted to the universe of the cameras. -/
abbrev WorldSig.closedWith (G : GSig.{max u v + 1}) (N : Type v) : WorldSig.{max u v} :=
  WorldSig.withLabels G (WithNative fun _ => ULift.{max u v + 1} N)

/-- The closed world signature of the cameras `G` with native labels only. -/
abbrev WorldSig.closed (G : GSig.{u + 1}) : WorldSig.{u} :=
  WorldSig.withLabels G NativeOnly

namespace WorldSig.closedWith

variable {G : GSig.{max u v + 1}} {N : Type v} {r : (closedWith.{u, v} G N).I}

/-! ## The names -/

/-- The name `n`, as a label of the rank `r`. -/
@[coe] def name (n : N) : (closedWith.{u, v} G N).LabelAt r := Sum.inr (ULift.up n)

instance : CoeTail N ((closedWith.{u, v} G N).LabelAt r) := ⟨name⟩

/-! ## The interpretation of the names -/

/-- The interpretation of the labels from the interpretation `D` of the names: a native label
reads as its lift, the name `n` of rank `r` as `D r n`. -/
def interp (D : (r : (closedWith.{u, v} G N).I) → N → IProp (closedWith.{u, v} G N))
    (r : (closedWith.{u, v} G N).I) : (closedWith.{u, v} G N).LabelAt r →
      IProp (closedWith.{u, v} G N) :=
  WithNative.extend (U' := fun _ => ULift.{max u v + 1} N) (fun s n => D s n.down) r

variable {D : (r : (closedWith.{u, v} G N).I) → N → IProp (closedWith.{u, v} G N)}

@[simp] theorem interp_name (n : N) : interp D r n = D r n := rfl

instance readsNative_interp : ReadsNative (interp D) := WithNative.extend_readsNative

/-- A label of rank `r` fits at `Rank.succ r` when every name of rank `r` does. -/
theorem fits_interp (h : ∀ n, Fits (Rank.succ r) (D r n))
    (u : (closedWith.{u, v} G N).LabelAt r) : Fits (Rank.succ r) (interp D r u) := by
  rcases u with p | n
  · exact (fits_lift r p).mono (Rank.le_succ r)
  · exact h n.down

theorem stratified_interp (h : ∀ r n, Fits (Rank.succ r) (D r n)) : Stratified (interp D) :=
  ⟨fun r => fits_interp (h r)⟩

end WorldSig.closedWith

/-! ## The interpretation of the closed world -/

namespace WorldSig.closed

variable {G : GSig.{u + 1}}

/-- The interpretation of the native labels: a raw predicate reads as its lift. -/
instance invGS : InvGS (closed G) where
  interp := nativeOnlyDec
  stratified := nativeOnlyDec_stratified
  readsNative := nativeOnlyDec_readsNative

end WorldSig.closed

end Lantana
