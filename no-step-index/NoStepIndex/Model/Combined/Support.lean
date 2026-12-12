import NoStepIndex.Model.Tower.FitsFix
import NoStepIndex.Model.Knowledge.BIKnowledge
import NoStepIndex.Model.Regimes.Measure

/-! # Consistent knowledge in the tower

This is where consistent knowledge (`NoStepIndex/Model/Knowledge/BIKnowledge.lean`) meets the
stratified model. A proposition is supported at a rank `b` when it fits at `b` (`Fits b`,
`NoStepIndex/Model/Tower/Fits.lean`: it observes only the world below `b`). A validity that
preserves support gives knowledge that is supported, so what is known can be stored. The
knowledges that fit at `b` (`FitsAll b`) are closed under the meets of the lattice of families
(`FitsAll.sInf`); so, for a validity `V` that fits at `b` at the knowledges that fit at `b`, every
global knowledge fits at `b` (`fits_generated`: induction on the generation), and what is known
is one of them (`fits_known`). A proposition that fits at `b = Rank.succ r` can be the meaning of
a name of rank `r` (`Stratified`, `NoStepIndex/Model/Ghost/Labels.lean`): what is known at a
level is stored one rank below it. The same holds at a cut: the knowledges that fit at `b` are
closed under the binary meet (`FitsAll.inf`), so if the cut fits at `b`, what is known in the
world closed at the cut fits at `b` (`fits_knownAt`). A proposition under a hypothesis of the
meta-logic fits if it fits when the hypothesis holds (`fits_guard`). So the measured validity of
a judgment (`Lattice.measured`, `NoStepIndex/Model/Regimes/Measure.lean`) preserves fitting where
the judgment does (`fits_measured`), and what is known for it is stored at the rank that it
speaks of. -/

noncomputable section

namespace NoStepIndex
open Iris Iris.BI

universe u v

section
variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)]
variable {C : Type _} {b : I}

/-- The knowledge `G` fits at `b`. -/
def FitsAll (b : I) (G : C → IProp I B GF) : Prop := ∀ c, Fits b (G c)

/-- The knowledges that fit at `b` are closed under the meets of the lattice of families. -/
theorem FitsAll.sInf {s : (C → IProp I B GF) → Prop} (h : ∀ X, s X → FitsAll b X) :
    FitsAll b (Lattice.sInf s) := fun c =>
  fits_sInf_apply (G := fun _ => True) (fun X hX c _ => h X hX c) c trivial

variable {V : (C → IProp I B GF) → C → IProp I B GF}

/-- **A global knowledge of a level fits at it.** For a validity that fits at `b` at the
knowledges that fit at `b`, every knowledge that it generates fits at `b`. -/
theorem fits_generated (hV : ∀ G, FitsAll b G → FitsAll b (V G)) {G : C → IProp I B GF}
    (h : Generated V G) : FitsAll b G :=
  generated_mem (fun _ h => FitsAll.sInf h) hV h

/-- **What is known at a level fits at it.** -/
theorem fits_known (hV : ∀ G, FitsAll b G → FitsAll b (V G)) : FitsAll b (known V) :=
  fits_generated hV generated_known

/-- A proposition under a hypothesis of the meta-logic (`Lattice.guard`) fits if it fits when the
hypothesis holds. -/
theorem fits_guard {φ : Prop} {P : IProp I B GF} (h : φ → Fits b P) :
    Fits b (Lattice.guard φ P) :=
  Fits.sForall fun _ hp => hp.2 ▸ h hp.1

end

end NoStepIndex

namespace NoStepIndex
open Iris Iris.BI

universe u v

variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)]
variable {C : Type _} {b : I} {V : (C → IProp I B GF) → C → IProp I B GF}

/-- The knowledges that fit at `b` are closed under the binary meet. -/
theorem FitsAll.inf {G u : C → IProp I B GF} (hG : FitsAll b G) (hu : FitsAll b u) :
    FitsAll b (Lattice.inf G u) :=
  FitsAll.sInf fun _ hX => by rcases hX with rfl | rfl <;> assumption

/-- **What is known at a cut can be stored.** If the cut fits at `b` and the validity
preserves fitting at `b`, what is known in the world closed at the cut fits at `b`. -/
theorem fits_knownAt {u : C → IProp I B GF} (hu : FitsAll b u)
    (hV : ∀ G, FitsAll b G → FitsAll b (V G)) : FitsAll b (knownAt u V) :=
  fits_known (V := Lattice.cutAt u V) fun _ hG => (hV _ (hG.inf hu)).inf hu

end NoStepIndex

/-! ## The measured validity -/

namespace NoStepIndex

section MeasuredFits
open Iris Iris.BI

universe u v
variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)]
  {C : Type _} {lt : C → C → Prop} {b : I}

/-- **The measured validity preserves fitting** where the judgment does: the hypothesis on the
claims below is a fact of the meta-logic (`fits_guard`). -/
theorem fits_measured {T : (C → IProp I B GF) → C → IProp I B GF}
    (hT : ∀ G, FitsAll b G → FitsAll b (T G)) (G : C → IProp I B GF) (hG : FitsAll b G) :
    FitsAll b (Lattice.measured lt T G) := fun c =>
  fits_guard fun _ => hT G hG c

end MeasuredFits

end NoStepIndex
