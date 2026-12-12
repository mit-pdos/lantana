import NoStepIndex.Model.Regimes.Measure
import NoStepIndex.Model.Knowledge.Tower

/-! # Knowledge for a measured validity, in the logic

`NoStepIndex/Model/Regimes/Measure.lean` on the lattice of families of propositions
(`NoStepIndex/Model/Knowledge/BIKnowledge.lean`), for the measured validity of a judgment `T`
along an order on the claims (`Lattice.measured`; `docs/consistent-knowledge.md`, §1.7,
Theorem 7, and §2.1). A proposition entails the measured validity of a claim if it entails its
judgment whenever the claims of the knowledge below it entail theirs (`measured_intro`). Along a
well-founded order a claim that is known for the measured validity entails its judgment at what
is known (`known_measured_le`: `Lattice.le_of_le_measured` at the consistency of what is known).
In the tower the measured validity preserves fitting where the judgment does (`fits_measured`,
by `fits_guard`), so what is known for it is stored at the rank that it speaks of
(`fits_known`, `NoStepIndex/Model/Knowledge/Tower.lean`). A stored update whose proof runs a
stored update below it uses the three (`NoStepIndex/Examples/Model/Knowledge/MeasuredUpdate.lean`). -/

namespace NoStepIndex

/-! ## Introduction and closing -/

section Measured
open Iris Iris.BI

variable {PROP : Type _} [BI PROP] {C : Type _} {lt : C → C → Prop}
  {T : (C → PROP) → C → PROP} {G : C → PROP} {c : C}

/-- **Introduction of the measured validity.** A proposition entails the measured validity of a
claim if it entails its judgment whenever the claims of the knowledge below it entail theirs. -/
theorem measured_intro {P : PROP} (h : (∀ c', lt c' c → G c' ⊢ T G c') → P ⊢ T G c) :
    P ⊢ Lattice.measured lt T G c :=
  Lattice.le_guard (M := PROP) h

/-- **The closing of the measured validity, in the logic.** Along a well-founded order, a claim
that is known for the measured validity entails its judgment at what is known
(`Lattice.le_of_le_measured` at the consistency of what is known, `known_elim`; equivalently
`Lattice.knownAt_measured_le` at the cut `⊤`). -/
theorem known_measured_le (hwf : WellFounded lt) (c : C) :
    known (Lattice.measured lt T) c ⊢ T (known (Lattice.measured lt T)) c :=
  Lattice.le_of_le_measured (M := PROP) hwf (T := T) (y := known (Lattice.measured lt T))
    (fun c => known_elim c) c

end Measured

/-! ## Storage in the tower -/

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
