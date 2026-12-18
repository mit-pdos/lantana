module

public import NoStepIndex.Model.Tower.Fits
public import NoStepIndex.Model.Ghost.Labels
public import NoStepIndex.Model.Knowledge.Cut
public import NoStepIndex.Model.Knowledge.Measure

/-! # Consistent knowledge in the tower

Where consistent knowledge meets the ranks (`docs/two-foundations.md` §4). A knowledge fits at a
rank `b` when each of its claims fits at `b` (`FitsAll b`). The knowledges that fit at `b` are
closed under the meets of the lattice of families, so for a validity that preserves fitting at
`b` every generated knowledge fits at `b`, by induction on the generation, and what is known is
one of them (`fits_known`); the same holds at a cut that fits at `b` (`fits_knownAt`). What is
known at `Rank.succ r` can be the meaning of a label of rank `r`: what fits at a rank is stored
one rank below it.

## Main statements
`fits_known`, `fits_knownAt`, and two consequences of storage: a change of validity that is
invisible at the knowledges that fit at `b` does not change what is known
(`same_known_of_fitsAll`), and
the body of a label at what is known is stored under the label and fits one rank up
(`storable_and_fits_known`). -/

@[expose] public noncomputable section

namespace NoStepIndex
open Iris Iris.BI

universe u v

variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)]

/-! ## What is known at a rank -/

section Known
variable {C : Type _} {b : I}

/-- The knowledge `G` fits at `b`. -/
def FitsAll (b : I) (G : C → IProp I B GF) : Prop := ∀ c, Fits b (G c)

theorem FitsAll.sInf {s : (C → IProp I B GF) → Prop} (h : ∀ G, s G → FitsAll b G) :
    FitsAll b (Lattice.sInf s) := fun c =>
  Fits.sForall fun _ ⟨G, hG, e⟩ => e ▸ h G hG c

variable {V : (C → IProp I B GF) → C → IProp I B GF}

theorem fits_generated (hV : ∀ G, FitsAll b G → FitsAll b (V G)) {G : C → IProp I B GF}
    (h : Lattice.Generated V G) : FitsAll b G :=
  h.mem (fun _ h => FitsAll.sInf h) hV

/-- What is known for a validity that preserves fitting at `b` fits at `b`. -/
theorem fits_known (hV : ∀ G, FitsAll b G → FitsAll b (V G)) : FitsAll b (Lattice.known V) :=
  fits_generated hV Lattice.generated_known

end Known

/-! ## What is known at a cut -/

section Cut
variable {C : Type _} {b : I} {V : (C → IProp I B GF) → C → IProp I B GF}

theorem FitsAll.inf {G u : C → IProp I B GF} (hG : FitsAll b G) (hu : FitsAll b u) :
    FitsAll b (Lattice.inf G u) :=
  FitsAll.sInf fun _ hX => by rcases hX with rfl | rfl <;> assumption

/-- If the cut fits at `b` and the validity preserves fitting at `b`, what is known at the cut
fits at `b`. -/
theorem fits_knownAt {u : C → IProp I B GF} (hu : FitsAll b u)
    (hV : ∀ G, FitsAll b G → FitsAll b (V G)) : FitsAll b (Lattice.knownAt u V) :=
  fits_known (V := Lattice.cutAt u V) fun _ hG => (hV _ (hG.inf hu)).inf hu

end Cut

/-! ## The measured validity -/

/-- A proposition under a hypothesis of the meta-logic (`Lattice.pureImp`) fits if it fits when the
hypothesis holds. -/
theorem fits_pureImp {b : I} {φ : Prop} {P : IProp I B GF} (h : φ → Fits b P) :
    Fits b (Lattice.pureImp φ P) :=
  Fits.sForall fun _ hp => hp.2 ▸ h hp.1

/-! ## A change of validity, and storage at what is known -/

section Storage
variable {C : Type _} {r b : I} {V W : (C → IProp I B GF) → C → IProp I B GF}

/-- A change of validity that is invisible at the knowledges that fit at `b` does not change what
is known: every knowledge that `V` generates fits at `b` (`fits_generated`). -/
theorem same_known_of_fitsAll (hV : ∀ G, FitsAll b G → FitsAll b (V G))
    (hW : ∀ G, FitsAll b G → V G = W G) : Lattice.known V = Lattice.known W :=
  Lattice.same_known fun _ hG => hW _ (fits_generated hV hG)

/-- The body `P` at what is known is stored at rank `r` as the meaning of the label `x`, and it
fits one rank up, where an interpretation that reads native labels stores it natively
(`storable_of_fits`): two routes of storage. -/
theorem storable_and_fits_known {U : Type (max u v) → Type (max u v)}
    (D : (C → IProp I B GF) → (s : I) → LabelAt B GF U s → IProp I B GF)
    (x : LabelAt B GF U r) (P : (C → IProp I B GF) → IProp I B GF)
    (hV : ∀ G, FitsAll (Rank.succ r) G → FitsAll (Rank.succ r) (V G))
    (hD : ∀ G, FitsAll (Rank.succ r) G → D G r x = P G)
    (hP : ∀ G, FitsAll (Rank.succ r) G → Fits (Rank.succ r) (P G)) :
    Storable (D (Lattice.known V)) r (P (Lattice.known V)) ∧
      Fits (Rank.succ r) (P (Lattice.known V)) :=
  have h := fits_known hV
  ⟨⟨x, hD _ h⟩, hP _ h⟩

end Storage

end NoStepIndex

end
