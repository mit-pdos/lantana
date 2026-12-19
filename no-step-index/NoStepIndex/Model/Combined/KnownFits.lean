module

public import NoStepIndex.Model.Tower.Fits
public import NoStepIndex.Model.Ghost.Labels
public import NoStepIndex.Model.Knowledge.Cut
public import NoStepIndex.Model.Knowledge.Measure

/-! # Consistent knowledge in the tower

Where consistent knowledge meets the ranks. A knowledge fits at a rank `b` when each of its claims
does (`FitsAll b`); the knowledges that fit are closed under meets, so for a validity that
preserves fitting at `b` every generated knowledge fits at `b`, by induction on the generation,
and what is known is one of them. So what is known at `Rank.succ r` can be the meaning of a label
of rank `r`. See `docs/two-foundations.md` §4.

## Main statements
`fits_known`, `fits_knownAt`, `same_known_of_fitsAll`, `storable_and_fits_known` -/

@[expose] public section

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

theorem fits_known (hV : ∀ G, FitsAll b G → FitsAll b (V G)) : FitsAll b (Lattice.known V) :=
  fits_generated hV Lattice.generated_known

end Known

/-! ## What is known at a cut -/

section Cut
variable {C : Type _} {b : I} {V : (C → IProp I B GF) → C → IProp I B GF}

theorem FitsAll.inf {G u : C → IProp I B GF} (hG : FitsAll b G) (hu : FitsAll b u) :
    FitsAll b (Lattice.inf G u) :=
  FitsAll.sInf fun _ hX => by rcases hX with rfl | rfl <;> assumption

theorem fits_knownAt {u : C → IProp I B GF} (hu : FitsAll b u)
    (hV : ∀ G, FitsAll b G → FitsAll b (V G)) : FitsAll b (Lattice.knownAt u V) :=
  fits_known (V := Lattice.cutAt u V) fun _ hG => (hV _ (hG.inf hu)).inf hu

end Cut

/-! ## The measured validity -/

theorem fits_pureImp {b : I} {φ : Prop} {P : IProp I B GF} (h : φ → Fits b P) :
    Fits b (Lattice.pureImp φ P) :=
  Fits.sForall fun _ hp => hp.2 ▸ h hp.1

/-! ## A change of validity, and storage at what is known -/

section Storage
variable {C : Type _} {r b : I} {V W : (C → IProp I B GF) → C → IProp I B GF}

theorem same_known_of_fitsAll (hV : ∀ G, FitsAll b G → FitsAll b (V G))
    (hW : ∀ G, FitsAll b G → V G = W G) : Lattice.known V = Lattice.known W :=
  Lattice.same_known fun _ hG => hW _ (fits_generated hV hG)

/-- Two routes of storage: the body `P` at what is known is the meaning of the label `x` of rank
`r`, and it fits one rank up, where an interpretation that reads native labels stores it. -/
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
