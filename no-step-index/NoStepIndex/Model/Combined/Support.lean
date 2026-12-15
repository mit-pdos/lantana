module

public import NoStepIndex.Model.Tower.Fits
public import NoStepIndex.Model.Ghost.Labels
public import NoStepIndex.Model.Knowledge.Cut

/-! # Consistent knowledge in the tower

Where consistent knowledge meets the ranks (`docs/two-foundations.md` §4). A knowledge is
supported at a rank `b` when each of its claims fits at `b` (`FitsAll b`). The supported
knowledges are closed under the meets of the lattice of families, so for a validity that
preserves support every global knowledge is supported, by induction on the generation, and what
is known is one of them (`fits_known`); the same holds at a cut that is supported
(`fits_knownAt`). What is known at `Rank.succ r` can be the meaning of a label of rank `r`: what
is known at a level is stored one rank below it.

## Main statements
`fits_known`, `fits_knownAt`, and two consequences of storage: a change of validity that is
invisible at the supported knowledges does not change what is known (`same_on_support`), and the
body of a label at what is known is stored under the label and fits one rank up (`two_routes`). -/

@[expose] public noncomputable section

noncomputable section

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

theorem FitsAll.sInf {s : (C → IProp I B GF) → Prop} (h : ∀ X, s X → FitsAll b X) :
    FitsAll b (Lattice.sInf s) := fun c =>
  Fits.sForall fun _ ⟨X, hX, e⟩ => e ▸ h X hX c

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

/-- If the cut fits at `b` and the validity preserves fitting at `b`, what is known in the world
closed at the cut fits at `b`. -/
theorem fits_knownAt {u : C → IProp I B GF} (hu : FitsAll b u)
    (hV : ∀ G, FitsAll b G → FitsAll b (V G)) : FitsAll b (Lattice.knownAt u V) :=
  fits_known (V := Lattice.cutAt u V) fun _ hG => (hV _ (hG.inf hu)).inf hu

end Cut

/-! ## A change of validity, and the two routes of storage -/

section Routes
variable {C : Type _} {r b : I} {V W : (C → IProp I B GF) → C → IProp I B GF}

/-- A change of validity that is invisible at the supported knowledges does not change what is
known: every knowledge that `V` generates is supported (`fits_generated`). -/
theorem same_on_support (hV : ∀ G, FitsAll b G → FitsAll b (V G))
    (hW : ∀ G, FitsAll b G → V G = W G) : Lattice.known V = Lattice.known W :=
  Lattice.same_known fun _ hG => hW _ (fits_generated hV hG)

/-- The two routes of storage: the body `F` at what is known is stored at rank `r` as the meaning
of the label `code`, and it fits one rank up, where an interpretation that reads native labels
stores it natively (`storable_of_fits`). -/
theorem two_routes {U : Type (max u v) → Type (max u v)}
    (D : (C → IProp I B GF) → (s : I) → LabelAt B GF U s → IProp I B GF)
    (code : LabelAt B GF U r) (F : (C → IProp I B GF) → IProp I B GF)
    (hV : ∀ G, FitsAll (Rank.succ r) G → FitsAll (Rank.succ r) (V G))
    (hD : ∀ G, FitsAll (Rank.succ r) G → D G r code = F G)
    (hF : ∀ G, FitsAll (Rank.succ r) G → Fits (Rank.succ r) (F G)) :
    Storable (D (Lattice.known V)) r (F (Lattice.known V)) ∧
      Fits (Rank.succ r) (F (Lattice.known V)) :=
  have h := fits_known hV
  ⟨⟨code, hD _ h⟩, hF _ h⟩

end Routes

end NoStepIndex

end
