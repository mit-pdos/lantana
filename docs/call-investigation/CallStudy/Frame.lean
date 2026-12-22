import CallStudy.Retain

/-! A frame can be abstract to its consumer. Its type specifies what it
can build at every retained proposal, using one linear set of resources. -/

noncomputable section
namespace NoStepIndex.CallStudy.Frame
open Iris BI Iris.ProofMode Iris.ProgramLogic
open Ordinals (Ordinal)
open Retain

variable {B : Type} [UCMRA B] {GF : Type 1 → Type 1} [∀ X, UCMRA (GF X)] {C : Type _}
  {V : (C → iProp B GF) → C → iProp B GF} {G : C → iProp B GF}
  {R : iProp B GF} {i j k : C}

abbrev Table (B : Type) [UCMRA B] (GF : Type 1 → Type 1) [∀ X, UCMRA (GF X)]
    (C : Type _) := C → iProp B GF

/-- A one-use frame can wrap evidence at the final interpretation or at
any stage inside another proof. -/
def map (V : Table B GF C → Table B GF C) (i j : C) : iProp B GF :=
  iprop(∀ t : {X // stage V X}, t.val i -∗ t.val j)

theorem map_iff : (R ⊢ map V i j) ↔ ∀ X, stage V X → R ∗ X i ⊢ X j :=
  ⟨fun h _ hx => wand_elim (h.trans (forall_elim (⟨_, hx⟩ : {X // stage V X}))),
    fun h => forall_intro fun t => wand_intro (h _ t.property)⟩

theorem apply (h : stage V G) : map V i j ∗ G i ⊢ G j :=
  map_iff.mp .rfl _ h

theorem deliver : map V i j ∗ final V i ⊢ final V j := apply Lattice.generated_known

theorem compose : map V j k ∗ map V i j ⊢ map V i k := by
  apply map_iff.mpr
  intro X h
  iintro ⟨⟨Hg, Hf⟩, Hi⟩
  iapply apply (i := j) h
  isplitl [Hg]
  · iexact Hg
  · iapply apply h $$ [$Hf $Hi]

theorem arg_mono {D : Type _} (out : D → C) (A : Table B GF C → Table B GF D)
    (mono : Lattice.Monotone A) :
    Lattice.Monotone (fun X => Lattice.image out (A X)) := by
  intro X Y sub
  exact Lattice.image_le_iff.mpr fun i =>
    Std.le_trans (mono sub i) (Lattice.le_image i)

/-- Several entry points can share an output index. Their captured
arguments may contain arbitrarily many already certified resumptions. -/
theorem introduce {D : Type _} (out : D → C) (A : Table B GF C → Table B GF D)
    (mono : Lattice.Monotone A)
    (prove : ∀ X, stage V X → (∀ a, A X a ⊢ X (out a)) → ∀ a, A X a ⊢ V X (out a))
    (g : stage V G) : ∀ a, A G a ⊢ G (out a) :=
  Lattice.image_le_iff.mp (build (F := fun X => Lattice.image out (A X))
    (V := V) (arg_mono out A mono)
    (fun X hx ih => Lattice.image_le_iff.mpr (prove X hx (Lattice.image_le_iff.mp ih))) g)

/-- The exact test can take both the incoming evidence and its validated
meaning as an additive conjunction. Only one copy is available. -/
theorem exact_iff :
    (R ⊢ map V i j) ↔ ∀ X, stage V X → R ∗ (X i ∧ V X i) ⊢ V X j := by
  let out := fun _ : Unit => j
  let A := fun (X : Table B GF C) (_ : Unit) => iprop(R ∗ X i)
  have mono : Lattice.Monotone A := fun _ _ h _ => sep_mono_right (h i)
  have law := Retain.all_iff (V := V) (arg_mono out A mono)
  rw [map_iff]
  constructor
  · intro h X hx
    have use := Lattice.image_le_iff.mp
      (law.mp (fun Y hy => Lattice.image_le_iff.mpr (fun _ => h Y hy)) X hx) ()
    unfold step at use
    rw [Lattice.pi_inf_eq] at use
    exact use
  · intro h X hx
    refine Lattice.image_le_iff.mp (law.mpr ?_ X hx) ()
    intro Y hy
    unfold step
    rw [Lattice.pi_inf_eq]
    exact Lattice.image_le_iff.mpr fun _ => h Y hy

theorem wrap (h : ∀ X, stage V X → R ∗ X i ⊢ V X j) : R ⊢ map V i j :=
  exact_iff.mpr fun X hx => (sep_mono_right and_elim_l).trans (h X hx)

theorem fits {b : Ordinal.{0}} (pres : ∀ X, FitsAll b X → FitsAll b (V X)) :
    Fits b (map V i j) := by
  apply Fits.forall
  intro t
  have fit := fits_generated pres (Retain.generated t.property)
  exact (fit _).wand (fit _)

section Programs

variable {U : Type 1 → Type 1} [InvIn GF U]
  {Expr State Obs Val : Type _} [Language Expr State Obs Val] [ProgramG B GF State Val]
  (A : Claims B GF U Expr Val C) (β : Bound Ordinal.{0})

abbrev V₀ := A.valid β ∅
abbrev evidence := final (V₀ A β)

theorem adapter
    (proof : ∀ X, stage (V₀ A β) X →
      (R ∗ X i) ∗ A.pre X j ⊢ initialWP A β X (A.mask j) (A.expr j) (A.post X j)) :
    R ⊢ map (V₀ A β) i j :=
  wrap fun X hx => (wand_intro (proof X hx)).trans guarded_valid

theorem group {D : Type _} (out : D → C) (env : Table B GF C → Table B GF D)
    (mono : Lattice.Monotone env)
    (check : ∀ X, stage (V₀ A β) X → (∀ a, env X a ⊢ X (out a)) →
      ∀ a, env X a ∗ A.pre X (out a) ⊢
        initialWP A β X (A.mask (out a)) (A.expr (out a)) (A.post X (out a)))
    (g : stage (V₀ A β) G) : ∀ a, env G a ⊢ G (out a) :=
  introduce out env mono
    (fun X hx ih a => (wand_intro (check X hx ih a)).trans guarded_valid) g

theorem run : evidence A β i ∗ A.pre (evidence A β) i ⊢
    pwp β (A.dec (evidence A β)) ∅ ⊥ (A.mask i) (A.expr i) (A.post (evidence A β) i) :=
  wand_elim (Claims.Consistent.plain (A := A) (G := evidence A β) (Retain.sound (V := V₀ A β)) _)

theorem ranked {b : Ordinal.{0}} [RankLe (Rank.succ Rank.zero) b] (hr : A.AtRank b) :
    FitsAll b (evidence A (.rank b)) :=
  hr.fits_generated (Retain.generated Lattice.generated_known)

end Programs

end NoStepIndex.CallStudy.Frame
