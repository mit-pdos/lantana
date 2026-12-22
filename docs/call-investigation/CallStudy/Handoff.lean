import CallStudy.Frame
import CallStudy.Switch

/-! Lift the one-use interface to a return site with a family of legal
restorations. The switch sees none of the private proof of its caller. -/
noncomputable section
namespace NoStepIndex.CallStudy.Handoff
open Iris BI Iris.ProofMode Iris.Std.LawfulSet
open Iris.ProgramLogic Iris.ProgramLogic.Language
open Switch
open Ordinals (Ordinal)

variable {B : Type} [UCMRA B] {GF : Type 1 → Type 1} [∀ X, UCMRA (GF X)]
  {I M H : Type _} (S : Convention B GF I M H)
  {i j : I} {m n : M} {a : H}

abbrev Table (_S : Convention B GF I M H) := I × M × H → iProp B GF

theorem monotone (i m) : Lattice.Monotone (fun G => ticket S G i m) :=
  fun _ _ h => forall_mono fun _ => wand_mono_right (h _)

variable {U : Type 1 → Type 1} [InvIn GF U]
  {Expr State Obs : Type _} [Language Expr State Obs Empty] [ProgramG B GF State Empty]
  (d : Table S → Label Ordinal.{0} B GF U → iProp B GF) (e : H → Expr)
  (β : Bound Ordinal.{0}) {G : Table S}

abbrev V := (chain S d e).valid β ∅
abbrev E := Retain.final (V S d e β)
abbrev Stage := Retain.stage (V S d e β)

/-- An opaque sender which can park a suspended computation, even inside
another proof at an unknown proposal. A may itself contain saved peers. -/
def builder (A : Table S → iProp B GF) (j : I) (n : M) :=
  iprop(∀ t : {X // Stage S d e β X}, A t.val -∗ ticket S t.val j n)

variable {A : Table S → iProp B GF} {R : iProp B GF}

theorem apply (g : Stage S d e β G) :
    builder S d e β A j n ∗ A G ⊢ ticket S G j n :=
  wand_elim (forall_elim (⟨G, g⟩ : {X // Stage S d e β X}))

/-- No global positivity requirement on inputs or decoder. Only what
gets captured in A must be reusable when the proposal shrinks. -/
theorem certify (mono : Lattice.Monotone A)
    (check : ∀ X, Stage S d e β X → (R ∗ A X ⊢ ticket S X j n) →
      ∀ a, S.admissible j n a →
      (R ∗ A X) ∗ input S (record S X) (j, n, a) ⊢
        initialWP (chain S d e) β X ⊤ (e a) (fun v => nomatch v)) :
    R ⊢ builder S d e β A j n := by
  refine forall_intro fun t => wand_intro ?_
  let D := {h // S.admissible j n h}
  let out := fun h : D => (j, n, h.val)
  let arg := fun (X : Table S) (_ : D) => iprop(R ∗ A X)
  have harg : Lattice.Monotone arg := fun _ _ sub _ => sep_mono_right (mono sub)
  have packer (X : Table S) (built : ∀ h, arg X h ⊢ X (out h)) :
      R ∗ A X ⊢ ticket S X j n := by
    iintro H %h %ok
    iapply built ⟨h, ok⟩ $$ H
  refine packer _ (Frame.group (chain S d e) β out arg harg ?_ t.property)
  exact fun X hx ih h => check X hx (packer X ih) h.val h.property

/-- The post-guard transfer, with the original linear input to the
builder. No inspection of the target's producer or sender's proof. -/
theorem park (g : Stage S d e β G) (good : S.good j n) :
    S.park i j ∗ S.cells j n ∗ S.stack j n ∗ builder S d e β A j n ∗ A G ⊢
      offer S (record S G) i j true :=
  (sep_mono_right (sep_mono_right (sep_mono_right
    (apply S d e β g)))).trans (park_caller S S good)

theorem resume {back : Bool} (ok : S.admissible i m a) :
    ticket S (E S d e β) i m ∗ transferred S i m a j back (record S (E S d e β)) ⊢
      pwp β (d (E S d e β)) ∅ ⊥ ⊤ (e a) (fun v => nomatch v) :=
  handoff S ok (Frame.run (chain S d e) β (i := (i, m, a)))


theorem fits {b : Ordinal.{0}} [RankLe (Rank.succ Rank.zero) b]
    (ranked : (chain S d e).AtRank b)
    (hA : ∀ X, FitsAll b X → Fits b (A X)) :
    Fits b (builder S d e (.rank b) A j n) := by
  apply Fits.forall
  intro t
  have fit : FitsAll b t.val := ranked.fits_generated (Retain.generated t.property)
  exact (hA _ fit).wand (Fits.forall fun _ => (fits_pure _ _).wand (fit _))

/-- A complete migratable ticket can be the argument of another builder. -/
theorem compose {k : I} {r : M} :
    builder S d e β (fun X => ticket S X j n) k r ∗ builder S d e β A j n ⊢
      builder S d e β A k r := by
  refine forall_intro fun t => wand_intro ?_
  iintro ⟨⟨Houter, Hinner⟩, H⟩
  ihave Hk := apply S d e β (A := A) (j := j) (n := n) t.property $$ [$Hinner $H]
  iapply apply S d e β (A := fun X => ticket S X j n) (j := k) (n := r) t.property
  isplitl [Houter]
  · iexact Houter
  · iexact Hk


/-- A handler which invokes a return channel can receive the recursive
evidence under two contravariant arrows. All other fields are fixed. -/
theorem return_channel {D : Type _}
    (event : D → iProp B GF) (returns : Table S → D → iProp B GF)
    (answer : iProp B GF) (mono : Lattice.Monotone returns) :
    Lattice.Monotone (fun X =>
      iprop((∀ b, event b ∗ returns X b -∗ answer) -∗ answer)) :=
  fun _ _ sub => wand_mono_left <| forall_mono fun b =>
    wand_mono_left (sep_mono_right (mono sub b))

/-- An unguarded negative input can pass the local execution test
at every proposal and fail the conclusion of the frame rule. -/
theorem negative :
    (∀ x : Prop, (¬ x) ≤ Not x) ∧ ¬ ((¬ Retain.final Not) ≤ Retain.final Not) := by
  refine ⟨fun _ => Std.le_refl _, ?_⟩
  intro h
  have deny : ¬ Retain.final Not := fun x => Retain.sound (V := Not) x x
  exact deny (h deny)

end NoStepIndex.CallStudy.Handoff
