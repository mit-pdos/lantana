import CallStudy.Switch

/-! The two-sided protocol at a fixed world. Each party consumes only the other
party's record. Two reversals give a monotone map. The two lower bounds keep
the solution from losing required test peers. -/

noncomputable section
namespace NoStepIndex.CallStudy.Paired
open Iris BI Iris.ProofMode Iris.Std.LawfulSet
open Iris.ProgramLogic Iris.ProgramLogic.Language
open Ordinals (Ordinal)

variable {B : Type} [UCMRA B] {GF : Type 1 → Type 1} [∀ X, UCMRA (GF X)]
  {I M H : Type _}

open Switch
open Std (le_trans le_of_eq le_refl le_antisymm)

section Algebra

variable {L : Type _} [Lattice.CompleteLattice L]
  {F T : L → L} {p s : L}

def Anti (F : L → L) : Prop := ∀ ⦃x y⦄, x ≤ y → F y ≤ F x

def solution (F T : L → L) (p : L) : L :=
  Lattice.lfp fun X => Lattice.sup p (F (T X))

theorem mono_pair (hf : Anti F) (ht : Anti T) :
    Lattice.Monotone (fun X => Lattice.sup p (F (T X))) :=
  fun _ _ h => Lattice.sup_le_sup_left (hf (ht h))

/-- A lower test on each side, stable when confronted with every answer to
that test. The selected solution is least on the first side above p. -/
theorem solve (hf : Anti F) (ht : Anti T)
    (hp : p ≤ F (T p)) (hs : s ≤ T (F s)) (compat : p ≤ F s) :
    solution F T p = F (T (solution F T p)) ∧
      p ≤ solution F T p ∧ s ≤ T (solution F T p) := by
  have eq : solution F T p = Lattice.sup p (F (T (solution F T p))) :=
    Lattice.lfp_unfold (mono_pair hf ht)
  have lo : p ≤ solution F T p := le_trans Lattice.le_sup_left (le_of_eq eq.symm)
  have hi : solution F T p ≤ F s :=
    Lattice.lfp_ind (Lattice.sup_le compat (hf hs))
  exact ⟨le_antisymm
    (le_trans (le_of_eq eq) (Lattice.sup_le (le_trans hp (hf (ht lo))) (le_refl _)))
    (le_trans Lattice.le_sup_right (le_of_eq eq.symm)), lo, le_trans hs (ht hi)⟩

theorem least {q : L} (h : p ≤ q) (hq : F (T q) ≤ q) : solution F T p ≤ q :=
  Lattice.lfp_ind (Lattice.sup_le h hq)

end Algebra

variable (S : Convention B GF I M H) (W : I × M × H → iProp B GF)
  {R R' : I → iProp B GF} {i j : I} {m : M} {h : H}

/-- A literal resumption wand, with the peer record in a negative position. -/
abbrev kont (R : I → iProp B GF) (q : I × M × H) : iProp B GF :=
  iprop(input S R q -∗ W q)

abbrev side (R : I → iProp B GF) := record S (kont S W R)

theorem input_mono (sub : R ≤ R') (q : I × M × H) : input S R q ⊢ input S R' q := by
  refine sep_mono_right (sep_mono_right (exists_mono fun j =>
    exists_mono fun back => sep_mono_left ?_))
  cases back
  · exact .rfl
  · exact sep_mono_right (sub j)

theorem anti : Anti (side S W) := by
  intro R R' sub i
  exact exists_mono fun _ => sep_mono_right <| sep_mono_right <| sep_mono_right <|
    forall_mono fun _ => wand_mono_right (wand_mono_left (input_mono S sub _))

/-- An exact record equation accepts the sender's wand as is. No quantification
over other proposed decoders is needed. -/
theorem deposit {X : I → iProp B GF} (eq : X = side S W R) (ok : S.good i m) :
    S.cells i m ∗ S.stack i m ∗ ticket S (kont S W R) i m ⊢ X i := by
  rw [eq]
  exact pack S ok

theorem recover {X : I → iProp B GF} (eq : X = side S W R) :
    X i ⊢ ∃ m, ⌜S.good i m⌝ ∗ S.cells i m ∗ S.stack i m ∗ ticket S (kont S W R) i m := by
  rw [eq]

/-- Both sides of the transfer. The outgoing record is made from an opaque
wand. The already restored target consumes that record and its own ticket. -/
theorem cross (T : Convention B GF I M H) (V : I × M × H → iProp B GF)
    {X Y : I → iProp B GF} {n : M} (old : Y = side T V X)
    (ad : S.admissible i m h) (ok : T.good j n) :
    ticket S (kont S W Y) i m ∗ S.restored i m h ∗ S.cells i m ∗ S.park i j ∗
      T.cells j n ∗ T.stack j n ∗ ticket T (kont T V X) j n ∗ S.payload i h j true ⊢
      W (i, m, h) := by
  iintro ⟨Hk, Hr, Hc, Ht, Hs, Ha, Hw, Hp⟩
  ihave Hy := deposit T V old ok $$ [$Hs $Ha $Hw]
  iapply handoff S (G := kont S W Y) (R := Y) (j := j) (back := true) ad wand_elim_left
  isplitl [Hk]
  · iexact Hk
  isplitl [Hr]
  · iexact Hr
  isplitl [Hc]
  · iexact Hc
  isplitl [Ht Hy]
  · simp only [offer, ↓reduceIte]
    isplitl [Ht]
    · iexact Ht
    · iexact Hy
  · iexact Hp

/-- Terminal park passes only raw cells. -/
theorem exit {Y : I → iProp B GF} (ad : S.admissible i m h) :
    ticket S (kont S W Y) i m ∗ S.restored i m h ∗ S.cells i m ∗ S.raw i j ∗
      S.payload i h j false ⊢ W (i, m, h) :=
  handoff S (G := kont S W Y) (R := Y) (j := j) (back := false) ad wand_elim_left

theorem exact_pair (T : Convention B GF I M H) (V : I × M × H → iProp B GF)
    {p s : I → iProp B GF}
    (hp : p ≤ side S W (side T V p)) (hs : s ≤ side T V (side S W s))
    (both : p ≤ side S W s) :
    ∃ X Y, X = side S W Y ∧ Y = side T V X ∧ p ≤ X ∧ s ≤ Y := by
  obtain ⟨eq, lo, hi⟩ := solve (anti S W) (anti T V) hp hs both
  exact ⟨_, _, eq, rfl, lo, hi⟩

/-- The rank bound is preserved by the paired construction whenever the two
physical interfaces preserve that bound. -/
theorem fits_pair {b : Ordinal.{0}} {p : I → iProp B GF}
    {F T : (I → iProp B GF) → I → iProp B GF}
    (hf : Anti F) (ht : Anti T) (hp : FitsAll b p)
    (pf : ∀ X, FitsAll b X → FitsAll b (F X)) (pt : ∀ X, FitsAll b X → FitsAll b (T X)) :
    FitsAll b (solution F T p) ∧ FitsAll b (T (solution F T p)) := by
  have hx : FitsAll b (solution F T p) := by
    apply fits_lfp (mono_pair hf ht)
    intro X hX i
    rw [Lattice.pi_sup_eq]
    exact (hp i).or (pf _ (pt _ hX) i)
  exact ⟨hx, pt _ hx⟩

end NoStepIndex.CallStudy.Paired
