import CallStudy.Receiver

/-! Exact recursion that accepts all ordinary final callers at a specified
interface. In the switch application only complete admissible tickets matter. -/
noncomputable section
namespace NoStepIndex.CallStudy.Cover
open Iris BI Iris.ProofMode Iris.Std.LawfulSet Iris.ProgramLogic
open Std (le_trans le_of_eq le_refl le_antisymm)
open Ordinals (Ordinal)
open Switch

section Abstract

variable {L M : Type _} [LE L] [Std.IsPartialOrder L] [LE M] [Std.IsPartialOrder M]
  {P : L → L} {O : L → M} {world : L → Prop} {k : L}

/-- We keep the world and promise to admit at least the old public outputs.
Contravariance only has to hold relative to the seed in its own world. -/
theorem criterion (seed : k ≤ P k) (mono : Lattice.Monotone O)
    (factor : ∀ {x y}, O x = O y → P x = P y)
    (respects : ∀ {x y}, O x = O y → world x → world y)
    (contra : ∀ x, world x → O k ≤ O x → P x ≤ P k) (x : L) :
    (x = P x ∧ world x ∧ O (P k) ≤ O x) ↔
    world (P k) ∧ O (P k) ≤ O (P (P k)) ∧ x = P (P k) := by
  constructor
  · rintro ⟨eq, w, h⟩
    have upper := le_trans (le_of_eq eq) (contra x w (le_trans (mono seed) h))
    have e := le_antisymm (mono upper) h
    have forced := eq.trans (factor e)
    exact ⟨respects e w, le_trans h (mono (le_of_eq forced)), forced⟩
  · rintro ⟨w, h, rfl⟩
    have e := le_antisymm h (mono (contra _ w (mono seed)))
    exact ⟨factor e, respects e w, h⟩

end Abstract

section Switch

variable {B : Type} [UCMRA B] {GF : Type 1 → Type 1} [∀ X, UCMRA (GF X)]
  {U : Type 1 → Type 1} [InvIn GF U]
  {I M H : Type _} (S : Convention B GF I M H)
  {Expr State Obs : Type _} [Language Expr State Obs Empty] [ProgramG B GF State Empty]
  (β : Bound Ordinal.{0})
  (d : (I → iProp B GF) → Label Ordinal.{0} B GF U → iProp B GF) (e : H → Expr)
  {G G' : I × M × H → iProp B GF}

abbrev tickets (G : I × M × H → iProp B GF) := ticket S G

theorem mono : Lattice.Monotone (tickets S) := fun _ _ h _ _ =>
  forall_mono fun _ => wand_mono_right (h _)

theorem records (h : tickets S G ≤ tickets S G') : record S G ≤ record S G' :=
  fun i => exists_mono fun m => sep_mono_right <| sep_mono_right <| sep_mono_right (h i m)

theorem inputs (h : tickets S G ≤ tickets S G') (q) :
    input S (record S G) q ⊢ input S (record S G') q := by
  refine sep_mono_right <| sep_mono_right <| exists_mono fun j => exists_mono fun b => ?_
  cases b
  · exact .rfl
  · exact sep_mono_left (sep_mono_right (records S h j))

abbrev P := (Record.A S d e).plain β ∅
abbrev same (G X : I × M × H → iProp B GF) :=
  DecAgree β (d (record S X)) (d (record S G))

theorem solution (ok : (Record.A S d e).Consistent β ∅ G) (X) :
    let N := P S β d e G
    (X = (Record.A S d e).valid β ∅ X ∧ same S β d G X ∧ tickets S N ≤ tickets S X) ↔
      same S β d G N ∧ tickets S N ≤ tickets S (P S β d e N) ∧ X = P S β d e N := by
  rw [Exact.licence.fixed]
  have rec_eq : ∀ {x y}, tickets S x = tickets S y → record S x = record S y :=
    fun h => le_antisymm (records S (le_of_eq h)) (records S (le_of_eq h.symm))
  refine criterion ok.plain (mono S) (fun h => Record.factor S β d e (rec_eq h)) ?_ ?_ X
  · intro x y sameTickets w
    unfold same at *
    rwa [← rec_eq sameTickets]
  · intro x w sub
    exact Exact.transport (.of_decAgree w) (inputs S sub) (fun _ v => nomatch v)

/-- The old *whole* ticket is tested once, at the requested restoration.
It can use the restored target, cells, peer package and payload together. -/
def runs (G N : I × M × H → iProp B GF) : Prop :=
  ∀ i m a, S.admissible i m a →
    ticket S N i m ∗ input S (record S N) (i, m, a) ⊢
      pwp β (d (record S G)) ∅ ⊥ ⊤ (e a) (fun v => nomatch v)

theorem test {N} (w : same S β d G N) :
    tickets S N ≤ tickets S (P S β d e N) ↔ runs S β d e G N := by
  constructor
  · intro h i m a ok
    iintro ⟨Ht, Hi⟩
    iapply pwp_mono_fupdLe (.of_decAgree w) (CallSpec.le_refl _) subset_refl
    ihave H := h i m $$ Ht
    iapply H $$ %a %ok Hi
  · intro h i m
    have rev : DecAgree β (d (record S G)) (d (record S N)) := fun c r => (w c r).symm
    iintro Ht %a %ok Hi
    iapply pwp_mono_fupdLe (.of_decAgree rev) (CallSpec.le_refl _) subset_refl
    iapply h i m a ok $$ [$Ht $Hi]

theorem exists_iff (ok : (Record.A S d e).Consistent β ∅ G) :
    let N := P S β d e G
    (∃ X, X = (Record.A S d e).valid β ∅ X ∧ same S β d G X ∧ tickets S N ≤ tickets S X) ↔
      same S β d G N ∧ runs S β d e G N := by
  constructor
  · rintro ⟨x, hx⟩
    obtain ⟨w, h, _⟩ := (solution S β d e ok x).mp hx
    exact ⟨w, (test S β d e w).mp h⟩
  · rintro ⟨w, h⟩
    exact ⟨_, (solution S β d e ok _).mpr ⟨w, (test S β d e w).mpr h, rfl⟩⟩

end Switch

end NoStepIndex.CallStudy.Cover
