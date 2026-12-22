import CallStudy.Cover
import CallStudy.Probe

/-! Test the least obligations forced by a program. A fixed decoder gives
a complete test for contracts antitone in the offered evidence. -/

noncomputable section
namespace NoStepIndex.CallStudy.Demand
open Iris BI Iris.ProofMode Iris.ProgramLogic
open Lattice
open Std (le_trans)
open Ordinals (Ordinal)

section Test

variable {L D : Type _} [CompleteLattice L]
  {F : L → L} {d : L → D} {P : D → L → L} {x : L}

/-- Producers F specify promises the chosen world must support. -/
def works (F : L → L) (P : D → L → L) (d : L → D) (x : L) :=
  F x ≤ x ∧ x ≤ P (d x) x

theorem sufficient (mono : Monotone F) (ok : lfp F ≤ P (d (lfp F)) (lfp F)) :
    works F P d (lfp F) := ⟨lfp_fold mono, ok⟩

/-- Keep the candidate's decoder, even when its table can be shrunk. -/
theorem necessary (contra : ∀ w a b, a ≤ b → P w b ≤ P w a) (ok : works F P d x) :
    lfp F ≤ P (d x) (lfp F) :=
  have lo := lfp_ind ok.1
  le_trans lo (le_trans ok.2 (contra _ _ _ lo))

theorem fixed_iff (mono : Monotone F) (contra : ∀ w a b, a ≤ b → P w b ≤ P w a) (w : D) :
    (∃ x, works F P (fun _ => w) x) ↔ lfp F ≤ P w (lfp F) :=
  ⟨fun ⟨_, h⟩ => necessary contra h, fun h => ⟨_, sufficient mono h⟩⟩

end Test

section Convention

open Switch

variable {B : Type} [UCMRA B] {GF : Type 1 → Type 1} [∀ X, UCMRA (GF X)]
  {U : Type 1 → Type 1} [InvIn GF U]
  {I M H : Type _} (S : Convention B GF I M H)
  {Expr State Obs : Type _} [Language Expr State Obs Empty] [ProgramG B GF State Empty]
  (β : Bound Ordinal.{0}) (e : H → Expr)
  {F : (I × M × H → iProp B GF) → I × M × H → iProp B GF}

abbrev frozen (w : Label Ordinal.{0} B GF U → iProp B GF) :=
  (chain S (fun _ => w) e).plain β ∅

theorem contra (w : Label Ordinal.{0} B GF U → iProp B GF) (X Y) (sub : X ≤ Y) :
    frozen S β e w Y ≤ frozen S β e w X :=
  fun q => wand_mono_left (Cover.inputs S (Cover.mono S sub) q)

theorem switch_iff (mono : Monotone F) (w : Label Ordinal.{0} B GF U → iProp B GF) :
    (∃ X, F X ≤ X ∧ (chain S (fun _ => w) e).Consistent β ∅ X) ↔
    lfp F ≤ frozen S β e w (lfp F) := by
  rw [← fixed_iff mono (contra S β e) w]
  exact ⟨fun ⟨X, a, b⟩ => ⟨X, a, b.plain⟩,
    fun ⟨X, a, b⟩ => ⟨X, a, Exact.licence.postfixed.mpr b⟩⟩

theorem switch_bound {X} (d : (I × M × H → iProp B GF) → Label Ordinal.{0} B GF U → iProp B GF)
    (issue : F X ≤ X) (ok : (chain S d e).Consistent β ∅ X) :
    lfp F ≤ frozen S β e (d X) (lfp F) :=
  necessary (d := d) (x := X) (contra S β e) ⟨issue, ok.plain⟩

end Convention

section Disagreement

open Opaque Opaque.Action Probe Switch
open Machine (bound)
open NoStepIndex.Tests.ProgramLogic.Knowledge.StoredTask (CellU Base CellGF WProp)

/-- The check needs one permission. Either role can carry it. Only
live exchanges are allowed, and the peer is the opposite role. -/
abbrev pair : Convention Base CellGF Bool Unit Unit :=
  { Opaque.S with payload := fun i _ j b => iprop(⌜j = !i ∧ b = true⌝) }

abbrev jobs (d : (Ix → WProp) → Decoder) := chain pair d (fun _ => check)

theorem formula (d : (Ix → WProp) → Decoder) (X : Ix → WProp) (b : Bool) :
    (jobs d).plain bound ∅ X (q b) = iprop(X (q (!b)) -∗ test (d X)) := by
  apply Std.le_antisymm
  · apply wand_mono_left
    iintro H
    isplitr
    · itrivial
    isplitr
    · itrivial
    iexists (!b), true
    isplitl [H]
    · iapply park_caller pair pair (m := ()) trivial
      isplitr
      · itrivial
      isplitr
      · itrivial
      isplitr
      · itrivial
      iintro %a -
      cases a
      iexact H
    · ipureintro
      exact ⟨rfl, rfl⟩
  · apply wand_mono_left
    iintro ⟨-, -, %j, %back, Ho, %hp⟩
    change j = !b ∧ back = true at hp
    obtain ⟨rfl, rfl⟩ := hp
    simp only [offer, ↓reduceIte]
    icases Ho with ⟨-, %m, -, -, -, Ht⟩
    cases m
    iapply Ht $$ %() %trivial

def paidBy (payer : Bool) (i : Ix) : WProp :=
  if payer = i.1 then permit else iprop(True)

theorem either (d : (Ix → WProp) → Decoder) (payer : Bool) :
    (jobs d).Consistent bound ∅ (paidBy payer) := by
  apply Exact.licence.postfixed.mpr
  rintro ⟨b, ⟨⟩, ⟨⟩⟩
  change paidBy payer (q b) ⊢ (jobs d).plain bound ∅ (paidBy payer) (q b)
  rw [formula]
  cases payer <;> cases b
  · exact wand_intro (sep_elim_left.trans (authorize _))
  · exact wand_intro (sep_elim_right.trans (authorize _))
  · exact wand_intro (sep_elim_right.trans (authorize _))
  · exact wand_intro (sep_elim_left.trans (authorize _))

/-- No choice of decoder, and no larger table, lets both roles rely
on the other to supply the permission. -/
theorem conflict (d : (Ix → WProp) → Decoder) :
    ¬ ∃ X, paidBy true ≤ X ∧ paidBy false ≤ X ∧ (jobs d).Consistent bound ∅ X := by
  rintro ⟨X, a, b, ok⟩
  have h := ok.plain (q false)
  unfold jobs at h
  rw [formula] at h
  have freeL : ⊢ X (q false) := true_intro.trans (a (q false))
  have freeR : ⊢ X (q true) := true_intro.trans (b (q true))
  exact insufficient _ (affine.trans (emp_sep.2.trans
    ((sep_mono (freeL.trans h) freeR).trans wand_elim_left)))

end Disagreement

end NoStepIndex.CallStudy.Demand
