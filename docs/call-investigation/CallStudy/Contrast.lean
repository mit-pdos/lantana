import CallStudy.Opaque
import CallStudy.Paired

/-! Keep the same language, resources, decoder and two-role protocol. This time
tie two literal equations. The process has a free record while the scheduler
still needs evidence to run the check. -/
noncomputable section
namespace NoStepIndex.CallStudy.Contrast
open Iris BI Iris.ProofMode
open Switch Paired Opaque
open Machine (free rank)
open NoStepIndex.Tests.ProgramLogic.Knowledge.StoredTask (WProp)

abbrev W : Ix → WProp := fun _ => checkWP
abbrev F := side S W

variable {R X Y : Bool → WProp}

theorem pack_cheap {i : Bool} :
    ticket S (kont S W R) i () ⊢ F R i := by
  iintro H
  iapply pack S (m := ()) trivial
  isplitr
  · itrivial
  isplitr
  · itrivial
  iexact H

theorem supply (R : Bool → WProp) (i : Bool) : checkWP ⊢ F R i := by
  refine Entails.trans ?_ pack_cheap
  iintro H %a - -
  iexact H

theorem scheduler (eq : Y = F X) : Y true ⊣⊢ checkWP := by
  rw [eq]
  refine ⟨?_, supply X true⟩
  iintro ⟨%m, -, -, -, Ht⟩
  cases m
  iapply Ht $$ %() %trivial
  iapply raw X

theorem costly : ¬ (⊢ checkWP) := by
  intro h
  have k : ⊢ K (q false) :=
    Claims.known_of_plain fun _ _ => wand_intro (sep_elim_left.trans h)
  apply no_free_ticket
  iintro %a -
  cases a
  iapply k


/-- A literal bridge for this example. The incoming scheduler provides
exactly the WP needed to reconstruct the old process input. -/
theorem feed (eq : Y = F X) :
    input S Y (q false) ⊢ input S (record S K) (q false) := by
  have k : checkWP ⊢ K (q true) :=
    Claims.known_of_plain fun _ _ => wand_intro sep_elim_left
  iintro ⟨-, -, %j, %b, Ho, %hp⟩
  change j = true ∧ (b = true ∨ false = true) at hp
  obtain ⟨rfl, rfl | h⟩ := hp
  · simp only [offer, ↓reduceIte]
    icases Ho with ⟨-, Hy⟩
    iapply live
    iapply k
    iapply (scheduler eq).1 $$ Hy
  · contradiction

/-- Consume the original opaque wand. This conversion uses no proof of its body. -/
theorem fold_original (hx : X = F Y) (hy : Y = F X) :
    ticket S P false () ⊢ X false := by
  rw [hx]
  refine Entails.trans ?_ pack_cheap
  iintro H %a %ok HI
  cases a
  iapply H $$ %() %ok
  iapply feed hy $$ HI

theorem separation (hx : X = F Y) (hy : Y = F X) :
    ¬ (X false ⊢ ticket S K false ()) :=
  fun h => no_deposit ((fold_original hx hy).trans h)


theorem fits_check : Fits rank checkWP := by
  haveI : DecBelow D rank := ⟨fun _ _ => fits_true _⟩
  refine fits_pwp (Std.le_refl rank) (Rank.lt_succ _) ⟨?_, fun w => nomatch w⟩
    inferInstance (fun w => nomatch w)
  intro b
  cases b
  · rw [bad_state]
    exact fits_pointsTo _ _ _
  · exact fits_true _

theorem fits_side (R : Bool → WProp) (h : FitsAll rank R) : FitsAll rank (F R) := by
  intro i
  refine Fits.exists fun _ => (fits_true _).sep <| (fits_true _).sep <|
    (fits_true _).sep <| Fits.forall fun a => (fits_true _).wand <| Fits.wand ?_ fits_check
  refine (fits_true _).sep <| (fits_true _).sep <|
    Fits.exists fun j => Fits.exists fun b => Fits.sep ?_ (fits_pure _ _)
  cases b
  · exact fits_true _
  · exact (fits_true _).sep (h j)

theorem witness :
    ∃ X Y, X = F Y ∧ Y = F X ∧ FitsAll rank X ∧ FitsAll rank Y ∧
      (⊢ X false) ∧ (Y true ⊣⊢ checkWP) ∧ (free ⊢ Y true) ∧ ¬ (⊢ Y true) := by
  let seed : Bool → WProp := fun _ => checkWP
  let X := solution F F seed
  have hx : X = F (F X) := (solve (anti S W) (anti S W) (p := seed) (s := seed)
    (supply _) (supply _) (supply _)).1
  have hf := fits_pair (anti S W) (anti S W) (p := seed)
    (fun _ => fits_check) fits_side fits_side
  have hs := scheduler (X := X) (Y := F X) rfl
  exact ⟨X, F X, hx, rfl, hf.1, hf.2, relay.trans (fold_original hx rfl), hs,
    authorized.trans hs.2, fun h => costly (h.trans hs.1)⟩

end NoStepIndex.CallStudy.Contrast
