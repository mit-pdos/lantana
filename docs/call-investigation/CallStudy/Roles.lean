import CallStudy.Record
import CallStudy.Probe

/-! Changing just the role stored by the decoder can decide existence.
Both roles run the same nonreturning check. -/
noncomputable section
namespace NoStepIndex.CallStudy.Roles
open Iris BI Iris.ProofMode Iris.Std.LawfulSet
open Iris.ProgramLogic Iris.ProgramLogic.Language
open Ordinals HeapLangNotation
open Machine (free bound post rank)
open Opaque Opaque.Action Switch Probe
open NoStepIndex.Tests.ProgramLogic.Knowledge.StoredTask (CellU Base CellGF WProp cellInv cellInv_acc)

abbrev table (x y : WProp) : Ix → WProp := fun q => if q.1 then y else x
abbrev jobs (d : (Ix → WProp) → Decoder) := chain Opaque.S d (fun _ => check)
abbrev proc (G : Ix → WProp) := G (q false)
abbrev sched (G : Ix → WProp) := G (q true)

variable {G : Ix → WProp} {d : (Ix → WProp) → Decoder}

theorem scheduler : (jobs d).plain bound ∅ G (q true) = test (d G) := by
  apply Std.le_antisymm
  · exact sep_emp.2.trans ((sep_mono_right (Opaque.raw _)).trans wand_elim_left)
  · exact wand_intro sep_elim_left

theorem process : (jobs d).plain bound ∅ G (q false) = iprop(sched G -∗ test (d G)) := by
  apply Std.le_antisymm
  · exact wand_mono_left Opaque.live
  · refine wand_mono_left ?_
    iintro ⟨-, -, %j, %b, Ho, %hp⟩
    change j = true ∧ (b = true ∨ false = true) at hp
    obtain ⟨rfl, rfl | h⟩ := hp
    · simp only [offer, ↓reduceIte]
      icases Ho with ⟨-, %m, -, -, -, Ht⟩
      cases m
      iapply Ht $$ %() %trivial
    · contradiction

/-- Every solution must give the process the identity wand, and the
scheduler precisely the check. This computation uses the raw case. -/
theorem normal :
    G = (jobs d).valid bound ∅ G ↔ G = table iprop(True) (test (d G)) := by
  rw [Exact.licence.fixed]
  have reduce (hs : sched G = test (d G)) :
      (jobs d).plain bound ∅ G = table iprop(True) (test (d G)) := by
    funext i
    rcases i with ⟨b, ⟨⟩, ⟨⟩⟩
    cases b
    · change (jobs d).plain bound ∅ G (q false) = iprop(True)
      rw [process, hs]
      exact Std.le_antisymm true_intro (affine.trans wand_rfl)
    · exact scheduler
  constructor
  · intro eq
    exact eq.trans (reduce ((congrFun eq (q true)).trans scheduler))
  · intro eq
    exact eq.trans (reduce (congrFun eq (q true))).symm

/-- All negative feedback has reduced to a single parameter Y.
The right side still recomputes its own decoder. -/
theorem exists_iff :
    (∃ G, G = (jobs d).valid bound ∅ G) ↔
      ∃ Y, Y = test (d (table iprop(True) Y)) := by
  constructor
  · rintro ⟨G, eq⟩
    have e := normal.mp eq
    exact ⟨test (d G), congrArg (fun t => test (d t)) e⟩
  · rintro ⟨Y, eq⟩
    exact ⟨_, normal.mpr (congrArg (table iprop(True)) eq)⟩

/-- An arbitrary observation of the process alone, including a nonlinear
one, now gives an exact and unique solution. -/
theorem unique_left (f : WProp → Decoder) :
    let A := jobs (fun G => f (proc G))
    let X := table iprop(True) (test (f iprop(True)))
    X = A.valid bound ∅ X ∧ ∀ G, G = A.valid bound ∅ G → G = X := by
  refine ⟨normal.mpr rfl, ?_⟩
  intro G eq
  have h := normal.mp eq
  have he : proc G = iprop(True) := congrFun h (q false)
  exact h.trans (congrArg (fun t => table iprop(True) (test (f t))) he)

abbrev box (a : WProp) := view iprop(slot ∗ □ a)
abbrev saveP (G : Ix → WProp) := box (proc G)
abbrev saveS (G : Ix → WProp) := box (sched G)

theorem right_impossible : ¬ ∃ G, G = (jobs saveS).valid bound ∅ G := by
  intro h
  obtain ⟨Y, eq⟩ := exists_iff.mp h
  exact no_boxed Y eq

theorem frozen (w : Decoder) : ∃ G, G = (jobs (fun _ => w)).valid bound ∅ G :=
  ⟨table iprop(True) (test w), normal.mpr rfl⟩

abbrev initial := (jobs saveP).known bound ∅
abbrev solved := table iprop(True) (test (box iprop(True)))

theorem left_exact : solved = (jobs saveP).valid bound ∅ solved :=
  (unique_left box).1

theorem no_update : ¬ (slot ⊢ fupd bound (saveP solved) ⊤ ⊤ (proc initial)) := by
  intro h
  have first := (Lattice.generated_true (V := (jobs saveP).valid bound ∅)).known_le_apply
    (q false)
  rw [Claims.valid_eq, empty_step] at first
  have give : ⊢ input Opaque.S (record Opaque.S (fun _ => iprop(True))) (q false) :=
    true_intro.trans (Opaque.live (G := fun _ => iprop(True)))
  have step := sep_emp.2.trans ((sep_mono first give).trans wand_elim_left)
  exact impossible _ (h.trans ((fupd_mono step).trans fupd_wpPre))

theorem no_initial : ¬ (slot ⊢ proc initial) := fun h => no_update (h.trans fupd_intro)

/-- Transporting all old updates would let us install the new body and
withdraw the old one at the same label. -/
theorem no_transport : ¬ FUpdLe bound (saveP initial) bound (saveP solved) := by
  intro move
  apply no_update
  iintro Hs
  imod invAt_alloc (D := Probe.read iprop(slot ∗ □ (True : WProp)))
    (r := Rank.zero) (CellU.cell ⟨0⟩) ⊤ $$ [Hs] with #I
  · isplitl [Hs]
    · iexact Hs
    · imodintro
      itrivial
  imod move.invAt_acc (D := Probe.read iprop(slot ∗ □ proc initial))
    (CellU.cell ⟨0⟩) subset_refl $$ I with ⟨⟨Hs, #H⟩, Hclose⟩
  imod Hclose $$ [Hs]
  · isplitl [Hs]
    · iexact Hs
    · iexact H
  imodintro
  iexact H

theorem changed : ¬ DecAgree bound (saveP initial) (saveP solved) :=
  fun h => no_transport (.of_decAgree h)

theorem no_completion : ¬ ∃ G, G = (jobs saveP).valid bound ∅ G ∧
    DecAgree bound (saveP initial) (saveP G) := by
  rintro ⟨G, eq, same⟩
  rw [(unique_left box).2 G eq] at same
  exact changed same

end NoStepIndex.CallStudy.Roles
