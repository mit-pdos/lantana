import CallStudy.Sites
import CallStudy.Probe

/-! The same lock may contain a parked process or a pinned scheduler.
The visibility condition can hold even when the complete record condition
fails. Both sites own an exclusive marker and a duplicable permission.
The process park also carries the permission at a live crossing. -/
noncomputable section
namespace NoStepIndex.CallStudy.TwoSlots
open Iris BI Iris.ProofMode Iris.Std.LawfulSet
open Iris.ProgramLogic Iris.ProgramLogic.Language
open Ordinals HeapLangNotation
open Machine (free bound post rank)
open Opaque Opaque.Action Switch Probe
open NoStepIndex.Tests.ProgramLogic.Knowledge.StoredTask (CellU Base CellGF WProp cellInv cellInv_acc)

abbrev protocol : Convention Base CellGF Bool Unit Unit :=
  { Opaque.S with park := fun _ j => if j then iprop(True) else permit }

abbrev mark (b : Bool) := if b then Machine.stack .proc else slot
abbrev frame (b : Bool) := iprop(mark b ∗ permit)
abbrev decoder (Z : Bool → WProp) := view iprop(Z false ∨ Z true)
abbrev jobs := Sites.family protocol id frame decoder (fun _ => check)
abbrev mem := Sites.memory protocol id frame
abbrev obs := Sites.see protocol id frame
abbrev original := jobs.known bound ∅
abbrev solution := jobs.plain bound ∅ original
abbrev arm (G : Ix → WProp) := iprop(mem G false ∨ mem G true)

variable {G : Ix → WProp}

theorem reduced (i : Bool) : record protocol G i = G (q i) := by
  apply Std.le_antisymm
  · iintro ⟨%m, -, -, -, Ht⟩
    cases m
    iapply Ht $$ %() %trivial
  · iintro H
    iapply pack protocol (m := ()) trivial
    isplitr
    · itrivial
    isplitr
    · itrivial
    iintro %a -
    cases a
    iexact H

theorem paid (i : Bool) : permit ⊢ original (q i) :=
  Claims.known_of_plain fun _ _ => wand_intro (sep_elim_left.trans (authorize _))

theorem stable {G : Ix → WProp} (g : jobs.Generated bound ∅ G) : mem G = frame := by
  funext b
  change iprop(frame b ∗ record protocol G b) = frame b
  rw [reduced]
  apply Std.le_antisymm sep_elim_left
  iintro ⟨Hm, #Hp⟩
  isplitl [Hm]
  · unfold frame
    iframe Hm Hp
  · iapply ((paid b).trans (g.known_le (q b))) $$ Hp

theorem raw (R : Bool → WProp) : ⊢ input protocol R (q true) := by
  istart
  isplitr
  · itrivial
  isplitr
  · itrivial
  iexists false, false
  isplit
  · iapply leave protocol
    itrivial
  · ipureintro
    exact ⟨rfl, .inr rfl⟩

theorem live (R : Bool → WProp) : R true ⊢ input protocol R (q false) := by
  iintro H
  isplitr
  · itrivial
  isplitr
  · itrivial
  iexists true, true
  isplitl [H]
  · simp only [offer, ↓reduceIte]
    isplitr
    · itrivial
    · iexact H
  · ipureintro
    exact ⟨rfl, .inl rfl⟩

/-- The raw exit tests the scheduler on an empty input. -/
theorem on_scheduler : solution (q true) ⊢ original (q true) := by
  apply Claims.known_of_plain
  intro G g
  change (input protocol (record protocol original) (q true) -∗ test (decoder (mem original))) ⊢
    input protocol (record protocol G) (q true) -∗ test (decoder (mem G))
  rw [stable g, stable (G := original) Claims.generated_known]
  exact wand_intro (sep_elim_left.trans (sep_emp.2.trans
    ((sep_mono_right (raw _)).trans wand_elim_left)))

theorem smaller : obs solution ≤ obs original := by
  apply (Sites.le_iff protocol id frame).mpr
  constructor
  · intro l
    unfold Sites.memory
    rw [reduced, reduced]
    iintro ⟨⟨Hm, #Hp⟩, -⟩
    isplitl [Hm]
    · unfold frame
      iframe Hm Hp
    · iapply paid $$ Hp
  · intro i a j
    unfold Sites.crossing
    simp only [offer, ↓reduceIte, reduced]
    refine sep_mono_left ?_
    cases j
    · change permit ∗ solution (q false) ⊢ permit ∗ original (q false)
      iintro ⟨#Hp, -⟩
      isplit
      · iexact Hp
      · iapply paid $$ Hp
    · exact sep_mono_right on_scheduler

theorem same : obs solution = obs original :=
  Std.le_antisymm smaller (Sites.monotone protocol id frame
    (show original ≤ solution from fun _ => Claims.known_plain))

theorem exact_at_both_sites :
    original ≤ solution ∧ solution = jobs.valid bound ∅ solution ∧
      Lattice.knownAt solution (jobs.valid bound ∅) = solution :=
  Sites.complete protocol id frame bound decoder (fun _ => check)
    (G := original) (Lattice.known_consistent (V := jobs.valid bound ∅)) smaller

theorem ordinary : ⊢ solution (q false) := by
  iintro ⟨-, -, %j, %b, Ho, %hp⟩
  change j = true ∧ (b = true ∨ false = true) at hp
  obtain ⟨rfl, rfl | h⟩ := hp
  · simp only [offer, ↓reduceIte, reduced]
    icases Ho with ⟨-, Hk⟩
    ihave Hw := Claims.known_plain (A := jobs) (c := q true) $$ Hk
    iapply Hw
    iapply raw _
  · contradiction

theorem cannot_pack : ¬ Record.Accepts protocol solution (record protocol original) := by
  intro h
  have sub := (Record.accepts_iff protocol).mp h false
  rw [reduced, reduced] at sub
  have first := (ordinary.trans sub).trans
    ((Lattice.generated_true (V := jobs.valid bound ∅)).known_le_apply (q false))
  rw [Claims.valid_eq, empty_step] at first
  have give : ⊢ input protocol (record protocol (fun _ => iprop(True))) (q false) := by
    refine Entails.trans ?_ (live _)
    rw [reduced]
    exact true_intro
  exact impossible _ (affine.trans (emp_sep.2.trans ((sep_mono first give).trans wand_elim_left)))


theorem rank_record (h : FitsAll rank G) (b : Bool) : Fits rank (record protocol G b) := by
  rw [reduced]
  exact h _

theorem rank_mem (h : FitsAll rank G) (b : Bool) : Fits rank (mem G b) := by
  refine Fits.sep (Fits.sep ?_ (fits_pointsTo _ _ _)) (rank_record h b)
  cases b <;> exact fits_pointsTo _ _ _

theorem ranked : jobs.AtRank rank where
  toProgramRank := program
  decBelow G h := fits_view ((rank_mem h false).or (rank_mem h true))
  fits_pre G h q := by
    refine (fits_true _).sep <| (fits_true _).sep <| Fits.exists fun j =>
      Fits.exists fun b => Fits.sep ?_ (fits_pure _ _)
    cases b
    · exact fits_true _
    · refine Fits.sep ?_ (rank_record h j)
      cases j
      · exact fits_pointsTo _ _ _
      · exact fits_true _
  fits_post _ _ _ v := nomatch v

theorem same_arm : arm original = arm solution :=
  congrArg (fun f : Bool → WProp => iprop(f false ∨ f true))
    (show mem original = mem solution from funext fun i => congrFun same.symm (.inl i))

theorem stored :
    FitsAll rank solution ∧ Storable (Probe.read (arm original)) Rank.zero (arm solution) :=
  ⟨Exact.fits_next ranked, ⟨.cell ⟨0⟩, same_arm⟩⟩

abbrev handle := cellInv ⊤ Rank.zero ⟨0⟩
abbrev world := view (arm original)

theorem access : handle ⊢ fupd bound world ⊤ (⊤ \ ⊤)
    iprop(arm solution ∗ (arm solution -∗ fupd bound world (⊤ \ ⊤) ⊤ emp)) := by
  rw [← same_arm]
  exact cellInv_acc (D := Probe.read (arm original)) subset_refl

theorem allocate (b : Bool) : frame b ⊢ fupd bound world ⊤ ⊤ handle := by
  refine Entails.trans ?_ (invAt_alloc (D := Probe.read (arm original)) (CellU.cell ⟨0⟩) ⊤)
  change frame b ⊢ arm original
  unfold arm
  rw [stable (G := original) Claims.generated_known]
  cases b
  · exact or_intro_l
  · exact or_intro_r

/-- The external process marker excludes the parked arm. The contents of
the running arm supply the permission for the replacement. The new process
wand is an opaque hypothesis, and the old scheduler record leaves intact. -/
theorem exchange :
    handle ∗ mark false ∗ solution (q false) ⊢
      fupd bound world ⊤ ⊤ iprop(mark true ∗ solution (q true)) := by
  iintro ⟨#I, Hm, Hnew⟩
  imod access $$ I with ⟨(Hpark | Hrun), Hclose⟩
  · icases Hpark with ⟨⟨Hm', -⟩, -⟩
    iapply false_elim
    have bad : mark false ∗ mark false ⊢ False := Machine.exclusive _
    iapply bad $$ [$Hm $Hm']
  · icases Hrun with ⟨⟨Hm', #Hp⟩, Hs⟩
    imod Hclose $$ [Hm Hnew]
    · ileft
      unfold mem Sites.memory
      simp only [reduced, id]
      isplitl [Hm]
      · unfold frame
        iframe Hm Hp
      · iexact Hnew
    imodintro
    isplitl [Hm']
    · iexact Hm'
    · have take : record protocol solution (id true) ⊢ solution (q true) :=
        Std.le_of_eq (reduced _)
      iapply take $$ Hs

theorem dispatch : handle ∗ slot ⊢ test world := by
  iintro ⟨#I, Hm⟩
  imod exchange $$ [Hm] with ⟨-, Hs⟩
  · isplitl []
    · iexact I
    isplitl [Hm]
    · have h : slot ⊢ mark false := .rfl
      iapply h $$ Hm
    · iapply ordinary
  iapply Hs
  iapply raw _

theorem startup :
    ∃ b : Base, ✓ b ∧ ((ownBase b : WProp) ⊢ test world) := by
  obtain ⟨b, hb, h⟩ := Boot.inhabited false false
  refine ⟨b, hb, h.trans ?_⟩
  iintro ⟨-, -, Hu, ⟨Hs, Ht, -⟩, -⟩
  imod Probe.freeze $$ Hu with #Hp
  imod allocate true $$ [Ht] with #I
  · isplitl [Ht]
    · have h : Machine.stack .proc ⊢ mark true := .rfl
      iapply h $$ Ht
    · iexact Hp
  iapply dispatch $$ [$I $Hs]


theorem safe : Adequate check true (fun _ => True) := by
  obtain ⟨b, hb, h⟩ := startup
  have ok : ⊢ (stateInterp (B := Base) (GF := CellGF) (Val := Empty) true) := true_intro
  refine pwp_adequacy (β := bound) (initial_ownBase hb)
    (bupd_exists_intro_trans world (Entails.trans ?_ fupd_intro))
  exact emp_sep.2.trans (sep_mono ok (h.trans (gwp_mono fun v => nomatch v)))

end NoStepIndex.CallStudy.TwoSlots
