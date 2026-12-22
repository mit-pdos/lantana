import CallStudy.Record
import CallStudy.Probe

/-! A strict separation in the actual WP. The process record carries a
persistent permission and exclusive storage. The bare process ticket is
strictly stronger than its final wand. After packing they agree. -/
noncomputable section
namespace NoStepIndex.CallStudy.Repack
open Iris BI Iris.ProofMode Iris.Std.LawfulSet
open Iris.ProgramLogic Iris.ProgramLogic.Language
open Ordinals HeapLangNotation
open Machine (free bound post rank)
open Opaque Opaque.Action Switch Probe
open NoStepIndex.Tests.ProgramLogic.Knowledge.StoredTask (CellU Base CellGF WProp cellInv cellInv_acc)

abbrev S' : Convention Base CellGF Bool Unit Unit :=
  { Opaque.S with stack := fun i _ => if i then iprop(True) else packet }

abbrev decoder (R : Bool → WProp) := view (R false)
abbrev jobs := Record.A S' decoder (fun _ => check)
abbrev cert := jobs.known bound ∅
abbrev next := jobs.plain bound ∅ cert
abbrev result := test (view packet)

variable {G : Ix → WProp}

theorem pack_proc : packet ∗ G (q false) ⊢ record S' G false := by
  iintro ⟨Hp, Hg⟩
  iapply pack S' (m := ()) trivial
  isplitr
  · itrivial
  isplitl [Hp]
  · exact .rfl
  iintro %a -
  cases a
  iexact Hg

theorem process (h : permit ⊢ G (q false)) : record S' G false = packet := by
  apply Std.le_antisymm
  · iintro ⟨%m, -, -, H, -⟩
    cases m
    exact .rfl
  · iintro ⟨Hs, #Hp⟩
    iapply pack_proc
    isplitl [Hs]
    · unfold packet
      iframe Hs Hp
    · iapply h $$ Hp

theorem sched : record S' G true = G (q true) := by
  apply Std.le_antisymm
  · iintro ⟨%m, -, -, -, Ht⟩
    cases m
    iapply Ht $$ %() %trivial
  · iintro H
    iapply pack S' (m := ()) trivial
    isplitr
    · itrivial
    isplitr
    · simp only [↓reduceIte]
      itrivial
    iintro %a -
    cases a
    iexact H

theorem basic (i : Bool) : permit ⊢ cert (q i) :=
  Claims.known_of_plain fun _ _ => wand_intro (sep_elim_left.trans (authorize _))

theorem stable (g : jobs.Generated bound ∅ G) : record S' G false = packet :=
  process ((basic false).trans (g.known_le _))

theorem ready (R : Bool → WProp) : ⊢ input S' R (q true) := Opaque.raw R

theorem wait (R : Bool → WProp) : R true ⊢ input S' R (q false) := by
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

theorem scheduled : next (q true) ⊢ cert (q true) := by
  apply Claims.known_of_plain
  intro G gen
  change next (q true) ⊢ input S' (record S' G) (q true) -∗ test (decoder (record S' G))
  change (input S' (record S' cert) (q true) -∗ test (view (record S' cert false))) ⊢ _
  unfold decoder
  rw [stable gen, process (basic false)]
  exact wand_intro (sep_elim_left.trans (sep_emp.2.trans
    ((sep_mono_right (ready _)).trans wand_elim_left)))

theorem same : record S' next = record S' cert := by
  funext i
  cases i
  · exact (process ((basic false).trans Claims.known_plain)).trans (process (basic false)).symm
  · rw [sched, sched]
    exact Std.le_antisymm scheduled Claims.known_plain

theorem accepts : Record.Accepts S' next (record S' cert) :=
  (Record.accepts_iff S').mpr (Std.le_of_eq same)

theorem complete :
    next = jobs.plain bound ∅ next ∧ next = jobs.valid bound ∅ next ∧
      Lattice.knownAt next (jobs.valid bound ∅) = next := by
  have h := Record.complete S' bound decoder (fun _ => check) accepts
  exact ⟨h.1, h.2.1, h.2.2.1⟩

theorem ordinary : ⊢ next (q false) := by
  iintro ⟨-, -, %j, %b, Ho, %hp⟩
  change j = true ∧ (b = true ∨ false = true) at hp
  obtain ⟨rfl, rfl | h⟩ := hp
  · simp only [offer, ↓reduceIte]
    icases Ho with ⟨-, %m, -, -, -, Ht⟩
    cases m
    ihave Hk := Ht $$ %() %trivial
    ihave Hw := Claims.known_plain (A := jobs) (c := q true) $$ Hk
    iapply Hw
    iapply ready _
  · contradiction

theorem costly : ¬ (slot ⊢ cert (q false)) := by
  intro h
  have first := h.trans ((Lattice.generated_top (V := jobs.valid bound ∅)).known_le_apply
    (q false))
  rw [Claims.valid_eq, empty_step] at first
  have give : ⊢ input S' (record S' ⊤) (q false) := by
    refine Entails.trans ?_ (wait _)
    rw [sched, Lattice.pi_top_eq]
    exact true_intro
  exact impossible _ (sep_emp.2.trans ((sep_mono first give).trans wand_elim_left))

theorem strict : ¬ (ticket S' next false () ⊢ ticket S' cert false ()) := by
  intro convert
  have h : ⊢ ticket S' next false () := by
    iintro %a -
    cases a
    iapply ordinary
  apply costly
  refine affine.trans ?_
  have take : ticket S' cert false () ⊢ cert (q false) := by
    iintro Ht
    iapply Ht $$ %() %trivial
  exact (h.trans convert).trans take


theorem ranked : jobs.AtRank rank where
  toProgramRank := program
  decBelow G h := fits_view (by
    refine Fits.exists fun _ => (fits_true _).sep <| (fits_true _).sep <| Fits.sep ?_ <|
      Fits.forall fun _ => (fits_pure _ _).wand (h _)
    exact (fits_pointsTo _ _ _).sep (fits_pointsTo _ _ _))
  fits_pre G h q := by
    refine (fits_true _).sep <| (fits_true _).sep <| Fits.exists fun j =>
      Fits.exists fun b => Fits.sep ?_ (fits_pure _ _)
    cases b
    · exact fits_true _
    · refine (fits_true _).sep <| Fits.exists fun _ => (fits_true _).sep <|
        (fits_true _).sep <| Fits.sep ?_ <| Fits.forall fun _ => (fits_pure _ _).wand (h _)
      cases j
      · exact (fits_pointsTo _ _ _).sep (fits_pointsTo _ _ _)
      · exact fits_true _
  fits_post _ _ _ v := nomatch v

theorem storable :
    FitsAll rank next ∧
    Storable (Probe.read (record S' cert false)) Rank.zero (record S' next false) :=
  ⟨Exact.fits_next ranked, ⟨.cell ⟨0⟩, congrFun same.symm false⟩⟩

abbrev handle := cellInv ⊤ Rank.zero ⟨0⟩

theorem allocate :
    packet ⊢ fupd bound (decoder (record S' cert)) ⊤ ⊤ handle := by
  exact (Std.le_of_eq (process (basic false)).symm).trans
    (invAt_alloc (D := Probe.read (record S' cert false)) (CellU.cell ⟨0⟩) ⊤)

/-- Recover the scheduler's ability to run from an actual registered
process, and return the record to the invariant. -/
theorem run : handle ⊢ test (decoder (record S' cert)) := by
  iintro #I
  iapply fupd_gwp
  imod cellInv_acc (D := Probe.read (record S' cert false)) subset_refl $$ I with ⟨Hr, Hclose⟩
  have unpack : record S' cert false ⊢ packet := Std.le_of_eq (process (basic false))
  icases unpack $$ Hr with ⟨Hs, #Hp⟩
  imod Hclose $$ [Hs]
  · iapply pack_proc
    isplitl [Hs]
    · unfold packet
      iframe Hs Hp
    · iapply basic false $$ Hp
  imodintro
  iapply authorize $$ Hp

theorem inhabited :
    ∃ b : Base, ✓ b ∧ ((ownBase b : WProp) ⊢
      |==> fupd bound (decoder (record S' cert)) ⊤ ⊤ handle) := by
  obtain ⟨b, hb, init⟩ := real_packet
  exact ⟨b, hb, init.trans (bupd_mono allocate)⟩

end NoStepIndex.CallStudy.Repack
