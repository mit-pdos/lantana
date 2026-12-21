import CallStudy.Boot
import NoStepIndex.ProgramLogic.Knowledge.Positions

/-! Even an inhabited, nonreturning, two-role interface at a constant decoder
can distinguish a universally certified ticket from its final-world wand. -/
noncomputable section
namespace NoStepIndex.CallStudy.Opaque
open Iris BI Iris.ProofMode Iris.Std.LawfulSet
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Ordinals Switch
open Machine (free bound post exclusive)
open NoStepIndex.Tests.ProgramLogic.Knowledge.StoredTask (CellU Base CellGF WProp)

inductive Action where
  | check | spin
open Action

inductive Step : Action × Bool → List Unit → Action × Bool × List Action → Prop where
  | ok : Step (check, true) [] (spin, true, [])
  | loop (b) : Step (spin, b) [] (spin, b, [])

instance : Language Action Bool Unit Empty where
  primStep := Step
  toVal _ := none
  ofVal w := nomatch w
  coe_of_toVal_eq_some := by intros; contradiction
  toVal_coe w := nomatch w
  val_stuck _ := rfl

scoped instance : ProgramG Base CellGF Bool Empty where
  stateInterp b := if b then iprop(True) else free
  forkPost w := nomatch w

theorem forever : spin -ᵖ-> spin where
  safe b := ⟨_, _, _, Step.loop b⟩
  deterministic s := by cases s; exact ⟨rfl, rfl, rfl, rfl⟩

abbrev D : Label Ordinal.{0} Base CellGF CellU → WProp := fun _ => iprop(True)
abbrev checkWP := pwp bound D ∅ ⊥ ⊤ check post

theorem bad_state : (stateInterp (B := Base) (GF := CellGF) (Val := Empty) false) = free := rfl

theorem authorized : free ⊢ checkWP := by
  refine Entails.trans ?_ wpPre_gwp
  rw [wpPre_of_toVal_none (e := check) rfl]
  iintro H %σ Hσ
  cases σ
  · iapply false_elim
    rw [bad_state]
    iapply exclusive ⟨0⟩
    isplitl [H]
    · iexact H
    · iexact Hσ
  · imod fupd_mask_subset (β := bound) (d := D) empty_subset with Hclose
    imodintro
    isplitr
    · ipureintro
      exact ⟨_, _, _, _, Step.ok⟩
    iintro %obs %e %σ' %efs %s
    cases s
    imod Hclose
    imodintro
    isplitl [Hσ]
    · iexact Hσ
    isplitr
    · iapply gwp_of_pure_step_self forever
    · iempintro

abbrev Ix := Bool × Unit × Unit
abbrev q (i : Bool) : Ix := (i, (), ())

/-- A process needs a scheduler record. The scheduler also accepts a raw
exit. Both resume at the same code. -/
abbrev S : Convention Base CellGF Bool Unit Unit where
  good _ _ := True
  cells _ _ := iprop(True)
  stack _ _ := iprop(True)
  admissible _ _ _ := True
  restored _ _ _ := iprop(True)
  park _ _ := iprop(True)
  raw _ _ := iprop(True)
  payload i _ j b := iprop(⌜j = !i ∧ (b = true ∨ i = true)⌝)

abbrev A := chain S (fun _ => D) (fun _ => check)
abbrev K := A.known bound ∅
abbrev P := A.plain bound ∅ K

theorem raw (R : Bool → WProp) : ⊢ input S R (q true) := by
  istart
  isplitr
  · itrivial
  isplitr
  · itrivial
  iexists false, false
  isplit
  · iapply leave S
    itrivial
  · ipureintro
    exact ⟨rfl, .inr rfl⟩

theorem live {G : Ix → WProp} :
    G (q true) ⊢ input S (record S G) (q false) := by
  iintro H
  isplitr
  · itrivial
  isplitr
  · itrivial
  iexists true, true
  isplitl [H]
  · iapply park_caller S S (m := ()) trivial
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
    exact ⟨rfl, .inl rfl⟩

theorem provide (i : Bool) : free ⊢ K (q i) :=
  Claims.known_of_plain fun _ _ => wand_intro (sep_elim_left.trans authorized)

theorem relay : ⊢ ticket S P false () := by
  iintro %a -
  cases a
  iintro ⟨-, -, %j, %b, Ho, %hp⟩
  change j = true ∧ (b = true ∨ false = true) at hp
  obtain ⟨rfl, rfl | h⟩ := hp
  · simp only [offer, ↓reduceIte]
    icases Ho with ⟨-, %m, -, -, -, Ht⟩
    cases m
    ihave Hk := Ht $$ %() %trivial
    ihave Hwp := Claims.known_plain (A := A) (c := q true) $$ Hk
    iapply Hwp
    iapply raw (record S K)
  · contradiction

theorem ready : ∃ b : Base, ✓ b ∧ ((ownBase b : WProp) ⊢ free) := by
  obtain ⟨b, hb, h⟩ := Boot.inhabited false false
  exact ⟨b, hb, h.trans (sep_elim_right.trans (sep_elim_right.trans sep_elim_left))⟩

/-- The live branch actually has a compatible initial state and runs. -/
theorem inhabited :
    (∃ b : Base, ✓ b ∧ ((ownBase b : WProp) ⊢ input S (record S K) (q false))) ∧
      Adequate check true (fun _ => True) := by
  obtain ⟨b, hb, h⟩ := ready
  have use : input S (record S K) (q false) ⊢ checkWP := by
    iintro H
    iapply relay $$ %() %trivial H
  have start := h.trans ((provide true).trans live)
  refine ⟨⟨_, hb, start⟩, pwp_adequacy (β := bound) (initial_ownBase hb)
    (bupd_exists_intro_trans D (Entails.trans ?_ fupd_intro))⟩
  have ok : ⊢ (stateInterp (B := Base) (GF := CellGF) (Val := Empty) true) := true_intro
  exact emp_sep.2.trans (sep_mono ok (start.trans (use.trans
    (gwp_mono fun w => nomatch w))))

theorem no_free_ticket : ¬ (⊢ ticket S K false ()) := by
  intro t
  have cert : ⊢ K (q false) := by
    iapply t $$ %() %trivial
  have first := cert.trans ((Lattice.generated_top (V := A.valid bound ∅)).known_le_apply
    (q false))
  rw [Claims.valid_eq, empty_step] at first
  have gratis : ⊢ input S (record S ⊤) (q false) := by
    refine Entails.trans ?_ (live (G := ⊤))
    rw [Lattice.pi_top_eq]
    exact true_intro
  have impossible : free ⊢ fupd bound D ⊤ ∅ iprop(⌜False⌝) := by
    have h := (emp_sep.2.trans (sep_mono first gratis)).trans wand_elim_left
    change ⊢ wpPre bound D _ (⊤, check, _) at h
    rw [wpPre_of_toVal_none (e := check) rfl] at h
    rw [← bad_state]
    iintro He
    imod h $$ %false He with ⟨%hr, -⟩
    obtain ⟨_, _, _, _, s⟩ := hr
    cases s
  obtain ⟨b, hb, start⟩ := ready
  exact fupd_soundness_mask hb (start.trans impossible)

theorem no_deposit : ¬ (ticket S P false () ⊢ ticket S K false ()) :=
  fun convert => no_free_ticket (relay.trans convert)

theorem no_deposit_direct :
    ¬ (ticket S P false () ⊢ ticket S (Lattice.known (direct A bound)) false ()) := by
  rw [empty_known]
  exact no_deposit

end NoStepIndex.CallStudy.Opaque
