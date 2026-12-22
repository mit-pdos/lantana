import CallStudy.ParkSwitch
import NoStepIndex.Model.Inv.Invariants

/-! # Parked proofs: a token in an invariant, resumed by another hart

Two harts share a slot. A process that yields leaves its token in an invariant, and whichever hart
polls first takes the token out and resumes the process. The body of the invariant is first-order
ghost state of the least rank; the proof of the process is in the pool of the adequacy proof. -/
noncomputable section
namespace NoStepIndex.CallStudy.ParkMigrate
open Iris BI Iris.ProofMode Iris.Std Iris.Std.LawfulSet ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Ordinals Park
open ParkSwitch (NatMap tokens tokens_empty)

/-! ## The machine -/

inductive Code where
  | boot | loop | check | yield | poll
open Code

/-- The state is the slot, full when a process is suspended, and the flag. -/
inductive Step : Code × Bool × Bool → List Unit → Code × (Bool × Bool) × List Code → Prop where
  | boot (s b) : Step (boot, s, b) [] (loop, (s, b), [poll])
  | loop (s b) : Step (loop, s, b) [] (check, (s, b), [])
  | check (s) : Step (check, s, true) [] (yield, (s, true), [])
  | yield (b) : Step (yield, false, b) [] (poll, (true, b), [])
  | take (b) : Step (poll, true, b) [] (loop, (false, b), [])
  | spin (b) : Step (poll, false, b) [] (poll, (false, b), [])

instance : Language Code (Bool × Bool) Unit Empty where
  primStep := Step
  toVal _ := none
  ofVal w := nomatch w
  coe_of_toVal_eq_some := by intros; contradiction
  toVal_coe w := nomatch w
  val_stuck _ := rfl

theorem loop_step : loop -ᵖ-> check where
  safe σ := ⟨_, _, _, Step.loop σ.1 σ.2⟩
  deterministic s := by cases s; exact ⟨rfl, rfl, rfl, rfl⟩

/-! ## Ghost state -/

/-- The only contract: a suspended process. -/
inductive Contract where
  | proc

abbrev Base : Type := HeapR Nat Unit NatMap × GenMap (GhostMapR Nat Contract NatMap)

/-- Invariants with native labels: a proposition is stored at a rank at which it fits. -/
abbrev GF : Type 1 → Type 1 := Over NativeOnly RegF

abbrev WProp := iProp Base GF

abbrev own (l : Nat) : WProp := pointsTo l (.own 1) ()
abbrev slotIs (s : Bool) : WProp := own (if s then 1 else 0)

/-- The client's private resource. It excludes the bad flag. -/
abbrev free : WProp := own 2

/-- The permission to run as the process. -/
abbrev run : WProp := own 3

theorem exclusive (l : Nat) : own l ∗ own l ⊢ False := by
  refine pointsTo_ne.trans ?_
  iintro %h
  exact (h rfl).elim

theorem agree (s t : Bool) : slotIs s ∗ slotIs (!t) ⊢ ⌜t = s⌝ := by
  cases s <;> cases t <;>
    first | exact pure_intro rfl | exact (exclusive _).trans false_elim

theorem rotate (s s' : Bool) : slotIs s ∗ slotIs (!s) ⊢ slotIs (!s') ∗ slotIs s' := by
  cases s <;> cases s' <;> first | exact .rfl | exact sep_comm.1

/-- The state holds the other slot fragment, and `free` when the flag is bad. -/
instance : ProgramG Base GF (Bool × Bool) Empty where
  stateInterp σ := iprop(slotIs (!σ.1) ∗ if σ.2 then True else free)
  forkPost w := nomatch w

theorem stateInterp_eq (s b : Bool) : (stateInterp (B := Base) (GF := GF) (Val := Empty)
    (s, b)) = iprop(slotIs (!s) ∗ if b then True else free) := rfl

/-- A token fits at every rank, for it is ghost state of the base. -/
theorem fits_tok (r : Ordinal.{0}) (γ : GName) (n : Nat) (φ : Contract) :
    Fits r ((tokens γ : Tokens Base GF Contract).tok n φ) :=
  fits_ownBaseNamed r γ _

instance (γ : GName) (n : Nat) (φ : Contract) :
    HasRank ((tokens γ : Tokens Base GF Contract).tok n φ) Rank.zero :=
  ⟨fits_tok _ γ n φ⟩

/-! ## The invariant and the rules of the machine -/

abbrev bound : Bound Ordinal.{0} := .rank (Rank.succ Rank.zero)
abbrev D : Label Ordinal.{0} Base GF NativeOnly → WProp := dec nativeOnlyInterp
abbrev post : Empty → WProp := fun w => nomatch w
abbrev Config := Conf Base GF Code Empty

section Proofs
variable (tk : Tokens Base GF Contract)

/-- The condition under which the process is resumed. -/
abbrev interp : Contract → Config → WProp
  | .proc, x => iprop(⌜x = (⊤, loop, post)⌝ ∗ run)

abbrev pre (W : Config → WProp) : Config → WProp := parkPre bound D tk interp W
abbrev wp : Config → WProp := pkwp bound D tk interp

/-- The slot is empty, or it is full and holds the token of a process and its permission. -/
abbrev body : WProp :=
  iprop(slotIs false ∨ (slotIs true ∗ (∃ n, tk.tok n .proc) ∗ run))

variable [∀ n φ, HasRank (tk.tok n φ) (Rank.zero : Ordinal.{0})]

/-- The side condition of storing the body: it fits at the least rank. -/
theorem fits_body : Fits (Rank.zero : Ordinal.{0}) (body tk) := HasRank.fits

/-- The invariant of the slot, at the least rank. -/
abbrev slotInv : WProp := invP ⊤ (body tk)

variable {tk} {W : Config → WProp}

/-- The switch, for an arbitrary family `W`, an arbitrary entry of the caller, parked as it is
given, and an arbitrary proof of the hart's own continuation. The token goes to the invariant. -/
theorem yield_spec :
    slotInv tk ∗ run ∗ entry interp W .proc ∗ W (⊤, poll, post) ⊢ pre tk W (⊤, yield, post) := by
  refine Entails.trans ?_ (parkPre_park .proc rfl)
  iintro ⟨#I, Hr, He, Hw⟩
  isplitl [He]
  · iexact He
  iintro %σ Hσ
  obtain ⟨s, b⟩ := σ
  rw [stateInterp_eq]
  icases Hσ with ⟨Ho, Hb⟩
  imod invP_acc (D := nativeOnlyInterp) (β := bound) (E := ⊤) subset_refl $$ I
    with ⟨(Hs | ⟨-, -, Hr'⟩), Hclose⟩
  · icases agree false s $$ [$Hs $Ho] with %e
    subst e
    imod fupd_mask_subset (β := bound) (d := D) (E₁ := ⊤ \ ⊤) empty_subset with Hmask
    imodintro
    isplitr
    · ipureintro
      exact ⟨_, _, _, _, Step.yield b⟩
    iintro %obs %z %σ₂ %es %k %n Ht
    cases k
    icases rotate false true $$ [$Hs $Ho] with ⟨Ho, Hs⟩
    imod Hmask
    imod Hclose $$ [Hs Ht Hr]
    · iright
      iframe Hs Hr
      iexists n
      iexact Ht
    imodintro
    rw [stateInterp_eq]
    iframe Ho Hb
    isplitl [Hw]
    · iapply next_here $$ Hw
    · iapply BigSepL.bigSepL_nil.2
      iempintro
  · iapply false_elim
    iapply exclusive 3 $$ [$Hr $Hr']

/-- A polling hart needs the invariant alone. It takes the token of a suspended process out of the
invariant and hands off to it, whichever hart ran the process before. -/
theorem poll_wp : slotInv tk ⊢ wp tk (⊤, poll, post) := by
  refine Entails.trans ?_ (pkwp_coind
    (X := fun x => iprop(⌜x = (⊤, poll, post)⌝ ∗ slotInv tk)) (fun x => ?_) _)
  · exact emp_sep.2.trans (sep_mono_left (pure_intro rfl))
  iintro ⟨%hx, #I⟩
  subst hx
  iapply parkPre_step rfl
  iintro %σ Hσ
  obtain ⟨s, b⟩ := σ
  rw [stateInterp_eq]
  icases Hσ with ⟨Ho, Hb⟩
  imod invP_acc (D := nativeOnlyInterp) (β := bound) (E := ⊤) subset_refl $$ I
    with ⟨(Hs | ⟨Hs, ⟨%n, Ht⟩, Hr⟩), Hclose⟩
  · icases agree false s $$ [$Hs $Ho] with %e
    subst e
    imod fupd_mask_subset (β := bound) (d := D) (E₁ := ⊤ \ ⊤) empty_subset with Hmask
    imodintro
    isplitr
    · ipureintro
      exact ⟨_, _, _, _, Step.spin b⟩
    iintro %obs %z %σ₂ %es %k
    cases k
    imod Hmask
    imod Hclose $$ [Hs]
    · ileft
      iexact Hs
    imodintro
    rw [stateInterp_eq]
    iframe Ho Hb
    isplitl []
    · iapply next_here
      ileft
      isplitr
      · ipureintro
        rfl
      · iexact I
    · iapply BigSepL.bigSepL_nil.2
      iempintro
  · icases agree true s $$ [$Hs $Ho] with %e
    subst e
    imod fupd_mask_subset (β := bound) (d := D) (E₁ := ⊤ \ ⊤) empty_subset with Hmask
    imodintro
    isplitr
    · ipureintro
      exact ⟨_, _, _, _, Step.take b⟩
    iintro %obs %z %σ₂ %es %k
    cases k
    icases rotate true false $$ [$Hs $Ho] with ⟨Ho, Hs⟩
    imod Hmask
    imod Hclose $$ [Hs]
    · ileft
      iexact Hs
    imodintro
    rw [stateInterp_eq]
    iframe Ho Hb
    isplitl [Ht Hr]
    · iapply next_handoff (n := n) (φ := .proc)
      isplitl [Ht]
      · iexact Ht
      isplitr
      · ipureintro
        rfl
      · iexact Hr
    · iapply BigSepL.bigSepL_nil.2
      iempintro

omit [∀ n φ, HasRank (tk.tok n φ) (Rank.zero : Ordinal.{0})] in
theorem check_step : free ∗ (free -∗ W (⊤, yield, post)) ⊢ pre tk W (⊤, check, post) := by
  refine Entails.trans ?_ (parkPre_step rfl)
  iintro ⟨H, Hk⟩ %σ Hσ
  obtain ⟨s, b⟩ := σ
  rw [stateInterp_eq]
  cases b
  · rw [ite_eq_right Bool.false_ne_true]
    icases Hσ with ⟨-, Hb⟩
    iapply false_elim
    iapply exclusive 2 $$ [$H $Hb]
  · imod fupd_mask_subset (β := bound) (d := D) (E₁ := ⊤) empty_subset with Hmask
    imodintro
    isplitr
    · ipureintro
      exact ⟨_, _, _, _, Step.check s⟩
    iintro %obs %z %σ₂ %es %k
    cases k
    imod Hmask
    imodintro
    isplitl [Hσ]
    · iexact Hσ
    isplitl [H Hk]
    · iapply next_here
      iapply Hk $$ H
    · iapply BigSepL.bigSepL_nil.2
      iempintro

/-! ## A client -/

/-- The client runs one of its codes with its private resource and the permission. -/
abbrev running (x : Config) : WProp :=
  iprop(⌜x = (⊤, loop, post) ∨ x = (⊤, check, post) ∨ x = (⊤, yield, post)⌝ ∗
    free ∗ run ∗ slotInv tk)

theorem running_intro {x : Config}
    (h : x = (⊤, loop, post) ∨ x = (⊤, check, post) ∨ x = (⊤, yield, post)) :
    free ∗ run ∗ slotInv tk ⊢ running (tk := tk) x :=
  emp_sep.2.trans (sep_mono_left (pure_intro h))

/-- The entry that the client passes to `yield_spec` captures `free`. -/
theorem client : ∀ x, running (tk := tk) x ⊢ wp tk x := by
  refine pkwp_coind fun x => ?_
  iintro ⟨%hx, Hf, Hr, #I⟩
  rcases hx with rfl | rfl | rfl
  · iapply wpPre_parkPre
    iapply wpPre_pure_step loop_step
    ileft
    iapply running_intro (.inr (.inl rfl)) $$ [$Hf $Hr $I]
  · iapply check_step
    iframe Hf
    iintro Hf
    ileft
    iapply running_intro (.inr (.inr rfl)) $$ [$Hf $Hr $I]
  · iapply yield_spec
    iframe I Hr
    isplitl [Hf]
    · iintro %y ⟨%hy, Hr⟩
      ileft
      iapply running_intro (.inl hy) $$ [$Hf $Hr $I]
    · iright
      iapply poll_wp $$ I

/-- Before the first step the invariant is allocated; the step forks the second hart. -/
theorem boot_wp : free ∗ run ∗ slotIs false ⊢ wp tk (⊤, boot, post) := by
  refine Entails.trans ?_ ((fupd_parkPre).trans (pkwp_fold _))
  iintro ⟨Hf, Hr, Hs⟩
  imod invP_alloc (D := nativeOnlyInterp) (β := bound) (E := ⊤) (P := body tk) ⊤ $$ [Hs] with #I
  · ileft
    iexact Hs
  imodintro
  iapply parkPre_step rfl
  iintro %σ Hσ
  obtain ⟨s, b⟩ := σ
  imod fupd_mask_subset (β := bound) (d := D) (E₁ := ⊤) empty_subset with Hmask
  imodintro
  isplitr
  · ipureintro
    exact ⟨_, _, _, _, Step.boot s b⟩
  iintro %obs %z %σ₂ %es %k
  cases k
  imod Hmask
  imodintro
  iframe Hσ
  isplitl [Hf Hr]
  · iapply next_here
    iapply client
    iapply running_intro (.inl rfl) $$ [$Hf $Hr $I]
  · iapply BigSepL.bigSepL_singleton.2
    iapply next_here
    have e : (forkPost : Empty → WProp) = post := funext fun w => nomatch w
    rw [e]
    iapply poll_wp $$ I

end Proofs

/-! ## Adequacy of the whole program -/

abbrev fragments : NatMap Unit :=
  PartialMap.insert (PartialMap.insert (PartialMap.insert (PartialMap.insert ∅ 0 ()) 1 ()) 2 ()) 3 ()

theorem initial : ∃ u : Base, ✓ u ∧ ((ownBase u : WProp) ⊢
    stateInterp (Val := Empty) (false, true) ∗ free ∗ run ∗ slotIs false) := by
  obtain ⟨u, hu, init⟩ := exists_heap_init (GF := GF)
    (b' := (unit : GenMap (GhostMapR Nat Contract NatMap))) (H := NatMap) fragments
    (ls := [0, 1, 2, 3]) (by decide) (fun l hl => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl | rfl <;> simp [fragments, LawfulPartialMap.get?_insert])
    unit_valid
  refine ⟨u, hu, init.trans ?_⟩
  iintro ⟨-, Hl, -⟩
  icases BigSepL.bigSepL_cons.1 $$ Hl with ⟨⟨%_, -, H0⟩, Hl⟩
  icases BigSepL.bigSepL_cons.1 $$ Hl with ⟨⟨%_, -, H1⟩, Hl⟩
  icases BigSepL.bigSepL_cons.1 $$ Hl with ⟨⟨%_, -, H2⟩, Hl⟩
  icases BigSepL.bigSepL_cons.1 $$ Hl with ⟨⟨%_, -, H3⟩, -⟩
  rw [stateInterp_eq, ite_eq_left rfl]
  isplitl [H1]
  · isplitl [H1]
    · iapply (show own 1 ⊢ slotIs (!false) from .rfl) $$ H1
    · itrivial
  isplitl [H2]
  · iexact H2
  isplitl [H3]
  · iexact H3
  · iapply (show own 0 ⊢ slotIs false from .rfl) $$ H0

/-- The program is safe, with no hypothesis left. -/
theorem safe : Adequate boot (false, true) (fun _ => True) := by
  obtain ⟨u, hu, init⟩ := initial
  refine pkwp_adequacy (B := Base) (GF := GF) (U := NativeOnly) (β := bound) (K := Contract)
    (initial_ownBase hu) ?_
  refine init.trans ?_
  iintro ⟨Hσ, H⟩
  imod ghostMap_alloc_empty (K := Nat) (V := Contract) (H := NatMap) with ⟨%γ, Ha⟩
  imodintro
  iexists D, tokens γ, interp
  imodintro
  iframe Hσ
  isplitl [Ha]
  · iapply tokens_empty $$ Ha
  · have e : (fun _ : Empty => iprop(⌜True⌝)) = post := funext fun w => nomatch w
    rw [e]
    iapply boot_wp $$ H

/-- The flag matters: the same program is stuck when it is bad. -/
theorem bad_flag : ¬ Adequate boot (false, false) (fun _ => True) := by
  intro h
  have s₁ : ([boot], (false, false)) -·->ₜₚ ([loop, poll], (false, false)) :=
    ⟨[], .atomic (Step.boot false false) [] []⟩
  have s₂ : ([loop, poll], (false, false)) -·->ₜₚ ([check, poll], (false, false)) :=
    ⟨[], .atomic (Step.loop false false) [] [poll]⟩
  rcases h.not_stuck (.tail (.tail .refl s₁) s₂) _ List.mem_cons_self with hv | ⟨_, _, _, _, k⟩
  · cases hv
  · cases k

/-- Migration happens: the process that the first hart suspends runs on the forked one. -/
theorem migrates : ([boot], (false, true)) -·->ₜₚ* ([poll, loop], (false, true)) :=
  .tail (.tail (.tail (.tail (.tail .refl
    ⟨[], .atomic (Step.boot false true) [] []⟩)
    ⟨[], .atomic (Step.loop false true) [] [poll]⟩)
    ⟨[], .atomic (Step.check false) [] [poll]⟩)
    ⟨[], .atomic (Step.yield true) [] [poll]⟩)
    ⟨[], .atomic (Step.take true) [poll] []⟩

end NoStepIndex.CallStudy.ParkMigrate
