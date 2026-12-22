import CallStudy.ParkAdequacy
import NoStepIndex.Lib.Heap.Heap
import NoStepIndex.Lib.GhostMap
import NoStepIndex.Tests.ProgramLogic.Knowledge.StoredTask

/-! # Parked proofs: a switch that accepts any caller

A process yields to a scheduler through a slot. The switch is verified once, for an arbitrary
parked entry of its caller; the client's entry captures an exclusive resource that its contract
does not mention. -/
noncomputable section
namespace NoStepIndex.CallStudy.ParkSwitch
open Iris BI Iris.ProofMode Iris.Std Iris.Std.LawfulSet ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Ordinals Park
open NoStepIndex.Tests.ProgramLogic.Knowledge.StoredTask (CellU CellGF)

/-! ## The machine -/

inductive Code where
  | boot | loop | check | yield | sched
open Code

/-- The state is the slot, full when a process is suspended, and the flag. -/
inductive Step : Code × Bool × Bool → List Unit → Code × (Bool × Bool) × List Code → Prop where
  | boot (s b) : Step (boot, s, b) [] (loop, (s, b), [])
  | loop (s b) : Step (loop, s, b) [] (check, (s, b), [])
  | check (s) : Step (check, s, true) [] (yield, (s, true), [])
  | yield (b) : Step (yield, false, b) [] (sched, (true, b), [])
  | sched (b) : Step (sched, true, b) [] (loop, (false, b), [])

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

/-- The contracts: which context a token resumes. -/
inductive Contract where
  | sched | proc

abbrev NatMap : Type → Type := (_root_.Std.ExtTreeMap Nat · compare)

/-- The base: exclusive fragments, and ghost maps for the table of contracts. -/
abbrev Base : Type := HeapR Nat Unit NatMap × GenMap (GhostMapR Nat Contract NatMap)

abbrev WProp := iProp Base CellGF

abbrev own (l : Nat) : WProp := pointsTo l (.own 1) ()
abbrev slotIs (s : Bool) : WProp := own (if s then 1 else 0)

/-- The client's private resource. It excludes the bad flag. -/
abbrev free : WProp := own 2

theorem exclusive (l : Nat) : own l ∗ own l ⊢ False := by
  refine pointsTo_ne.trans ?_
  iintro %h
  exact (h rfl).elim

/-- The state holds the other slot fragment, and `free` when the flag is bad. -/
instance : ProgramG Base CellGF (Bool × Bool) Empty where
  stateInterp σ := iprop(slotIs (!σ.1) ∗ if σ.2 then True else free)
  forkPost w := nomatch w

theorem stateInterp_eq (s b : Bool) : (stateInterp (B := Base) (GF := CellGF) (Val := Empty)
    (s, b)) = iprop(slotIs (!s) ∗ if b then True else free) := rfl

/-- The table of contracts as a ghost map from positions. -/
def tokens {B : Type} [UCMRA B] {GF : Type 1 → Type 1} [∀ X, UCMRA (GF X)] {K : Type}
    [GhostMapIn Nat K NatMap B] (γ : GName) : Tokens B GF K where
  auth T := iprop(∃ m : NatMap K, ⌜∀ n, PartialMap.get? m n = T[n]?⌝ ∗ γ ↪●MAP m)
  tok n φ := γ ↪◯MAP[n] φ
  alloc T φ := by
    iintro ⟨%m, %hm, H⟩
    imod ghostMap_insert T.length φ (by rw [hm]; simp) $$ H with ⟨H, Ht⟩
    imodintro
    iframe Ht
    iexists PartialMap.insert m T.length φ
    iframe H
    ipureintro
    intro n
    by_cases h : T.length = n
    · subst h
      rw [LawfulPartialMap.get?_insert_eq rfl]
      simp
    · rw [LawfulPartialMap.get?_insert_ne h, hm, List.getElem?_append]
      split
      · rfl
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]
  lookup T n φ := by
    iintro ⟨⟨%m, %hm, H⟩, Ht⟩
    icases ghostMap_lookup $$ [$H $Ht] with %h
    ipureintro
    rw [← hm, h]
  excl n φ ψ := by
    refine ghostMapElem_ne.trans ?_
    iintro %h
    exact (h rfl).elim

theorem tokens_empty {B : Type} [UCMRA B] {GF : Type 1 → Type 1} [∀ X, UCMRA (GF X)] {K : Type}
    [GhostMapIn Nat K NatMap B] {γ : GName} :
    (γ ↪●MAP (∅ : NatMap K)) ⊢ (tokens γ : Tokens B GF K).auth [] := by
  change _ ⊢ iprop(∃ m : NatMap K, ⌜∀ n, PartialMap.get? m n = ([] : List K)[n]?⌝ ∗ γ ↪●MAP m)
  iintro H
  iexists ∅
  iframe H
  ipureintro
  intro n
  rw [LawfulPartialMap.get?_empty]
  rfl

/-! ## The contracts and the rules of the machine -/

abbrev bound : Bound Ordinal.{0} := .rank (Rank.succ Rank.zero)
abbrev D : Label Ordinal.{0} Base CellGF CellU → WProp := fun _ => iprop(True)
abbrev post : Empty → WProp := fun w => nomatch w
abbrev Config := Conf Base CellGF Code Empty

section Proofs
variable (tk : Tokens Base CellGF Contract)

/-- Some entry with the contract `φ` may be resumed. -/
abbrev ready (φ : Contract) : WProp := iprop(∃ n, tk.tok n φ)

/-- The condition under which a context is resumed: each mentions the other's token. -/
abbrev interp : Contract → Config → WProp
  | .sched, x => iprop(⌜x = (⊤, sched, post)⌝ ∗ slotIs true ∗ ready tk .proc)
  | .proc, x => iprop(⌜x = (⊤, loop, post)⌝ ∗ slotIs false ∗ ready tk .sched)

theorem interp_sched : slotIs true ∗ ready tk .proc ⊢ interp tk .sched (⊤, sched, post) :=
  emp_sep.2.trans (sep_mono_left (pure_intro rfl))

theorem interp_proc : slotIs false ∗ ready tk .sched ⊢ interp tk .proc (⊤, loop, post) :=
  emp_sep.2.trans (sep_mono_left (pure_intro rfl))

abbrev pre (W : Config → WProp) : Config → WProp := parkPre bound D tk (interp tk) W
abbrev wp : Config → WProp := pkwp bound D tk (interp tk)
abbrev parked (W : Config → WProp) (φ : Contract) : WProp := entry (interp tk) W φ

variable {tk} {W : Config → WProp}

theorem unique {x y z : Code} {s s' b : Bool} {σ : Bool × Bool} {obs es}
    (h : Step (x, s, b) [] (y, (s', b), [])) (k : Step (x, s, b) obs (z, σ, es)) :
    z = y ∧ σ = (s', b) ∧ es = [] := by
  cases h <;> cases k <;> exact ⟨rfl, rfl, rfl⟩

/-- A step that needs the slot in the state `s`, leaves it in `s'` and parks one entry. -/
theorem slot_step {x y : Code} {s s' : Bool} (φ : Contract)
    (h : ∀ b, Step (x, s, b) [] (y, (s', b), [])) :
    slotIs s ∗ parked tk W φ ∗
        (slotIs s' -∗ ready tk φ -∗ next tk (interp tk) W (⊤, y, post)) ⊢
      pre tk W (⊤, x, post) := by
  refine Entails.trans ?_ (parkPre_park φ rfl)
  iintro ⟨Hs, He, Hk⟩
  isplitl [He]
  · iexact He
  iintro %σ Hσ
  obtain ⟨t, b⟩ := σ
  rw [stateInterp_eq]
  icases Hσ with ⟨Ho, Hb⟩
  by_cases hts : t = s
  · subst t
    have rotate : slotIs s ∗ slotIs (!s) ⊢ slotIs (!s') ∗ slotIs s' := by
      cases s <;> cases s' <;> first | exact .rfl | exact sep_comm.1
    imod fupd_mask_subset (β := bound) (d := D) (E₁ := ⊤) empty_subset with Hclose
    imodintro
    isplitr
    · ipureintro
      exact ⟨_, _, _, _, h b⟩
    iintro %obs %z %σ₂ %es %k %n Ht
    obtain ⟨rfl, rfl, rfl⟩ := unique (h b) k
    imod Hclose
    imodintro
    icases rotate $$ [$Hs $Ho] with ⟨Ho, Hs⟩
    rw [stateInterp_eq]
    isplitl [Ho Hb]
    · isplitl [Ho]
      · iexact Ho
      · iexact Hb
    isplitl [Hs Hk Ht]
    · iapply Hk $$ Hs [Ht]
      iexists n
      iexact Ht
    · iapply BigSepL.bigSepL_nil.2
      iempintro
  · have e : (!t) = s := by cases t <;> cases s <;> first | rfl | exact absurd rfl hts
    rw [e]
    iapply false_elim
    iapply exclusive _ $$ [$Hs $Ho]

theorem check_step : free ∗ (free -∗ W (⊤, yield, post)) ⊢ pre tk W (⊤, check, post) := by
  refine Entails.trans ?_ (wpPre_parkPre _)
  rw [wpPre_of_toVal_none (e := check) rfl]
  iintro ⟨H, Hk⟩ %σ Hσ
  obtain ⟨s, b⟩ := σ
  rw [stateInterp_eq]
  cases b
  · rw [ite_eq_right Bool.false_ne_true]
    icases Hσ with ⟨-, Hb⟩
    iapply false_elim
    iapply exclusive 2
    isplitl [H]
    · iexact H
    · iexact Hb
  · imod fupd_mask_subset (β := bound) (d := D) (E₁ := ⊤) empty_subset with Hclose
    imodintro
    isplitr
    · ipureintro
      exact ⟨_, _, _, _, Step.check s⟩
    iintro %obs %z %σ₂ %es %k
    cases k
    imod Hclose
    imodintro
    isplitl [Hσ]
    · iexact Hσ
    isplitl [H Hk]
    · iapply Hk $$ H
    · iapply BigSepL.bigSepL_nil.2
      iempintro

/-! ## The switch -/

/-- The switch, for an arbitrary family `W` and an arbitrary entry of the caller, parked as it is
given. -/
theorem yield_spec :
    slotIs false ∗ ready tk .sched ∗ parked tk W .proc ⊢ pre tk W (⊤, yield, post) := by
  refine Entails.trans ?_ (slot_step .proc Step.yield)
  iintro ⟨Hs, ⟨%n, Ht⟩, He⟩
  iframe Hs He
  iintro Hs Hp
  iapply next_handoff (n := n) (φ := .sched)
  isplitl [Ht]
  · iexact Ht
  · iapply interp_sched $$ [$Hs $Hp]

/-- The switch accepts a finished proof of the caller's continuation. -/
theorem yield_wp :
    slotIs false ∗ ready tk .sched ∗ parked tk (wp tk) .proc ⊢ wp tk (⊤, yield, post) :=
  yield_spec.trans (pkwp_fold _)

/-- The scheduler: it parks itself again and hands off to the process. -/
theorem sched_wp : ∀ x, interp tk .sched x ⊢ wp tk x := by
  refine pkwp_coind fun x => ?_
  iintro ⟨%hx, Hs, ⟨%n, Ht⟩⟩
  subst hx
  iapply slot_step .sched Step.sched
  iframe Hs
  isplitr
  · iintro %y H
    ileft
    iexact H
  iintro Hs Hr
  iapply next_handoff (n := n) (φ := .proc)
  isplitl [Ht]
  · iexact Ht
  · iapply interp_proc $$ [$Hs $Hr]

theorem sched_entry : ⊢ parked tk (wp tk) .sched := by
  iintro %x H
  iapply sched_wp x $$ H

/-- A token of the scheduler runs it at once, with no step before it. -/
theorem sched_now : ready tk .sched ∗ slotIs true ∗ ready tk .proc ⊢ wp tk (⊤, sched, post) := by
  iintro ⟨⟨%n, Ht⟩, H⟩
  iapply tok_entry $$ Ht
  iapply interp_sched $$ H

/-! ## A client -/

/-- The client runs one of its codes with its private resource, the empty slot and a token of the
scheduler. -/
abbrev running (x : Config) : WProp :=
  iprop(⌜x = (⊤, loop, post) ∨ x = (⊤, check, post) ∨ x = (⊤, yield, post)⌝ ∗
    free ∗ slotIs false ∗ ready tk .sched)

theorem running_intro {x : Config}
    (h : x = (⊤, loop, post) ∨ x = (⊤, check, post) ∨ x = (⊤, yield, post)) :
    free ∗ slotIs false ∗ ready tk .sched ⊢ running (tk := tk) x :=
  emp_sep.2.trans (sep_mono_left (pure_intro h))

/-- The entry that the client passes to `yield_spec` captures `free`. -/
theorem client : ∀ x, running (tk := tk) x ⊢ wp tk x := by
  refine pkwp_coind fun x => ?_
  iintro ⟨%hx, Hf, Hs, Hr⟩
  rcases hx with rfl | rfl | rfl
  · iapply wpPre_parkPre
    iapply wpPre_pure_step loop_step
    ileft
    iapply running_intro (.inr (.inl rfl)) $$ [$Hf $Hs $Hr]
  · iapply check_step
    iframe Hf
    iintro Hf
    ileft
    iapply running_intro (.inr (.inr rfl)) $$ [$Hf $Hs $Hr]
  · iapply yield_spec
    iframe Hs Hr
    iintro %y ⟨%hy, Hs, Hr⟩
    ileft
    iapply running_intro (.inl hy) $$ [$Hf $Hs $Hr]

theorem proc : free ∗ slotIs false ∗ ready tk .sched ⊢ wp tk (⊤, loop, post) :=
  (running_intro (.inl rfl)).trans (client _)

/-- The first step parks the scheduler's entry. -/
theorem boot_wp : free ∗ slotIs false ⊢ wp tk (⊤, boot, post) := by
  refine Entails.trans ?_ (pkwp_fold _)
  iintro ⟨Hf, Hs⟩
  iapply slot_step .sched (Step.boot false)
  iframe Hs
  isplitr
  · iapply sched_entry
  iintro Hs Hr
  iapply next_here
  iapply proc
  iframe Hf Hs Hr

end Proofs

/-! ## Adequacy of the whole program -/

abbrev fragments : NatMap Unit :=
  PartialMap.insert (PartialMap.insert (PartialMap.insert ∅ 0 ()) 1 ()) 2 ()

theorem initial : ∃ u : Base, ✓ u ∧ ((ownBase u : WProp) ⊢
    stateInterp (Val := Empty) (false, true) ∗ free ∗ slotIs false) := by
  obtain ⟨u, hu, init⟩ := exists_heap_init (GF := CellGF)
    (b' := (unit : GenMap (GhostMapR Nat Contract NatMap))) (H := NatMap) fragments
    (ls := [0, 1, 2]) (by decide) (fun l hl => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl <;> simp [fragments, LawfulPartialMap.get?_insert])
    unit_valid
  refine ⟨u, hu, init.trans ?_⟩
  iintro ⟨-, Hl, -⟩
  icases BigSepL.bigSepL_cons.1 $$ Hl with ⟨⟨%_, -, H0⟩, Hl⟩
  icases BigSepL.bigSepL_cons.1 $$ Hl with ⟨⟨%_, -, H1⟩, Hl⟩
  icases BigSepL.bigSepL_cons.1 $$ Hl with ⟨⟨%_, -, H2⟩, -⟩
  rw [stateInterp_eq, ite_eq_left rfl]
  isplitl [H1]
  · isplitl [H1]
    · iapply (show own 1 ⊢ slotIs (!false) from .rfl) $$ H1
    · itrivial
  isplitl [H2]
  · iexact H2
  · iapply (show own 0 ⊢ slotIs false from .rfl) $$ H0

/-- The program is safe, with no hypothesis left. -/
theorem safe : Adequate boot (false, true) (fun _ => True) := by
  obtain ⟨u, hu, init⟩ := initial
  refine pkwp_adequacy (B := Base) (GF := CellGF) (U := CellU) (β := bound) (K := Contract)
    (initial_ownBase hu) ?_
  refine init.trans ?_
  iintro ⟨Hσ, H⟩
  imod ghostMap_alloc_empty (K := Nat) (V := Contract) (H := NatMap) with ⟨%γ, Ha⟩
  imodintro
  iexists D, tokens γ, interp (tokens γ)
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
  have s₁ : ([boot], (false, false)) -·->ₜₚ ([loop], (false, false)) :=
    ⟨[], .atomic (Step.boot false false) [] []⟩
  have s₂ : ([loop], (false, false)) -·->ₜₚ ([check], (false, false)) :=
    ⟨[], .atomic (Step.loop false false) [] []⟩
  rcases h.not_stuck (.tail (.tail .refl s₁) s₂) _ List.mem_cons_self with hv | ⟨_, _, _, _, k⟩
  · cases hv
  · cases k

end NoStepIndex.CallStudy.ParkSwitch
