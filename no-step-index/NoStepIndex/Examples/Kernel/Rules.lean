import NoStepIndex.Examples.Kernel.Machine

/-! # The proof rules of the machine

TODO header -/

noncomputable section

namespace NoStepIndex.Kernel
open Iris BI Iris.ProofMode Registry
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep

variable {PROP : Type _} [BI PROP] [BIAffine PROP] [BIUpdate PROP] {Nm K : Type _}
  [Registry PROP Nm K] [HeapG PROP Cell Nat]

/-! ## Lists of cells -/

section cells

/-- The points-to assertions of a list of cells, separated (with no trailing `emp`). -/
def cells : List (Cell × Nat) → PROP
  | [] => emp
  | [c] => c.1 ↦ₘ c.2
  | c :: d :: l => iprop(c.1 ↦ₘ c.2 ∗ cells (d :: l))

/-- The points-to assertions of a list of cells, then `Q`. -/
def cellsK : List (Cell × Nat) → PROP → PROP
  | [], Q => Q
  | c :: l, Q => iprop(c.1 ↦ₘ c.2 ∗ cellsK l Q)

/-- `Q`, then the points-to assertions of a list of cells (with no trailing `emp`). -/
def cellsT (Q : PROP) : List (Cell × Nat) → PROP
  | [] => Q
  | c :: l => iprop(Q ∗ cells (c :: l))

omit [BIAffine PROP] in
/-- A list of cells, by its first cell. -/
theorem cells_cons (c : Cell) (v : Nat) (l : List (Cell × Nat)) :
    cells (PROP := PROP) ((c, v) :: l) ⊣⊢ iprop(c ↦ₘ v ∗ cells l) := by
  cases l with
  | nil => exact sep_emp.symm
  | cons d l => exact .rfl

omit [BIAffine PROP] in
/-- `cellsK` is the separating conjunction of the cells and `Q`. -/
theorem cellsK_iff (l : List (Cell × Nat)) (Q : PROP) : cellsK l Q ⊣⊢ iprop(cells l ∗ Q) := by
  induction l with
  | nil => exact emp_sep.symm
  | cons c l ih =>
    exact (sep_congr_right ih).trans <|
      sep_assoc.symm.trans (sep_congr_left (cells_cons c.1 c.2 l).symm)

omit [BIAffine PROP] in
/-- `cellsT` is the separating conjunction of `Q` and the cells. -/
theorem cellsT_iff (Q : PROP) (l : List (Cell × Nat)) : cellsT Q l ⊣⊢ iprop(Q ∗ cells l) := by
  cases l with
  | nil => exact sep_emp.symm
  | cons c l => exact .rfl

omit [BIAffine PROP] in
/-- `cellsK` is monotone in what follows the cells. -/
theorem cellsK_mono {l : List (Cell × Nat)} {Q Q' : PROP} (h : Q ⊢ Q') : cellsK l Q ⊢ cellsK l Q' := by
  induction l with
  | nil => exact h
  | cons c l ih => exact sep_mono_right ih

variable {σ : MState}

/-- The heap holds the cells that are owned. -/
theorem cells_lookup (l : List (Cell × Nat)) :
    HeapG.heapInterp σ ∗ cells (PROP := PROP) l ⊢ ⌜∀ c ∈ l, σ c.1 = some c.2⌝ := by
  induction l with
  | nil => exact pure_intro (by simp)
  | cons c l ih =>
    refine (sep_mono_right (cells_cons c.1 c.2 l).1).trans ?_
    iintro ⟨HSI, Hc, Hl⟩
    ihave %h₁ := HeapG.pointsTo_lookup $$ [HSI Hc]
    · isplitl [HSI]
      · iexact HSI
      · iexact Hc
    ihave %h₂ := ih $$ [HSI Hl]
    · isplitl [HSI]
      · iexact HSI
      · iexact Hl
    ipureintro
    intro c' hc'
    rcases List.mem_cons.1 hc' with rfl | hc'
    · exact h₁
    · exact h₂ c' hc'

end cells

/-! ## Footprints -/

/-- A cell of the footprint of an instruction: the cell, its value before the instruction, and
its value after it if the instruction writes it (`none` if it only reads it). -/
abbrev Slot : Type := Cell × Nat × Option Nat

/-- A cell of a footprint, before the instruction. -/
def Slot.pre (s : Slot) : Cell × Nat := (s.1, s.2.1)

/-- A cell of a footprint, after the instruction. -/
def Slot.post (s : Slot) : Cell × Nat := (s.1, s.2.2.getD s.2.1)

/-- The write of a cell of a footprint, if it is written. -/
def Slot.write (s : Slot) : Option (Cell × Nat) := s.2.2.map fun v => (s.1, v)

/-- Owning the cells of a footprint before an instruction, the heap is updated by its writes, and
the cells are owned after it. -/
theorem cells_update {σ : MState} (sl : List Slot) :
    HeapG.heapInterp σ ∗ cells (PROP := PROP) (sl.map Slot.pre) ⊢
      |==> (HeapG.heapInterp (writeAll σ (sl.filterMap Slot.write)) ∗
        cells (sl.map Slot.post)) := by
  induction sl generalizing σ with
  | nil =>
    show HeapG.heapInterp σ ∗ cells [] ⊢ |==> (HeapG.heapInterp σ ∗ cells [])
    exact BIUpdate.intro
  | cons s sl ih =>
    obtain ⟨c, v, o⟩ := s
    cases o with
    | none =>
      show HeapG.heapInterp σ ∗ cells ((c, v) :: sl.map Slot.pre) ⊢
        |==> (HeapG.heapInterp (writeAll σ (sl.filterMap Slot.write)) ∗
          cells ((c, v) :: sl.map Slot.post))
      refine (sep_mono_right (cells_cons _ _ _).1).trans ?_
      refine Entails.trans ?_ (bupd_mono (sep_mono_right (cells_cons _ _ _).2))
      iintro ⟨HSI, Hc, Hl⟩
      imod ih $$ [HSI Hl] with ⟨HSI, Hl⟩
      · isplitl [HSI]
        · iexact HSI
        · iexact Hl
      imodintro
      isplitl [HSI]
      · iexact HSI
      isplitl [Hc]
      · iexact Hc
      · iexact Hl
    | some w =>
      show HeapG.heapInterp σ ∗ cells ((c, v) :: sl.map Slot.pre) ⊢
        |==> (HeapG.heapInterp (writeAll (σ.set c (some w)) (sl.filterMap Slot.write)) ∗
          cells ((c, w) :: sl.map Slot.post))
      refine (sep_mono_right (cells_cons _ _ _).1).trans ?_
      refine Entails.trans ?_ (bupd_mono (sep_mono_right (cells_cons _ _ _).2))
      iintro ⟨HSI, Hc, Hl⟩
      imod HeapG.heap_update w $$ [HSI Hc] with ⟨HSI, Hc⟩
      · isplitl [HSI]
        · iexact HSI
        · iexact Hc
      imod ih $$ [HSI Hl] with ⟨HSI, Hl⟩
      · isplitl [HSI]
        · iexact HSI
        · iexact Hl
      imodintro
      isplitl [HSI]
      · iexact HSI
      isplitl [Hc]
      · iexact Hc
      · iexact Hl

omit [BIAffine PROP] in
/-- The cells of a footprint before an instruction, by its first two cells. -/
theorem cells_slots_pre {c₁ c₂ : Cell} {v₁ v₂ : Nat} {o₁ o₂ : Option Nat} {rest : List Slot} :
    cells (PROP := PROP) (List.map Slot.pre ((c₁, v₁, o₁) :: (c₂, v₂, o₂) :: rest)) ⊣⊢
      iprop(c₁ ↦ₘ v₁ ∗ c₂ ↦ₘ v₂ ∗ cells (rest.map Slot.pre)) :=
  (cells_cons _ _ _).trans (sep_congr_right (cells_cons _ _ _))

omit [BIAffine PROP] in
/-- The cells of a footprint after an instruction, by its first two cells, the first written. -/
theorem cells_slots_post {c₁ c₂ : Cell} {v₁ w₁ v₂ : Nat} {o₂ : Option Nat} {rest : List Slot} :
    cells (PROP := PROP) (List.map Slot.post ((c₁, v₁, some w₁) :: (c₂, v₂, o₂) :: rest)) ⊣⊢
      iprop(c₁ ↦ₘ w₁ ∗ c₂ ↦ₘ o₂.getD v₂ ∗ cells (rest.map Slot.post)) :=
  (cells_cons _ _ _).trans (sep_congr_right (cells_cons _ _ _))

/-- A trap writes the program counter, the interrupt flag and `epc`, in this order. -/
theorem writeAll_trapWrites (σ : MState) (P : Program) (h a : Nat) :
    writeAll σ (trapWrites P h a) =
      ((σ.set (.pc h) (some P.tvec)).set (.ie h) (some 0)).set (.epc h) (some a) := rfl

/-! ## The core rules -/

variable {P : Program} {S : NSet Nm} {d : K → PROP}
  {V W : NSet Nm × MExpr P × (Empty → PROP) → PROP}

/-- A step of hart `h`, for a pair of families `V`, `W` such that a step whose continuation is in
`V` is in `W`: if the resources `Q` and the state interpretation give that hart `h` can step, and
that after any of its steps the state interpretation is restored and `V` holds (through a
masked update from `E'` to `E`), then `W` holds, under a masked update from `E` to `E'` that may
open invariants. -/
theorem step_run (hstep : ∀ a, wpPre S d V a ⊢ W a) {h : Nat} {E E' : NSet Nm}
    {Φ : Empty → PROP} {Q : PROP}
    (hQ : ∀ σ, stateInterp σ ∗ Q ⊢ ⌜∃ σ', HartStep P h σ σ'⌝ ∗
      ∀ σ', ⌜HartStep P h σ σ'⌝ -∗
        |==> (stateInterp σ' ∗ fupd S d E' E (V (E, .run h, Φ)))) :
    fupd S d E E' Q ⊢ W (E, .run h, Φ) := by
  refine Entails.trans ?_ (hstep _)
  rw [wpPre_of_toVal_none (toVal_mExpr _)]
  iintro HQ %σ HSI
  imod HQ
  ihave H := hQ σ $$ [HSI HQ]
  · isplitl [HSI]
    · iexact HSI
    · iexact HQ
  icases H with ⟨%hred, H⟩
  imod fupd_mask_subseteq (S := S) (d := d) (NSet.empty_subset E') with Hclose
  imodintro
  isplitr
  · ipureintro
    obtain ⟨σ', hs⟩ := hred
    exact ⟨[], _, _, _, primStep_run_iff.2 ⟨rfl, rfl, rfl, hs⟩⟩
  iintro %obs %e₂ %σ₂ %efs %hst
  obtain ⟨-, rfl, rfl, hs⟩ := primStep_run_iff.1 hst
  imod Hclose
  imod H $$ %σ₂ %hs with ⟨HSI, HK⟩
  imod HK
  imodintro
  isplitl [HSI]
  · iexact HSI
  isplitl [HK]
  · iexact HK
  · iempintro

/-- The footprint of an instruction at address `a` of hart `h` run with interrupts off: the
program counter (from `a` to `a'`), the interrupt flag (`0`, written to `ie'` if `ie'` is a
value), and the instruction's own cells `rest`. -/
abbrev offSlots (h a a' : Nat) (ie' : Option Nat) (rest : List Slot) : List Slot :=
  (.pc h, a, some a') :: (.ie h, 0, ie') :: rest

/-- The footprint of an instruction at address `a` of hart `h` run with interrupts on: as
`offSlots`, with the interrupt flag at `1`. -/
abbrev onSlots (h a a' : Nat) (ie' : Option Nat) (rest : List Slot) : List Slot :=
  (.pc h, a, some a') :: (.ie h, 1, ie') :: rest

/-- The core rule with interrupts off. The instruction `i` at address `a` of hart `h`, whose
writes in any state that holds the cells of the footprint `offSlots h a a' ie' rest` are the
writes of the footprint (`hexec`), takes the cells of the footprint before it to the cells after
it. The resources and the continuation are under masked updates (from `E` to `E'` and back). -/
theorem step_instr_fupd (hstep : ∀ a, wpPre S d V a ⊢ W a) {h a a' : Nat} {i : Instr}
    (hi : P.instr a = some i) {ie' : Option Nat} {rest : List Slot}
    (hexec : ∀ σ : MState, σ (.pc h) = some a → σ (.ie h) = some 0 →
      (∀ s ∈ rest, σ s.1 = some s.2.1) →
        i.exec h a σ = some ((offSlots h a a' ie' rest).filterMap Slot.write))
    {E E' : NSet Nm} {Φ : Empty → PROP} :
    fupd S d E E' (cellsK ((offSlots h a a' ie' rest).map Slot.pre)
      iprop(cells ((offSlots h a a' ie' rest).map Slot.post) -∗
        fupd S d E' E (V (E, .run h, Φ)))) ⊢ W (E, .run h, Φ) := by
  refine step_run hstep fun σ => ?_
  refine (sep_mono_right (cellsK_iff _ _).1).trans ?_
  iintro ⟨HSI, Hc, HK⟩
  ihave %hσ := cells_lookup _ $$ [HSI Hc]
  · isplitl [HSI]
    · iexact HSI
    · iexact Hc
  have hpc : σ (.pc h) = some a := hσ (.pc h, a) (by simp [Slot.pre])
  have hie : σ (.ie h) = some 0 := hσ (.ie h, 0) (by simp [Slot.pre])
  have hrest : ∀ s ∈ rest, σ s.1 = some s.2.1 := fun s hs =>
    hσ (Slot.pre s) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem hs)))
  have hex := hexec σ hpc hie hrest
  isplitr
  · ipureintro
    exact ⟨_, .exec hpc hi hex⟩
  iintro %σ' %hs
  rcases (hartStep_iff hpc hi hex).1 hs with rfl | ⟨hie₁, -⟩
  · imod cells_update _ $$ [HSI Hc] with ⟨HSI, Hc⟩
    · isplitl [HSI]
      · iexact HSI
      · iexact Hc
    imodintro
    isplitl [HSI]
    · iexact HSI
    · iapply HK
      iexact Hc
  · rw [hie] at hie₁
    cases hie₁

/-- The core rule with interrupts on. As `step_instr_fupd`, with the interrupt flag at `1` and
the exception program counter among the resources: the continuation is a conjunction of the
instruction's (the footprint after it, with `epc` returned) and the timer trap's (the program
counter at `tvec`, interrupts off, `epc` at `a`, the instruction's own cells unchanged). -/
theorem step_instr_trap_fupd (hstep : ∀ a, wpPre S d V a ⊢ W a) {h a a' : Nat} {i : Instr}
    (hi : P.instr a = some i) {ie' : Option Nat} {rest : List Slot}
    (hexec : ∀ σ : MState, σ (.pc h) = some a → σ (.ie h) = some 1 →
      (∀ s ∈ rest, σ s.1 = some s.2.1) →
        i.exec h a σ = some ((onSlots h a a' ie' rest).filterMap Slot.write))
    {E E' : NSet Nm} {Φ : Empty → PROP} :
    fupd S d E E' (cellsK [(.pc h, a), (.ie h, 1)] iprop((∃ v, Cell.epc h ↦ₘ v) ∗
      cellsK (rest.map Slot.pre) iprop(
        (cellsK [(.pc h, a'), (.ie h, ie'.getD 1)]
            (cellsT iprop(∃ v, Cell.epc h ↦ₘ v) (rest.map Slot.post)) -∗
          fupd S d E' E (V (E, .run h, Φ))) ∧
        (cellsK [(.pc h, P.tvec), (.ie h, 0)] (cellsT (Cell.epc h ↦ₘ a) (rest.map Slot.pre)) -∗
          fupd S d E' E (V (E, .run h, Φ)))))) ⊢ W (E, .run h, Φ) := by
  refine step_run hstep fun σ => ?_
  simp only [cellsK]
  iintro ⟨HSI, Hpc, Hie, ⟨%ve, Hepc⟩, HQ⟩
  icases (cellsK_iff _ _).1 $$ HQ with ⟨Hc, HK⟩
  ihave %hpc := HeapG.pointsTo_lookup $$ [HSI Hpc]
  · isplitl [HSI]
    · iexact HSI
    · iexact Hpc
  ihave %hie := HeapG.pointsTo_lookup $$ [HSI Hie]
  · isplitl [HSI]
    · iexact HSI
    · iexact Hie
  ihave %hepc := HeapG.pointsTo_lookup $$ [HSI Hepc]
  · isplitl [HSI]
    · iexact HSI
    · iexact Hepc
  ihave %hσ := cells_lookup _ $$ [HSI Hc]
  · isplitl [HSI]
    · iexact HSI
    · iexact Hc
  have hrest : ∀ s ∈ rest, σ s.1 = some s.2.1 := fun s hs =>
    hσ (Slot.pre s) (List.mem_map_of_mem hs)
  have hex := hexec σ hpc hie hrest
  isplitr
  · ipureintro
    exact ⟨_, .exec hpc hi hex⟩
  iintro %σ' %hs
  rcases (hartStep_iff hpc hi hex).1 hs with rfl | ⟨-, -, rfl⟩
  · ihave Hall : cells ((onSlots h a a' ie' rest).map Slot.pre) $$ [Hpc Hie Hc]
    · iapply cells_slots_pre.2
      isplitl [Hpc]
      · iexact Hpc
      isplitl [Hie]
      · iexact Hie
      · iexact Hc
    imod cells_update _ $$ [HSI Hall] with ⟨HSI, Hall⟩
    · isplitl [HSI]
      · iexact HSI
      · iexact Hall
    icases cells_slots_post.1 $$ Hall with ⟨Hpc, Hie, Hc⟩
    icases HK with ⟨HN, -⟩
    imodintro
    isplitl [HSI]
    · iexact HSI
    iapply HN
    isplitl [Hpc]
    · iexact Hpc
    isplitl [Hie]
    · iexact Hie
    iapply (cellsT_iff _ _).2
    isplitl [Hepc]
    · iexists ve
      iexact Hepc
    · iexact Hc
  · imod HeapG.heap_update P.tvec $$ [HSI Hpc] with ⟨HSI, Hpc⟩
    · isplitl [HSI]
      · iexact HSI
      · iexact Hpc
    imod HeapG.heap_update 0 $$ [HSI Hie] with ⟨HSI, Hie⟩
    · isplitl [HSI]
      · iexact HSI
      · iexact Hie
    imod HeapG.heap_update a $$ [HSI Hepc] with ⟨HSI, Hepc⟩
    · isplitl [HSI]
      · iexact HSI
      · iexact Hepc
    icases HK with ⟨-, HT⟩
    imodintro
    rw [writeAll_trapWrites]
    isplitl [HSI]
    · iexact HSI
    iapply HT
    isplitl [Hpc]
    · iexact Hpc
    isplitl [Hie]
    · iexact Hie
    iapply (cellsT_iff _ _).2
    isplitl [Hepc]
    · iexact Hepc
    · iexact Hc

end NoStepIndex.Kernel

end
