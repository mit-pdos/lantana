import NoStepIndex.Examples.Kernel.Machine

/-! # The proof rules of the machine

One rule per instruction of the machine of `Examples/Kernel/Machine.lean`, for hart `h` at the
instruction `i` at address `a` (`hi : P.instr a = some i`). Every rule is stated for an arbitrary
pair of families `V W : NSet Nm × MExpr P × (Empty → PROP) → PROP` with the hypothesis
`hstep : ∀ a, wpPre S d V a ⊢ W a` ("a step whose continuation is in `V` is in `W`"), and
concludes `W (E, .run h, Φ)`. The two common pairs:

* `(pwp S d J ⊥, pwp S d J ⊥)`, with `hstep := pwp_bot_hstep` (`wpPre_gwp`), against any
  interface `J`, at the empty hypothesis;
* `(X ∨ pwp S d J X, pwp S d J X)`, with `hstep := pwp_hstep` (`wpPre_pwp`), for parameterized
  coinduction (`pwp_pcoind`): a rule proves `pwp S d J X E (.run h) Φ`, and its continuation
  concludes with the coinduction hypothesis (`ileft`) or with `pwp` (`iright`, then a rule).

Both are covered by the pair `(gwp S d J g g, gwp S d J r g)` at any hypotheses `r` (usable at
once) and `g` (usable after a step), with `hstep := gwp_hstep` (`wpPre_gwp`): at `r = g = ⊥` it
is the first; at `r = ⊥`, `g = X` it concludes `pwp S d J X`, from a continuation in
`gwp S d J X X`, which `X` and `pwp S d J X` both give (`gwp_base`, `gwp_of_guard`) and which goes
on by a rule at `(X, X)`.

**Interrupts off** (`step_*_fupd`; `step_*` is the same with `E' = E` and no masked update).
With `pre` and `post` the points-to assertions of exactly the cells that the instruction reads
and writes, other than `pc h` and `ie h`:

    fupd S d E E' iprop(Cell.pc h ↦ₘ a ∗ Cell.ie h ↦ₘ 0 ∗ pre ∗
        (Cell.pc h ↦ₘ a' ∗ Cell.ie h ↦ₘ ie₁ ∗ post -∗ fupd S d E' E (V (E, .run h, Φ))))
      ⊢ W (E, .run h, Φ)

The masked updates let a client open an invariant around the instruction and close it after.
When the content `m` of a memory cell of the footprint is only known once the invariant is open,
`step_load_fupd_ex`, `step_casi_fupd_ex`, `step_store_fupd_ex` and `step_swtch_fupd_ex` take the
resources as `∃ m, …` after the first masked update (from the core rule `step_instr_fupd_ex`).

**Interrupts on** (`step_*_trap_fupd` and `step_*_trap`), for the instructions that do not touch
`epc` (all but `rdepc`, `wrepc`, `iret`): a timer trap may be taken instead of the instruction,
and the continuation is the conjunction of the two cases, which share the resources:

    fupd S d E E' iprop(Cell.pc h ↦ₘ a ∗ Cell.ie h ↦ₘ 1 ∗ (∃ e, Cell.epc h ↦ₘ e) ∗ pre ∗
        ((Cell.pc h ↦ₘ a' ∗ Cell.ie h ↦ₘ ie₁ ∗ (∃ e, Cell.epc h ↦ₘ e) ∗ post -∗
            fupd S d E' E (V (E, .run h, Φ))) ∧
          (Cell.pc h ↦ₘ P.tvec ∗ Cell.ie h ↦ₘ 0 ∗ Cell.epc h ↦ₘ a ∗ pre -∗
            fupd S d E' E (V (E, .run h, Φ)))))
      ⊢ W (E, .run h, Φ)

In the proof mode: `iapply step_j_trap hstep (a := a) rfl`, the resources by `isplitl`, then
`isplit` for the two cases (each gets the remaining context). The normal case returns `epc` with
its value forgotten.

**The table.** The rules of `li` are `step_li`, `step_li_fupd`, `step_li_trap` and
`step_li_trap_fupd`, and so on; `addi_self` and `load_self` are the rules of `addi` and `load`
with one register used twice (separately owned registers are distinct, so the others are for
distinct registers). In the table `r ↦ v` is `Cell.reg h r ↦ₘ v`, `[x] ↦ v` is
`Cell.mem x ↦ₘ v`, `epc ↦ e` is `Cell.epc h ↦ₘ e`, and `o` is `off`; `post` is `pre` with the
writes of the instruction done. `ie₁` is the interrupt flag before the instruction (`0` off, `1`
on), except after `di` (`0`), `ei` and `iret` (`1`).

| rule | `pre` | writes | `a'` |
|---|---|---|---|
| `li rd n` | `rd ↦ v` | `rd := n` | `a + 1` |
| `addi rd rs n` | `rd ↦ v ∗ rs ↦ x` | `rd := x + n` | `a + 1` |
| `addi_self rd n` | `rd ↦ x` | `rd := x + n` | `a + 1` |
| `load rd rb o` | `rd ↦ v ∗ rb ↦ x ∗ [x + o] ↦ m` | `rd := m` | `a + 1` |
| `load_self rd o` | `rd ↦ x ∗ [x + o] ↦ m` | `rd := m` | `a + 1` |
| `store rs rb o` | `rs ↦ v ∗ rb ↦ x ∗ [x + o] ↦ m` | `[x + o] := v` | `a + 1` |
| `casi rd rb o exp new` | `rd ↦ v ∗ rb ↦ x ∗ [x + o] ↦ m` | see below | `a + 1` |
| `beqz r t` | `r ↦ v` | | `if v = 0 then t else a + 1` |
| `j t` | | | `t` |
| `jal t` | `ra ↦ r` | `ra := a + 1` | `t` |
| `ret` | `ra ↦ r` | | `r` |
| `swtch` | `ra ↦ r ∗ a0 ↦ x ∗ t0 ↦ y ∗ [x] ↦ m₁ ∗ [y] ↦ m` | `ra := m`, `[x] := r` | `m` |
| `rdepc rd` (off only) | `rd ↦ v ∗ epc ↦ e` | `rd := e` | `a + 1` |
| `wrepc rs` (off only) | `rs ↦ v ∗ epc ↦ e` | `epc := v` | `a + 1` |
| `iret` (off only) | `epc ↦ e` | `ie := 1` | `e` |
| `di` | | `ie := 0` | `a + 1` |
| `ei` | | `ie := 1` | `a + 1` |

`casi` writes `rd := if m = exp then 1 else 0` and `[x + o] := if m = exp then new else m`.
`boot` (`step_boot`): `iprop(V (E, .run 0, Φ) ∗ V (S, .run 1, forkPost)) ⊢ W (E, .boot, Φ)`.

**Fractions.** A cell that an instruction only reads may be owned in part: `c ↦ₘ{q} v` is enough
to read it, and it is returned at the same fraction. The rules of the table take every cell whole;
`step_load_frac`, `step_load_frac_fupd`, `step_load_frac_trap` and `step_load_frac_trap_fupd` are
those of `load rd rb o` with the memory cell at any fraction (`[x + o] ↦{q} m` before and after),
and the core rules give the same for any cell that an instruction reads without writing it.

**How they are proved.** `step_run` is a step of a hart for any resources `Q` from which the
state interpretation gives the possible steps and their effect. The core rules
`step_instr_fupd` (interrupts off) and `step_instr_trap_fupd` (on) take the instruction's
footprint as a list of `Slot`s (a cell, its value before, and its `Access`: read from a fraction
of the cell, or written with a value, which needs the whole cell); their hypothesis `hexec`, that
the instruction's writes (`Instr.exec`) in any state holding the footprint are the footprint's,
is discharged by `exec_tac`. The heap is updated generically (`cells_lookup`, `cells_update`),
and the trap by three updates. The points-to assertions of a list of cells, each with its
fraction (`cells`, `cellsK`, `cellsT`), unfold, on the concrete lists of each corollary, to the
separating conjunctions of its statement, so that each corollary is the core rule applied to its
footprint, with no proof of its own. -/

noncomputable section

namespace NoStepIndex.Kernel
open Iris BI Iris.ProofMode Registry
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep

variable {PROP : Type _} [BI PROP] [BIAffine PROP] [BIUpdate PROP] {Nm K : Type _}
  [Registry PROP Nm K] [HeapG PROP Cell Nat]

/-! ## Lists of cells -/

section cells

/-- The points-to assertions of a list of cells, each given as the cell, the fraction of it that
is owned and its value, separated (with no trailing `emp`). -/
def cells : List (Cell × Qp × Nat) → PROP
  | [] => emp
  | [c] => c.1 ↦ₘ{c.2.1} c.2.2
  | c :: d :: l => iprop(c.1 ↦ₘ{c.2.1} c.2.2 ∗ cells (d :: l))

/-- The points-to assertions of a list of cells (each with a fraction), then `Q`. -/
def cellsK : List (Cell × Qp × Nat) → PROP → PROP
  | [], Q => Q
  | c :: l, Q => iprop(c.1 ↦ₘ{c.2.1} c.2.2 ∗ cellsK l Q)

/-- `Q`, then the points-to assertions of a list of cells (each with a fraction; with no trailing
`emp`). -/
def cellsT (Q : PROP) : List (Cell × Qp × Nat) → PROP
  | [] => Q
  | c :: l => iprop(Q ∗ cells (c :: l))

omit [BIAffine PROP] in
/-- A list of cells, by its first cell. -/
theorem cells_cons (c : Cell) (q : Qp) (v : Nat) (l : List (Cell × Qp × Nat)) :
    cells (PROP := PROP) ((c, q, v) :: l) ⊣⊢ iprop(c ↦ₘ{q} v ∗ cells l) := by
  cases l with
  | nil => exact sep_emp.symm
  | cons d l => exact .rfl

omit [BIAffine PROP] in
/-- `cellsK` is the separating conjunction of the cells and `Q`. -/
theorem cellsK_iff (l : List (Cell × Qp × Nat)) (Q : PROP) :
    cellsK l Q ⊣⊢ iprop(cells l ∗ Q) := by
  induction l with
  | nil => exact emp_sep.symm
  | cons c l ih =>
    exact (sep_congr_right ih).trans <|
      sep_assoc.symm.trans (sep_congr_left (cells_cons c.1 c.2.1 c.2.2 l).symm)

omit [BIAffine PROP] in
/-- `cellsT` is the separating conjunction of `Q` and the cells. -/
theorem cellsT_iff (Q : PROP) (l : List (Cell × Qp × Nat)) :
    cellsT Q l ⊣⊢ iprop(Q ∗ cells l) := by
  cases l with
  | nil => exact sep_emp.symm
  | cons c l => exact .rfl

omit [BIAffine PROP] in
/-- `cellsK` is monotone in what follows the cells. -/
theorem cellsK_mono {l : List (Cell × Qp × Nat)} {Q Q' : PROP} (h : Q ⊢ Q') :
    cellsK l Q ⊢ cellsK l Q' := by
  induction l with
  | nil => exact h
  | cons c l ih => exact sep_mono_right ih

variable {σ : MState}

/-- The heap holds the cells of which a fraction is owned. -/
theorem cells_lookup (l : List (Cell × Qp × Nat)) :
    HeapG.heapInterp σ ∗ cells (PROP := PROP) l ⊢ ⌜∀ c ∈ l, σ c.1 = some c.2.2⌝ := by
  induction l with
  | nil => exact pure_intro (by simp)
  | cons c l ih =>
    refine (sep_mono_right (cells_cons c.1 c.2.1 c.2.2 l).1).trans ?_
    iintro ⟨HSI, Hc, Hl⟩
    ihave %h₁ := HeapG.pointsToFrac_lookup $$ [HSI Hc]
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

/-- How an instruction uses a cell of its footprint: it only reads it, for which any fraction `q`
of the cell is enough, or it writes `w` to it, for which the whole cell is needed. -/
inductive Access where
  /-- The cell is only read, from the fraction `q` of it. -/
  | read (q : Qp)
  /-- The value `w` is written to the cell. -/
  | write (w : Nat)

namespace Access

/-- The fraction of the cell that an access needs: `q` for a read from `q`, the whole cell for a
write. -/
def frac : Access → Qp
  | read q => q
  | write _ => 1

/-- The value written by an access, if it writes. -/
def written : Access → Option Nat
  | read _ => none
  | write w => some w

/-- The access of a whole cell that is written if a value is given and only read otherwise. -/
def ofOption : Option Nat → Access
  | none => read 1
  | some w => write w

/-- The access of `ofOption` needs the whole cell. -/
@[simp] theorem frac_ofOption (o : Option Nat) : (ofOption o).frac = 1 := by
  cases o <;> rfl

/-- The access of `ofOption o` writes `o`. -/
@[simp] theorem written_ofOption (o : Option Nat) : (ofOption o).written = o := by
  cases o <;> rfl

end Access

/-- A cell of the footprint of an instruction: the cell, its value before the instruction, and
how the instruction uses it (`Access`: a read from a fraction of it, or a write of a value). -/
abbrev Slot : Type := Cell × Nat × Access

/-- A cell of a footprint before the instruction, with the fraction of it that is needed. -/
def Slot.pre (s : Slot) : Cell × Qp × Nat := (s.1, s.2.2.frac, s.2.1)

/-- A cell of a footprint after the instruction, with the same fraction of it. -/
def Slot.post (s : Slot) : Cell × Qp × Nat := (s.1, s.2.2.frac, s.2.2.written.getD s.2.1)

/-- The write of a cell of a footprint, if it is written. -/
def Slot.write (s : Slot) : Option (Cell × Nat) := s.2.2.written.map fun v => (s.1, v)

/-- Owning the cells of a footprint before an instruction (a fraction of each cell that is only
read, the whole of each cell that is written), the heap is updated by its writes, and the cells
are owned after it. -/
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
    | read q =>
      show HeapG.heapInterp σ ∗ cells ((c, q, v) :: sl.map Slot.pre) ⊢
        |==> (HeapG.heapInterp (writeAll σ (sl.filterMap Slot.write)) ∗
          cells ((c, q, v) :: sl.map Slot.post))
      refine (sep_mono_right (cells_cons _ _ _ _).1).trans ?_
      refine Entails.trans ?_ (bupd_mono (sep_mono_right (cells_cons _ _ _ _).2))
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
    | write w =>
      show HeapG.heapInterp σ ∗ cells ((c, 1, v) :: sl.map Slot.pre) ⊢
        |==> (HeapG.heapInterp (writeAll (σ.set c (some w)) (sl.filterMap Slot.write)) ∗
          cells ((c, 1, w) :: sl.map Slot.post))
      refine (sep_mono_right (cells_cons _ _ _ _).1).trans ?_
      refine Entails.trans ?_ (bupd_mono (sep_mono_right (cells_cons _ _ _ _).2))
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
/-- The cells of a footprint before an instruction, by its first two cells: the first written, the
second written or read as a whole (`Access.ofOption`). -/
theorem cells_slots_pre {c₁ c₂ : Cell} {v₁ w₁ v₂ : Nat} {o₂ : Option Nat} {rest : List Slot} :
    cells (PROP := PROP)
        (List.map Slot.pre ((c₁, v₁, .write w₁) :: (c₂, v₂, .ofOption o₂) :: rest)) ⊣⊢
      iprop(c₁ ↦ₘ v₁ ∗ c₂ ↦ₘ v₂ ∗ cells (rest.map Slot.pre)) := by
  cases o₂ <;> exact (cells_cons _ _ _ _).trans (sep_congr_right (cells_cons _ _ _ _))

omit [BIAffine PROP] in
/-- The cells of a footprint after an instruction, by its first two cells: the first written, the
second written or read as a whole (`Access.ofOption`). -/
theorem cells_slots_post {c₁ c₂ : Cell} {v₁ w₁ v₂ : Nat} {o₂ : Option Nat} {rest : List Slot} :
    cells (PROP := PROP)
        (List.map Slot.post ((c₁, v₁, .write w₁) :: (c₂, v₂, .ofOption o₂) :: rest)) ⊣⊢
      iprop(c₁ ↦ₘ w₁ ∗ c₂ ↦ₘ o₂.getD v₂ ∗ cells (rest.map Slot.post)) := by
  cases o₂ <;> exact (cells_cons _ _ _ _).trans (sep_congr_right (cells_cons _ _ _ _))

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
  (.pc h, a, .write a') :: (.ie h, 0, .ofOption ie') :: rest

/-- The footprint of an instruction at address `a` of hart `h` run with interrupts on: as
`offSlots`, with the interrupt flag at `1`. -/
abbrev onSlots (h a a' : Nat) (ie' : Option Nat) (rest : List Slot) : List Slot :=
  (.pc h, a, .write a') :: (.ie h, 1, .ofOption ie') :: rest

/-- The hypothesis of `step_run` for an instruction run with interrupts off: the instruction `i`
at address `a` of hart `h`, whose writes in any state that holds the cells of the footprint
`offSlots h a a' ie' rest` are the writes of the footprint (`hexec`), can step from the cells of
the footprint before it, and its only step leaves the cells after it. -/
theorem instr_off_step {h a a' : Nat} {i : Instr}
    (hi : P.instr a = some i) {ie' : Option Nat} {rest : List Slot}
    (hexec : ∀ σ : MState, σ (.pc h) = some a → σ (.ie h) = some 0 →
      (∀ s ∈ rest, σ s.1 = some s.2.1) →
        i.exec h a σ = some ((offSlots h a a' ie' rest).filterMap Slot.write))
    {E E' : NSet Nm} {Φ : Empty → PROP} (σ : MState) :
    stateInterp σ ∗ cellsK ((offSlots h a a' ie' rest).map Slot.pre)
      iprop(cells ((offSlots h a a' ie' rest).map Slot.post) -∗
        fupd S d E' E (V (E, .run h, Φ))) ⊢ ⌜∃ σ', HartStep P h σ σ'⌝ ∗
      ∀ σ', ⌜HartStep P h σ σ'⌝ -∗ |==> (stateInterp σ' ∗ fupd S d E' E (V (E, .run h, Φ))) := by
  refine (sep_mono_right (cellsK_iff _ _).1).trans ?_
  iintro ⟨HSI, Hc, HK⟩
  ihave %hσ := cells_lookup _ $$ [HSI Hc]
  · isplitl [HSI]
    · iexact HSI
    · iexact Hc
  have hpc : σ (.pc h) = some a := hσ (.pc h, 1, a) (by simp [Slot.pre, Access.frac])
  have hie : σ (.ie h) = some 0 := hσ (.ie h, 1, 0) (by simp [Slot.pre])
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
        fupd S d E' E (V (E, .run h, Φ)))) ⊢ W (E, .run h, Φ) :=
  step_run hstep (instr_off_step hi hexec)

/-- The core rule with interrupts off, for a footprint chosen after the masked update: as
`step_instr_fupd`, with the footprint (and the target `a'`) depending on a witness `x` that the
resources provide, for instance the content of a cell found in an invariant opened by the masked
update. -/
theorem step_instr_fupd_ex (hstep : ∀ a, wpPre S d V a ⊢ W a) {h a : Nat} {i : Instr}
    (hi : P.instr a = some i) {A : Type _} {a' : A → Nat} {ie' : Option Nat}
    {rest : A → List Slot}
    (hexec : ∀ x, ∀ σ : MState, σ (.pc h) = some a → σ (.ie h) = some 0 →
      (∀ s ∈ rest x, σ s.1 = some s.2.1) →
        i.exec h a σ = some ((offSlots h a (a' x) ie' (rest x)).filterMap Slot.write))
    {E E' : NSet Nm} {Φ : Empty → PROP} :
    fupd S d E E' iprop(∃ x, cellsK ((offSlots h a (a' x) ie' (rest x)).map Slot.pre)
      iprop(cells ((offSlots h a (a' x) ie' (rest x)).map Slot.post) -∗
        fupd S d E' E (V (E, .run h, Φ)))) ⊢ W (E, .run h, Φ) :=
  step_run hstep fun σ =>
    sep_exists_left.1.trans (exists_elim fun x => instr_off_step hi (hexec x) σ)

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
    fupd S d E E' (cellsK [(.pc h, 1, a), (.ie h, 1, 1)] iprop((∃ v, Cell.epc h ↦ₘ v) ∗
      cellsK (rest.map Slot.pre) iprop(
        (cellsK [(.pc h, 1, a'), (.ie h, 1, ie'.getD 1)]
            (cellsT iprop(∃ v, Cell.epc h ↦ₘ v) (rest.map Slot.post)) -∗
          fupd S d E' E (V (E, .run h, Φ))) ∧
        (cellsK [(.pc h, 1, P.tvec), (.ie h, 1, 0)]
          (cellsT (Cell.epc h ↦ₘ a) (rest.map Slot.pre)) -∗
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

/-- The core rule with interrupts off and the masks unchanged (no masked update). -/
theorem step_instr (hstep : ∀ a, wpPre S d V a ⊢ W a) {h a a' : Nat} {i : Instr}
    (hi : P.instr a = some i) {ie' : Option Nat} {rest : List Slot}
    (hexec : ∀ σ : MState, σ (.pc h) = some a → σ (.ie h) = some 0 →
      (∀ s ∈ rest, σ s.1 = some s.2.1) →
        i.exec h a σ = some ((offSlots h a a' ie' rest).filterMap Slot.write))
    {E : NSet Nm} {Φ : Empty → PROP} :
    cellsK ((offSlots h a a' ie' rest).map Slot.pre)
      iprop(cells ((offSlots h a a' ie' rest).map Slot.post) -∗ V (E, .run h, Φ)) ⊢
        W (E, .run h, Φ) :=
  fupd_intro.trans <| (fupd_mono (cellsK_mono (wand_mono_right fupd_intro))).trans
    (step_instr_fupd hstep hi hexec)

/-- The core rule with interrupts on and the masks unchanged (no masked update). -/
theorem step_instr_trap (hstep : ∀ a, wpPre S d V a ⊢ W a) {h a a' : Nat} {i : Instr}
    (hi : P.instr a = some i) {ie' : Option Nat} {rest : List Slot}
    (hexec : ∀ σ : MState, σ (.pc h) = some a → σ (.ie h) = some 1 →
      (∀ s ∈ rest, σ s.1 = some s.2.1) →
        i.exec h a σ = some ((onSlots h a a' ie' rest).filterMap Slot.write))
    {E : NSet Nm} {Φ : Empty → PROP} :
    cellsK [(.pc h, 1, a), (.ie h, 1, 1)] iprop((∃ v, Cell.epc h ↦ₘ v) ∗
      cellsK (rest.map Slot.pre) iprop(
        (cellsK [(.pc h, 1, a'), (.ie h, 1, ie'.getD 1)]
            (cellsT iprop(∃ v, Cell.epc h ↦ₘ v) (rest.map Slot.post)) -∗ V (E, .run h, Φ)) ∧
        (cellsK [(.pc h, 1, P.tvec), (.ie h, 1, 0)]
          (cellsT (Cell.epc h ↦ₘ a) (rest.map Slot.pre)) -∗
          V (E, .run h, Φ)))) ⊢ W (E, .run h, Φ) :=
  fupd_intro.trans <| (fupd_mono (cellsK_mono (sep_mono_right (cellsK_mono
    (and_mono (wand_mono_right fupd_intro) (wand_mono_right fupd_intro)))))).trans
      (step_instr_trap_fupd hstep hi hexec)

/-- Discharge the hypothesis `hexec` of the core rules: the writes of the instruction, computed
from the values of the cells of its footprint. -/
scoped macro "exec_tac" : tactic => `(tactic| (
  intro σ _ _ hσ
  simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq,
    List.not_mem_nil, false_imp_iff, imp_true_iff, implies_true, and_true] at hσ
  simp_all [Instr.exec] <;> rfl))

/-! ## Boot, and the two common pairs of families -/

/-- The boot thread steps, in any state, to hart `0` at the mask `E` and forks hart `1` at the
mask `S` with the postcondition `forkPost` of forked threads. -/
theorem step_boot (hstep : ∀ a, wpPre S d V a ⊢ W a) {E : NSet Nm} {Φ : Empty → PROP} :
    iprop(V (E, .run 0, Φ) ∗ V (S, .run 1, forkPost)) ⊢ W (E, .boot, Φ) := by
  refine Entails.trans ?_ (hstep _)
  rw [wpPre_of_toVal_none (toVal_mExpr _)]
  iintro ⟨H0, H1⟩ %σ HSI
  imod fupd_mask_subseteq (S := S) (d := d) (NSet.empty_subset E) with Hclose
  imodintro
  isplitr
  · ipureintro
    exact ⟨[], _, _, _, primStep_boot_iff.2 ⟨rfl, rfl, rfl, rfl⟩⟩
  iintro %obs %e₂ %σ₂ %efs %hst
  obtain ⟨-, rfl, rfl, rfl⟩ := primStep_boot_iff.1 hst
  imod Hclose
  imodintro
  isplitl [HSI]
  · iexact HSI
  isplitl [H0]
  · iexact H0
  · iapply BigSepL.bigSepL_singleton.2
    iexact H1

omit [BIAffine PROP] in
/-- The pair `(pwp ⊥, pwp ⊥)`, against any interface: a step whose continuation is in the weakest
precondition at the empty hypothesis is in it (`wpPre_gwp`). -/
theorem pwp_bot_hstep {J : Iface PROP Nm (MExpr P) Empty}
    (a : NSet Nm × MExpr P × (Empty → PROP)) :
    wpPre S d (fun a => pwp S d J ⊥ a.1 a.2.1 a.2.2) a ⊢ pwp S d J ⊥ a.1 a.2.1 a.2.2 :=
  wpPre_gwp_fold a

omit [BIAffine PROP] in
/-- The pair `(X ∨ pwp S d J X, pwp S d J X)` of parameterized coinduction, against any
interface: a step whose continuation is in the coinduction hypothesis `X` or in `pwp` is in
`pwp` (`wpPre_pwp`). -/
theorem pwp_hstep {J : Iface PROP Nm (MExpr P) Empty}
    {X : NSet Nm × MExpr P × (Empty → PROP) → PROP} (a : NSet Nm × MExpr P × (Empty → PROP)) :
    wpPre S d (fun a => iprop(X a ∨ pwp S d J X a.1 a.2.1 a.2.2)) a ⊢ pwp S d J X a.1 a.2.1 a.2.2 :=
  wpPre_pwp

omit [BIAffine PROP] in
/-- The pair `(gwp S d J g g, gwp S d J r g)`, against any interface and at any hypotheses: a step
whose continuation is in the weakest precondition at the guarded hypothesis `g`, now usable at
once, is in the weakest precondition at `(r, g)` (`wpPre_gwp`). At `r = g = ⊥` it is
`pwp_bot_hstep`. -/
theorem gwp_hstep {J : Iface PROP Nm (MExpr P) Empty}
    {r g : NSet Nm × MExpr P × (Empty → PROP) → PROP} (a : NSet Nm × MExpr P × (Empty → PROP)) :
    wpPre S d (fun a => gwp S d J g g a.1 a.2.1 a.2.2) a ⊢ gwp S d J r g a.1 a.2.1 a.2.2 :=
  wpPre_gwp

/-! ## Interrupts off

One rule per instruction, with the masked updates (`step_*_fupd`) and without them
(`step_*`, the masks unchanged). -/

section off

variable (hstep : ∀ a, wpPre S d V a ⊢ W a) {h a : Nat} {E E' : NSet Nm} {Φ : Empty → PROP}
include hstep

/-- `li rd n`, interrupts off, with masked updates around it. -/
theorem step_li_fupd {rd : Reg} {n v : Nat} (hi : P.instr a = some (.li rd n)) :
    fupd S d E E' iprop(Cell.pc h ↦ₘ a ∗ Cell.ie h ↦ₘ 0 ∗ Cell.reg h rd ↦ₘ v ∗
      (Cell.pc h ↦ₘ a + 1 ∗ Cell.ie h ↦ₘ 0 ∗ Cell.reg h rd ↦ₘ n -∗
        fupd S d E' E (V (E, .run h, Φ)))) ⊢ W (E, .run h, Φ) :=
  step_instr_fupd hstep hi (a' := a + 1) (ie' := none)
    (rest := [(.reg h rd, v, .write n)]) (by exec_tac)

/-- `li rd n`, interrupts off, masks unchanged. -/
theorem step_li {rd : Reg} {n v : Nat} (hi : P.instr a = some (.li rd n)) :
    iprop(Cell.pc h ↦ₘ a ∗ Cell.ie h ↦ₘ 0 ∗ Cell.reg h rd ↦ₘ v ∗
      (Cell.pc h ↦ₘ a + 1 ∗ Cell.ie h ↦ₘ 0 ∗ Cell.reg h rd ↦ₘ n -∗
        V (E, .run h, Φ))) ⊢ W (E, .run h, Φ) :=
  step_instr hstep hi (a' := a + 1) (ie' := none) (rest := [(.reg h rd, v, .write n)]) (by exec_tac)

/-- `addi rd rs n` for distinct `rd` and `rs`, interrupts off, with masked updates around it. -/
theorem step_addi_fupd {rd rs : Reg} {n v x : Nat} (hi : P.instr a = some (.addi rd rs n)) :
    fupd S d E E' iprop(Cell.pc h ↦ₘ a ∗ Cell.ie h ↦ₘ 0 ∗ Cell.reg h rd ↦ₘ v ∗ Cell.reg h rs ↦ₘ x ∗
      (Cell.pc h ↦ₘ a + 1 ∗ Cell.ie h ↦ₘ 0 ∗ Cell.reg h rd ↦ₘ x + n ∗ Cell.reg h rs ↦ₘ x -∗
        fupd S d E' E (V (E, .run h, Φ)))) ⊢ W (E, .run h, Φ) :=
  step_instr_fupd hstep hi (a' := a + 1) (ie' := none)
    (rest := [(.reg h rd, v, .write (x + n)), (.reg h rs, x, .read 1)]) (by exec_tac)

/-- `addi rd rs n` for distinct `rd` and `rs`, interrupts off, masks unchanged. -/
theorem step_addi {rd rs : Reg} {n v x : Nat} (hi : P.instr a = some (.addi rd rs n)) :
    iprop(Cell.pc h ↦ₘ a ∗ Cell.ie h ↦ₘ 0 ∗ Cell.reg h rd ↦ₘ v ∗ Cell.reg h rs ↦ₘ x ∗
      (Cell.pc h ↦ₘ a + 1 ∗ Cell.ie h ↦ₘ 0 ∗ Cell.reg h rd ↦ₘ x + n ∗ Cell.reg h rs ↦ₘ x -∗
        V (E, .run h, Φ))) ⊢ W (E, .run h, Φ) :=
  step_instr hstep hi (a' := a + 1) (ie' := none)
    (rest := [(.reg h rd, v, .write (x + n)), (.reg h rs, x, .read 1)]) (by exec_tac)

/-- `addi rd rd n`, interrupts off, with masked updates around it. -/
theorem step_addi_self_fupd {rd : Reg} {n x : Nat} (hi : P.instr a = some (.addi rd rd n)) :
    fupd S d E E' iprop(Cell.pc h ↦ₘ a ∗ Cell.ie h ↦ₘ 0 ∗ Cell.reg h rd ↦ₘ x ∗
      (Cell.pc h ↦ₘ a + 1 ∗ Cell.ie h ↦ₘ 0 ∗ Cell.reg h rd ↦ₘ x + n -∗
        fupd S d E' E (V (E, .run h, Φ)))) ⊢ W (E, .run h, Φ) :=
  step_instr_fupd hstep hi (a' := a + 1) (ie' := none)
    (rest := [(.reg h rd, x, .write (x + n))]) (by exec_tac)

/-- `addi rd rd n`, interrupts off, masks unchanged. -/
theorem step_addi_self {rd : Reg} {n x : Nat} (hi : P.instr a = some (.addi rd rd n)) :
    iprop(Cell.pc h ↦ₘ a ∗ Cell.ie h ↦ₘ 0 ∗ Cell.reg h rd ↦ₘ x ∗
      (Cell.pc h ↦ₘ a + 1 ∗ Cell.ie h ↦ₘ 0 ∗ Cell.reg h rd ↦ₘ x + n -∗
        V (E, .run h, Φ))) ⊢ W (E, .run h, Φ) :=
  step_instr hstep hi (a' := a + 1) (ie' := none)
    (rest := [(.reg h rd, x, .write (x + n))]) (by exec_tac)

/-- `load rd rb off` for distinct `rd` and `rb`, interrupts off, with masked updates around it. -/
theorem step_load_fupd {rd rb : Reg} {off v x m : Nat} (hi : P.instr a = some (.load rd rb off)) :
    fupd S d E E' iprop(Cell.pc h ↦ₘ a ∗ Cell.ie h ↦ₘ 0 ∗ Cell.reg h rd ↦ₘ v ∗ Cell.reg h rb ↦ₘ x ∗
      Cell.mem (x + off) ↦ₘ m ∗
      (Cell.pc h ↦ₘ a + 1 ∗ Cell.ie h ↦ₘ 0 ∗ Cell.reg h rd ↦ₘ m ∗ Cell.reg h rb ↦ₘ x ∗
        Cell.mem (x + off) ↦ₘ m -∗
        fupd S d E' E (V (E, .run h, Φ)))) ⊢ W (E, .run h, Φ) :=
  step_instr_fupd hstep hi (a' := a + 1) (ie' := none)
    (rest := [(.reg h rd, v, .write m), (.reg h rb, x, .read 1), (.mem (x + off), m, .read 1)])
    (by exec_tac)

/-- `load rd rb off` for distinct `rd` and `rb`, interrupts off, masks unchanged. -/
theorem step_load {rd rb : Reg} {off v x m : Nat} (hi : P.instr a = some (.load rd rb off)) :
    iprop(Cell.pc h ↦ₘ a ∗ Cell.ie h ↦ₘ 0 ∗ Cell.reg h rd ↦ₘ v ∗ Cell.reg h rb ↦ₘ x ∗
      Cell.mem (x + off) ↦ₘ m ∗
      (Cell.pc h ↦ₘ a + 1 ∗ Cell.ie h ↦ₘ 0 ∗ Cell.reg h rd ↦ₘ m ∗ Cell.reg h rb ↦ₘ x ∗
        Cell.mem (x + off) ↦ₘ m -∗
        V (E, .run h, Φ))) ⊢ W (E, .run h, Φ) :=
  step_instr hstep hi (a' := a + 1) (ie' := none)
    (rest := [(.reg h rd, v, .write m), (.reg h rb, x, .read 1), (.mem (x + off), m, .read 1)])
    (by exec_tac)

/-- `load rd rd off`, interrupts off, with masked updates around it. -/
theorem step_load_self_fupd {rd : Reg} {off x m : Nat} (hi : P.instr a = some (.load rd rd off)) :
    fupd S d E E' iprop(Cell.pc h ↦ₘ a ∗ Cell.ie h ↦ₘ 0 ∗ Cell.reg h rd ↦ₘ x ∗
      Cell.mem (x + off) ↦ₘ m ∗
      (Cell.pc h ↦ₘ a + 1 ∗ Cell.ie h ↦ₘ 0 ∗ Cell.reg h rd ↦ₘ m ∗ Cell.mem (x + off) ↦ₘ m -∗
        fupd S d E' E (V (E, .run h, Φ)))) ⊢ W (E, .run h, Φ) :=
  step_instr_fupd hstep hi (a' := a + 1) (ie' := none)
    (rest := [(.reg h rd, x, .write m), (.mem (x + off), m, .read 1)]) (by exec_tac)

/-- `load rd rd off`, interrupts off, masks unchanged. -/
theorem step_load_self {rd : Reg} {off x m : Nat} (hi : P.instr a = some (.load rd rd off)) :
    iprop(Cell.pc h ↦ₘ a ∗ Cell.ie h ↦ₘ 0 ∗ Cell.reg h rd ↦ₘ x ∗ Cell.mem (x + off) ↦ₘ m ∗
      (Cell.pc h ↦ₘ a + 1 ∗ Cell.ie h ↦ₘ 0 ∗ Cell.reg h rd ↦ₘ m ∗ Cell.mem (x + off) ↦ₘ m -∗
        V (E, .run h, Φ))) ⊢ W (E, .run h, Φ) :=
  step_instr hstep hi (a' := a + 1) (ie' := none)
    (rest := [(.reg h rd, x, .write m), (.mem (x + off), m, .read 1)]) (by exec_tac)

/-- `load rd rb off` for distinct `rd` and `rb`, interrupts off, from the fraction `q` of the
memory cell (the instruction only reads it), with masked updates around it. -/
theorem step_load_frac_fupd {rd rb : Reg} {off v x m : Nat} {q : Qp}
    (hi : P.instr a = some (.load rd rb off)) :
    fupd S d E E' iprop(Cell.pc h ↦ₘ a ∗ Cell.ie h ↦ₘ 0 ∗ Cell.reg h rd ↦ₘ v ∗ Cell.reg h rb ↦ₘ x ∗
      Cell.mem (x + off) ↦ₘ{q} m ∗
      (Cell.pc h ↦ₘ a + 1 ∗ Cell.ie h ↦ₘ 0 ∗ Cell.reg h rd ↦ₘ m ∗ Cell.reg h rb ↦ₘ x ∗
        Cell.mem (x + off) ↦ₘ{q} m -∗
        fupd S d E' E (V (E, .run h, Φ)))) ⊢ W (E, .run h, Φ) :=
  step_instr_fupd hstep hi (a' := a + 1) (ie' := none)
    (rest := [(.reg h rd, v, .write m), (.reg h rb, x, .read 1), (.mem (x + off), m, .read q)])
    (by exec_tac)

/-- `load rd rb off` for distinct `rd` and `rb`, interrupts off, from the fraction `q` of the
memory cell (the instruction only reads it), masks unchanged. -/
theorem step_load_frac {rd rb : Reg} {off v x m : Nat} {q : Qp}
    (hi : P.instr a = some (.load rd rb off)) :
    iprop(Cell.pc h ↦ₘ a ∗ Cell.ie h ↦ₘ 0 ∗ Cell.reg h rd ↦ₘ v ∗ Cell.reg h rb ↦ₘ x ∗
      Cell.mem (x + off) ↦ₘ{q} m ∗
      (Cell.pc h ↦ₘ a + 1 ∗ Cell.ie h ↦ₘ 0 ∗ Cell.reg h rd ↦ₘ m ∗ Cell.reg h rb ↦ₘ x ∗
        Cell.mem (x + off) ↦ₘ{q} m -∗
        V (E, .run h, Φ))) ⊢ W (E, .run h, Φ) :=
  step_instr hstep hi (a' := a + 1) (ie' := none)
    (rest := [(.reg h rd, v, .write m), (.reg h rb, x, .read 1), (.mem (x + off), m, .read q)])
    (by exec_tac)

/-- `store rs rb off` for distinct `rs` and `rb`, interrupts off, with masked updates around it. -/
theorem step_store_fupd {rs rb : Reg} {off v x m : Nat} (hi : P.instr a = some (.store rs rb off)) :
    fupd S d E E' iprop(Cell.pc h ↦ₘ a ∗ Cell.ie h ↦ₘ 0 ∗ Cell.reg h rs ↦ₘ v ∗ Cell.reg h rb ↦ₘ x ∗
      Cell.mem (x + off) ↦ₘ m ∗
      (Cell.pc h ↦ₘ a + 1 ∗ Cell.ie h ↦ₘ 0 ∗ Cell.reg h rs ↦ₘ v ∗ Cell.reg h rb ↦ₘ x ∗
        Cell.mem (x + off) ↦ₘ v -∗
        fupd S d E' E (V (E, .run h, Φ)))) ⊢ W (E, .run h, Φ) :=
  step_instr_fupd hstep hi (a' := a + 1) (ie' := none)
    (rest := [(.reg h rs, v, .read 1), (.reg h rb, x, .read 1), (.mem (x + off), m, .write v)])
    (by exec_tac)

/-- `store rs rb off` for distinct `rs` and `rb`, interrupts off, masks unchanged. -/
theorem step_store {rs rb : Reg} {off v x m : Nat} (hi : P.instr a = some (.store rs rb off)) :
    iprop(Cell.pc h ↦ₘ a ∗ Cell.ie h ↦ₘ 0 ∗ Cell.reg h rs ↦ₘ v ∗ Cell.reg h rb ↦ₘ x ∗
      Cell.mem (x + off) ↦ₘ m ∗
      (Cell.pc h ↦ₘ a + 1 ∗ Cell.ie h ↦ₘ 0 ∗ Cell.reg h rs ↦ₘ v ∗ Cell.reg h rb ↦ₘ x ∗
        Cell.mem (x + off) ↦ₘ v -∗
        V (E, .run h, Φ))) ⊢ W (E, .run h, Φ) :=
  step_instr hstep hi (a' := a + 1) (ie' := none)
    (rest := [(.reg h rs, v, .read 1), (.reg h rb, x, .read 1), (.mem (x + off), m, .write v)])
    (by exec_tac)

/-- `casi rd rb off exp new` for distinct `rd` and `rb`, interrupts off, with masked updates around
it. -/
theorem step_casi_fupd {rd rb : Reg} {off exp new v x m : Nat}
    (hi : P.instr a = some (.casi rd rb off exp new)) :
    fupd S d E E' iprop(Cell.pc h ↦ₘ a ∗ Cell.ie h ↦ₘ 0 ∗ Cell.reg h rd ↦ₘ v ∗ Cell.reg h rb ↦ₘ x ∗
      Cell.mem (x + off) ↦ₘ m ∗
      (Cell.pc h ↦ₘ a + 1 ∗ Cell.ie h ↦ₘ 0 ∗ Cell.reg h rd ↦ₘ (if m = exp then 1 else 0) ∗
        Cell.reg h rb ↦ₘ x ∗ Cell.mem (x + off) ↦ₘ (if m = exp then new else m) -∗
        fupd S d E' E (V (E, .run h, Φ)))) ⊢ W (E, .run h, Φ) :=
  step_instr_fupd hstep hi (a' := a + 1) (ie' := none)
    (rest := [(.reg h rd, v, .write (if m = exp then 1 else 0)), (.reg h rb, x, .read 1),
      (.mem (x + off), m, .write (if m = exp then new else m))])
    (by exec_tac)

/-- `casi rd rb off exp new` for distinct `rd` and `rb`, interrupts off, masks unchanged. -/
theorem step_casi {rd rb : Reg} {off exp new v x m : Nat}
    (hi : P.instr a = some (.casi rd rb off exp new)) :
    iprop(Cell.pc h ↦ₘ a ∗ Cell.ie h ↦ₘ 0 ∗ Cell.reg h rd ↦ₘ v ∗ Cell.reg h rb ↦ₘ x ∗
      Cell.mem (x + off) ↦ₘ m ∗
      (Cell.pc h ↦ₘ a + 1 ∗ Cell.ie h ↦ₘ 0 ∗ Cell.reg h rd ↦ₘ (if m = exp then 1 else 0) ∗
        Cell.reg h rb ↦ₘ x ∗ Cell.mem (x + off) ↦ₘ (if m = exp then new else m) -∗
        V (E, .run h, Φ))) ⊢ W (E, .run h, Φ) :=
  step_instr hstep hi (a' := a + 1) (ie' := none)
    (rest := [(.reg h rd, v, .write (if m = exp then 1 else 0)), (.reg h rb, x, .read 1),
      (.mem (x + off), m, .write (if m = exp then new else m))])
    (by exec_tac)

/-- `beqz r t`, interrupts off, with masked updates around it. -/
theorem step_beqz_fupd {r : Reg} {t v : Nat} (hi : P.instr a = some (.beqz r t)) :
    fupd S d E E' iprop(Cell.pc h ↦ₘ a ∗ Cell.ie h ↦ₘ 0 ∗ Cell.reg h r ↦ₘ v ∗
      (Cell.pc h ↦ₘ (if v = 0 then t else a + 1) ∗ Cell.ie h ↦ₘ 0 ∗ Cell.reg h r ↦ₘ v -∗
        fupd S d E' E (V (E, .run h, Φ)))) ⊢ W (E, .run h, Φ) :=
  step_instr_fupd hstep hi (a' := (if v = 0 then t else a + 1)) (ie' := none)
    (rest := [(.reg h r, v, .read 1)]) (by exec_tac)

/-- `beqz r t`, interrupts off, masks unchanged. -/
theorem step_beqz {r : Reg} {t v : Nat} (hi : P.instr a = some (.beqz r t)) :
    iprop(Cell.pc h ↦ₘ a ∗ Cell.ie h ↦ₘ 0 ∗ Cell.reg h r ↦ₘ v ∗
      (Cell.pc h ↦ₘ (if v = 0 then t else a + 1) ∗ Cell.ie h ↦ₘ 0 ∗ Cell.reg h r ↦ₘ v -∗
        V (E, .run h, Φ))) ⊢ W (E, .run h, Φ) :=
  step_instr hstep hi (a' := (if v = 0 then t else a + 1)) (ie' := none)
    (rest := [(.reg h r, v, .read 1)]) (by exec_tac)

/-- `j t`, interrupts off, with masked updates around it. -/
theorem step_j_fupd {t : Nat} (hi : P.instr a = some (.j t)) :
    fupd S d E E' iprop(Cell.pc h ↦ₘ a ∗ Cell.ie h ↦ₘ 0 ∗
      (Cell.pc h ↦ₘ t ∗ Cell.ie h ↦ₘ 0 -∗
        fupd S d E' E (V (E, .run h, Φ)))) ⊢ W (E, .run h, Φ) :=
  step_instr_fupd hstep hi (a' := t) (ie' := none) (rest := []) (by exec_tac)

/-- `j t`, interrupts off, masks unchanged. -/
theorem step_j {t : Nat} (hi : P.instr a = some (.j t)) :
    iprop(Cell.pc h ↦ₘ a ∗ Cell.ie h ↦ₘ 0 ∗
      (Cell.pc h ↦ₘ t ∗ Cell.ie h ↦ₘ 0 -∗
        V (E, .run h, Φ))) ⊢ W (E, .run h, Φ) :=
  step_instr hstep hi (a' := t) (ie' := none) (rest := []) (by exec_tac)

/-- `jal t`, interrupts off, with masked updates around it. -/
theorem step_jal_fupd {t r : Nat} (hi : P.instr a = some (.jal t)) :
    fupd S d E E' iprop(Cell.pc h ↦ₘ a ∗ Cell.ie h ↦ₘ 0 ∗ Cell.reg h .ra ↦ₘ r ∗
      (Cell.pc h ↦ₘ t ∗ Cell.ie h ↦ₘ 0 ∗ Cell.reg h .ra ↦ₘ a + 1 -∗
        fupd S d E' E (V (E, .run h, Φ)))) ⊢ W (E, .run h, Φ) :=
  step_instr_fupd hstep hi (a' := t) (ie' := none)
    (rest := [(.reg h .ra, r, .write (a + 1))]) (by exec_tac)

/-- `jal t`, interrupts off, masks unchanged. -/
theorem step_jal {t r : Nat} (hi : P.instr a = some (.jal t)) :
    iprop(Cell.pc h ↦ₘ a ∗ Cell.ie h ↦ₘ 0 ∗ Cell.reg h .ra ↦ₘ r ∗
      (Cell.pc h ↦ₘ t ∗ Cell.ie h ↦ₘ 0 ∗ Cell.reg h .ra ↦ₘ a + 1 -∗
        V (E, .run h, Φ))) ⊢ W (E, .run h, Φ) :=
  step_instr hstep hi (a' := t) (ie' := none)
    (rest := [(.reg h .ra, r, .write (a + 1))]) (by exec_tac)

/-- `ret`, interrupts off, with masked updates around it. -/
theorem step_ret_fupd {r : Nat} (hi : P.instr a = some .ret) :
    fupd S d E E' iprop(Cell.pc h ↦ₘ a ∗ Cell.ie h ↦ₘ 0 ∗ Cell.reg h .ra ↦ₘ r ∗
      (Cell.pc h ↦ₘ r ∗ Cell.ie h ↦ₘ 0 ∗ Cell.reg h .ra ↦ₘ r -∗
        fupd S d E' E (V (E, .run h, Φ)))) ⊢ W (E, .run h, Φ) :=
  step_instr_fupd hstep hi (a' := r) (ie' := none) (rest := [(.reg h .ra, r, .read 1)])
    (by exec_tac)

/-- `ret`, interrupts off, masks unchanged. -/
theorem step_ret {r : Nat} (hi : P.instr a = some .ret) :
    iprop(Cell.pc h ↦ₘ a ∗ Cell.ie h ↦ₘ 0 ∗ Cell.reg h .ra ↦ₘ r ∗
      (Cell.pc h ↦ₘ r ∗ Cell.ie h ↦ₘ 0 ∗ Cell.reg h .ra ↦ₘ r -∗
        V (E, .run h, Φ))) ⊢ W (E, .run h, Φ) :=
  step_instr hstep hi (a' := r) (ie' := none) (rest := [(.reg h .ra, r, .read 1)]) (by exec_tac)

/-- `swtch`, with `a0` and `t0` pointing to separate cells, interrupts off, with masked updates
around it. -/
theorem step_swtch_fupd {r x y m₁ m : Nat} (hi : P.instr a = some .swtch) :
    fupd S d E E' iprop(Cell.pc h ↦ₘ a ∗ Cell.ie h ↦ₘ 0 ∗ Cell.reg h .ra ↦ₘ r ∗
      Cell.reg h .a0 ↦ₘ x ∗ Cell.reg h .t0 ↦ₘ y ∗ Cell.mem x ↦ₘ m₁ ∗ Cell.mem y ↦ₘ m ∗
      (Cell.pc h ↦ₘ m ∗ Cell.ie h ↦ₘ 0 ∗ Cell.reg h .ra ↦ₘ m ∗ Cell.reg h .a0 ↦ₘ x ∗
        Cell.reg h .t0 ↦ₘ y ∗ Cell.mem x ↦ₘ r ∗ Cell.mem y ↦ₘ m -∗
        fupd S d E' E (V (E, .run h, Φ)))) ⊢ W (E, .run h, Φ) :=
  step_instr_fupd hstep hi (a' := m) (ie' := none)
    (rest := [(.reg h .ra, r, .write m), (.reg h .a0, x, .read 1), (.reg h .t0, y, .read 1),
      (.mem x, m₁, .write r), (.mem y, m, .read 1)])
    (by exec_tac)

/-- `swtch`, with `a0` and `t0` pointing to separate cells, interrupts off, masks unchanged. -/
theorem step_swtch {r x y m₁ m : Nat} (hi : P.instr a = some .swtch) :
    iprop(Cell.pc h ↦ₘ a ∗ Cell.ie h ↦ₘ 0 ∗ Cell.reg h .ra ↦ₘ r ∗ Cell.reg h .a0 ↦ₘ x ∗
      Cell.reg h .t0 ↦ₘ y ∗ Cell.mem x ↦ₘ m₁ ∗ Cell.mem y ↦ₘ m ∗
      (Cell.pc h ↦ₘ m ∗ Cell.ie h ↦ₘ 0 ∗ Cell.reg h .ra ↦ₘ m ∗ Cell.reg h .a0 ↦ₘ x ∗
        Cell.reg h .t0 ↦ₘ y ∗ Cell.mem x ↦ₘ r ∗ Cell.mem y ↦ₘ m -∗
        V (E, .run h, Φ))) ⊢ W (E, .run h, Φ) :=
  step_instr hstep hi (a' := m) (ie' := none)
    (rest := [(.reg h .ra, r, .write m), (.reg h .a0, x, .read 1), (.reg h .t0, y, .read 1),
      (.mem x, m₁, .write r), (.mem y, m, .read 1)])
    (by exec_tac)

/-- `rdepc rd`, interrupts off, with masked updates around it. -/
theorem step_rdepc_fupd {rd : Reg} {v e : Nat} (hi : P.instr a = some (.rdepc rd)) :
    fupd S d E E' iprop(Cell.pc h ↦ₘ a ∗ Cell.ie h ↦ₘ 0 ∗ Cell.reg h rd ↦ₘ v ∗ Cell.epc h ↦ₘ e ∗
      (Cell.pc h ↦ₘ a + 1 ∗ Cell.ie h ↦ₘ 0 ∗ Cell.reg h rd ↦ₘ e ∗ Cell.epc h ↦ₘ e -∗
        fupd S d E' E (V (E, .run h, Φ)))) ⊢ W (E, .run h, Φ) :=
  step_instr_fupd hstep hi (a' := a + 1) (ie' := none)
    (rest := [(.reg h rd, v, .write e), (.epc h, e, .read 1)]) (by exec_tac)

/-- `rdepc rd`, interrupts off, masks unchanged. -/
theorem step_rdepc {rd : Reg} {v e : Nat} (hi : P.instr a = some (.rdepc rd)) :
    iprop(Cell.pc h ↦ₘ a ∗ Cell.ie h ↦ₘ 0 ∗ Cell.reg h rd ↦ₘ v ∗ Cell.epc h ↦ₘ e ∗
      (Cell.pc h ↦ₘ a + 1 ∗ Cell.ie h ↦ₘ 0 ∗ Cell.reg h rd ↦ₘ e ∗ Cell.epc h ↦ₘ e -∗
        V (E, .run h, Φ))) ⊢ W (E, .run h, Φ) :=
  step_instr hstep hi (a' := a + 1) (ie' := none)
    (rest := [(.reg h rd, v, .write e), (.epc h, e, .read 1)]) (by exec_tac)

/-- `wrepc rs`, interrupts off, with masked updates around it. -/
theorem step_wrepc_fupd {rs : Reg} {v e : Nat} (hi : P.instr a = some (.wrepc rs)) :
    fupd S d E E' iprop(Cell.pc h ↦ₘ a ∗ Cell.ie h ↦ₘ 0 ∗ Cell.reg h rs ↦ₘ v ∗ Cell.epc h ↦ₘ e ∗
      (Cell.pc h ↦ₘ a + 1 ∗ Cell.ie h ↦ₘ 0 ∗ Cell.reg h rs ↦ₘ v ∗ Cell.epc h ↦ₘ v -∗
        fupd S d E' E (V (E, .run h, Φ)))) ⊢ W (E, .run h, Φ) :=
  step_instr_fupd hstep hi (a' := a + 1) (ie' := none)
    (rest := [(.reg h rs, v, .read 1), (.epc h, e, .write v)]) (by exec_tac)

/-- `wrepc rs`, interrupts off, masks unchanged. -/
theorem step_wrepc {rs : Reg} {v e : Nat} (hi : P.instr a = some (.wrepc rs)) :
    iprop(Cell.pc h ↦ₘ a ∗ Cell.ie h ↦ₘ 0 ∗ Cell.reg h rs ↦ₘ v ∗ Cell.epc h ↦ₘ e ∗
      (Cell.pc h ↦ₘ a + 1 ∗ Cell.ie h ↦ₘ 0 ∗ Cell.reg h rs ↦ₘ v ∗ Cell.epc h ↦ₘ v -∗
        V (E, .run h, Φ))) ⊢ W (E, .run h, Φ) :=
  step_instr hstep hi (a' := a + 1) (ie' := none)
    (rest := [(.reg h rs, v, .read 1), (.epc h, e, .write v)]) (by exec_tac)

/-- `iret`, interrupts off, with masked updates around it. -/
theorem step_iret_fupd {e : Nat} (hi : P.instr a = some .iret) :
    fupd S d E E' iprop(Cell.pc h ↦ₘ a ∗ Cell.ie h ↦ₘ 0 ∗ Cell.epc h ↦ₘ e ∗
      (Cell.pc h ↦ₘ e ∗ Cell.ie h ↦ₘ 1 ∗ Cell.epc h ↦ₘ e -∗
        fupd S d E' E (V (E, .run h, Φ)))) ⊢ W (E, .run h, Φ) :=
  step_instr_fupd hstep hi (a' := e) (ie' := some 1) (rest := [(.epc h, e, .read 1)]) (by exec_tac)

/-- `iret`, interrupts off, masks unchanged. -/
theorem step_iret {e : Nat} (hi : P.instr a = some .iret) :
    iprop(Cell.pc h ↦ₘ a ∗ Cell.ie h ↦ₘ 0 ∗ Cell.epc h ↦ₘ e ∗
      (Cell.pc h ↦ₘ e ∗ Cell.ie h ↦ₘ 1 ∗ Cell.epc h ↦ₘ e -∗
        V (E, .run h, Φ))) ⊢ W (E, .run h, Φ) :=
  step_instr hstep hi (a' := e) (ie' := some 1) (rest := [(.epc h, e, .read 1)]) (by exec_tac)

/-- `di`, interrupts off, with masked updates around it. -/
theorem step_di_fupd (hi : P.instr a = some .di) :
    fupd S d E E' iprop(Cell.pc h ↦ₘ a ∗ Cell.ie h ↦ₘ 0 ∗
      (Cell.pc h ↦ₘ a + 1 ∗ Cell.ie h ↦ₘ 0 -∗
        fupd S d E' E (V (E, .run h, Φ)))) ⊢ W (E, .run h, Φ) :=
  step_instr_fupd hstep hi (a' := a + 1) (ie' := some 0) (rest := []) (by exec_tac)

/-- `di`, interrupts off, masks unchanged. -/
theorem step_di (hi : P.instr a = some .di) :
    iprop(Cell.pc h ↦ₘ a ∗ Cell.ie h ↦ₘ 0 ∗
      (Cell.pc h ↦ₘ a + 1 ∗ Cell.ie h ↦ₘ 0 -∗
        V (E, .run h, Φ))) ⊢ W (E, .run h, Φ) :=
  step_instr hstep hi (a' := a + 1) (ie' := some 0) (rest := []) (by exec_tac)

/-- `ei`, interrupts off, with masked updates around it. -/
theorem step_ei_fupd (hi : P.instr a = some .ei) :
    fupd S d E E' iprop(Cell.pc h ↦ₘ a ∗ Cell.ie h ↦ₘ 0 ∗
      (Cell.pc h ↦ₘ a + 1 ∗ Cell.ie h ↦ₘ 1 -∗
        fupd S d E' E (V (E, .run h, Φ)))) ⊢ W (E, .run h, Φ) :=
  step_instr_fupd hstep hi (a' := a + 1) (ie' := some 1) (rest := []) (by exec_tac)

/-- `ei`, interrupts off, masks unchanged. -/
theorem step_ei (hi : P.instr a = some .ei) :
    iprop(Cell.pc h ↦ₘ a ∗ Cell.ie h ↦ₘ 0 ∗
      (Cell.pc h ↦ₘ a + 1 ∗ Cell.ie h ↦ₘ 1 -∗
        V (E, .run h, Φ))) ⊢ W (E, .run h, Φ) :=
  step_instr hstep hi (a' := a + 1) (ie' := some 1) (rest := []) (by exec_tac)

/-! The rules of the memory instructions with the content `m` of the memory cell chosen after
the masked update (`step_instr_fupd_ex`): `m` is a witness of the resources, as when the cell is
in an invariant opened by the masked update. -/

/-- `load rd rb off` for distinct `rd` and `rb`, interrupts off, with masked updates around it, the
content of the memory cell chosen after the first masked update. -/
theorem step_load_fupd_ex {rd rb : Reg} {off v x : Nat}
    (hi : P.instr a = some (.load rd rb off)) :
    fupd S d E E' iprop(∃ m, Cell.pc h ↦ₘ a ∗ Cell.ie h ↦ₘ 0 ∗ Cell.reg h rd ↦ₘ v ∗
      Cell.reg h rb ↦ₘ x ∗ Cell.mem (x + off) ↦ₘ m ∗
      (Cell.pc h ↦ₘ a + 1 ∗ Cell.ie h ↦ₘ 0 ∗ Cell.reg h rd ↦ₘ m ∗ Cell.reg h rb ↦ₘ x ∗
        Cell.mem (x + off) ↦ₘ m -∗
        fupd S d E' E (V (E, .run h, Φ)))) ⊢ W (E, .run h, Φ) :=
  step_instr_fupd_ex hstep hi (A := Nat) (a' := fun _ => a + 1) (ie' := none)
    (rest := fun m => [(.reg h rd, v, .write m), (.reg h rb, x, .read 1),
      (.mem (x + off), m, .read 1)])
    (fun _ => by exec_tac)

/-- `casi rd rb off exp new` for distinct `rd` and `rb`, interrupts off, with masked updates around
it, the content of the memory cell chosen after the first masked update. -/
theorem step_casi_fupd_ex {rd rb : Reg} {off exp new v x : Nat}
    (hi : P.instr a = some (.casi rd rb off exp new)) :
    fupd S d E E' iprop(∃ m, Cell.pc h ↦ₘ a ∗ Cell.ie h ↦ₘ 0 ∗ Cell.reg h rd ↦ₘ v ∗
      Cell.reg h rb ↦ₘ x ∗ Cell.mem (x + off) ↦ₘ m ∗
      (Cell.pc h ↦ₘ a + 1 ∗ Cell.ie h ↦ₘ 0 ∗ Cell.reg h rd ↦ₘ (if m = exp then 1 else 0) ∗
        Cell.reg h rb ↦ₘ x ∗ Cell.mem (x + off) ↦ₘ (if m = exp then new else m) -∗
        fupd S d E' E (V (E, .run h, Φ)))) ⊢ W (E, .run h, Φ) :=
  step_instr_fupd_ex hstep hi (A := Nat) (a' := fun _ => a + 1) (ie' := none)
    (rest := fun m => [(.reg h rd, v, .write (if m = exp then 1 else 0)), (.reg h rb, x, .read 1),
      (.mem (x + off), m, .write (if m = exp then new else m))])
    (fun _ => by exec_tac)

/-- `store rs rb off` for distinct `rs` and `rb`, interrupts off, with masked updates around it, the
old content of the memory cell chosen after the first masked update. -/
theorem step_store_fupd_ex {rs rb : Reg} {off v x : Nat}
    (hi : P.instr a = some (.store rs rb off)) :
    fupd S d E E' iprop(∃ m, Cell.pc h ↦ₘ a ∗ Cell.ie h ↦ₘ 0 ∗ Cell.reg h rs ↦ₘ v ∗
      Cell.reg h rb ↦ₘ x ∗ Cell.mem (x + off) ↦ₘ m ∗
      (Cell.pc h ↦ₘ a + 1 ∗ Cell.ie h ↦ₘ 0 ∗ Cell.reg h rs ↦ₘ v ∗ Cell.reg h rb ↦ₘ x ∗
        Cell.mem (x + off) ↦ₘ v -∗
        fupd S d E' E (V (E, .run h, Φ)))) ⊢ W (E, .run h, Φ) :=
  step_instr_fupd_ex hstep hi (A := Nat) (a' := fun _ => a + 1) (ie' := none)
    (rest := fun m => [(.reg h rs, v, .read 1), (.reg h rb, x, .read 1),
      (.mem (x + off), m, .write v)])
    (fun _ => by exec_tac)

/-- `swtch`, with `a0` and `t0` pointing to separate cells, interrupts off, with masked updates
around it, the content `m` of the cell `mem[t0]` (the new program counter) chosen after the first
masked update. -/
theorem step_swtch_fupd_ex {r x y m₁ : Nat} (hi : P.instr a = some .swtch) :
    fupd S d E E' iprop(∃ m, Cell.pc h ↦ₘ a ∗ Cell.ie h ↦ₘ 0 ∗ Cell.reg h .ra ↦ₘ r ∗
      Cell.reg h .a0 ↦ₘ x ∗ Cell.reg h .t0 ↦ₘ y ∗ Cell.mem x ↦ₘ m₁ ∗ Cell.mem y ↦ₘ m ∗
      (Cell.pc h ↦ₘ m ∗ Cell.ie h ↦ₘ 0 ∗ Cell.reg h .ra ↦ₘ m ∗ Cell.reg h .a0 ↦ₘ x ∗
        Cell.reg h .t0 ↦ₘ y ∗ Cell.mem x ↦ₘ r ∗ Cell.mem y ↦ₘ m -∗
        fupd S d E' E (V (E, .run h, Φ)))) ⊢ W (E, .run h, Φ) :=
  step_instr_fupd_ex hstep hi (A := Nat) (a' := fun m => m) (ie' := none)
    (rest := fun m => [(.reg h .ra, r, .write m), (.reg h .a0, x, .read 1),
      (.reg h .t0, y, .read 1), (.mem x, m₁, .write r), (.mem y, m, .read 1)])
    (fun _ => by exec_tac)

end off

/-! ## Interrupts on

One rule per instruction that does not touch `epc`, with the masked updates
(`step_*_trap_fupd`) and without them (`step_*_trap`). -/

section on

variable (hstep : ∀ a, wpPre S d V a ⊢ W a) {h a : Nat} {E E' : NSet Nm} {Φ : Empty → PROP}
include hstep

/-- `li rd n`, interrupts on: the instruction or a timer trap, with masked updates around it. -/
theorem step_li_trap_fupd {rd : Reg} {n v : Nat} (hi : P.instr a = some (.li rd n)) :
    fupd S d E E' iprop(Cell.pc h ↦ₘ a ∗ Cell.ie h ↦ₘ 1 ∗ (∃ e, Cell.epc h ↦ₘ e) ∗
      Cell.reg h rd ↦ₘ v ∗
      ((Cell.pc h ↦ₘ a + 1 ∗ Cell.ie h ↦ₘ 1 ∗ (∃ e, Cell.epc h ↦ₘ e) ∗ Cell.reg h rd ↦ₘ n -∗
          fupd S d E' E (V (E, .run h, Φ))) ∧
        (Cell.pc h ↦ₘ P.tvec ∗ Cell.ie h ↦ₘ 0 ∗ Cell.epc h ↦ₘ a ∗ Cell.reg h rd ↦ₘ v -∗
          fupd S d E' E (V (E, .run h, Φ))))) ⊢ W (E, .run h, Φ) :=
  step_instr_trap_fupd hstep hi (a' := a + 1) (ie' := none)
    (rest := [(.reg h rd, v, .write n)]) (by exec_tac)

/-- `li rd n`, interrupts on: the instruction or a timer trap, masks unchanged. -/
theorem step_li_trap {rd : Reg} {n v : Nat} (hi : P.instr a = some (.li rd n)) :
    iprop(Cell.pc h ↦ₘ a ∗ Cell.ie h ↦ₘ 1 ∗ (∃ e, Cell.epc h ↦ₘ e) ∗ Cell.reg h rd ↦ₘ v ∗
      ((Cell.pc h ↦ₘ a + 1 ∗ Cell.ie h ↦ₘ 1 ∗ (∃ e, Cell.epc h ↦ₘ e) ∗ Cell.reg h rd ↦ₘ n -∗
          V (E, .run h, Φ)) ∧
        (Cell.pc h ↦ₘ P.tvec ∗ Cell.ie h ↦ₘ 0 ∗ Cell.epc h ↦ₘ a ∗ Cell.reg h rd ↦ₘ v -∗
          V (E, .run h, Φ)))) ⊢ W (E, .run h, Φ) :=
  step_instr_trap hstep hi (a' := a + 1) (ie' := none)
    (rest := [(.reg h rd, v, .write n)]) (by exec_tac)

/-- `addi rd rs n` for distinct `rd` and `rs`, interrupts on: the instruction or a timer trap, with
masked updates around it. -/
theorem step_addi_trap_fupd {rd rs : Reg} {n v x : Nat} (hi : P.instr a = some (.addi rd rs n)) :
    fupd S d E E' iprop(Cell.pc h ↦ₘ a ∗ Cell.ie h ↦ₘ 1 ∗ (∃ e, Cell.epc h ↦ₘ e) ∗
      Cell.reg h rd ↦ₘ v ∗ Cell.reg h rs ↦ₘ x ∗
      ((Cell.pc h ↦ₘ a + 1 ∗ Cell.ie h ↦ₘ 1 ∗ (∃ e, Cell.epc h ↦ₘ e) ∗ Cell.reg h rd ↦ₘ x + n ∗
          Cell.reg h rs ↦ₘ x -∗
          fupd S d E' E (V (E, .run h, Φ))) ∧
        (Cell.pc h ↦ₘ P.tvec ∗ Cell.ie h ↦ₘ 0 ∗ Cell.epc h ↦ₘ a ∗ Cell.reg h rd ↦ₘ v ∗
          Cell.reg h rs ↦ₘ x -∗
          fupd S d E' E (V (E, .run h, Φ))))) ⊢ W (E, .run h, Φ) :=
  step_instr_trap_fupd hstep hi (a' := a + 1) (ie' := none)
    (rest := [(.reg h rd, v, .write (x + n)), (.reg h rs, x, .read 1)]) (by exec_tac)

/-- `addi rd rs n` for distinct `rd` and `rs`, interrupts on: the instruction or a timer trap, masks
unchanged. -/
theorem step_addi_trap {rd rs : Reg} {n v x : Nat} (hi : P.instr a = some (.addi rd rs n)) :
    iprop(Cell.pc h ↦ₘ a ∗ Cell.ie h ↦ₘ 1 ∗ (∃ e, Cell.epc h ↦ₘ e) ∗ Cell.reg h rd ↦ₘ v ∗
      Cell.reg h rs ↦ₘ x ∗
      ((Cell.pc h ↦ₘ a + 1 ∗ Cell.ie h ↦ₘ 1 ∗ (∃ e, Cell.epc h ↦ₘ e) ∗ Cell.reg h rd ↦ₘ x + n ∗
          Cell.reg h rs ↦ₘ x -∗
          V (E, .run h, Φ)) ∧
        (Cell.pc h ↦ₘ P.tvec ∗ Cell.ie h ↦ₘ 0 ∗ Cell.epc h ↦ₘ a ∗ Cell.reg h rd ↦ₘ v ∗
          Cell.reg h rs ↦ₘ x -∗
          V (E, .run h, Φ)))) ⊢ W (E, .run h, Φ) :=
  step_instr_trap hstep hi (a' := a + 1) (ie' := none)
    (rest := [(.reg h rd, v, .write (x + n)), (.reg h rs, x, .read 1)]) (by exec_tac)

/-- `addi rd rd n`, interrupts on: the instruction or a timer trap, with masked updates around it.
-/
theorem step_addi_self_trap_fupd {rd : Reg} {n x : Nat} (hi : P.instr a = some (.addi rd rd n)) :
    fupd S d E E' iprop(Cell.pc h ↦ₘ a ∗ Cell.ie h ↦ₘ 1 ∗ (∃ e, Cell.epc h ↦ₘ e) ∗
      Cell.reg h rd ↦ₘ x ∗
      ((Cell.pc h ↦ₘ a + 1 ∗ Cell.ie h ↦ₘ 1 ∗ (∃ e, Cell.epc h ↦ₘ e) ∗ Cell.reg h rd ↦ₘ x + n -∗
          fupd S d E' E (V (E, .run h, Φ))) ∧
        (Cell.pc h ↦ₘ P.tvec ∗ Cell.ie h ↦ₘ 0 ∗ Cell.epc h ↦ₘ a ∗ Cell.reg h rd ↦ₘ x -∗
          fupd S d E' E (V (E, .run h, Φ))))) ⊢ W (E, .run h, Φ) :=
  step_instr_trap_fupd hstep hi (a' := a + 1) (ie' := none)
    (rest := [(.reg h rd, x, .write (x + n))]) (by exec_tac)

/-- `addi rd rd n`, interrupts on: the instruction or a timer trap, masks unchanged. -/
theorem step_addi_self_trap {rd : Reg} {n x : Nat} (hi : P.instr a = some (.addi rd rd n)) :
    iprop(Cell.pc h ↦ₘ a ∗ Cell.ie h ↦ₘ 1 ∗ (∃ e, Cell.epc h ↦ₘ e) ∗ Cell.reg h rd ↦ₘ x ∗
      ((Cell.pc h ↦ₘ a + 1 ∗ Cell.ie h ↦ₘ 1 ∗ (∃ e, Cell.epc h ↦ₘ e) ∗ Cell.reg h rd ↦ₘ x + n -∗
          V (E, .run h, Φ)) ∧
        (Cell.pc h ↦ₘ P.tvec ∗ Cell.ie h ↦ₘ 0 ∗ Cell.epc h ↦ₘ a ∗ Cell.reg h rd ↦ₘ x -∗
          V (E, .run h, Φ)))) ⊢ W (E, .run h, Φ) :=
  step_instr_trap hstep hi (a' := a + 1) (ie' := none)
    (rest := [(.reg h rd, x, .write (x + n))]) (by exec_tac)

/-- `load rd rb off` for distinct `rd` and `rb`, interrupts on: the instruction or a timer trap,
with masked updates around it. -/
theorem step_load_trap_fupd {rd rb : Reg} {off v x m : Nat}
    (hi : P.instr a = some (.load rd rb off)) :
    fupd S d E E' iprop(Cell.pc h ↦ₘ a ∗ Cell.ie h ↦ₘ 1 ∗ (∃ e, Cell.epc h ↦ₘ e) ∗
      Cell.reg h rd ↦ₘ v ∗ Cell.reg h rb ↦ₘ x ∗ Cell.mem (x + off) ↦ₘ m ∗
      ((Cell.pc h ↦ₘ a + 1 ∗ Cell.ie h ↦ₘ 1 ∗ (∃ e, Cell.epc h ↦ₘ e) ∗ Cell.reg h rd ↦ₘ m ∗
          Cell.reg h rb ↦ₘ x ∗ Cell.mem (x + off) ↦ₘ m -∗
          fupd S d E' E (V (E, .run h, Φ))) ∧
        (Cell.pc h ↦ₘ P.tvec ∗ Cell.ie h ↦ₘ 0 ∗ Cell.epc h ↦ₘ a ∗ Cell.reg h rd ↦ₘ v ∗
          Cell.reg h rb ↦ₘ x ∗ Cell.mem (x + off) ↦ₘ m -∗
          fupd S d E' E (V (E, .run h, Φ))))) ⊢ W (E, .run h, Φ) :=
  step_instr_trap_fupd hstep hi (a' := a + 1) (ie' := none)
    (rest := [(.reg h rd, v, .write m), (.reg h rb, x, .read 1), (.mem (x + off), m, .read 1)])
    (by exec_tac)

/-- `load rd rb off` for distinct `rd` and `rb`, interrupts on: the instruction or a timer trap,
masks unchanged. -/
theorem step_load_trap {rd rb : Reg} {off v x m : Nat} (hi : P.instr a = some (.load rd rb off)) :
    iprop(Cell.pc h ↦ₘ a ∗ Cell.ie h ↦ₘ 1 ∗ (∃ e, Cell.epc h ↦ₘ e) ∗ Cell.reg h rd ↦ₘ v ∗
      Cell.reg h rb ↦ₘ x ∗ Cell.mem (x + off) ↦ₘ m ∗
      ((Cell.pc h ↦ₘ a + 1 ∗ Cell.ie h ↦ₘ 1 ∗ (∃ e, Cell.epc h ↦ₘ e) ∗ Cell.reg h rd ↦ₘ m ∗
          Cell.reg h rb ↦ₘ x ∗ Cell.mem (x + off) ↦ₘ m -∗
          V (E, .run h, Φ)) ∧
        (Cell.pc h ↦ₘ P.tvec ∗ Cell.ie h ↦ₘ 0 ∗ Cell.epc h ↦ₘ a ∗ Cell.reg h rd ↦ₘ v ∗
          Cell.reg h rb ↦ₘ x ∗ Cell.mem (x + off) ↦ₘ m -∗
          V (E, .run h, Φ)))) ⊢ W (E, .run h, Φ) :=
  step_instr_trap hstep hi (a' := a + 1) (ie' := none)
    (rest := [(.reg h rd, v, .write m), (.reg h rb, x, .read 1), (.mem (x + off), m, .read 1)])
    (by exec_tac)

/-- `load rd rd off`, interrupts on: the instruction or a timer trap, with masked updates around it.
-/
theorem step_load_self_trap_fupd {rd : Reg} {off x m : Nat}
    (hi : P.instr a = some (.load rd rd off)) :
    fupd S d E E' iprop(Cell.pc h ↦ₘ a ∗ Cell.ie h ↦ₘ 1 ∗ (∃ e, Cell.epc h ↦ₘ e) ∗
      Cell.reg h rd ↦ₘ x ∗ Cell.mem (x + off) ↦ₘ m ∗
      ((Cell.pc h ↦ₘ a + 1 ∗ Cell.ie h ↦ₘ 1 ∗ (∃ e, Cell.epc h ↦ₘ e) ∗ Cell.reg h rd ↦ₘ m ∗
          Cell.mem (x + off) ↦ₘ m -∗
          fupd S d E' E (V (E, .run h, Φ))) ∧
        (Cell.pc h ↦ₘ P.tvec ∗ Cell.ie h ↦ₘ 0 ∗ Cell.epc h ↦ₘ a ∗ Cell.reg h rd ↦ₘ x ∗
          Cell.mem (x + off) ↦ₘ m -∗
          fupd S d E' E (V (E, .run h, Φ))))) ⊢ W (E, .run h, Φ) :=
  step_instr_trap_fupd hstep hi (a' := a + 1) (ie' := none)
    (rest := [(.reg h rd, x, .write m), (.mem (x + off), m, .read 1)]) (by exec_tac)

/-- `load rd rd off`, interrupts on: the instruction or a timer trap, masks unchanged. -/
theorem step_load_self_trap {rd : Reg} {off x m : Nat} (hi : P.instr a = some (.load rd rd off)) :
    iprop(Cell.pc h ↦ₘ a ∗ Cell.ie h ↦ₘ 1 ∗ (∃ e, Cell.epc h ↦ₘ e) ∗ Cell.reg h rd ↦ₘ x ∗
      Cell.mem (x + off) ↦ₘ m ∗
      ((Cell.pc h ↦ₘ a + 1 ∗ Cell.ie h ↦ₘ 1 ∗ (∃ e, Cell.epc h ↦ₘ e) ∗ Cell.reg h rd ↦ₘ m ∗
          Cell.mem (x + off) ↦ₘ m -∗
          V (E, .run h, Φ)) ∧
        (Cell.pc h ↦ₘ P.tvec ∗ Cell.ie h ↦ₘ 0 ∗ Cell.epc h ↦ₘ a ∗ Cell.reg h rd ↦ₘ x ∗
          Cell.mem (x + off) ↦ₘ m -∗
          V (E, .run h, Φ)))) ⊢ W (E, .run h, Φ) :=
  step_instr_trap hstep hi (a' := a + 1) (ie' := none)
    (rest := [(.reg h rd, x, .write m), (.mem (x + off), m, .read 1)]) (by exec_tac)

/-- `load rd rb off` for distinct `rd` and `rb`, interrupts on, from the fraction `q` of the
memory cell (the instruction only reads it): the instruction or a timer trap, with masked updates
around it. -/
theorem step_load_frac_trap_fupd {rd rb : Reg} {off v x m : Nat} {q : Qp}
    (hi : P.instr a = some (.load rd rb off)) :
    fupd S d E E' iprop(Cell.pc h ↦ₘ a ∗ Cell.ie h ↦ₘ 1 ∗ (∃ e, Cell.epc h ↦ₘ e) ∗
      Cell.reg h rd ↦ₘ v ∗ Cell.reg h rb ↦ₘ x ∗ Cell.mem (x + off) ↦ₘ{q} m ∗
      ((Cell.pc h ↦ₘ a + 1 ∗ Cell.ie h ↦ₘ 1 ∗ (∃ e, Cell.epc h ↦ₘ e) ∗ Cell.reg h rd ↦ₘ m ∗
          Cell.reg h rb ↦ₘ x ∗ Cell.mem (x + off) ↦ₘ{q} m -∗
          fupd S d E' E (V (E, .run h, Φ))) ∧
        (Cell.pc h ↦ₘ P.tvec ∗ Cell.ie h ↦ₘ 0 ∗ Cell.epc h ↦ₘ a ∗ Cell.reg h rd ↦ₘ v ∗
          Cell.reg h rb ↦ₘ x ∗ Cell.mem (x + off) ↦ₘ{q} m -∗
          fupd S d E' E (V (E, .run h, Φ))))) ⊢ W (E, .run h, Φ) :=
  step_instr_trap_fupd hstep hi (a' := a + 1) (ie' := none)
    (rest := [(.reg h rd, v, .write m), (.reg h rb, x, .read 1), (.mem (x + off), m, .read q)])
    (by exec_tac)

/-- `load rd rb off` for distinct `rd` and `rb`, interrupts on, from the fraction `q` of the
memory cell (the instruction only reads it): the instruction or a timer trap, masks unchanged. -/
theorem step_load_frac_trap {rd rb : Reg} {off v x m : Nat} {q : Qp}
    (hi : P.instr a = some (.load rd rb off)) :
    iprop(Cell.pc h ↦ₘ a ∗ Cell.ie h ↦ₘ 1 ∗ (∃ e, Cell.epc h ↦ₘ e) ∗ Cell.reg h rd ↦ₘ v ∗
      Cell.reg h rb ↦ₘ x ∗ Cell.mem (x + off) ↦ₘ{q} m ∗
      ((Cell.pc h ↦ₘ a + 1 ∗ Cell.ie h ↦ₘ 1 ∗ (∃ e, Cell.epc h ↦ₘ e) ∗ Cell.reg h rd ↦ₘ m ∗
          Cell.reg h rb ↦ₘ x ∗ Cell.mem (x + off) ↦ₘ{q} m -∗
          V (E, .run h, Φ)) ∧
        (Cell.pc h ↦ₘ P.tvec ∗ Cell.ie h ↦ₘ 0 ∗ Cell.epc h ↦ₘ a ∗ Cell.reg h rd ↦ₘ v ∗
          Cell.reg h rb ↦ₘ x ∗ Cell.mem (x + off) ↦ₘ{q} m -∗
          V (E, .run h, Φ)))) ⊢ W (E, .run h, Φ) :=
  step_instr_trap hstep hi (a' := a + 1) (ie' := none)
    (rest := [(.reg h rd, v, .write m), (.reg h rb, x, .read 1), (.mem (x + off), m, .read q)])
    (by exec_tac)

/-- `store rs rb off` for distinct `rs` and `rb`, interrupts on: the instruction or a timer trap,
with masked updates around it. -/
theorem step_store_trap_fupd {rs rb : Reg} {off v x m : Nat}
    (hi : P.instr a = some (.store rs rb off)) :
    fupd S d E E' iprop(Cell.pc h ↦ₘ a ∗ Cell.ie h ↦ₘ 1 ∗ (∃ e, Cell.epc h ↦ₘ e) ∗
      Cell.reg h rs ↦ₘ v ∗ Cell.reg h rb ↦ₘ x ∗ Cell.mem (x + off) ↦ₘ m ∗
      ((Cell.pc h ↦ₘ a + 1 ∗ Cell.ie h ↦ₘ 1 ∗ (∃ e, Cell.epc h ↦ₘ e) ∗ Cell.reg h rs ↦ₘ v ∗
          Cell.reg h rb ↦ₘ x ∗ Cell.mem (x + off) ↦ₘ v -∗
          fupd S d E' E (V (E, .run h, Φ))) ∧
        (Cell.pc h ↦ₘ P.tvec ∗ Cell.ie h ↦ₘ 0 ∗ Cell.epc h ↦ₘ a ∗ Cell.reg h rs ↦ₘ v ∗
          Cell.reg h rb ↦ₘ x ∗ Cell.mem (x + off) ↦ₘ m -∗
          fupd S d E' E (V (E, .run h, Φ))))) ⊢ W (E, .run h, Φ) :=
  step_instr_trap_fupd hstep hi (a' := a + 1) (ie' := none)
    (rest := [(.reg h rs, v, .read 1), (.reg h rb, x, .read 1), (.mem (x + off), m, .write v)])
    (by exec_tac)

/-- `store rs rb off` for distinct `rs` and `rb`, interrupts on: the instruction or a timer trap,
masks unchanged. -/
theorem step_store_trap {rs rb : Reg} {off v x m : Nat} (hi : P.instr a = some (.store rs rb off)) :
    iprop(Cell.pc h ↦ₘ a ∗ Cell.ie h ↦ₘ 1 ∗ (∃ e, Cell.epc h ↦ₘ e) ∗ Cell.reg h rs ↦ₘ v ∗
      Cell.reg h rb ↦ₘ x ∗ Cell.mem (x + off) ↦ₘ m ∗
      ((Cell.pc h ↦ₘ a + 1 ∗ Cell.ie h ↦ₘ 1 ∗ (∃ e, Cell.epc h ↦ₘ e) ∗ Cell.reg h rs ↦ₘ v ∗
          Cell.reg h rb ↦ₘ x ∗ Cell.mem (x + off) ↦ₘ v -∗
          V (E, .run h, Φ)) ∧
        (Cell.pc h ↦ₘ P.tvec ∗ Cell.ie h ↦ₘ 0 ∗ Cell.epc h ↦ₘ a ∗ Cell.reg h rs ↦ₘ v ∗
          Cell.reg h rb ↦ₘ x ∗ Cell.mem (x + off) ↦ₘ m -∗
          V (E, .run h, Φ)))) ⊢ W (E, .run h, Φ) :=
  step_instr_trap hstep hi (a' := a + 1) (ie' := none)
    (rest := [(.reg h rs, v, .read 1), (.reg h rb, x, .read 1), (.mem (x + off), m, .write v)])
    (by exec_tac)

/-- `casi rd rb off exp new` for distinct `rd` and `rb`, interrupts on: the instruction or a timer
trap, with masked updates around it. -/
theorem step_casi_trap_fupd {rd rb : Reg} {off exp new v x m : Nat}
    (hi : P.instr a = some (.casi rd rb off exp new)) :
    fupd S d E E' iprop(Cell.pc h ↦ₘ a ∗ Cell.ie h ↦ₘ 1 ∗ (∃ e, Cell.epc h ↦ₘ e) ∗
      Cell.reg h rd ↦ₘ v ∗ Cell.reg h rb ↦ₘ x ∗ Cell.mem (x + off) ↦ₘ m ∗
      ((Cell.pc h ↦ₘ a + 1 ∗ Cell.ie h ↦ₘ 1 ∗ (∃ e, Cell.epc h ↦ₘ e) ∗
          Cell.reg h rd ↦ₘ (if m = exp then 1 else 0) ∗ Cell.reg h rb ↦ₘ x ∗
          Cell.mem (x + off) ↦ₘ (if m = exp then new else m) -∗
          fupd S d E' E (V (E, .run h, Φ))) ∧
        (Cell.pc h ↦ₘ P.tvec ∗ Cell.ie h ↦ₘ 0 ∗ Cell.epc h ↦ₘ a ∗ Cell.reg h rd ↦ₘ v ∗
          Cell.reg h rb ↦ₘ x ∗ Cell.mem (x + off) ↦ₘ m -∗
          fupd S d E' E (V (E, .run h, Φ))))) ⊢ W (E, .run h, Φ) :=
  step_instr_trap_fupd hstep hi (a' := a + 1) (ie' := none)
    (rest := [(.reg h rd, v, .write (if m = exp then 1 else 0)), (.reg h rb, x, .read 1),
      (.mem (x + off), m, .write (if m = exp then new else m))])
    (by exec_tac)

/-- `casi rd rb off exp new` for distinct `rd` and `rb`, interrupts on: the instruction or a timer
trap, masks unchanged. -/
theorem step_casi_trap {rd rb : Reg} {off exp new v x m : Nat}
    (hi : P.instr a = some (.casi rd rb off exp new)) :
    iprop(Cell.pc h ↦ₘ a ∗ Cell.ie h ↦ₘ 1 ∗ (∃ e, Cell.epc h ↦ₘ e) ∗ Cell.reg h rd ↦ₘ v ∗
      Cell.reg h rb ↦ₘ x ∗ Cell.mem (x + off) ↦ₘ m ∗
      ((Cell.pc h ↦ₘ a + 1 ∗ Cell.ie h ↦ₘ 1 ∗ (∃ e, Cell.epc h ↦ₘ e) ∗
          Cell.reg h rd ↦ₘ (if m = exp then 1 else 0) ∗ Cell.reg h rb ↦ₘ x ∗
          Cell.mem (x + off) ↦ₘ (if m = exp then new else m) -∗
          V (E, .run h, Φ)) ∧
        (Cell.pc h ↦ₘ P.tvec ∗ Cell.ie h ↦ₘ 0 ∗ Cell.epc h ↦ₘ a ∗ Cell.reg h rd ↦ₘ v ∗
          Cell.reg h rb ↦ₘ x ∗ Cell.mem (x + off) ↦ₘ m -∗
          V (E, .run h, Φ)))) ⊢ W (E, .run h, Φ) :=
  step_instr_trap hstep hi (a' := a + 1) (ie' := none)
    (rest := [(.reg h rd, v, .write (if m = exp then 1 else 0)), (.reg h rb, x, .read 1),
      (.mem (x + off), m, .write (if m = exp then new else m))])
    (by exec_tac)

/-- `beqz r t`, interrupts on: the instruction or a timer trap, with masked updates around it. -/
theorem step_beqz_trap_fupd {r : Reg} {t v : Nat} (hi : P.instr a = some (.beqz r t)) :
    fupd S d E E' iprop(Cell.pc h ↦ₘ a ∗ Cell.ie h ↦ₘ 1 ∗ (∃ e, Cell.epc h ↦ₘ e) ∗
      Cell.reg h r ↦ₘ v ∗
      ((Cell.pc h ↦ₘ (if v = 0 then t else a + 1) ∗ Cell.ie h ↦ₘ 1 ∗ (∃ e, Cell.epc h ↦ₘ e) ∗
          Cell.reg h r ↦ₘ v -∗
          fupd S d E' E (V (E, .run h, Φ))) ∧
        (Cell.pc h ↦ₘ P.tvec ∗ Cell.ie h ↦ₘ 0 ∗ Cell.epc h ↦ₘ a ∗ Cell.reg h r ↦ₘ v -∗
          fupd S d E' E (V (E, .run h, Φ))))) ⊢ W (E, .run h, Φ) :=
  step_instr_trap_fupd hstep hi (a' := (if v = 0 then t else a + 1)) (ie' := none)
    (rest := [(.reg h r, v, .read 1)]) (by exec_tac)

/-- `beqz r t`, interrupts on: the instruction or a timer trap, masks unchanged. -/
theorem step_beqz_trap {r : Reg} {t v : Nat} (hi : P.instr a = some (.beqz r t)) :
    iprop(Cell.pc h ↦ₘ a ∗ Cell.ie h ↦ₘ 1 ∗ (∃ e, Cell.epc h ↦ₘ e) ∗ Cell.reg h r ↦ₘ v ∗
      ((Cell.pc h ↦ₘ (if v = 0 then t else a + 1) ∗ Cell.ie h ↦ₘ 1 ∗ (∃ e, Cell.epc h ↦ₘ e) ∗
          Cell.reg h r ↦ₘ v -∗
          V (E, .run h, Φ)) ∧
        (Cell.pc h ↦ₘ P.tvec ∗ Cell.ie h ↦ₘ 0 ∗ Cell.epc h ↦ₘ a ∗ Cell.reg h r ↦ₘ v -∗
          V (E, .run h, Φ)))) ⊢ W (E, .run h, Φ) :=
  step_instr_trap hstep hi (a' := (if v = 0 then t else a + 1)) (ie' := none)
    (rest := [(.reg h r, v, .read 1)]) (by exec_tac)

/-- `j t`, interrupts on: the instruction or a timer trap, with masked updates around it. -/
theorem step_j_trap_fupd {t : Nat} (hi : P.instr a = some (.j t)) :
    fupd S d E E' iprop(Cell.pc h ↦ₘ a ∗ Cell.ie h ↦ₘ 1 ∗ (∃ e, Cell.epc h ↦ₘ e) ∗
      ((Cell.pc h ↦ₘ t ∗ Cell.ie h ↦ₘ 1 ∗ (∃ e, Cell.epc h ↦ₘ e) -∗
          fupd S d E' E (V (E, .run h, Φ))) ∧
        (Cell.pc h ↦ₘ P.tvec ∗ Cell.ie h ↦ₘ 0 ∗ Cell.epc h ↦ₘ a -∗
          fupd S d E' E (V (E, .run h, Φ))))) ⊢ W (E, .run h, Φ) :=
  step_instr_trap_fupd hstep hi (a' := t) (ie' := none) (rest := []) (by exec_tac)

/-- `j t`, interrupts on: the instruction or a timer trap, masks unchanged. -/
theorem step_j_trap {t : Nat} (hi : P.instr a = some (.j t)) :
    iprop(Cell.pc h ↦ₘ a ∗ Cell.ie h ↦ₘ 1 ∗ (∃ e, Cell.epc h ↦ₘ e) ∗
      ((Cell.pc h ↦ₘ t ∗ Cell.ie h ↦ₘ 1 ∗ (∃ e, Cell.epc h ↦ₘ e) -∗
          V (E, .run h, Φ)) ∧
        (Cell.pc h ↦ₘ P.tvec ∗ Cell.ie h ↦ₘ 0 ∗ Cell.epc h ↦ₘ a -∗
          V (E, .run h, Φ)))) ⊢ W (E, .run h, Φ) :=
  step_instr_trap hstep hi (a' := t) (ie' := none) (rest := []) (by exec_tac)

/-- `jal t`, interrupts on: the instruction or a timer trap, with masked updates around it. -/
theorem step_jal_trap_fupd {t r : Nat} (hi : P.instr a = some (.jal t)) :
    fupd S d E E' iprop(Cell.pc h ↦ₘ a ∗ Cell.ie h ↦ₘ 1 ∗ (∃ e, Cell.epc h ↦ₘ e) ∗
      Cell.reg h .ra ↦ₘ r ∗
      ((Cell.pc h ↦ₘ t ∗ Cell.ie h ↦ₘ 1 ∗ (∃ e, Cell.epc h ↦ₘ e) ∗ Cell.reg h .ra ↦ₘ a + 1 -∗
          fupd S d E' E (V (E, .run h, Φ))) ∧
        (Cell.pc h ↦ₘ P.tvec ∗ Cell.ie h ↦ₘ 0 ∗ Cell.epc h ↦ₘ a ∗ Cell.reg h .ra ↦ₘ r -∗
          fupd S d E' E (V (E, .run h, Φ))))) ⊢ W (E, .run h, Φ) :=
  step_instr_trap_fupd hstep hi (a' := t) (ie' := none)
    (rest := [(.reg h .ra, r, .write (a + 1))]) (by exec_tac)

/-- `jal t`, interrupts on: the instruction or a timer trap, masks unchanged. -/
theorem step_jal_trap {t r : Nat} (hi : P.instr a = some (.jal t)) :
    iprop(Cell.pc h ↦ₘ a ∗ Cell.ie h ↦ₘ 1 ∗ (∃ e, Cell.epc h ↦ₘ e) ∗ Cell.reg h .ra ↦ₘ r ∗
      ((Cell.pc h ↦ₘ t ∗ Cell.ie h ↦ₘ 1 ∗ (∃ e, Cell.epc h ↦ₘ e) ∗ Cell.reg h .ra ↦ₘ a + 1 -∗
          V (E, .run h, Φ)) ∧
        (Cell.pc h ↦ₘ P.tvec ∗ Cell.ie h ↦ₘ 0 ∗ Cell.epc h ↦ₘ a ∗ Cell.reg h .ra ↦ₘ r -∗
          V (E, .run h, Φ)))) ⊢ W (E, .run h, Φ) :=
  step_instr_trap hstep hi (a' := t) (ie' := none)
    (rest := [(.reg h .ra, r, .write (a + 1))]) (by exec_tac)

/-- `ret`, interrupts on: the instruction or a timer trap, with masked updates around it. -/
theorem step_ret_trap_fupd {r : Nat} (hi : P.instr a = some .ret) :
    fupd S d E E' iprop(Cell.pc h ↦ₘ a ∗ Cell.ie h ↦ₘ 1 ∗ (∃ e, Cell.epc h ↦ₘ e) ∗
      Cell.reg h .ra ↦ₘ r ∗
      ((Cell.pc h ↦ₘ r ∗ Cell.ie h ↦ₘ 1 ∗ (∃ e, Cell.epc h ↦ₘ e) ∗ Cell.reg h .ra ↦ₘ r -∗
          fupd S d E' E (V (E, .run h, Φ))) ∧
        (Cell.pc h ↦ₘ P.tvec ∗ Cell.ie h ↦ₘ 0 ∗ Cell.epc h ↦ₘ a ∗ Cell.reg h .ra ↦ₘ r -∗
          fupd S d E' E (V (E, .run h, Φ))))) ⊢ W (E, .run h, Φ) :=
  step_instr_trap_fupd hstep hi (a' := r) (ie' := none)
    (rest := [(.reg h .ra, r, .read 1)]) (by exec_tac)

/-- `ret`, interrupts on: the instruction or a timer trap, masks unchanged. -/
theorem step_ret_trap {r : Nat} (hi : P.instr a = some .ret) :
    iprop(Cell.pc h ↦ₘ a ∗ Cell.ie h ↦ₘ 1 ∗ (∃ e, Cell.epc h ↦ₘ e) ∗ Cell.reg h .ra ↦ₘ r ∗
      ((Cell.pc h ↦ₘ r ∗ Cell.ie h ↦ₘ 1 ∗ (∃ e, Cell.epc h ↦ₘ e) ∗ Cell.reg h .ra ↦ₘ r -∗
          V (E, .run h, Φ)) ∧
        (Cell.pc h ↦ₘ P.tvec ∗ Cell.ie h ↦ₘ 0 ∗ Cell.epc h ↦ₘ a ∗ Cell.reg h .ra ↦ₘ r -∗
          V (E, .run h, Φ)))) ⊢ W (E, .run h, Φ) :=
  step_instr_trap hstep hi (a' := r) (ie' := none) (rest := [(.reg h .ra, r, .read 1)])
    (by exec_tac)

/-- `swtch`, with `a0` and `t0` pointing to separate cells, interrupts on: the instruction or a
timer trap, with masked updates around it. -/
theorem step_swtch_trap_fupd {r x y m₁ m : Nat} (hi : P.instr a = some .swtch) :
    fupd S d E E' iprop(Cell.pc h ↦ₘ a ∗ Cell.ie h ↦ₘ 1 ∗ (∃ e, Cell.epc h ↦ₘ e) ∗
      Cell.reg h .ra ↦ₘ r ∗ Cell.reg h .a0 ↦ₘ x ∗ Cell.reg h .t0 ↦ₘ y ∗ Cell.mem x ↦ₘ m₁ ∗
      Cell.mem y ↦ₘ m ∗
      ((Cell.pc h ↦ₘ m ∗ Cell.ie h ↦ₘ 1 ∗ (∃ e, Cell.epc h ↦ₘ e) ∗ Cell.reg h .ra ↦ₘ m ∗
          Cell.reg h .a0 ↦ₘ x ∗ Cell.reg h .t0 ↦ₘ y ∗ Cell.mem x ↦ₘ r ∗ Cell.mem y ↦ₘ m -∗
          fupd S d E' E (V (E, .run h, Φ))) ∧
        (Cell.pc h ↦ₘ P.tvec ∗ Cell.ie h ↦ₘ 0 ∗ Cell.epc h ↦ₘ a ∗ Cell.reg h .ra ↦ₘ r ∗
          Cell.reg h .a0 ↦ₘ x ∗ Cell.reg h .t0 ↦ₘ y ∗ Cell.mem x ↦ₘ m₁ ∗ Cell.mem y ↦ₘ m -∗
          fupd S d E' E (V (E, .run h, Φ))))) ⊢ W (E, .run h, Φ) :=
  step_instr_trap_fupd hstep hi (a' := m) (ie' := none)
    (rest := [(.reg h .ra, r, .write m), (.reg h .a0, x, .read 1), (.reg h .t0, y, .read 1),
      (.mem x, m₁, .write r), (.mem y, m, .read 1)])
    (by exec_tac)

/-- `swtch`, with `a0` and `t0` pointing to separate cells, interrupts on: the instruction or a
timer trap, masks unchanged. -/
theorem step_swtch_trap {r x y m₁ m : Nat} (hi : P.instr a = some .swtch) :
    iprop(Cell.pc h ↦ₘ a ∗ Cell.ie h ↦ₘ 1 ∗ (∃ e, Cell.epc h ↦ₘ e) ∗ Cell.reg h .ra ↦ₘ r ∗
      Cell.reg h .a0 ↦ₘ x ∗ Cell.reg h .t0 ↦ₘ y ∗ Cell.mem x ↦ₘ m₁ ∗ Cell.mem y ↦ₘ m ∗
      ((Cell.pc h ↦ₘ m ∗ Cell.ie h ↦ₘ 1 ∗ (∃ e, Cell.epc h ↦ₘ e) ∗ Cell.reg h .ra ↦ₘ m ∗
          Cell.reg h .a0 ↦ₘ x ∗ Cell.reg h .t0 ↦ₘ y ∗ Cell.mem x ↦ₘ r ∗ Cell.mem y ↦ₘ m -∗
          V (E, .run h, Φ)) ∧
        (Cell.pc h ↦ₘ P.tvec ∗ Cell.ie h ↦ₘ 0 ∗ Cell.epc h ↦ₘ a ∗ Cell.reg h .ra ↦ₘ r ∗
          Cell.reg h .a0 ↦ₘ x ∗ Cell.reg h .t0 ↦ₘ y ∗ Cell.mem x ↦ₘ m₁ ∗ Cell.mem y ↦ₘ m -∗
          V (E, .run h, Φ)))) ⊢ W (E, .run h, Φ) :=
  step_instr_trap hstep hi (a' := m) (ie' := none)
    (rest := [(.reg h .ra, r, .write m), (.reg h .a0, x, .read 1), (.reg h .t0, y, .read 1),
      (.mem x, m₁, .write r), (.mem y, m, .read 1)])
    (by exec_tac)

/-- `di`, interrupts on: the instruction or a timer trap, with masked updates around it. -/
theorem step_di_trap_fupd (hi : P.instr a = some .di) :
    fupd S d E E' iprop(Cell.pc h ↦ₘ a ∗ Cell.ie h ↦ₘ 1 ∗ (∃ e, Cell.epc h ↦ₘ e) ∗
      ((Cell.pc h ↦ₘ a + 1 ∗ Cell.ie h ↦ₘ 0 ∗ (∃ e, Cell.epc h ↦ₘ e) -∗
          fupd S d E' E (V (E, .run h, Φ))) ∧
        (Cell.pc h ↦ₘ P.tvec ∗ Cell.ie h ↦ₘ 0 ∗ Cell.epc h ↦ₘ a -∗
          fupd S d E' E (V (E, .run h, Φ))))) ⊢ W (E, .run h, Φ) :=
  step_instr_trap_fupd hstep hi (a' := a + 1) (ie' := some 0) (rest := []) (by exec_tac)

/-- `di`, interrupts on: the instruction or a timer trap, masks unchanged. -/
theorem step_di_trap (hi : P.instr a = some .di) :
    iprop(Cell.pc h ↦ₘ a ∗ Cell.ie h ↦ₘ 1 ∗ (∃ e, Cell.epc h ↦ₘ e) ∗
      ((Cell.pc h ↦ₘ a + 1 ∗ Cell.ie h ↦ₘ 0 ∗ (∃ e, Cell.epc h ↦ₘ e) -∗
          V (E, .run h, Φ)) ∧
        (Cell.pc h ↦ₘ P.tvec ∗ Cell.ie h ↦ₘ 0 ∗ Cell.epc h ↦ₘ a -∗
          V (E, .run h, Φ)))) ⊢ W (E, .run h, Φ) :=
  step_instr_trap hstep hi (a' := a + 1) (ie' := some 0) (rest := []) (by exec_tac)

/-- `ei`, interrupts on: the instruction or a timer trap, with masked updates around it. -/
theorem step_ei_trap_fupd (hi : P.instr a = some .ei) :
    fupd S d E E' iprop(Cell.pc h ↦ₘ a ∗ Cell.ie h ↦ₘ 1 ∗ (∃ e, Cell.epc h ↦ₘ e) ∗
      ((Cell.pc h ↦ₘ a + 1 ∗ Cell.ie h ↦ₘ 1 ∗ (∃ e, Cell.epc h ↦ₘ e) -∗
          fupd S d E' E (V (E, .run h, Φ))) ∧
        (Cell.pc h ↦ₘ P.tvec ∗ Cell.ie h ↦ₘ 0 ∗ Cell.epc h ↦ₘ a -∗
          fupd S d E' E (V (E, .run h, Φ))))) ⊢ W (E, .run h, Φ) :=
  step_instr_trap_fupd hstep hi (a' := a + 1) (ie' := some 1) (rest := []) (by exec_tac)

/-- `ei`, interrupts on: the instruction or a timer trap, masks unchanged. -/
theorem step_ei_trap (hi : P.instr a = some .ei) :
    iprop(Cell.pc h ↦ₘ a ∗ Cell.ie h ↦ₘ 1 ∗ (∃ e, Cell.epc h ↦ₘ e) ∗
      ((Cell.pc h ↦ₘ a + 1 ∗ Cell.ie h ↦ₘ 1 ∗ (∃ e, Cell.epc h ↦ₘ e) -∗
          V (E, .run h, Φ)) ∧
        (Cell.pc h ↦ₘ P.tvec ∗ Cell.ie h ↦ₘ 0 ∗ Cell.epc h ↦ₘ a -∗
          V (E, .run h, Φ)))) ⊢ W (E, .run h, Φ) :=
  step_instr_trap hstep hi (a' := a + 1) (ie' := some 1) (rest := []) (by exec_tac)

end on

end NoStepIndex.Kernel

end
