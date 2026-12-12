module

public import NoStepIndex.Examples.ProgramLogic.Kernel.Machine

/-! # The proof rules of the machine

The rules of the instructions of the machine of `Examples/ProgramLogic/Kernel/Machine.lean`, for hart `h` at
the instruction `i` at address `a` (`hi : P.instr a = some i`). Every rule is stated for an
arbitrary pair of families `V W : NSet Nm × MExpr P × (Empty → PROP) → PROP` with the hypothesis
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

**Two styles of specification.** The general one is the pair `(V, W)`: a rule, or the
specification of a segment of code, is stated for any families `V` and `W` with `hstep` (and,
against an interface, a hypothesis for each operation, as `hsw` in `Store.lean`), and a segment of
several instructions chains its steps with `hWV : ∀ a, W a ⊢ V a`, which holds for both common
pairs (`Sched.lean`). The pair `(gwp S d J g g, gwp S d J r g)` is its instance at
`V := gwp S d J g g`, `W := gwp S d J r g` and `hstep := gwp_hstep`, which chains its steps
without `hWV`: the steps after the first are at `r = g`, where `W = V`. Code with a loop of its
own, closed by `gwp_cofix` at every `r` and `g`, is stated in it (`LockSched.lean`).

**The general rules.** They take the instruction's footprint as a list of `Slot`s: a cell, its
value before the instruction, and its `Access`, `.read q` (read from the fraction `q` of the cell,
returned at the same fraction) or `.write v` (written with `v`, which needs the whole cell). The
program counter, from `a` to `a'`, and the interrupt flag, written with `ie'` if `ie'` is a value,
come first (`offSlots`, `onSlots`); `rest` is the instruction's own cells.

* `step_instr_fupd`, interrupts off, with masked updates around the instruction (from `E` to `E'`
  and back), so that a client can open an invariant around it and close it after;
* `step_instr_fupd_exists`, the same with the footprint chosen after the first masked update: it
  depends on a witness of the resources, such as the content of a cell found in the invariant;
* `step_instr_trap_fupd`, interrupts on, for the instructions that do not touch `epc`: a timer
  trap may be taken instead of the instruction, and the continuation is the conjunction of the
  two cases, which share the resources;
* `step_instr` and `step_instr_trap`, the same with the masks unchanged (no masked update).

Their hypothesis `hexec`, that the instruction's writes (`Instr.exec`) in any state holding the
footprint are the footprint's, is discharged by `exec_tac`.

**The rule of an instruction** is a general rule applied to the instruction's footprint, with no
proof of its own; for `li rd n` with `rd ↦ v`, interrupts off and the masks unchanged:

    step_instr hstep hi (a' := a + 1) (ie' := none) (rest := [(.reg h rd, v, .write n)])
      (by exec_tac)

The points-to assertions of a list of cells, each with its fraction (`cells`, `cellsK`, `cellsT`,
and the wands of them, `cellsW`), unfold on a concrete list to separating conjunctions (and
wands), so that the rule can be stated with the points-to assertions written out, as below.

This file states the rules that the kernels use: one per instruction with interrupts off and the
masks unchanged (`step_li`, `step_addi`, ...); for the memory instructions, the masked rules with
the content `m` of the memory cell chosen after the first masked update (`step_load_fupd_exists`,
`step_casi_fupd_exists`, `step_store_fupd_exists`, `step_swtch_fupd_exists`); and one worked
instance of each other form: `step_li_fupd` (interrupts off, masked), `step_j_trap` and
`step_j_trap_fupd` (interrupts on). Any other rule is obtained in the same way, from the
footprints of the table below.

**Interrupts off**, with masked updates (`step_li_fupd`; without them, the same with `E' = E` and
no masked update). With `pre` and `post` the points-to assertions of exactly the cells that the
instruction reads and writes, other than `pc h` and `ie h`:

    fupd S d E E' iprop(MCell.pc h ↦ₘ a ∗ MCell.ie h ↦ₘ 0 ∗ pre ∗
        (MCell.pc h ↦ₘ a' ∗ MCell.ie h ↦ₘ ie₁ ∗ post -∗ fupd S d E' E (V (E, .run h, Φ))))
      ⊢ W (E, .run h, Φ)

**Interrupts on** (`step_j_trap_fupd`, and `step_j_trap` with the masks unchanged):

    fupd S d E E' iprop(MCell.pc h ↦ₘ a ∗ MCell.ie h ↦ₘ 1 ∗ (∃ e, MCell.epc h ↦ₘ e) ∗ pre ∗
        ((MCell.pc h ↦ₘ a' ∗ MCell.ie h ↦ₘ ie₁ ∗ (∃ e, MCell.epc h ↦ₘ e) ∗ post -∗
            fupd S d E' E (V (E, .run h, Φ))) ∧
          (MCell.pc h ↦ₘ P.tvec ∗ MCell.ie h ↦ₘ 0 ∗ MCell.epc h ↦ₘ a ∗ pre -∗
            fupd S d E' E (V (E, .run h, Φ)))))
      ⊢ W (E, .run h, Φ)

In the proof mode: `iapply step_j_trap hstep (a := a) rfl`, the resources by `isplitl`, then
`isplit` for the two cases (each gets the remaining context). The normal case returns `epc` with
its value forgotten.

**The table** of the footprints. `addi_self` and `load_self` are `addi` and `load` with one
register used twice (separately owned registers are distinct, so the others are for distinct
registers). In the table `r ↦ v` is `MCell.reg h r ↦ₘ v`, `[x] ↦ v` is `MCell.mem x ↦ₘ v`,
`epc ↦ e` is `MCell.epc h ↦ₘ e`, and `o` is `off`; `post` is `pre` with the writes of the
instruction done. `ie₁` is the interrupt flag before the instruction (`0` off, `1` on), except
after `di` (`0`), `ei` and `iret` (`1`).

| instruction | `pre` | writes | `a'` |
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
to read it, and it is returned at the same fraction (`.read q`). The rules stated here take every
cell whole except `step_load_frac`, the rule of `load rd rb o` with the memory cell at any
fraction (`[x + o] ↦{q} m` before and after).

**How they are proved.** `step_run` is a step of a hart for any resources `Q` from which the
state interpretation gives the possible steps and their effect. The heap is updated generically
for a footprint (`cells_lookup`, `cells_update`), and the trap by three updates. -/

@[expose] public noncomputable section

noncomputable section

namespace NoStepIndex.Kernel
open Iris BI Iris.ProofMode Registry
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep

variable {PROP : Type _} [BI PROP] [BIAffine PROP] [BIUpdate PROP] {Nm K : Type _}
  [Registry PROP Nm K] [HeapG PROP MCell Nat]

/-! ## Lists of cells -/

section cells

/-- The points-to assertions of a list of cells, each given as the cell, the fraction of it that
is owned and its value, separated (with no trailing `emp`). -/
def cells : List (MCell × Qp × Nat) → PROP
  | [] => emp
  | [c] => c.1 ↦ₘ{c.2.1} c.2.2
  | c :: d :: l => iprop(c.1 ↦ₘ{c.2.1} c.2.2 ∗ cells (d :: l))

/-- The points-to assertions of a list of cells (each with a fraction), then `Q`. -/
def cellsK : List (MCell × Qp × Nat) → PROP → PROP
  | [], Q => Q
  | c :: l, Q => iprop(c.1 ↦ₘ{c.2.1} c.2.2 ∗ cellsK l Q)

/-- `Q`, then the points-to assertions of a list of cells (each with a fraction; with no trailing
`emp`). -/
def cellsT (Q : PROP) : List (MCell × Qp × Nat) → PROP
  | [] => Q
  | c :: l => iprop(Q ∗ cells (c :: l))

omit [BIAffine PROP] in
/-- A list of cells, by its first cell. -/
theorem cells_cons (c : MCell) (q : Qp) (v : Nat) (l : List (MCell × Qp × Nat)) :
    cells (PROP := PROP) ((c, q, v) :: l) ⊣⊢ iprop(c ↦ₘ{q} v ∗ cells l) := by
  cases l with
  | nil => exact sep_emp.symm
  | cons d l => exact .rfl

omit [BIAffine PROP] in
/-- `cellsK` is the separating conjunction of the cells and `Q`. -/
theorem cellsK_iff (l : List (MCell × Qp × Nat)) (Q : PROP) :
    cellsK l Q ⊣⊢ iprop(cells l ∗ Q) := by
  induction l with
  | nil => exact emp_sep.symm
  | cons c l ih =>
    exact (sep_congr_right ih).trans <|
      sep_assoc.symm.trans (sep_congr_left (cells_cons c.1 c.2.1 c.2.2 l).symm)

omit [BIAffine PROP] in
/-- `cellsT` is the separating conjunction of `Q` and the cells. -/
theorem cellsT_iff (Q : PROP) (l : List (MCell × Qp × Nat)) :
    cellsT Q l ⊣⊢ iprop(Q ∗ cells l) := by
  cases l with
  | nil => exact sep_emp.symm
  | cons c l => exact .rfl

omit [BIAffine PROP] in
/-- `cellsK` is monotone in what follows the cells. -/
theorem cellsK_mono {l : List (MCell × Qp × Nat)} {Q Q' : PROP} (h : Q ⊢ Q') :
    cellsK l Q ⊢ cellsK l Q' := by
  induction l with
  | nil => exact h
  | cons c l ih => exact sep_mono_right ih

/-- The wands of the points-to assertions of a list of cells (each with a fraction), then `Q`:
`c₁ ↦{q₁} v₁ -∗ … -∗ cₙ ↦{qₙ} vₙ -∗ Q`. -/
def cellsW : List (MCell × Qp × Nat) → PROP → PROP
  | [], Q => Q
  | c :: l, Q => iprop(c.1 ↦ₘ{c.2.1} c.2.2 -∗ cellsW l Q)

omit [BIAffine PROP] in
/-- The wands of a list of cells, applied to the cells. -/
theorem cellsW_elim (l : List (MCell × Qp × Nat)) (Q : PROP) :
    iprop(cellsW l Q ∗ cells l) ⊢ Q := by
  induction l with
  | nil => exact sep_emp.1
  | cons c l ih =>
    obtain ⟨c, q, v⟩ := c
    refine (sep_mono_right (cells_cons c q v l).1).trans ?_
    simp only [cellsW]
    iintro ⟨HW, Hc, Hl⟩
    iapply ih
    isplitl [HW Hc]
    · iapply HW $$ Hc
    · iexact Hl

variable {σ : MState}

/-- The heap holds the cells of which a fraction is owned. -/
theorem cells_lookup (l : List (MCell × Qp × Nat)) :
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
abbrev Slot : Type := MCell × Nat × Access

/-- A cell of a footprint before the instruction, with the fraction of it that is needed. -/
def Slot.pre (s : Slot) : MCell × Qp × Nat := (s.1, s.2.2.frac, s.2.1)

/-- A cell of a footprint after the instruction, with the same fraction of it. -/
def Slot.post (s : Slot) : MCell × Qp × Nat := (s.1, s.2.2.frac, s.2.2.written.getD s.2.1)

/-- The write of a cell of a footprint, if it is written. -/
def Slot.write (s : Slot) : Option (MCell × Nat) := s.2.2.written.map fun v => (s.1, v)

/-- Owning the cells of a footprint before an instruction (a fraction of each cell that is only
read, the whole of each cell that is written), the heap is updated by its writes, and the cells
are owned after it. -/
theorem cells_update {σ : MState} (sl : List Slot) :
    HeapG.heapInterp σ ∗ cells (PROP := PROP) (sl.map Slot.pre) ⊢
      |==> (HeapG.heapInterp (writeAll σ (sl.filterMap Slot.write)) ∗
        cells (sl.map Slot.post)) := by
  induction sl generalizing σ with
  | nil =>
    change HeapG.heapInterp σ ∗ cells [] ⊢ |==> (HeapG.heapInterp σ ∗ cells [])
    exact BIUpdate.intro
  | cons s sl ih =>
    obtain ⟨c, v, o⟩ := s
    cases o with
    | read q =>
      change HeapG.heapInterp σ ∗ cells ((c, q, v) :: sl.map Slot.pre) ⊢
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
      change HeapG.heapInterp σ ∗ cells ((c, 1, v) :: sl.map Slot.pre) ⊢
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
theorem cells_slots_pre {c₁ c₂ : MCell} {v₁ w₁ v₂ : Nat} {o₂ : Option Nat} {rest : List Slot} :
    cells (PROP := PROP)
        (List.map Slot.pre ((c₁, v₁, .write w₁) :: (c₂, v₂, .ofOption o₂) :: rest)) ⊣⊢
      iprop(c₁ ↦ₘ v₁ ∗ c₂ ↦ₘ v₂ ∗ cells (rest.map Slot.pre)) := by
  cases o₂ <;> exact (cells_cons _ _ _ _).trans (sep_congr_right (cells_cons _ _ _ _))

omit [BIAffine PROP] in
/-- The cells of a footprint after an instruction, by its first two cells: the first written, the
second written or read as a whole (`Access.ofOption`). -/
theorem cells_slots_post {c₁ c₂ : MCell} {v₁ w₁ v₂ : Nat} {o₂ : Option Nat} {rest : List Slot} :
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
  imod fupd_mask_subset (S := S) (d := d) (NSet.empty_subset E') with Hclose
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
theorem step_instr_fupd_exists (hstep : ∀ a, wpPre S d V a ⊢ W a) {h a : Nat} {i : Instr}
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
    fupd S d E E' (cellsK [(.pc h, 1, a), (.ie h, 1, 1)] iprop((∃ v, MCell.epc h ↦ₘ v) ∗
      cellsK (rest.map Slot.pre) iprop(
        (cellsK [(.pc h, 1, a'), (.ie h, 1, ie'.getD 1)]
            (cellsT iprop(∃ v, MCell.epc h ↦ₘ v) (rest.map Slot.post)) -∗
          fupd S d E' E (V (E, .run h, Φ))) ∧
        (cellsK [(.pc h, 1, P.tvec), (.ie h, 1, 0)]
          (cellsT (MCell.epc h ↦ₘ a) (rest.map Slot.pre)) -∗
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
    cellsK [(.pc h, 1, a), (.ie h, 1, 1)] iprop((∃ v, MCell.epc h ↦ₘ v) ∗
      cellsK (rest.map Slot.pre) iprop(
        (cellsK [(.pc h, 1, a'), (.ie h, 1, ie'.getD 1)]
            (cellsT iprop(∃ v, MCell.epc h ↦ₘ v) (rest.map Slot.post)) -∗ V (E, .run h, Φ)) ∧
        (cellsK [(.pc h, 1, P.tvec), (.ie h, 1, 0)]
          (cellsT (MCell.epc h ↦ₘ a) (rest.map Slot.pre)) -∗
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
  imod fupd_mask_subset (S := S) (d := d) (NSet.empty_subset E) with Hclose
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

The rules that the kernels use: one per instruction with the masks unchanged (`step_*`); the
masked rules of the memory instructions with the memory cell's content chosen after the first
masked update (`step_*_fupd_exists`); and the worked instance `step_li_fupd` of the masked form. -/

section off

variable (hstep : ∀ a, wpPre S d V a ⊢ W a) {h a : Nat} {E E' : NSet Nm} {Φ : Empty → PROP}
include hstep

/-- `li rd n`, interrupts off, with masked updates around it. -/
theorem step_li_fupd {rd : Reg} {n v : Nat} (hi : P.instr a = some (.li rd n)) :
    fupd S d E E' iprop(MCell.pc h ↦ₘ a ∗ MCell.ie h ↦ₘ 0 ∗ MCell.reg h rd ↦ₘ v ∗
      (MCell.pc h ↦ₘ a + 1 ∗ MCell.ie h ↦ₘ 0 ∗ MCell.reg h rd ↦ₘ n -∗
        fupd S d E' E (V (E, .run h, Φ)))) ⊢ W (E, .run h, Φ) :=
  step_instr_fupd hstep hi (a' := a + 1) (ie' := none)
    (rest := [(.reg h rd, v, .write n)]) (by exec_tac)

/-- `li rd n`, interrupts off, masks unchanged. -/
theorem step_li {rd : Reg} {n v : Nat} (hi : P.instr a = some (.li rd n)) :
    iprop(MCell.pc h ↦ₘ a ∗ MCell.ie h ↦ₘ 0 ∗ MCell.reg h rd ↦ₘ v ∗
      (MCell.pc h ↦ₘ a + 1 ∗ MCell.ie h ↦ₘ 0 ∗ MCell.reg h rd ↦ₘ n -∗
        V (E, .run h, Φ))) ⊢ W (E, .run h, Φ) :=
  step_instr hstep hi (a' := a + 1) (ie' := none) (rest := [(.reg h rd, v, .write n)]) (by exec_tac)

/-- `addi rd rs n` for distinct `rd` and `rs`, interrupts off, masks unchanged. -/
theorem step_addi {rd rs : Reg} {n v x : Nat} (hi : P.instr a = some (.addi rd rs n)) :
    iprop(MCell.pc h ↦ₘ a ∗ MCell.ie h ↦ₘ 0 ∗ MCell.reg h rd ↦ₘ v ∗ MCell.reg h rs ↦ₘ x ∗
      (MCell.pc h ↦ₘ a + 1 ∗ MCell.ie h ↦ₘ 0 ∗ MCell.reg h rd ↦ₘ x + n ∗ MCell.reg h rs ↦ₘ x -∗
        V (E, .run h, Φ))) ⊢ W (E, .run h, Φ) :=
  step_instr hstep hi (a' := a + 1) (ie' := none)
    (rest := [(.reg h rd, v, .write (x + n)), (.reg h rs, x, .read 1)]) (by exec_tac)

/-- `addi rd rd n`, interrupts off, masks unchanged. -/
theorem step_addi_self {rd : Reg} {n x : Nat} (hi : P.instr a = some (.addi rd rd n)) :
    iprop(MCell.pc h ↦ₘ a ∗ MCell.ie h ↦ₘ 0 ∗ MCell.reg h rd ↦ₘ x ∗
      (MCell.pc h ↦ₘ a + 1 ∗ MCell.ie h ↦ₘ 0 ∗ MCell.reg h rd ↦ₘ x + n -∗
        V (E, .run h, Φ))) ⊢ W (E, .run h, Φ) :=
  step_instr hstep hi (a' := a + 1) (ie' := none)
    (rest := [(.reg h rd, x, .write (x + n))]) (by exec_tac)

/-- `load rd rb off` for distinct `rd` and `rb`, interrupts off, masks unchanged. -/
theorem step_load {rd rb : Reg} {off v x m : Nat} (hi : P.instr a = some (.load rd rb off)) :
    iprop(MCell.pc h ↦ₘ a ∗ MCell.ie h ↦ₘ 0 ∗ MCell.reg h rd ↦ₘ v ∗ MCell.reg h rb ↦ₘ x ∗
      MCell.mem (x + off) ↦ₘ m ∗
      (MCell.pc h ↦ₘ a + 1 ∗ MCell.ie h ↦ₘ 0 ∗ MCell.reg h rd ↦ₘ m ∗ MCell.reg h rb ↦ₘ x ∗
        MCell.mem (x + off) ↦ₘ m -∗
        V (E, .run h, Φ))) ⊢ W (E, .run h, Φ) :=
  step_instr hstep hi (a' := a + 1) (ie' := none)
    (rest := [(.reg h rd, v, .write m), (.reg h rb, x, .read 1), (.mem (x + off), m, .read 1)])
    (by exec_tac)

/-- `load rd rb off` for distinct `rd` and `rb`, interrupts off, from the fraction `q` of the
memory cell (the instruction only reads it), masks unchanged. -/
theorem step_load_frac {rd rb : Reg} {off v x m : Nat} {q : Qp}
    (hi : P.instr a = some (.load rd rb off)) :
    iprop(MCell.pc h ↦ₘ a ∗ MCell.ie h ↦ₘ 0 ∗ MCell.reg h rd ↦ₘ v ∗ MCell.reg h rb ↦ₘ x ∗
      MCell.mem (x + off) ↦ₘ{q} m ∗
      (MCell.pc h ↦ₘ a + 1 ∗ MCell.ie h ↦ₘ 0 ∗ MCell.reg h rd ↦ₘ m ∗ MCell.reg h rb ↦ₘ x ∗
        MCell.mem (x + off) ↦ₘ{q} m -∗
        V (E, .run h, Φ))) ⊢ W (E, .run h, Φ) :=
  step_instr hstep hi (a' := a + 1) (ie' := none)
    (rest := [(.reg h rd, v, .write m), (.reg h rb, x, .read 1), (.mem (x + off), m, .read q)])
    (by exec_tac)

/-- `store rs rb off` for distinct `rs` and `rb`, interrupts off, masks unchanged. -/
theorem step_store {rs rb : Reg} {off v x m : Nat} (hi : P.instr a = some (.store rs rb off)) :
    iprop(MCell.pc h ↦ₘ a ∗ MCell.ie h ↦ₘ 0 ∗ MCell.reg h rs ↦ₘ v ∗ MCell.reg h rb ↦ₘ x ∗
      MCell.mem (x + off) ↦ₘ m ∗
      (MCell.pc h ↦ₘ a + 1 ∗ MCell.ie h ↦ₘ 0 ∗ MCell.reg h rs ↦ₘ v ∗ MCell.reg h rb ↦ₘ x ∗
        MCell.mem (x + off) ↦ₘ v -∗
        V (E, .run h, Φ))) ⊢ W (E, .run h, Φ) :=
  step_instr hstep hi (a' := a + 1) (ie' := none)
    (rest := [(.reg h rs, v, .read 1), (.reg h rb, x, .read 1), (.mem (x + off), m, .write v)])
    (by exec_tac)

/-- `beqz r t`, interrupts off, masks unchanged. -/
theorem step_beqz {r : Reg} {t v : Nat} (hi : P.instr a = some (.beqz r t)) :
    iprop(MCell.pc h ↦ₘ a ∗ MCell.ie h ↦ₘ 0 ∗ MCell.reg h r ↦ₘ v ∗
      (MCell.pc h ↦ₘ (if v = 0 then t else a + 1) ∗ MCell.ie h ↦ₘ 0 ∗ MCell.reg h r ↦ₘ v -∗
        V (E, .run h, Φ))) ⊢ W (E, .run h, Φ) :=
  step_instr hstep hi (a' := (if v = 0 then t else a + 1)) (ie' := none)
    (rest := [(.reg h r, v, .read 1)]) (by exec_tac)

/-- `j t`, interrupts off, masks unchanged. -/
theorem step_j {t : Nat} (hi : P.instr a = some (.j t)) :
    iprop(MCell.pc h ↦ₘ a ∗ MCell.ie h ↦ₘ 0 ∗
      (MCell.pc h ↦ₘ t ∗ MCell.ie h ↦ₘ 0 -∗
        V (E, .run h, Φ))) ⊢ W (E, .run h, Φ) :=
  step_instr hstep hi (a' := t) (ie' := none) (rest := []) (by exec_tac)

/-- `jal t`, interrupts off, masks unchanged. -/
theorem step_jal {t r : Nat} (hi : P.instr a = some (.jal t)) :
    iprop(MCell.pc h ↦ₘ a ∗ MCell.ie h ↦ₘ 0 ∗ MCell.reg h .ra ↦ₘ r ∗
      (MCell.pc h ↦ₘ t ∗ MCell.ie h ↦ₘ 0 ∗ MCell.reg h .ra ↦ₘ a + 1 -∗
        V (E, .run h, Φ))) ⊢ W (E, .run h, Φ) :=
  step_instr hstep hi (a' := t) (ie' := none)
    (rest := [(.reg h .ra, r, .write (a + 1))]) (by exec_tac)

/-- `ret`, interrupts off, masks unchanged. -/
theorem step_ret {r : Nat} (hi : P.instr a = some .ret) :
    iprop(MCell.pc h ↦ₘ a ∗ MCell.ie h ↦ₘ 0 ∗ MCell.reg h .ra ↦ₘ r ∗
      (MCell.pc h ↦ₘ r ∗ MCell.ie h ↦ₘ 0 ∗ MCell.reg h .ra ↦ₘ r -∗
        V (E, .run h, Φ))) ⊢ W (E, .run h, Φ) :=
  step_instr hstep hi (a' := r) (ie' := none) (rest := [(.reg h .ra, r, .read 1)]) (by exec_tac)

/-- `rdepc rd`, interrupts off, masks unchanged. -/
theorem step_rdepc {rd : Reg} {v e : Nat} (hi : P.instr a = some (.rdepc rd)) :
    iprop(MCell.pc h ↦ₘ a ∗ MCell.ie h ↦ₘ 0 ∗ MCell.reg h rd ↦ₘ v ∗ MCell.epc h ↦ₘ e ∗
      (MCell.pc h ↦ₘ a + 1 ∗ MCell.ie h ↦ₘ 0 ∗ MCell.reg h rd ↦ₘ e ∗ MCell.epc h ↦ₘ e -∗
        V (E, .run h, Φ))) ⊢ W (E, .run h, Φ) :=
  step_instr hstep hi (a' := a + 1) (ie' := none)
    (rest := [(.reg h rd, v, .write e), (.epc h, e, .read 1)]) (by exec_tac)

/-- `wrepc rs`, interrupts off, masks unchanged. -/
theorem step_wrepc {rs : Reg} {v e : Nat} (hi : P.instr a = some (.wrepc rs)) :
    iprop(MCell.pc h ↦ₘ a ∗ MCell.ie h ↦ₘ 0 ∗ MCell.reg h rs ↦ₘ v ∗ MCell.epc h ↦ₘ e ∗
      (MCell.pc h ↦ₘ a + 1 ∗ MCell.ie h ↦ₘ 0 ∗ MCell.reg h rs ↦ₘ v ∗ MCell.epc h ↦ₘ v -∗
        V (E, .run h, Φ))) ⊢ W (E, .run h, Φ) :=
  step_instr hstep hi (a' := a + 1) (ie' := none)
    (rest := [(.reg h rs, v, .read 1), (.epc h, e, .write v)]) (by exec_tac)

/-- `iret`, interrupts off, masks unchanged. -/
theorem step_iret {e : Nat} (hi : P.instr a = some .iret) :
    iprop(MCell.pc h ↦ₘ a ∗ MCell.ie h ↦ₘ 0 ∗ MCell.epc h ↦ₘ e ∗
      (MCell.pc h ↦ₘ e ∗ MCell.ie h ↦ₘ 1 ∗ MCell.epc h ↦ₘ e -∗
        V (E, .run h, Φ))) ⊢ W (E, .run h, Φ) :=
  step_instr hstep hi (a' := e) (ie' := some 1) (rest := [(.epc h, e, .read 1)]) (by exec_tac)

/-- `ei`, interrupts off, masks unchanged. -/
theorem step_ei (hi : P.instr a = some .ei) :
    iprop(MCell.pc h ↦ₘ a ∗ MCell.ie h ↦ₘ 0 ∗
      (MCell.pc h ↦ₘ a + 1 ∗ MCell.ie h ↦ₘ 1 -∗
        V (E, .run h, Φ))) ⊢ W (E, .run h, Φ) :=
  step_instr hstep hi (a' := a + 1) (ie' := some 1) (rest := []) (by exec_tac)

/-! The rules of the memory instructions with the content `m` of the memory cell chosen after
the masked update (`step_instr_fupd_exists`): `m` is a witness of the resources, as when the cell is
in an invariant opened by the masked update. -/

/-- `load rd rb off` for distinct `rd` and `rb`, interrupts off, with masked updates around it, the
content of the memory cell chosen after the first masked update. -/
theorem step_load_fupd_exists {rd rb : Reg} {off v x : Nat}
    (hi : P.instr a = some (.load rd rb off)) :
    fupd S d E E' iprop(∃ m, MCell.pc h ↦ₘ a ∗ MCell.ie h ↦ₘ 0 ∗ MCell.reg h rd ↦ₘ v ∗
      MCell.reg h rb ↦ₘ x ∗ MCell.mem (x + off) ↦ₘ m ∗
      (MCell.pc h ↦ₘ a + 1 ∗ MCell.ie h ↦ₘ 0 ∗ MCell.reg h rd ↦ₘ m ∗ MCell.reg h rb ↦ₘ x ∗
        MCell.mem (x + off) ↦ₘ m -∗
        fupd S d E' E (V (E, .run h, Φ)))) ⊢ W (E, .run h, Φ) :=
  step_instr_fupd_exists hstep hi (A := Nat) (a' := fun _ => a + 1) (ie' := none)
    (rest := fun m => [(.reg h rd, v, .write m), (.reg h rb, x, .read 1),
      (.mem (x + off), m, .read 1)])
    (fun _ => by exec_tac)

/-- `casi rd rb off exp new` for distinct `rd` and `rb`, interrupts off, with masked updates around
it, the content of the memory cell chosen after the first masked update. -/
theorem step_casi_fupd_exists {rd rb : Reg} {off exp new v x : Nat}
    (hi : P.instr a = some (.casi rd rb off exp new)) :
    fupd S d E E' iprop(∃ m, MCell.pc h ↦ₘ a ∗ MCell.ie h ↦ₘ 0 ∗ MCell.reg h rd ↦ₘ v ∗
      MCell.reg h rb ↦ₘ x ∗ MCell.mem (x + off) ↦ₘ m ∗
      (MCell.pc h ↦ₘ a + 1 ∗ MCell.ie h ↦ₘ 0 ∗ MCell.reg h rd ↦ₘ (if m = exp then 1 else 0) ∗
        MCell.reg h rb ↦ₘ x ∗ MCell.mem (x + off) ↦ₘ (if m = exp then new else m) -∗
        fupd S d E' E (V (E, .run h, Φ)))) ⊢ W (E, .run h, Φ) :=
  step_instr_fupd_exists hstep hi (A := Nat) (a' := fun _ => a + 1) (ie' := none)
    (rest := fun m => [(.reg h rd, v, .write (if m = exp then 1 else 0)), (.reg h rb, x, .read 1),
      (.mem (x + off), m, .write (if m = exp then new else m))])
    (fun _ => by exec_tac)

/-- `store rs rb off` for distinct `rs` and `rb`, interrupts off, with masked updates around it, the
old content of the memory cell chosen after the first masked update. -/
theorem step_store_fupd_exists {rs rb : Reg} {off v x : Nat}
    (hi : P.instr a = some (.store rs rb off)) :
    fupd S d E E' iprop(∃ m, MCell.pc h ↦ₘ a ∗ MCell.ie h ↦ₘ 0 ∗ MCell.reg h rs ↦ₘ v ∗
      MCell.reg h rb ↦ₘ x ∗ MCell.mem (x + off) ↦ₘ m ∗
      (MCell.pc h ↦ₘ a + 1 ∗ MCell.ie h ↦ₘ 0 ∗ MCell.reg h rs ↦ₘ v ∗ MCell.reg h rb ↦ₘ x ∗
        MCell.mem (x + off) ↦ₘ v -∗
        fupd S d E' E (V (E, .run h, Φ)))) ⊢ W (E, .run h, Φ) :=
  step_instr_fupd_exists hstep hi (A := Nat) (a' := fun _ => a + 1) (ie' := none)
    (rest := fun m => [(.reg h rs, v, .read 1), (.reg h rb, x, .read 1),
      (.mem (x + off), m, .write v)])
    (fun _ => by exec_tac)

/-- `swtch`, with `a0` and `t0` pointing to separate cells, interrupts off, with masked updates
around it, the content `m` of the cell `mem[t0]` (the new program counter) chosen after the first
masked update. -/
theorem step_swtch_fupd_exists {r x y m₁ : Nat} (hi : P.instr a = some .swtch) :
    fupd S d E E' iprop(∃ m, MCell.pc h ↦ₘ a ∗ MCell.ie h ↦ₘ 0 ∗ MCell.reg h .ra ↦ₘ r ∗
      MCell.reg h .a0 ↦ₘ x ∗ MCell.reg h .t0 ↦ₘ y ∗ MCell.mem x ↦ₘ m₁ ∗ MCell.mem y ↦ₘ m ∗
      (MCell.pc h ↦ₘ m ∗ MCell.ie h ↦ₘ 0 ∗ MCell.reg h .ra ↦ₘ m ∗ MCell.reg h .a0 ↦ₘ x ∗
        MCell.reg h .t0 ↦ₘ y ∗ MCell.mem x ↦ₘ r ∗ MCell.mem y ↦ₘ m -∗
        fupd S d E' E (V (E, .run h, Φ)))) ⊢ W (E, .run h, Φ) :=
  step_instr_fupd_exists hstep hi (A := Nat) (a' := fun m => m) (ie' := none)
    (rest := fun m => [(.reg h .ra, r, .write m), (.reg h .a0, x, .read 1),
      (.reg h .t0, y, .read 1), (.mem x, m₁, .write r), (.mem y, m, .read 1)])
    (fun _ => by exec_tac)

end off

/-! ## Interrupts on

The worked instances for `j t`, with the masked updates (`step_j_trap_fupd`) and without them
(`step_j_trap`); the rule of any other instruction that does not touch `epc` is obtained from
`step_instr_trap_fupd` or `step_instr_trap` in the same way. The kernels run user code with
interrupts on through `step_instr_trap` directly (`Preempt.lean`). -/

section on

variable (hstep : ∀ a, wpPre S d V a ⊢ W a) {h a : Nat} {E E' : NSet Nm} {Φ : Empty → PROP}
include hstep

/-- `j t`, interrupts on: the instruction or a timer trap, with masked updates around it. -/
theorem step_j_trap_fupd {t : Nat} (hi : P.instr a = some (.j t)) :
    fupd S d E E' iprop(MCell.pc h ↦ₘ a ∗ MCell.ie h ↦ₘ 1 ∗ (∃ e, MCell.epc h ↦ₘ e) ∗
      ((MCell.pc h ↦ₘ t ∗ MCell.ie h ↦ₘ 1 ∗ (∃ e, MCell.epc h ↦ₘ e) -∗
          fupd S d E' E (V (E, .run h, Φ))) ∧
        (MCell.pc h ↦ₘ P.tvec ∗ MCell.ie h ↦ₘ 0 ∗ MCell.epc h ↦ₘ a -∗
          fupd S d E' E (V (E, .run h, Φ))))) ⊢ W (E, .run h, Φ) :=
  step_instr_trap_fupd hstep hi (a' := t) (ie' := none) (rest := []) (by exec_tac)

/-- `j t`, interrupts on: the instruction or a timer trap, masks unchanged. -/
theorem step_j_trap {t : Nat} (hi : P.instr a = some (.j t)) :
    iprop(MCell.pc h ↦ₘ a ∗ MCell.ie h ↦ₘ 1 ∗ (∃ e, MCell.epc h ↦ₘ e) ∗
      ((MCell.pc h ↦ₘ t ∗ MCell.ie h ↦ₘ 1 ∗ (∃ e, MCell.epc h ↦ₘ e) -∗
          V (E, .run h, Φ)) ∧
        (MCell.pc h ↦ₘ P.tvec ∗ MCell.ie h ↦ₘ 0 ∗ MCell.epc h ↦ₘ a -∗
          V (E, .run h, Φ)))) ⊢ W (E, .run h, Φ) :=
  step_instr_trap hstep hi (a' := t) (ie' := none) (rest := []) (by exec_tac)

end on

end NoStepIndex.Kernel

end

end
