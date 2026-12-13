/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ProgramLogic.Knowledge.Claims
public import Lantana.HeapLang.ProofMode
public import Lantana.HeapLang.TemporalLaws
public import Lantana.BaseLogic.Mask.Invariants
public import Lantana.Trace.TemporalFormulaRules
public import Lantana.Trace.TemporalFormulaRun

/-! # A reentrant callback, by knowledge alone

A cell holds a task; the task of the cell `l` (`task`), at an argument `n > 0`, exchanges itself
for what the cell holds and runs it at `n - 1`, itself included. The program `main` allocates the
cell, puts its task in it and runs what the cell holds. The calls of tasks are claims (`tasks`,
over any model of the interface, at the instances of HeapLang's program logic in context), paid
with the fuel of their argument (`cost`). A cell is stored under a label `lab l` that the decoder
at a knowledge `G` reads as `cell G l`: the cell holds a task each call of which `G` holds. A call
of the task of a cell is valid at a knowledge that holds the calls from the handles of the cells
(`task_valid`), so the calls are known from the handle of the cell by coinduction
(`task_known`), and the program runs at the decoder at a consistent knowledge, with a bill paid
with its fuel (`main_lwp_bill_of`, `main_lwp_of`), what is known included (`main_lwp`).

The program terminates: the main thread commits to return `()` on an obligation in its bill, an
until whose content is stored under a label `retLab o` (`returnRes`), which guarantees that the
thread returns `()` (`returnsUnit`, `guarAt_returnRes`), and discharges it at its return
(`main_live_of`, `main_live`). No rank is mentioned. -/

@[expose] public noncomputable section

namespace LantanaTest.Foundations.Callback

open Iris Iris.BI Iris.ProofMode Lantana Lantana.HeapLang NoStepIndex
open scoped Lantana.TrProp

/-- The task of the cell `l`: at an argument `n > 0` it puts itself in the cell and runs what the
cell held at `n - 1`. -/
def task (l : Loc) : Val :=
  hl_val(rec f n := if n ≤ #0 then #() else (xchg(#(.loc l), f)) (n - #1))

/-- The program: it allocates a cell, puts the task of the cell in it and runs what the cell
holds at `k`. -/
def main (k : Int) : Exp :=
  hl(let c := ref(#()); c ← (rec f n := if n ≤ #0 then #() else (xchg(c, f)) (n - #1));
    (!c) #(.int k))

/-- A call of a task: the task, its argument, the evaluation context of the call and the bill
of the calling thread. -/
structure Call where
  task : Val
  arg : Int
  ctx : List ECtxItem
  bill : OblIds

/-- The expression of a call. -/
abbrev Call.expr (c : Call) : Exp :=
  .app (.val c.task) (.val (.lit (.int c.arg)))

/-- The fuel of a call at the argument `n`. -/
def cost (n : Int) : Nat := 5 * n.toNat + 3

variable {PROP : Type _} {GS : GSig} {Nm K : Type _} [LogicG PROP GS Nm K] {Lv : Type _}
  [Level Lv] {Idx : Type} [FairChoices Idx] [ModelGS_gen Idx GS] [HeapGS_gen Lv GS]

/-- The cell `l` at the knowledge `G`: it holds a task, each call of which is held by `G`. -/
def cell (G : Call → PROP) (l : Loc) : PROP :=
  iprop(∃ t : Val, l ↦ some t ∗ □ ∀ n C B, G ⟨t, n, C, B⟩)

/-- The calls of tasks, at the decoder `dec`: a call runs at the full mask from the token of its
expression, the bill of the caller and the fuel of its argument, and returns `()` with the token
and the bill. -/
abbrev tasks (dec : (Call → PROP) → DecGS PROP K) : lwp.Claims Exp Val PROP K Call where
  dec := dec
  mask _ := ⊤
  expr c := c.expr
  pre _ c i := iprop(threadExpr i c.ctx c.expr ∗ thCarriers i c.bill ∗
    Obl.fuels c.bill ((cost c.arg : Nat) : Measure))
  post _ c i v := iprop(⌜v = .lit .unit⌝ ∗ threadExpr i c.ctx (.val v) ∗ thCarriers i c.bill)

variable (dec : (Call → PROP) → DecGS PROP K) (lab : Loc → K)
  (hdec : ∀ G l, (dec G).dec (lab l) = cell G l) (N : Namespace) {s : Stuckness}

/-- The handle of the cell of the task of a call. -/
def handle (c : Call) : PROP :=
  iprop(∃ l, ⌜c.task = task l⌝ ∗ Mask.invL N (lab l))

/-- **A call of the task of a cell is valid** at a knowledge whose decoder reads the cells and
that holds the calls of the tasks of cells: after its steps, the task opens the cell, exchanges
itself for what the cell holds, closes the cell and runs what it took under the licence. -/
theorem task_valid (G : Call → PROP) (hdecG : ∀ l, (dec G).dec (lab l) = cell G l)
    (hX : ∀ c, handle lab N c ⊢ G c) (c : Call) :
    handle lab N c ⊢ (tasks dec).valid s ∅ G c := by
  obtain ⟨t, n, C, B⟩ := c
  unfold lwp.Claims.valid handle
  letI : DecGS PROP K := dec G
  iintro ⟨%l, %ht, #Hinv⟩ %i ⟨HT, HB, HF⟩
  subst ht
  unfold cost task
  dsimp only [Call.expr]
  lwp_expr_simp
  lwp_step HT HB HF
  lwp_expr_simp
  lwp_step HT HB HF
  by_cases hn : n ≤ 0
  · rw [decide_eq_true hn]
    lwp_step HT HB HF
    iapply lwp_value'
    iframe
    ipureintro
    rfl
  icases Obl.fuels_add_nat 3 (5 * (n - 1).toNat + 3) _ B (by omega) $$ HF with ⟨HF, HFc⟩
  rw [decide_eq_false hn]
  lwp_step HT HB HF
  lwp_step HT HB HF
  lwp_expr_simp
  lwp_bind hl(xchg(#(.loc l),
    v(rec f n := if n ≤ #0 then #() else (xchg(#(.loc l), f)) (n - #1))))
  haveI : Stored (cell G l) (lab l) := ⟨hdecG l⟩
  ihave Hacc := (show Mask.invL N (lab l) ⊢ Mask.inv N (cell G l) from .rfl) $$ Hinv
  ihave Hacc := Mask.inv_acc (P := cell G l) (N := N) (E := ⊤) CoPset.subseteq_top $$ Hacc
  ihave Hacc := fupd_mupd (Expr := Exp) (State := State) _ _ _ $$ Hacc
  imod Hacc with ⟨Hc, Hclose⟩
  unfold cell
  icases Hc with ⟨%t, Hl, #Ht⟩
  iapply lwp_xchg (C := _ ++ C) (G := B) (R := ∅) $$ [HT HB HF Hl]
  · iframe HT Hl
    iapply stepPre_nil $$ HB HF
  iintro ⟨HT, ⟨HB, -⟩, Hl⟩
  imod Hclose $$ [Hl] with -
  · iexists _
    iframe Hl
    imodintro
    iintro %n' %C' %B'
    iapply hX
    unfold handle
    iexists l
    isplitr
    · ipureintro
      rfl
    · iexact Hinv
  imodintro
  ihave HT := (threadExpr_fill i C _ _).mpr $$ HT
  lwp_expr_simp
  iapply (tasks dec).lwp_run (G := G) (c := ⟨t, n - 1, C, B⟩) Std.LawfulSet.subset_refl
    $$ [HT HB HFc]
  · isplitl []
    · iapply Ht
    dsimp only [Call.expr, cost]
    iframe
  · iintro %v Hv
    iexact Hv

include hdec in
/-- **A call of the task of a cell is known** from the handle of the cell. -/
theorem task_known (c : Call) : handle lab N c ⊢ (tasks dec).known s ∅ c :=
  lwp.Claims.known_coind (fun G _ hX c => task_valid dec lab N G (hdec G) hX c) c

/-- The fuel of the program at the argument `n`: the call of the task and the program's own
steps. -/
def mainCost (n : Int) : Nat := cost n + 8

/-- **The program runs** with the bill `B`, paid with the fuel of the program, at the decoder at
a knowledge `G` that is consistent for the calls, reads the cells and holds the calls of their
tasks: it returns `()` with the bill. -/
theorem main_lwp_bill_of (G : Call → PROP) (hG : (tasks dec).Consistent s ∅ G)
    (hdecG : ∀ l, (dec G).dec (lab l) = cell G l) (hknow : ∀ c, handle lab N c ⊢ G c) (k : Int)
    (i : ThreadId) (B : OblIds) :
    letI := dec G
    threadExpr (PROP := PROP) i [] (main k) ∗ thCarriers i B ∗
        Obl.fuels B ((mainCost k : Nat) : Measure) ⊢
      lWP (main k) @ s; i; ⊤ {{ v, ⌜v = .lit .unit⌝ ∗ threadExpr i [] (.val v) ∗
        thCarriers i B }} := by
  letI := dec G
  iintro ⟨HT, HB, HF⟩
  icases Obl.fuels_add_nat 5 (cost k + 3) _ B (by unfold mainCost; omega) $$ HF with ⟨HF, HR⟩
  ihave HR := Obl.fuels_add_nat 1 (cost k + 2) _ B (by omega) $$ HR
  unfold main
  lwp_expr_simp
  lwp_bind hl(ref(#()))
  icases HR with ⟨H1, HR⟩
  iapply lwp_alloc (C := _ ++ []) (G := B) (R := ∅) $$ [HT HB H1]
  · iframe HT
    iapply stepPre_nil $$ HB H1
  iintro %l ⟨HT, ⟨HB, -⟩, Hl, -⟩
  ihave HR := Obl.fuels_add_nat 1 (cost k + 1) _ B (by omega) $$ HR
  ihave HT := (threadExpr_fill i [] _ _).mpr $$ HT
  lwp_expr_simp
  lwp_step HT HB HF
  lwp_pures
  lwp_bind hl(#(.loc l) ←
    v(rec f n := if n ≤ #0 then #() else (xchg(#(.loc l), f)) (n - #1)))
  icases HR with ⟨H1, HR⟩
  iapply lwp_store (C := _ ++ []) (G := B) (R := ∅) $$ [HT HB Hl H1]
  · iframe HT Hl
    iapply stepPre_nil $$ HB H1
  iintro ⟨HT, ⟨HB, -⟩, Hl⟩
  ihave HR := Obl.fuels_add_nat 1 (cost k) _ B (by omega) $$ HR
  ihave HT := (threadExpr_fill i [] _ _).mpr $$ HT
  lwp_expr_simp
  lwp_pures
  haveI : Stored (cell G l) (lab l) := ⟨hdecG l⟩
  iapply fupd_lwp
  imod Mask.inv_alloc_open N ⊤ (cell G l) CoPset.subseteq_top
    with ⟨#Hinv, Hclose⟩
  imod Hclose $$ [Hl] with -
  · unfold cell
    iexists _
    iframe Hl
    imodintro
    iintro %n %C %B
    iapply hknow
    unfold handle
    iexists l
    isplitr
    · ipureintro
      rfl
    · iapply (show Mask.inv N (cell G l) ⊢ Mask.invL N (lab l) from .rfl)
      unfold cell
      iexact Hinv
  imodintro
  lwp_bind hl(!#(.loc l))
  ihave Hacc := Mask.inv_acc (P := cell G l) (N := N) (E := ⊤)
    CoPset.subseteq_top $$ Hinv
  ihave Hacc := fupd_mupd (Expr := Exp) (State := State) _ _ _ $$ Hacc
  imod Hacc with ⟨Hc, Hclose⟩
  unfold cell
  icases Hc with ⟨%t, Hl, #Ht⟩
  icases HR with ⟨H1, HC⟩
  iapply lwp_load (C := _ ++ []) (G := B) (R := ∅) $$ [HT HB Hl H1]
  · iframe HT Hl
    iapply stepPre_nil $$ HB H1
  iintro ⟨HT, ⟨HB, -⟩, Hl⟩
  imod Hclose $$ [Hl] with -
  · iexists t
    iframe Hl
    iexact Ht
  imodintro
  ihave HT := (threadExpr_fill i [] _ _).mpr $$ HT
  lwp_expr_simp
  iapply (BIBase.BiEntails.of_eq lwpI_empty).1
  iapply hG.client ⟨t, k, [], B⟩ i
  isplitl []
  · iapply Ht
  dsimp only
  iframe

/-- **The program runs** at the decoder at a knowledge `G` that is consistent for the calls,
reads the cells and holds the calls of their tasks: it returns `()`. -/
theorem main_lwp_of (G : Call → PROP) (hG : (tasks dec).Consistent s ∅ G)
    (hdecG : ∀ l, (dec G).dec (lab l) = cell G l) (hknow : ∀ c, handle lab N c ⊢ G c) (k : Int)
    (i : ThreadId) :
    letI := dec G
    threadExpr (PROP := PROP) i [] (main k) ∗ thCarriers i ∅ ⊢
      lWP (main k) @ s; i; ⊤ {{ v, ⌜v = .lit .unit⌝ ∗ threadExpr i [] (.val v) ∗
        thCarriers i ∅ }} := by
  letI := dec G
  iintro ⟨HT, HB⟩
  iapply main_lwp_bill_of dec lab N G hG hdecG hknow k i ∅
  iframe
  iapply Obl.fuels_empty

include hdec N in
/-- **The program runs** at the decoder at what is known: it returns `()`. -/
theorem main_lwp (k : Int) (i : ThreadId) :
    letI := dec ((tasks dec).known s ∅)
    threadExpr (PROP := PROP) i [] (main k) ∗ thCarriers i ∅ ⊢
      lWP (main k) @ s; i; ⊤ {{ v, ⌜v = .lit .unit⌝ ∗ threadExpr i [] (.val v) ∗
        thCarriers i ∅ }} :=
  main_lwp_of dec lab N _ lwp.Claims.known_consistent (hdec _) (task_known dec lab hdec N) k i

/-! ## Termination -/

/-- The thread `i` has returned `()`. -/
abbrev exitedUnit (i : ThreadId) : TrProp (EventCfg Exp State Empty) :=
  TrProp.state (ThreadExprSat i [] (.val (.lit .unit)))

/-- The thread `i` returns `()`: it eventually has returned `()`. -/
def returnsUnit (i : ThreadId) : TrProp (EventCfg Exp State Empty) := ◇ₜ exitedUnit i

/-- The namespace of the commitment to return. -/
def returnN : Namespace := nroot.@"return"

/-- The content of the commitment of the thread `i` on the obligation `o`: `True` until `o` is
discharged, then the record of the return of `i`, at the least level. -/
abbrev returnContent (i : ThreadId) (o : OblId) : PROP :=
  Obl.content o iprop(True) (untilDischarged (Level.zero : Lv) o (exitedUnit i))

/-- The commitment of the thread `i` to return `()` on the obligation `o`, its content stored
under the label `c`: `True` until the thread has returned `()`, at the least level. -/
abbrev returnRes [DecGS PROP K] (i : ThreadId) (o : OblId) {c : K}
    [Stored (returnContent (PROP := PROP) (Lv := Lv) i o) c] : PROP :=
  untilIGuar (Level.zero : Lv) returnN o 1 iprop(True) (threadExpr i [] (.val (.lit .unit)))
    ⌜True⌝ₜ (exitedUnit i)

/-- **The commitment guarantees the return**, at every level above the least. -/
theorem guarAt_returnRes [DecGS PROP K] (i : ThreadId) (o : OblId) {c : K}
    [Stored (returnContent (PROP := PROP) (Lv := Lv) i o) c] {t : Lv} (ht : Level.zero < t) :
    ⊢ returnRes (PROP := PROP) (Lv := Lv) i o ⊨ₜ[t] returnsUnit i :=
  (guarAt_untilIGuar ht).trans (guarAt_weaken fun _ h => h)

/-- **The program terminates** at the decoder at a knowledge `G` that is consistent for the
calls, reads the cells, holds the calls of their tasks and reads the label `retLab o` as the
content of the commitment on `o`: from the pieces of the thread `i`, an obligation `o` of `i`
gets the commitment of `i` to return `()`, and from it the program returns `()` and
terminates. -/
theorem main_live_of (G : Call → PROP) (hG : (tasks dec).Consistent s ∅ G)
    (hdecG : ∀ l, (dec G).dec (lab l) = cell G l) (hknow : ∀ c, handle lab N c ⊢ G c) (k : Int)
    (i : ThreadId) (retLab : OblId → K)
    (hret : ∀ o, Stored (D := dec G) (returnContent (PROP := PROP) (Lv := Lv) i o) (retLab o)) :
    letI := dec G
    threadExpr (PROP := PROP) i [] (main k) ⊢ thActive i -∗ thKids i ∅ -∗ thCarriers i ∅ -∗
      |={⊤}=>m ∃ o, returnRes i o ∗ (returnRes i o -∗ |={⊤}=>m
        lWP (main k) @ s; i; ⊤ {{ lwp.liftTerm i fun _ v => iprop(⌜v = .lit .unit⌝) }}) := by
  letI := dec G
  iintro HT HA HK HB
  imod untilIGuar_alloc (E := ⊤) (.thread i) ∅ ∅ 0 ((mainCost k : Nat) : Measure) $$ [] HK HB
    with ⟨%o, -, HK, HB, Ho, Fo, -, Ao⟩
  · iapply Par.le_thread
  imod Ao $$ %⊤ %returnN %(Level.zero : Lv) %iprop(True) %(threadExpr i [] (.val (.lit .unit)))
    %⌜True⌝ₜ %(exitedUnit i) %(retLab o) %(hret o) [] [] [] with U
  · ipureintro
    exact guarAt_stateFact _ _
  · iapply guarAt_true
  · ipureintro
    trivial
  imodintro
  iexists o
  iframe U
  iintro U
  imodintro
  iapply lwp_strong_mono_mupd (Std.IsPreorder.le_refl _) Std.LawfulSet.subset_refl $$ [HT HB Fo]
  · iapply main_lwp_bill_of dec lab N G hG hdecG hknow k i
    iframe HT HB
    iapply Obl.fuels_insert ∅ o 0 _ $$ Fo
    iapply Obl.fuels_empty
  iintro %v ⟨%hv, HT, -⟩
  subst hv
  imod untilIGuar_discharge_mupd (.thread i) _ (fun _ _ => CoPset.mem_full)
    Std.ExtTreeSet.mem_insert_self $$ HK Ho U HT with ⟨-, -, HK, -⟩
  imod Th.terminate ⊤ i $$ HA [HK] with #Hd
  · iapply Par.kids_congr _ $$ HK
    intro z
    simp
  imodintro
  unfold lwp.liftTerm
  iframe Hd
  ipureintro
  rfl

include hdec N in
/-- **The program terminates** at the decoder at what is known, which reads the label `retLab o`
as the content of the commitment on `o`. -/
theorem main_live (k : Int) (i : ThreadId) (retLab : OblId → K)
    (hret : ∀ o, Stored (D := dec ((tasks dec).known s ∅))
      (returnContent (PROP := PROP) (Lv := Lv) i o) (retLab o)) :
    letI := dec ((tasks dec).known s ∅)
    threadExpr (PROP := PROP) i [] (main k) ⊢ thActive i -∗ thKids i ∅ -∗ thCarriers i ∅ -∗
      |={⊤}=>m ∃ o, returnRes i o ∗ (returnRes i o -∗ |={⊤}=>m
        lWP (main k) @ s; i; ⊤ {{ lwp.liftTerm i fun _ v => iprop(⌜v = .lit .unit⌝) }}) :=
  main_live_of dec lab N _ lwp.Claims.known_consistent (hdec _) (task_known dec lab hdec N) k i
    retLab hret

end LantanaTest.Foundations.Callback
