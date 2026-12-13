/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ProgramLogic.Knowledge.Claims
public import Lantana.HeapLang.ProofMode
public import Lantana.BaseLogic.Mask.Invariants
public import Lantana.Trace.TemporalFormula

/-! # A reentrant callback, by knowledge alone

A cell holds a task; the task of the cell `l` (`task`), at an argument `n > 0`, exchanges itself
for what the cell holds and runs it at `n - 1`, itself included. The program `main` allocates the
cell, puts its task in it and runs what the cell holds. The calls of tasks are claims (`tasks`,
over any model of the interface), paid with the fuel of their argument (`cost`). A cell is stored
under a label `lab ι l` that the decoder at a knowledge `G` reads as `cell ι G l`: the cell holds
a task each call of which `G` holds. The labels and the knowledge range over the instances `ι` of
the program logic (`Inst`), so that the decoder does not depend on the instances that adequacy
allocates later; a call is valid at its own instances, with the temporal interpretation at the
decoder at the knowledge (`valid`). The calls of the task of a cell are known from the handle of
the cell, by coinduction (`task_known`); what is known is consistent for the calls at the
instances of the context (`known_consistent`, by `lwp.Claims.consistent_known_of`), and the
program runs at the decoder at what is known (`main_lwp`). No rank is mentioned. -/

@[expose] public noncomputable section

namespace LantanaTest.Foundations.Callback

open Iris Iris.BI Iris.ProofMode Lantana Lantana.HeapLang NoStepIndex

/-- The task of the cell `l`: at an argument `n > 0` it puts itself in the cell and runs what the
cell held at `n - 1`. -/
def task (l : Loc) : Val :=
  hl_val(rec f n := if n ≤ #0 then #() else (xchg(#(.loc l), f)) (n - #1))

/-- The program: it allocates a cell, puts the task of the cell in it and runs what the cell
holds at `k`. -/
def main (k : Int) : Exp :=
  hl(let c := ref(#()); c ← (rec f n := if n ≤ #0 then #() else (xchg(c, f)) (n - #1));
    (!c) #(.int k))

/-- The instances of HeapLang's program logic: the obligation model and HeapLang's ghost
state. -/
structure Inst (Idx : Type) (Lv : Type _) (GS : GSig) where
  model : ModelGS Idx GS
  heap : HeapGS Lv GS

/-- A call of a task: the instances it runs at, the task, its argument, the evaluation context
of the call and the bill of the calling thread. -/
structure Call (Idx : Type) (Lv : Type _) (GS : GSig) where
  inst : Inst Idx Lv GS
  task : Val
  arg : Int
  ctx : List ECtxItem
  bill : OblIds

/-- The expression of a call. -/
abbrev Call.expr {Idx : Type} {Lv : Type _} {GS : GSig} (c : Call Idx Lv GS) : Exp :=
  .app (.val c.task) (.val (.lit (.int c.arg)))

/-- The fuel of a call at the argument `n`. -/
def cost (n : Int) : Nat := 5 * n.toNat + 3

variable {PROP : Type _} {GS : GSig} {Nm K : Type _} [LogicG PROP GS Nm K] {Lv : Type _}
  [Level Lv] {Idx : Type} [FairChoices Idx]

/-- The cell `l` at the instances `ι` and the knowledge `G`: it holds a task, each call of which
is held by `G`. -/
def cell (ι : Inst Idx Lv GS) (G : Call Idx Lv GS → PROP) (l : Loc) : PROP :=
  letI := ι.model
  letI := ι.heap
  iprop(∃ t : Val, l ↦ some t ∗ □ ∀ n C B, G ⟨ι, t, n, C, B⟩)

/-- The calls at the instances `ι`, at the decoder `dec`: a call runs at the full mask from the
token of its expression, the bill of the caller and the fuel of its argument, and returns `()`
with the token and the bill. -/
abbrev tasks (dec : (Call Idx Lv GS → PROP) → DecGS PROP K) (ι : Inst Idx Lv GS) :
    lwp.Claims Exp Val PROP K (Call Idx Lv GS) where
  dec := dec
  mask _ := ⊤
  expr c := c.expr
  pre _ c i :=
    letI := ι.model
    letI := ι.heap
    iprop(⌜c.inst = ι⌝ ∗ threadExpr i c.ctx c.expr ∗ thCarriers i c.bill ∗
      Obl.fuels c.bill ((cost c.arg : Nat) : Measure))
  post _ c i v :=
    letI := ι.model
    letI := ι.heap
    iprop(⌜v = .lit .unit⌝ ∗ threadExpr i c.ctx (.val v) ∗ thCarriers i c.bill)

/-- The validity of a call at its own instances, with the temporal interpretation at the
decoder at the knowledge. -/
def valid (dec : (Call Idx Lv GS → PROP) → DecGS PROP K) (s : Stuckness)
    (G : Call Idx Lv GS → PROP) (c : Call Idx Lv GS) : PROP :=
  letI := c.inst.model
  letI := c.inst.heap
  letI := dec G
  (tasks dec c.inst).valid s ∅ G c

variable (dec : (Call Idx Lv GS → PROP) → DecGS PROP K) (lab : Inst Idx Lv GS → Loc → K)
  (hdec : ∀ G ι l, (dec G).dec (lab ι l) = cell ι G l) (N : Namespace) {s : Stuckness}

/-- The handle of the cell of the task of a call. -/
def handle (c : Call Idx Lv GS) : PROP :=
  iprop(∃ l, ⌜c.task = task l⌝ ∗ Mask.invL N (lab c.inst l))

omit [FairChoices Idx] in
/-- **A call of the task of a cell is valid** at a knowledge whose decoder reads the cells and
that holds the calls of the tasks of cells: after its steps, the task opens the cell, exchanges
itself for what the cell holds, closes the cell and runs what it took under the licence. -/
theorem task_valid [FairChoices Idx] (G : Call Idx Lv GS → PROP)
    (hdecG : ∀ ι l, (dec G).dec (lab ι l) = cell ι G l) (hX : ∀ c, handle lab N c ⊢ G c)
    (c : Call Idx Lv GS) : handle lab N c ⊢ valid dec s G c := by
  obtain ⟨ι, t, n, C, B⟩ := c
  unfold valid lwp.Claims.valid handle
  letI := ι.model
  letI := ι.heap
  letI : DecGS PROP K := dec G
  iintro ⟨%l, %ht, #Hinv⟩ %i ⟨%-, HT, HB, HF⟩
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
  haveI : Stored (cell ι G l) (lab ι l) := ⟨hdecG ι l⟩
  ihave Hacc := (show Mask.invL N (lab ι l) ⊢ Mask.inv N (cell ι G l) from .rfl) $$ Hinv
  ihave Hacc := Mask.inv_acc (P := cell ι G l) (N := N) (E := ⊤) CoPset.subseteq_top $$ Hacc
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
  iapply (tasks dec ι).lwp_run (G := G) (c := ⟨ι, t, n - 1, C, B⟩) Std.LawfulSet.subset_refl
    $$ [HT HB HFc]
  · isplitl []
    · iapply Ht
    isplitr
    · ipureintro
      rfl
    iframe
    simp only [cost]
    iexact HFc
  · iintro %v Hv
    iexact Hv

/-- What is known about the calls, at every instance. -/
def known (s : Stuckness) : Call Idx Lv GS → PROP := NoStepIndex.known (valid dec s)

include hdec in
/-- **A call of the task of a cell is known** from the handle of the cell. -/
theorem task_known (c : Call Idx Lv GS) : handle lab N c ⊢ known dec s c :=
  NoStepIndex.known_coind (fun G _ hX c => task_valid dec lab N G (hdec G) hX c) c

section Here
variable [ModelGS Idx GS] [HeapGS Lv GS]

/-- The instances of the context. -/
abbrev here : Inst Idx Lv GS := ⟨inferInstance, inferInstance⟩

/-- At a knowledge, the validity of a call is its validity at the instances of the context, with
the temporal interpretation at the decoder at the knowledge: a call at other instances has a
false precondition there. -/
theorem valid_here (G : Call Idx Lv GS → PROP) (c : Call Idx Lv GS) :
    letI := dec G
    valid dec s G c ⊢ (tasks dec here).valid s ∅ G c := by
  letI := dec G
  obtain ⟨ι, t, n, C, B⟩ := c
  by_cases h : ι = here
  · subst h
    exact .rfl
  · refine lwp.Claims.valid_of_pre_false fun i => ?_
    iintro ⟨%h', -⟩
    exact absurd h' h

/-- **What is known is consistent** for the calls at the instances of the context, at the decoder
at what is known. -/
theorem known_consistent :
    letI := dec (known dec s)
    (tasks dec here).Consistent s ∅ (known dec s) :=
  letI := dec (known dec s)
  lwp.Claims.consistent_known_of fun c => valid_here dec _ c

omit [FairChoices Idx] in
/-- **The program runs** at the instances of the context and the decoder at a knowledge `G` that
is consistent for the calls there, reads the cells there and holds the calls of their tasks: it
returns `()`. -/
theorem main_lwp_of [FairChoices Idx] (G : Call Idx Lv GS → PROP)
    (hG : letI := dec G; (tasks dec here).Consistent s ∅ G)
    (hdecG : ∀ l, (dec G).dec (lab here l) = cell here G l)
    (hknow : ∀ c, handle lab N c ⊢ G c) (k : Int) (i : ThreadId) :
    letI := dec G
    threadExpr (PROP := PROP) i [] (main k) ∗ thCarriers i ∅ ⊢
      lWP (main k) @ s; i; ⊤ {{ v, ⌜v = .lit .unit⌝ ∗ threadExpr i [] (.val v) ∗
        thCarriers i ∅ }} := by
  letI := dec G
  iintro ⟨HT, HB⟩
  unfold main
  lwp_expr_simp
  lwp_bind hl(ref(#()))
  iapply lwp_alloc (C := _ ++ []) (G := ∅) (R := ∅) $$ [HT HB]
  · iframe HT
    iapply stepPre_nil $$ HB
    iapply Obl.fuels_empty
  iintro %l ⟨HT, ⟨HB, -⟩, Hl, -⟩
  ihave HT := (threadExpr_fill i [] _ _).mpr $$ HT
  lwp_expr_simp
  ihave HF := Obl.fuels_empty (PROP := PROP) ((20 : Nat) : Measure)
  lwp_step HT HB HF
  lwp_pures
  lwp_bind hl(#(.loc l) ←
    v(rec f n := if n ≤ #0 then #() else (xchg(#(.loc l), f)) (n - #1)))
  iapply lwp_store (C := _ ++ []) (G := ∅) (R := ∅) $$ [HT HB Hl]
  · iframe HT Hl
    iapply stepPre_nil $$ HB
    iapply Obl.fuels_empty
  iintro ⟨HT, ⟨HB, -⟩, Hl⟩
  ihave HT := (threadExpr_fill i [] _ _).mpr $$ HT
  lwp_expr_simp
  lwp_pures
  haveI : Stored (cell here G l) (lab here l) := ⟨hdecG l⟩
  iapply fupd_lwp
  imod Mask.inv_alloc_open N ⊤ (cell here G l) CoPset.subseteq_top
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
    · iapply (show Mask.inv N (cell here G l) ⊢ Mask.invL N (lab here l) from .rfl)
      unfold cell
      iexact Hinv
  imodintro
  lwp_bind hl(!#(.loc l))
  ihave Hacc := Mask.inv_acc (P := cell here G l) (N := N) (E := ⊤)
    CoPset.subseteq_top $$ Hinv
  ihave Hacc := fupd_mupd (Expr := Exp) (State := State) _ _ _ $$ Hacc
  imod Hacc with ⟨Hc, Hclose⟩
  unfold cell
  icases Hc with ⟨%t, Hl, #Ht⟩
  iapply lwp_load (C := _ ++ []) (G := ∅) (R := ∅) $$ [HT HB Hl]
  · iframe HT Hl
    iapply stepPre_nil $$ HB
    iapply Obl.fuels_empty
  iintro ⟨HT, ⟨HB, -⟩, Hl⟩
  imod Hclose $$ [Hl] with -
  · iexists t
    iframe Hl
    iexact Ht
  imodintro
  ihave HT := (threadExpr_fill i [] _ _).mpr $$ HT
  lwp_expr_simp
  iapply (BIBase.BiEntails.of_eq lwpI_empty).1
  iapply hG.client ⟨here, t, k, [], ∅⟩ i
  isplitl []
  · iapply Ht
  isplitr
  · ipureintro
    rfl
  iframe
  iapply Obl.fuels_empty

include hdec N in
/-- **The program runs** at the instances of the context and the decoder at what is known: it
returns `()`. -/
theorem main_lwp (k : Int) (i : ThreadId) :
    letI := dec (known dec s)
    threadExpr (PROP := PROP) i [] (main k) ∗ thCarriers i ∅ ⊢
      lWP (main k) @ s; i; ⊤ {{ v, ⌜v = .lit .unit⌝ ∗ threadExpr i [] (.val v) ∗
        thCarriers i ∅ }} :=
  main_lwp_of dec lab N _ (known_consistent dec) (hdec _ here) (task_known dec lab hdec N) k i

end Here

end LantanaTest.Foundations.Callback
