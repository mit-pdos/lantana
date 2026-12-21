/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Sig.Standard
public import Lantana.HeapLang.Sig.Rules
public import Lantana.HeapLang.Sig.Invariants
public import Lantana.HeapLang.Sig.Claims
public import Lantana.HeapLang.Tactics
public import Lantana.ProofMode.CodeBinders
public import NoStepIndex.ProofMode.Codes

/-! # Tests of the claims of a signature

At a variable signature, closed at `heapSig`. Every step is paid by the bill of the thread, and a
heap step is its law (`glwp_load`, `glwp_store`, `glwp_xchg`, `glwp_alloc`) applied after
`lwp_bind`.

* A stored function: the triples of the calls of `incr` at every context are known from its
  β-step (`Sig.known_intro_pure_step_triple`), stored in an invariant with the location that holds
  the function, loaded and called by a client through `Sig.known_lwp_triple`.
* The callback that stores itself (the HeapLang form of
  `LantanaTest/ProgramLogic/Formula/Callback.lean`): the calls of the task of a cell are known
  from the cell's invariant by coinduction over every argument and bill
  (`Sig.known_cofix_map_pure_step_triple`), and the program that allocates the cell, stores the
  task in it and calls it returns.
* A loop known by coinduction at one claim (`Sig.known_cofix_pure_step_triple`), paid from the
  empty bill.
* The consequence, and what is known taken as an assumption at a generated knowledge.
* The hand-off's stored task: its claim, the code of a task, its meaning, and its invariant. -/

@[expose] public noncomputable section

namespace LantanaTest.HeapLang.Sig.Claims
open Iris Iris.BI Iris.ProofMode ORA NoStepIndex NoStepIndex.Formula
open Lantana Lantana.Model Lantana.HeapLang Lantana.HeapLangNotation
open Iris.ProgramLogic.ToVal (ofVal)

section Variable
variable {S : Sig}

/-! ## A stored function -/

/-- The function that adds one. -/
abbrev incr : Val := hl_val(λ x, x + #1)

/-- The precondition of a call of `incr` by the thread `i` of the bill `D`: two units of the
bill's fuel, for the β-step and the addition. -/
abbrev incrPre (D : OblIds) (i : ThreadId) : S.Code := code(thCarriers i D ∗ Obl.fuels D 2)

/-- The postcondition of a call at `n`: `n + 1`, and the bill back. -/
abbrev incrPost (n : Int) (D : OblIds) (i : ThreadId) (v : Val) : S.Code :=
  code(⌜v = hl_val(#(n + 1 : Int))⌝ ∗ thCarriers i D)

/-- The calls of `incr` are known at every context, from its β-step. -/
theorem incr_known (n : Int) (D : OblIds) :
    ⊢ S.knownTriple S.known ⊤ hl(v(&incr) #n) (incrPre D) (incrPost n D) := by
  refine Sig.known_intro_pure_step_triple fun G _ C i {r g} => ?_
  iintro %Φ ⟨-, HD, HF⟩ HΦ
  icases Obl.fuels_add_nat D (m₁ := 1) (m₂ := 1) rfl $$ HF with ⟨HF, HF'⟩
  iexists D, ∅
  isplitl [HD HF]
  · iapply stepPre_nil $$ HD HF
  iintro ⟨HT, HD, -⟩
  lwp_expr_simp
  lwp_pure
  iapply glwp_value
  iapply HΦ
  iframe HT HD
  ipureintro
  rfl

/-- The specification of a function `f` that adds one: the triples of its calls at every argument
and bill, each at every context. -/
abbrev incrSpec (f : Val) : S.Code :=
  code(∀ n : Int, ∀ D : OblIds, S.knownTripleCode ⊤ hl(v(&f) #n) (incrPre D) (incrPost n D))

/-- The namespace of the function's cell. -/
abbrev fnN : Namespace := nroot.@"fn"

/-- The cell `l` holds a function that adds one. -/
abbrev fnCell (l : Loc) : S.Code := code(∃ f : Val, l ↦ f ∗ □ incrSpec f)

/-- The cell's invariant is allocated with `incr` in it. -/
theorem fnCell_alloc (l : Loc) : l ↦ incr ⊢ S.fupd ⊤ ⊤ (S.inv fnN (fnCell l)) := by
  iintro Hl
  iapply Sig.inv_alloc fnN (fnCell l)
  iexists incr
  iframe Hl
  imodintro
  iintro %n %D
  iapply incr_known n D

/-- The client: it calls the function that the cell `l` holds at `n`. -/
abbrev client (l : Loc) (n : Int) : Exp := hl((!#l) #n)

/-- The client returns `n + 1`, at every generated knowledge: it opens the invariant around the
load (the law `glwp_load`), keeps the specification of the function it loaded, and calls it by
`Sig.known_lwp_triple`. Three units of the bill's fuel: the load and the two of the call. -/
theorem client_spec (G : S.Know) [S.Generated G] (i : ThreadId) (C : List ECtxItem) (D : OblIds)
    (l : Loc) (n : Int) :
    S.inv fnN (fnCell l) ∗ threadExpr i C (client l n) ∗ thCarriers i D ∗ Obl.fuels D 3 ⊢
      S.lwpAt G i ⊤ (client l n) fun v =>
        iprop(⌜v = hl_val(#(n + 1 : Int))⌝ ∗ threadExpr i C (ofVal v) ∗ thCarriers i D) := by
  iintro ⟨#Hinv, HT, HD, HF⟩
  icases Obl.fuels_add_nat D (m₁ := 1) (m₂ := 2) rfl $$ HF with ⟨HF, HF'⟩
  lwp_bind hl(!#l)
  iinv Hinv with ⟨%f, Hl, #Hf⟩ Hclose
  ihave Hpre := stepPre_nil i D $$ HD HF
  iapply glwp_load l (.own 1) f $$ [HT Hpre Hl]
  · iframe HT Hpre Hl
  iintro ⟨HT, ⟨HD, -⟩, Hl⟩
  imod Hclose $$ [Hl]
  · iexists f
    iframe Hl Hf
  imodintro
  lwp_expr_simp
  iapply Sig.known_lwp_triple (E := ⊤) (p := incrPre D) (q := incrPost n D) $$ [HT HD HF']
  · iframe HT HD HF'
    iapply Hf
  iintro %v ⟨HT, %hv, HD⟩
  iframe HT HD
  ipureintro
  exact hv

/-- From the cell holding `incr`, the client returns `n + 1` at what is known. -/
theorem client_alloc (i : ThreadId) (C : List ECtxItem) (D : OblIds) (l : Loc) (n : Int) :
    l ↦ incr ∗ threadExpr i C (client l n) ∗ thCarriers i D ∗ Obl.fuels D 3 ⊢
      S.lwp i ⊤ (client l n) fun v =>
        iprop(⌜v = hl_val(#(n + 1 : Int))⌝ ∗ threadExpr i C (ofVal v) ∗ thCarriers i D) := by
  iintro ⟨Hl, H⟩
  iapply Sig.fupd_glwp
  imod fnCell_alloc l $$ Hl with #Hinv
  imodintro
  iapply client_spec S.known i C D l n $$ [Hinv H]
  iframe Hinv H

/-! ## The callback that stores itself -/

/-- The task of the cell `l`: at `n > 0` it puts itself in the cell and calls what the cell held
at `n - 1`. Reducible, so that instance search finds its β-step. -/
abbrev task (l : Loc) : Val :=
  hl_val(rec f n := if n ≤ #0 then #() else (xchg(#l, f)) (n - #1))

/-- The fuel of a call at `n`: five steps for each level of the recursion, three for the last. -/
def cost (n : Int) : Nat := 5 * n.toNat + 3

/-- The precondition of a call at `n` by the thread `i` of the bill `D`: the fuel of `n`. -/
abbrev taskPre (n : Int) (D : OblIds) (i : ThreadId) : S.Code :=
  code(thCarriers i D ∗ Obl.fuels D (cost n : Measure))

/-- The postcondition of a call: `()`, and the bill back. -/
abbrev taskPost (D : OblIds) (i : ThreadId) (v : Val) : S.Code :=
  code(⌜v = hl_val(#())⌝ ∗ thCarriers i D)

/-- The calls of `t` at every argument and bill, each at every context. -/
abbrev callsOf (t : Val) : S.Code :=
  code(∀ n : Int, ∀ D : OblIds, S.knownTripleCode ⊤ hl(v(&t) #n) (taskPre n D) (taskPost D))

/-- The namespace of the task's cell. -/
abbrev taskN : Namespace := nroot.@"task"

/-- The cell `l` holds a task each call of which is known. -/
abbrev taskCell (l : Loc) : S.Code := code(∃ t : Val, l ↦ t ∗ □ callsOf t)

/-- The calls of the task of the cell `l` are known from the cell's invariant, by coinduction over
every argument and bill at once: after the β-step, paid from the bill, the task at `n ≤ 0` returns,
and at `n > 0` it opens the cell, puts itself back in it, closes it with its own calls by the
hypothesis of the coinduction, and calls what it took at `n - 1`. -/
theorem task_known (l : Loc) (n : Int) (D : OblIds) :
    S.inv taskN (taskCell l) ⊢
      S.knownTriple S.known ⊤ hl(v(&(task l)) #n) (taskPre n D) (taskPost D) := by
  refine Sig.known_cofix_map_pure_step_triple (R := fun _ => S.inv taskN (taskCell l))
    (E := fun _ => ⊤) (e := fun j : Int × OblIds => hl(v(&(task l)) #(j.1)))
    (p := fun j => taskPre j.1 j.2) (q := fun j => taskPost j.2)
    (fun G _ hself j C i {r g} => ?_) (fun _ => purePrimStep_of_pureExecCtx trivial) (n, D)
  obtain ⟨n, D⟩ := j
  dsimp only
  iintro %Φ ⟨#Hinv, HD, HF⟩ HΦ
  by_cases hn : n ≤ 0
  · icases Obl.fuels_add_nat D (m₁ := 1) (m₂ := 2) (by unfold cost; omega) $$ HF with ⟨HF1, HF⟩
    iexists D, ∅
    isplitl [HD HF1]
    · iapply stepPre_nil $$ HD HF1
    iintro ⟨HT, HD, -⟩
    lwp_expr_simp
    lwp_pure
    rw [decide_eq_true hn]
    lwp_pure
    iapply glwp_value
    iapply HΦ
    iframe HT HD
    ipureintro
    rfl
  icases Obl.fuels_add_nat D (m₁ := 1) (m₂ := 4 + cost (n - 1)) (by unfold cost; omega) $$ HF
    with ⟨HF1, HF⟩
  iexists D, ∅
  isplitl [HD HF1]
  · iapply stepPre_nil $$ HD HF1
  iintro ⟨HT, HD, -⟩
  icases Obl.fuels_add_nat D (m₁ := 3) (m₂ := 1 + cost (n - 1)) (by omega) $$ HF with ⟨HF, HF'⟩
  lwp_expr_simp
  lwp_pure HT HD HF
  rw [decide_eq_false hn]
  lwp_pure HT HD HF
  lwp_pure HT HD HF
  icases Obl.fuels_add_nat D (m₁ := 1) (m₂ := cost (n - 1)) (by omega) $$ HF' with ⟨HF, HF'⟩
  lwp_bind hl(xchg(#l, v(&(task l))))
  iinv Hinv with ⟨%t, Hl, #Ht⟩ Hclose
  ihave Hpre := stepPre_nil i D $$ HD HF
  iapply glwp_xchg l t (task l) $$ [HT Hpre Hl]
  · iframe HT Hpre Hl
  iintro ⟨HT, ⟨HD, -⟩, Hl⟩
  imod Hclose $$ [Hl]
  · iexists task l
    iframe Hl
    imodintro
    iintro %n' %D'
    iapply hself (n', D') $$ Hinv
  imodintro
  lwp_expr_simp
  iapply Sig.known_lwp_triple (E := ⊤) (p := taskPre (n - 1) D) (q := taskPost D) $$ [HT HD HF']
  · iframe HT HD HF'
    iapply Ht
  iexact HΦ

/-- The program: it allocates a cell, puts the task of the cell in it and calls what the cell holds
at `k`. -/
def main (k : Int) : Exp :=
  hl(let c := ref(#()); c ← (rec f n := if n ≤ #0 then #() else (xchg(c, f)) (n - #1));
    (!c) #k)

/-- The fuel of the program at `k`: the call, and the program's own eight steps. -/
def mainCost (k : Int) : Nat := cost k + 8

/-- The program returns `()` at what is known, paid by the bill `D`: the cell's invariant is
allocated once the cell holds the task, closed by the task's calls (`task_known`). -/
theorem main_spec (k : Int) (i : ThreadId) (C : List ECtxItem) (D : OblIds) :
    threadExpr i C (main k) ∗ thCarriers i D ∗ Obl.fuels D (mainCost k : Measure) ⊢
      S.lwp i ⊤ (main k) fun v =>
        iprop(⌜v = hl_val(#())⌝ ∗ threadExpr i C (ofVal v) ∗ thCarriers i D) := by
  iintro ⟨HT, HD, HF⟩
  icases Obl.fuels_add_nat D (m₁ := 7) (m₂ := 1 + cost k) (by unfold mainCost; omega) $$ HF
    with ⟨HF, HFc⟩
  icases Obl.fuels_add_nat D (m₁ := 1) (m₂ := 6) rfl $$ HF with ⟨H1, HF⟩
  unfold main
  lwp_bind hl(ref(#()))
  ihave Hpre := stepPre_nil i D $$ HD H1
  iapply glwp_alloc hl_val(#()) $$ [HT Hpre]
  · iframe HT Hpre
  iintro %l ⟨HT, ⟨HD, -⟩, Hl⟩
  lwp_expr_simp
  lwp_pure HT HD HF
  lwp_pure HT HD HF
  lwp_pure HT HD HF
  icases Obl.fuels_add_nat D (m₁ := 1) (m₂ := 2) rfl $$ HF with ⟨H1, HF⟩
  lwp_bind hl(#l ← v(&(task l)))
  ihave Hpre := stepPre_nil i D $$ HD H1
  iapply glwp_store l hl_val(#()) (task l) $$ [HT Hpre Hl]
  · iframe HT Hpre Hl
  iintro ⟨HT, ⟨HD, -⟩, Hl⟩
  lwp_expr_simp
  iapply Sig.fupd_glwp
  imod Sig.inv_alloc_self taskN (taskCell l) $$ [Hl] with #Hinv
  · iintro #Hinv
    iexists task l
    iframe Hl
    imodintro
    iintro %n %D'
    iapply task_known l n D' $$ Hinv
  imodintro
  lwp_pure HT HD HF
  lwp_pure HT HD HF
  icases Obl.fuels_add_nat D (m₁ := 1) (m₂ := cost k) (by omega) $$ HFc with ⟨H1, HFc⟩
  lwp_bind hl(!#l)
  iinv Hinv with ⟨%t, Hl, #Ht⟩ Hclose
  ihave Hpre := stepPre_nil i D $$ HD H1
  iapply glwp_load l (.own 1) t $$ [HT Hpre Hl]
  · iframe HT Hpre Hl
  iintro ⟨HT, ⟨HD, -⟩, Hl⟩
  imod Hclose $$ [Hl]
  · iexists t
    iframe Hl Ht
  imodintro
  lwp_expr_simp
  iapply Sig.known_lwp_triple (E := ⊤) (p := taskPre k D) (q := taskPost D) $$ [HT HD HFc]
  · iframe HT HD HFc
    iapply Ht
  iintro %v ⟨HT, %hv, HD⟩
  iframe HT HD
  ipureintro
  exact hv

/-! ## A loop, by coinduction at one claim -/

/-- The function that calls itself for ever. -/
abbrev loop : Val := hl_val(rec f x := f x)

/-- A call of `loop` by a thread of the empty bill, whose fuel is free. -/
abbrev loopPre (i : ThreadId) : S.Code := code(thCarriers i ∅)

/-- No call of `loop` returns. -/
abbrev loopPost (_ : ThreadId) (_ : Val) : S.Code := code(False)

/-- The calls of `loop` are known by coinduction at the one claim: after the β-step, paid from the
empty bill, the reduct is the call itself, run by the hypothesis of the coinduction. -/
theorem loop_known : ⊢ S.knownTriple S.known ⊤ hl(v(&loop) #()) loopPre loopPost := by
  refine Sig.known_cofix_pure_step_triple fun G _ hself C i {r g} => ?_
  iintro %Φ ⟨-, HD⟩ HΦ
  iexists ∅, ∅
  isplitl [HD]
  · iapply stepPre_nil $$ HD
    iapply Obl.fuels_empty
  iintro ⟨HT, HD, -⟩
  lwp_expr_simp
  iapply Sig.known_lwp_triple (E := ⊤) (p := loopPre) (q := loopPost) $$ [HT HD]
  · iframe HT HD
    iapply hself
  iexact HΦ

/-! ## Consequence and what is known -/

/-- The calls of `incr`, with the value forgotten. -/
example (n : Int) (D : OblIds) :
    S.knownTriple S.known ⊤ hl(v(&incr) #n) (incrPre D) (incrPost n D) ⊢
      S.knownTriple S.known ⊤ hl(v(&incr) #n) (incrPre D) fun i _ => code(thCarriers i D) := by
  refine emp_sep.2.trans (wand_elim (Sig.known_consequence_triple fun G _ i => ?_))
  iintro ⟨-, HP⟩
  imodintro
  iframe HP
  iintro %v ⟨-, HD⟩
  imodintro
  iexact HD

/-- What is known holds at every generated knowledge, as an assumption. -/
example (G : S.Know) [S.Generated G] (n : Int) (D : OblIds) :
    S.knownTriple S.known ⊤ hl(v(&incr) #n) (incrPre D) (incrPost n D) ⊢
      S.knownTriple G ⊤ hl(v(&incr) #n) (incrPre D) (incrPost n D) := by
  iintro H
  iexact H

/-! ## The hand-off's stored task -/

/-- The precondition of a run of the task that discharges `K` with `μ` units of fuel at `ℓt`, from
the parent `p` of `K` with the children `K'`, by the thread `i` of the bill `B`. -/
abbrev runPre (ℓt : Layer) (μ : Measure) (K B : OblIds) (p : Parent) (K' : OblIds)
    (i : ThreadId) : S.Code :=
  code(thKids i B ∗ thCarriers i B ∗ ([∗set] g ∈ B, Obl.fuel g ℓt μ) ∗ Par.kids p K' ∗
    ⌜K ⊆ K'⌝)

/-- The postcondition of the run: the bill back, and `K` discharged from the children of `p`. -/
abbrev runPost (K B : OblIds) (p : Parent) (K' : OblIds) (i : ThreadId) (_ : Val) : S.Code :=
  code(thKids i B ∗ thCarriers i B ∗ Par.kids p (K' \ K))

/-- The claim of a run of the task `f a` at the context `C`. -/
abbrev taskClaim (C : List ECtxItem) (ℓt : Layer) (μ : Measure) (f a : Val) (K B : OblIds)
    (p : Parent) (K' : OblIds) : S.Claim :=
  S.tripleClaim C ⊤ hl(v(&f) v(&a)) (runPre ℓt μ K B p K') (runPost K B p K')

/-- A task below the layer `ℓ`, as the code of its known claims at every context. -/
abbrev isTask (ℓ : Layer) (f a : Val) (K : OblIds) : S.Code :=
  code(∃ ℓt : Layer, ⌜ℓt < ℓ⌝ ∗ ∃ μ : Measure, ∀ B : OblIds, ∀ p : Parent, ∀ K' : OblIds,
    S.knownTripleCode ⊤ hl(v(&f) v(&a)) (runPre ℓt μ K B p K') (runPost K B p K'))

/-- The precondition has a code: it reads the same at every knowledge. -/
example (ℓt : Layer) (μ : Measure) (K B : OblIds) (p : Parent) (K' : OblIds) (i : ThreadId) :
    HasCode S.level iprop(thKids i B ∗ thCarriers i B ∗ ([∗set] g ∈ B, Obl.fuel g ℓt μ) ∗
      Par.kids p K' ∗ ⌜K ⊆ K'⌝) :=
  inferInstance

/-- The task means its known claims at every context, at every knowledge. -/
example (ℓ : Layer) (f a : Val) (K : OblIds) :
    (isTask ℓ f a K : S.Code).Means fun G => iprop(∃ ℓt : Layer, ⌜ℓt < ℓ⌝ ∗ ∃ μ : Measure,
      ∀ (B : OblIds) (p : Parent) (K' : OblIds),
        ∀ C : List ECtxItem, G (taskClaim C ℓt μ f a K B p K')) :=
  inferInstance

/-- A task is stored in an invariant from its claims, known at every context. -/
example (N : Namespace) (ℓ ℓt : Layer) (hℓ : ℓt < ℓ) (μ : Measure) (f a : Val) (K : OblIds) :
    (∀ (B : OblIds) (p : Parent) (K' : OblIds),
        S.knownTriple S.known ⊤ hl(v(&f) v(&a)) (runPre ℓt μ K B p K') (runPost K B p K')) ⊢
      S.fupd ⊤ ⊤ (S.inv N (isTask ℓ f a K)) := by
  iintro H
  iapply Sig.inv_alloc N (isTask ℓ f a K)
  iexists ℓt
  isplitr
  · ipureintro
    exact hℓ
  iexists μ
  iexact H

end Variable

/-! ## Closed -/

example (i : ThreadId) (C : List ECtxItem) (D : OblIds) (l : Loc) (n : Int) :
    l ↦ incr ∗ threadExpr i C (client l n) ∗ thCarriers i D ∗ Obl.fuels D 3 ⊢
      heapSig.lwp i ⊤ (client l n) fun v =>
        iprop(⌜v = hl_val(#(n + 1 : Int))⌝ ∗ threadExpr i C (ofVal v) ∗ thCarriers i D) :=
  client_alloc i C D l n

example (k : Int) (i : ThreadId) (C : List ECtxItem) (D : OblIds) :
    threadExpr i C (main k) ∗ thCarriers i D ∗ Obl.fuels D (mainCost k : Measure) ⊢
      heapSig.lwp i ⊤ (main k) fun v =>
        iprop(⌜v = hl_val(#())⌝ ∗ threadExpr i C (ofVal v) ∗ thCarriers i D) :=
  main_spec k i C D

example : ⊢ heapSig.knownTriple heapSig.known ⊤ hl(v(&loop) #()) loopPre loopPost := loop_known

end LantanaTest.HeapLang.Sig.Claims

end
