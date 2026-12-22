import CallStudy.ParkSwitch
import NoStepIndex.Model.Inv.Invariants

/-! # Parked proofs: a machine with data

xv6's `swtch`, `sched`, `yield` and `fork` in one small machine with one hart.

**The machine.** The memory maps an address to a word: a number, a *saved context* or a *run
queue*. A context is named by the address of its save area, so the memory contains the table of
saved contexts; the area holds the saved program point, which is data. `swtch a b k` saves `k` in
`a` and continues at the point saved in `b`; it is stuck when `b` holds no program point. The
scheduler `sched` takes the head `c` of the run queue, switches to `c`, puts `c` back when it is
switched to again, and repeats. `fork e k` allocates a context with the entry point `e` and
enqueues it; `create e k` allocates one without enqueueing it. `incr r n k` is stuck unless `r`
holds `n`; it writes `n + 1`.

**The layers.** Each layer is stated over an arbitrary type `K` of contracts.

1. `swtch_spec`: one specification of `swtch`, for all contexts, program points and contracts, and
   for an arbitrary entry of the caller. It asks nothing of `K`.
2. The *scheduling library*: the contracts `Sched`, the run queue under an invariant of rank zero
   that holds the tokens (`queueInv`), `yield_spec`, `fork_spec` and `sched_wp`. It chooses
   contracts itself, so it needs an `Embedding` of `Sched` into `K`.
3. A *client* with a contract of its own, `Peer`, for a direct switch that bypasses the scheduler
   (`transfer_spec`). Its type of contracts is `Sched ⊕ Peer`; the library is not changed.

**The program.** A worker owns a cell that no contract and no invariant mentions. It loops: it
increments the cell, which is stuck unless the cell holds what the worker wrote last; it switches
to its private helper and back; it forks a new worker; it yields to the scheduler. So every process
creates processes, for ever, and each is parked twice in every round, with its cell and with the
token of its helper captured in the parked proof. The helper has a private cell too.

`safe` is the closed theorem. `shared_cell` and `empty_context` are negative controls: two processes
that both believe they own one cell get stuck, and so does a switch to a context that holds
nothing. -/
noncomputable section
namespace NoStepIndex.CallStudy.ParkContext
open Iris BI Iris.ProofMode Iris.Std Iris.Std.LawfulSet ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Ordinals Park
open ParkSwitch (NatMap tokens tokens_empty)

/-! ## Two general rules that `Park.lean` does not have

Both hold for every language. -/

section General
variable {B : Type} [UCMRA B] {GF : Type 1 → Type 1} [∀ X, UCMRA (GF X)]
  {U : Type 1 → Type 1} [InvIn GF U]
variable {Expr State Obs Val : Type _} [Language Expr State Obs Val] [ProgramG B GF State Val]
variable {K : Type} {β : Bound Ordinal.{0}} {d : Label Ordinal.{0} B GF U → iProp B GF}
  {tk : Tokens B GF K} {interp : K → Conf B GF Expr Val → iProp B GF}
  {W X : Conf B GF Expr Val → iProp B GF} {E : NSet Name} {e : Expr} {Φ : Val → iProp B GF}

/-- A step that parks one entry chosen *after* the step. `parkPre_park` fixes the contract before
the step, which is too early for an allocation: the contract of a new context names its address. -/
theorem parkPre_park_after (h : toVal e = none) :
    iprop(∀ σ, stateInterp σ -∗ fupd β d E ∅
      iprop(⌜Reducible (e, σ)⌝ ∗ ∀ obs e₂ σ₂ efs, ⌜(e, σ) -<obs>-> (e₂, σ₂, efs)⌝ -∗
        fupd β d ∅ ∅ iprop(∃ φ, entry interp W φ ∗ ∀ n, tk.tok n φ -∗
          fupd β d ∅ E iprop(stateInterp σ₂ ∗ next tk interp W (E, e₂, Φ) ∗
            [∗list] ef ∈ efs, next tk interp W (⊤, ef, forkPost))))) ⊢
      parkPre β d tk interp W (E, e, Φ) := by
  rw [parkPre_of_toVal_none h]
  iintro H %σ Hσ
  imod H $$ Hσ with ⟨%hr, H⟩
  imodintro
  isplitr
  · ipureintro
    exact hr
  iintro %obs %e₂ %σ₂ %efs %s
  imod H $$ %obs %e₂ %σ₂ %efs %s with ⟨%φ, He, H⟩
  imodintro
  iexists [φ]
  isplitl [He]
  · iapply BigSepL.bigSepL_singleton.2
    iexact He
  iintro %ns Ht
  icases BigSepL2.bigSepL2_cons_inv_right $$ Ht with ⟨%n, %ns', %hns, Ht, -⟩
  iapply H $$ %n Ht

/-- `X` now, or any number of steps and handoffs that end in `X` or never end. In a coinduction it
stands for "`X` later", so that `X` has to describe the heads of the loops only. -/
def later (β : Bound Ordinal.{0}) (d : Label Ordinal.{0} B GF U → iProp B GF)
    (tk : Tokens B GF K) (interp : K → Conf B GF Expr Val → iProp B GF)
    (X : Conf B GF Expr Val → iProp B GF) : Conf B GF Expr Val → iProp B GF :=
  Lattice.gfp fun W x => iprop(X x ∨ parkStep β d tk interp W x)

theorem later_monotone : Lattice.Monotone
    (fun W (x : Conf B GF Expr Val) => iprop(X x ∨ parkStep β d tk interp W x)) :=
  fun _ _ h x => or_mono_right (parkStep_monotone h x)

theorem later_unfold (x : Conf B GF Expr Val) : later β d tk interp X x ⊣⊢
    X x ∨ parkStep β d tk interp (later β d tk interp X) x :=
  .of_eq (congrFun (Lattice.gfp_unfold later_monotone) x)

theorem later_now (x : Conf B GF Expr Val) : X x ⊢ later β d tk interp X x :=
  or_intro_l.trans (later_unfold x).2

theorem later_step (x : Conf B GF Expr Val) :
    parkPre β d tk interp (later β d tk interp X) x ⊢ later β d tk interp X x :=
  (or_intro_r.trans or_intro_r).trans (later_unfold x).2

/-- Coinduction over whole rounds of a loop: `X` makes one step, and then any number of steps
before it returns to `X`. An entry parked on the way may assume `X` as well. -/
theorem pkwp_coind_later (h : ∀ x, X x ⊢ parkPre β d tk interp (later β d tk interp X) x) :
    ∀ x, X x ⊢ pkwp β d tk interp x := by
  have fold : ∀ x, later β d tk interp X x ⊢ pkwp β d tk interp x :=
    Lattice.gfp_coind (F := parkStep β d tk interp) fun x =>
      (later_unfold x).1.trans (or_elim ((h x).trans or_intro_r) .rfl)
  exact fun x => (later_now x).trans (fold x)

/-- A finished proof serves in the place of `X` later. -/
theorem pkwp_later (x : Conf B GF Expr Val) :
    pkwp β d tk interp x ⊢ later β d tk interp X x :=
  Lattice.gfp_coind (F := fun W x => iprop(X x ∨ parkStep β d tk interp W x))
    (fun x => (pkwp_unfold x).1.trans or_intro_r) x

end General

/-! ## The machine -/

/-- The two loops of the program, with their registers. -/
inductive Loop where
  /-- The worker with context `c`, helper `h` and private cell `r`, which it left at `n`. -/
  | worker (c h r n : Nat)
  /-- The helper `h` of `c`, with the private cell `s`, which it left at `m`. -/
  | helper (c h s m : Nat)

/-- Program points: an instruction with its operands and its continuations. An instruction that
allocates passes the address to a continuation. -/
inductive Code where
  /-- Take the head `c` of the run queue and switch to it; wait when the queue is empty. -/
  | sched
  /-- Append `c` to the run queue. -/
  | push (c : Nat) (k : Code)
  /-- Save `k` in the context `a` and continue at the program point saved in the context `b`. -/
  | swtch (a b : Nat) (k : Code)
  /-- Allocate a context with the entry point `e` and enqueue it. -/
  | fork (e : Nat → Code) (k : Code)
  /-- Allocate a context with the entry point `e`; do not enqueue it. -/
  | create (e k : Nat → Code)
  /-- Allocate a cell that holds `n`. -/
  | alloc (n : Nat) (k : Nat → Code)
  /-- Increment the cell `r`; stuck unless it holds `n`. -/
  | incr (r n : Nat) (k : Code)
  /-- Jump to the head of a loop. -/
  | loop (l : Loop)
open Code Loop

/-- The contents of an address. -/
inductive Word where
  /-- A number. The save area of a context that holds nothing is a number. -/
  | num (n : Nat)
  /-- A saved context: its program point. -/
  | ctx (pc : Code)
  /-- A run queue: the contexts that wait. -/
  | queue (q : List Nat)

abbrev Mem : Type := NatMap Word

/-- The address of the run queue. -/
abbrev Q : Nat := 0
/-- The context of the scheduler. -/
abbrev S : Nat := 1

/-- The entry point of a process: allocate the two cells, create the helper, enter the loop. -/
def start (c : Nat) : Code :=
  alloc 0 fun r => alloc 0 fun s => create (fun h => loop (helper c h s 0)) fun h =>
    loop (worker c h r 0)

/-- The bodies of the loops. The worker increments its cell, switches to its helper, creates a
process, and yields. The helper increments its cell and switches back. -/
def body : Loop → Code
  | worker c h r n => incr r n <| swtch c h <| fork start <| swtch c S <| loop (worker c h r (n + 1))
  | helper c h s m => incr s m <| swtch h c <| loop (helper c h s (m + 1))

/-- The steps of the hart. Allocation chooses any free address. -/
inductive Step : Code → Mem → Code → Mem → Prop where
  | idle {σ : Mem} (h : PartialMap.get? σ Q = some (.queue [])) : Step sched σ sched σ
  | pick {σ : Mem} {c q} (h : PartialMap.get? σ Q = some (.queue (c :: q))) :
      Step sched σ (swtch S c (push c sched)) (PartialMap.insert σ Q (.queue q))
  | push {σ : Mem} {c k q} (h : PartialMap.get? σ Q = some (.queue q)) :
      Step (push c k) σ k (PartialMap.insert σ Q (.queue (q ++ [c])))
  | swtch {σ : Mem} {a b k pc} (h : PartialMap.get? σ b = some (.ctx pc)) :
      Step (swtch a b k) σ pc (PartialMap.insert σ a (.ctx k))
  | fork {σ : Mem} {e k q} (d : Nat) (h : PartialMap.get? σ Q = some (.queue q))
      (hd : PartialMap.get? σ d = none) :
      Step (fork e k) σ k
        (PartialMap.insert (PartialMap.insert σ d (.ctx (e d))) Q (.queue (q ++ [d])))
  | create {σ : Mem} {e k} (d : Nat) (hd : PartialMap.get? σ d = none) :
      Step (create e k) σ (k d) (PartialMap.insert σ d (.ctx (e d)))
  | alloc {σ : Mem} {n k} (r : Nat) (hr : PartialMap.get? σ r = none) :
      Step (alloc n k) σ (k r) (PartialMap.insert σ r (.num n))
  | incr {σ : Mem} {r n k} (h : PartialMap.get? σ r = some (.num n)) :
      Step (incr r n k) σ k (PartialMap.insert σ r (.num (n + 1)))
  | loop {σ : Mem} {l} : Step (loop l) σ (body l) σ

instance : Language Code Mem Unit Empty where
  primStep p obs q := obs = [] ∧ q.2.2 = [] ∧ Step p.1 p.2 q.1 q.2.1
  toVal _ := none
  ofVal w := nomatch w
  coe_of_toVal_eq_some := by intros; contradiction
  toVal_coe w := nomatch w
  val_stuck _ := rfl

theorem exists_free (σ : Mem) : ∃ d, PartialMap.get? σ d = none := by
  obtain ⟨d, hd⟩ := Iris.Std.List.fresh σ.keys
  refine ⟨d, ?_⟩
  change σ.get? d = none
  grind

/-! ## The logic of the machine, for every type of contracts -/

/-- Invariants with native labels: a proposition is stored at a rank at which it fits. -/
abbrev GF : Type 1 → Type 1 := Over NativeOnly RegF

abbrev bound : Bound Ordinal.{0} := .rank (Rank.succ Rank.zero)

section Library
variable {B : Type} [UCMRA B] [HeapIn Nat Word NatMap B]

abbrev D : Label Ordinal.{0} B GF NativeOnly → iProp B GF := dec nativeOnlyInterp
abbrev post : Empty → iProp B GF := fun w => nomatch w
/-- The configuration of the hart at the program point `pc`. -/
abbrev Config (B : Type) [UCMRA B] : Type _ := Conf B GF Code Empty
abbrev at_ (pc : Code) : Config B := (⊤, pc, post)

/-- The address `l` holds `w`, and nobody else knows about it. -/
abbrev cell (l : Nat) (w : Word) : iProp B GF := pointsTo l (.own 1) w

/-- The state interpretation is the authority of the memory alone. -/
instance : ProgramG B GF Mem Empty where
  stateInterp σ := heapInterp σ
  forkPost w := nomatch w

variable {K : Type} (tk : Tokens B GF K) (interp : K → Config B → iProp B GF)

abbrev pre (W : Config B → iProp B GF) : Config B → iProp B GF := parkPre bound D tk interp W
abbrev wp : Config B → iProp B GF := pkwp bound D tk interp

variable {tk interp} {W : Config B → iProp B GF}

/-- A step that parks nothing, in the terms of `Step`. -/
theorem step_rule {e : Code} :
    iprop(∀ σ : Mem, heapInterp σ -∗ fupd bound D ⊤ ∅ iprop(⌜∃ e₂ σ₂, Step e σ e₂ σ₂⌝ ∗
      ∀ e₂ σ₂, ⌜Step e σ e₂ σ₂⌝ -∗ fupd bound D ∅ ⊤ iprop(heapInterp σ₂ ∗ W (at_ e₂)))) ⊢
      pre tk interp W (at_ e) := by
  refine Entails.trans ?_ (parkPre_step rfl)
  iintro H %σ Hσ
  imod H $$ Hσ with ⟨%hr, H⟩
  imodintro
  isplitr
  · ipureintro
    obtain ⟨e₂, σ₂, h⟩ := hr
    exact ⟨[], e₂, σ₂, [], rfl, rfl, h⟩
  iintro %obs %e₂ %σ₂ %efs %s
  obtain ⟨-, hs, s⟩ := s
  simp only at hs s
  subst hs
  imod H $$ %e₂ %σ₂ %s with ⟨Hσ, H⟩
  imodintro
  iframe Hσ
  isplitl [H]
  · iapply next_here $$ H
  · iapply BigSepL.bigSepL_nil.2
    iempintro

/-- A step that parks one entry, chosen after the step. -/
theorem park_rule {e : Code} :
    iprop(∀ σ : Mem, heapInterp σ -∗ fupd bound D ⊤ ∅ iprop(⌜∃ e₂ σ₂, Step e σ e₂ σ₂⌝ ∗
      ∀ e₂ σ₂, ⌜Step e σ e₂ σ₂⌝ -∗ fupd bound D ∅ ∅ iprop(∃ φ, entry interp W φ ∗
        ∀ n, tk.tok n φ -∗ fupd bound D ∅ ⊤ iprop(heapInterp σ₂ ∗ next tk interp W (at_ e₂))))) ⊢
      pre tk interp W (at_ e) := by
  refine Entails.trans ?_ (parkPre_park_after rfl)
  iintro H %σ Hσ
  imod H $$ Hσ with ⟨%hr, H⟩
  imodintro
  isplitr
  · ipureintro
    obtain ⟨e₂, σ₂, h⟩ := hr
    exact ⟨[], e₂, σ₂, [], rfl, rfl, h⟩
  iintro %obs %e₂ %σ₂ %efs %s
  obtain ⟨-, hs, s⟩ := s
  simp only at hs s
  subst hs
  imod H $$ %e₂ %σ₂ %s with ⟨%φ, He, H⟩
  imodintro
  iexists φ
  iframe He
  iintro %n Ht
  imod H $$ %n Ht with ⟨Hσ, H⟩
  imodintro
  iframe Hσ H
  iapply BigSepL.bigSepL_nil.2
  iempintro

/-! ### The switch -/

/-- **The specification of `swtch`**, for all contexts `a` and `b`, all program points, every type
`K` of contracts, every family `W` and every entry of the caller. It

- consumes the token of `b`, whatever its contract `ψ` is;
- parks the caller's entry for a contract `φ` of the caller's choice, as it is given;
- gives the new token of `a` and the two save areas to the caller, who establishes the condition
  of `ψ` with them.

It asks nothing of `K` and `interp`: the caller chooses both contracts, so no embedding is needed
here. Only a library that chooses contracts itself needs one (`Embedding`). -/
theorem swtch_spec {a b n : Nat} {w : Word} {pc ret : Code} {φ ψ : K} :
    cell a w ∗ cell b (.ctx pc) ∗ tk.tok n ψ ∗ entry interp W φ ∗
      (∀ m, tk.tok m φ -∗ cell a (.ctx ret) -∗ cell b (.ctx pc) -∗ interp ψ (at_ pc)) ⊢
    pre tk interp W (at_ (swtch a b ret)) := by
  refine Entails.trans ?_ park_rule
  iintro ⟨Ha, Hb, Ht, He, Hk⟩ %σ Hσ
  icases pointsTo_lookup $$ [$Hσ $Hb] with %hb
  imod fupd_mask_subset (β := bound) (d := D) (E₁ := ⊤) empty_subset with Hmask
  imodintro
  isplitr
  · ipureintro
    exact ⟨_, _, .swtch hb⟩
  iintro %e₂ %σ₂ %s
  cases s with | swtch h =>
  cases hb.symm.trans h
  imod heap_update (.ctx ret) $$ [$Hσ $Ha] with ⟨Hσ, Ha⟩
  imodintro
  iexists φ
  iframe He
  iintro %m Hm
  imod Hmask
  imodintro
  iframe Hσ
  iapply next_handoff (n := n) (φ := ψ)
  iframe Ht
  iapply Hk $$ %m Hm Ha Hb

/-! ### The other instructions -/

theorem loop_spec {l : Loop} : W (at_ (body l)) ⊢ pre tk interp W (at_ (loop l)) := by
  refine Entails.trans ?_ step_rule
  iintro H %σ Hσ
  imod fupd_mask_subset (β := bound) (d := D) (E₁ := ⊤) empty_subset with Hmask
  imodintro
  isplitr
  · ipureintro
    exact ⟨_, _, .loop⟩
  iintro %e₂ %σ₂ %s
  cases s
  imod Hmask
  imodintro
  iframe Hσ H

theorem alloc_spec {n : Nat} {k : Nat → Code} :
    (∀ r, cell r (.num n) -∗ W (at_ (k r))) ⊢ pre tk interp W (at_ (alloc n k)) := by
  refine Entails.trans ?_ step_rule
  iintro H %σ Hσ
  imod fupd_mask_subset (β := bound) (d := D) (E₁ := ⊤) empty_subset with Hmask
  imodintro
  isplitr
  · ipureintro
    obtain ⟨r, hr⟩ := exists_free σ
    exact ⟨_, _, .alloc r hr⟩
  iintro %e₂ %σ₂ %s
  cases s with | alloc r hr =>
  imod heap_alloc (.num n) hr $$ Hσ with ⟨Hσ, Hr⟩
  imod Hmask
  imodintro
  iframe Hσ
  iapply H $$ %r Hr

theorem incr_spec {r n : Nat} {k : Code} :
    cell r (.num n) ∗ (cell r (.num (n + 1)) -∗ W (at_ k)) ⊢ pre tk interp W (at_ (incr r n k)) := by
  refine Entails.trans ?_ step_rule
  iintro ⟨Hr, H⟩ %σ Hσ
  icases pointsTo_lookup $$ [$Hσ $Hr] with %hr
  imod fupd_mask_subset (β := bound) (d := D) (E₁ := ⊤) empty_subset with Hmask
  imodintro
  isplitr
  · ipureintro
    exact ⟨_, _, .incr hr⟩
  iintro %e₂ %σ₂ %s
  cases s with | incr h =>
  imod heap_update (.num (n + 1)) $$ [$Hσ $Hr] with ⟨Hσ, Hr⟩
  imod Hmask
  imodintro
  iframe Hσ
  iapply H $$ Hr

/-- A new context, for an arbitrary contract `φ d` of the creator's choice that may name the new
address `d`. The creator proves the entry and receives the token. -/
theorem create_spec {e k : Nat → Code} (φ : Nat → K) :
    (∀ d, entry interp W (φ d)) ∗
      (∀ d m, tk.tok m (φ d) -∗ cell d (.ctx (e d)) -∗ W (at_ (k d))) ⊢
    pre tk interp W (at_ (create e k)) := by
  refine Entails.trans ?_ park_rule
  iintro ⟨He, H⟩ %σ Hσ
  imod fupd_mask_subset (β := bound) (d := D) (E₁ := ⊤) empty_subset with Hmask
  imodintro
  isplitr
  · ipureintro
    obtain ⟨d, hd⟩ := exists_free σ
    exact ⟨_, _, .create d hd⟩
  iintro %e₂ %σ₂ %s
  cases s with | create d hd =>
  imod heap_alloc (.ctx (e d)) hd $$ Hσ with ⟨Hσ, Hd⟩
  imodintro
  iexists φ d
  isplitl [He]
  · iapply He $$ %d
  iintro %m Hm
  imod Hmask
  imodintro
  iframe Hσ
  iapply next_here
  iapply H $$ %d %m Hm Hd

/-! ## The scheduling library -/

/-- The contracts of the scheduling library. There are infinitely many: a contract carries the
context and the saved program point. -/
inductive Sched where
  /-- The scheduler, suspended while the process `c` runs. -/
  | back (c : Nat)
  /-- A process, suspended in the context `c` at the program point `pc`. -/
  | proc (c : Nat) (pc : Code)

section Contracts
variable (tk) (emb : Sched → K)

/-- A suspended process: its save area and its token. -/
abbrev suspended (c : Nat) : iProp B GF :=
  iprop(∃ pc n, cell c (.ctx pc) ∗ tk.tok n (emb (.proc c pc)))

/-- What the process `c` holds while it runs, to yield later: the scheduler's save area and
token. -/
abbrev sched_ready (c : Nat) : iProp B GF :=
  iprop(cell S (.ctx (push c sched)) ∗ ∃ n, tk.tok n (emb (.back c)))

/-- The conditions of the library's contracts. The scheduler is resumed with the suspended process
that it has to put back; a process is resumed with its save area and with what it needs to yield
again. Each condition mentions tokens of the other contract, through the embedding, and tokens are
defined before the conditions. -/
def schedInterp : Sched → Config B → iProp B GF
  | .back c, x => iprop(⌜x = at_ (push c sched)⌝ ∗ cell S (.ctx (push c sched)) ∗
      suspended tk emb c)
  | .proc c pc, x => iprop(⌜x = at_ pc⌝ ∗ cell c (.ctx pc) ∗ sched_ready tk emb c)

/-- The run queue holds the save area and the token of every context in it. -/
abbrev queueBody : iProp B GF :=
  iprop(∃ q, cell Q (.queue q) ∗ [∗list] c ∈ q, suspended tk emb c)

end Contracts

variable (tk interp) in
/-- What the library asks of a type `K` of contracts: a map of its own contracts into `K` whose
values mean what the library means. Nothing else is needed. The map need not be injective, for a
token is never inverted; and nothing is asked of the other contracts in `K`. The law is needed in
both directions: the library establishes a condition to resume a context, and uses one in an entry.
The library's conditions depend on the map, for the tokens they mention are tokens over `K`. -/
structure Embedding where
  emb : Sched → K
  law : ∀ φ x, interp (emb φ) x ⊣⊢ schedInterp tk emb φ x

variable (L : Embedding tk interp)

theorem Embedding.back (c : Nat) (x : Config B) : interp (L.emb (.back c)) x ⊣⊢
    ⌜x = at_ (push c sched)⌝ ∗ cell S (.ctx (push c sched)) ∗ suspended tk L.emb c :=
  L.law (.back c) x

theorem Embedding.proc (c : Nat) (pc : Code) (x : Config B) : interp (L.emb (.proc c pc)) x ⊣⊢
    ⌜x = at_ pc⌝ ∗ cell c (.ctx pc) ∗ sched_ready tk L.emb c :=
  L.law (.proc c pc) x

/-- `yield`: a switch to the scheduler, for an arbitrary entry of the process, and for every
context, program point and family `W`. An instance of `swtch_spec`. -/
theorem yield_spec {c : Nat} {w : Word} {ret : Code} :
    cell c w ∗ sched_ready tk L.emb c ∗ entry interp W (L.emb (.proc c ret)) ⊢
      pre tk interp W (at_ (swtch c S ret)) := by
  iintro ⟨Hc, ⟨HS, %n, Ht⟩, He⟩
  iapply swtch_spec (φ := L.emb (.proc c ret)) (ψ := L.emb (.back c))
  iframe Hc HS Ht He
  iintro %m Hm Hc HS
  iapply (L.back _ _).2
  iframe HS
  isplitr
  · ipureintro
    rfl
  iexists ret, m
  iframe Hc Hm

variable [∀ n φ, HasRank (tk.tok n φ) (Rank.zero : Ordinal.{0})]

/-- The side condition of storing the queue: it fits at the least rank, with all its tokens. -/
theorem fits_queueBody (emb : Sched → K) : Fits (Rank.zero : Ordinal.{0}) (queueBody tk emb) :=
  HasRank.fits

variable (tk) in
/-- The invariant of the run queue, at the least rank. -/
abbrev queueInv (emb : Sched → K) : iProp B GF := invP ⊤ (queueBody tk emb)

/-- `fork`, for an arbitrary entry point `e` and an arbitrary proof of the new process. The proof
may capture resources of the creator. The token is created at this step and goes to the queue. -/
theorem fork_spec {e : Nat → Code} {k : Code} :
    queueInv tk L.emb ∗ (∀ d, entry interp W (L.emb (.proc d (e d)))) ∗ W (at_ k) ⊢
      pre tk interp W (at_ (fork e k)) := by
  refine Entails.trans ?_ park_rule
  iintro ⟨#I, He, H⟩ %σ Hσ
  imod invP_acc (D := nativeOnlyInterp) (β := bound) (E := ⊤) subset_refl $$ I
    with ⟨⟨%q, HQ, Hq⟩, Hclose⟩
  icases pointsTo_lookup $$ [$Hσ $HQ] with %hq
  imod fupd_mask_subset (β := bound) (d := D) (E₁ := ⊤ \ ⊤) empty_subset with Hmask
  imodintro
  isplitr
  · ipureintro
    obtain ⟨d, hd⟩ := exists_free σ
    exact ⟨_, _, .fork d hq hd⟩
  iintro %e₂ %σ₂ %s
  cases s with | fork d h hd =>
  cases hq.symm.trans h
  imod heap_alloc (.ctx (e d)) hd $$ Hσ with ⟨Hσ, Hd⟩
  imod heap_update (.queue (q ++ [d])) $$ [$Hσ $HQ] with ⟨Hσ, HQ⟩
  imodintro
  iexists L.emb (.proc d (e d))
  isplitl [He]
  · iapply He $$ %d
  iintro %m Hm
  imod Hmask
  imod Hclose $$ [HQ Hq Hd Hm]
  · iexists q ++ [d]
    iframe HQ
    iapply BigSepL.bigSepL_snoc.2
    iframe Hq
    iexists e d, m
    iframe Hd Hm
  imodintro
  iframe Hσ
  iapply next_here $$ H

/-- The scheduler puts a suspended process back into the queue. -/
theorem push_spec {emb : Sched → K} {c : Nat} {k : Code} :
    queueInv tk emb ∗ suspended tk emb c ∗ W (at_ k) ⊢ pre tk interp W (at_ (push c k)) := by
  refine Entails.trans ?_ step_rule
  iintro ⟨#I, Hc, H⟩ %σ Hσ
  imod invP_acc (D := nativeOnlyInterp) (β := bound) (E := ⊤) subset_refl $$ I
    with ⟨⟨%q, HQ, Hq⟩, Hclose⟩
  icases pointsTo_lookup $$ [$Hσ $HQ] with %hq
  imod fupd_mask_subset (β := bound) (d := D) (E₁ := ⊤ \ ⊤) empty_subset with Hmask
  imodintro
  isplitr
  · ipureintro
    exact ⟨_, _, .push hq⟩
  iintro %e₂ %σ₂ %s
  cases s with | push h =>
  cases hq.symm.trans h
  imod heap_update (.queue (q ++ [c])) $$ [$Hσ $HQ] with ⟨Hσ, HQ⟩
  imod Hmask
  imod Hclose $$ [HQ Hq Hc]
  · iexists q ++ [c]
    iframe HQ
    iapply BigSepL.bigSepL_snoc.2
    iframe Hq Hc
  imodintro
  iframe Hσ H

/-- The scheduler waits, or takes a suspended process out of the queue. -/
theorem pick_spec {emb : Sched → K} :
    queueInv tk emb ∗ (W (at_ sched) ∧
      ∀ c, suspended tk emb c -∗ W (at_ (swtch S c (push c sched)))) ⊢
    pre tk interp W (at_ sched) := by
  refine Entails.trans ?_ step_rule
  iintro ⟨#I, H⟩ %σ Hσ
  imod invP_acc (D := nativeOnlyInterp) (β := bound) (E := ⊤) subset_refl $$ I
    with ⟨⟨%q, HQ, Hq⟩, Hclose⟩
  icases pointsTo_lookup $$ [$Hσ $HQ] with %hq
  imod fupd_mask_subset (β := bound) (d := D) (E₁ := ⊤ \ ⊤) empty_subset with Hmask
  imodintro
  cases q with
  | nil =>
    isplitr
    · ipureintro
      exact ⟨_, _, .idle hq⟩
    iintro %e₂ %σ₂ %s
    cases s with
    | pick h => cases hq.symm.trans h
    | idle h =>
      imod Hmask
      imod Hclose $$ [HQ Hq]
      · iexists []
        iframe HQ Hq
      imodintro
      iframe Hσ
      iapply and_elim_l $$ H
  | cons c q =>
    isplitr
    · ipureintro
      exact ⟨_, _, .pick hq⟩
    iintro %e₂ %σ₂ %s
    cases s with
    | idle h => cases hq.symm.trans h
    | pick h =>
      cases hq.symm.trans h
      icases BigSepL.bigSepL_cons.1 $$ Hq with ⟨Hc, Hq⟩
      imod heap_update (.queue q) $$ [$Hσ $HQ] with ⟨Hσ, HQ⟩
      imod Hmask
      imod Hclose $$ [HQ Hq]
      · iexists q
        iframe HQ Hq
      imodintro
      iframe Hσ
      ihave H := and_elim_r $$ H
      iapply H $$ %c Hc

/-- **The scheduler loop**, proved once for every client: it needs the invariant and its own save
area. It never learns what the processes do. -/
theorem sched_wp : queueInv tk L.emb ∗ (∃ w, cell S w) ⊢ wp tk interp (at_ sched) := by
  refine Entails.trans ?_ (pkwp_coind_later
    (X := fun x => iprop(⌜x = at_ sched⌝ ∗ queueInv tk L.emb ∗ ∃ w, cell S w)) (fun x => ?_) _)
  · exact emp_sep.2.trans (sep_mono_left (pure_intro rfl))
  iintro ⟨%hx, #I, %w, HS⟩
  subst hx
  iapply pick_spec (emb := L.emb)
  iframe I
  isplit
  · iapply later_now
    iframe I
    isplitr
    · ipureintro
      rfl
    iexists w
    iexact HS
  iintro %c ⟨%pc, %n, Hc, Ht⟩
  iapply later_step
  iapply swtch_spec (φ := L.emb (.back c)) (ψ := L.emb (.proc c pc))
  iframe HS Hc Ht
  isplitl []
  · iintro %y Hy
    icases (L.back _ _).1 $$ Hy with ⟨%hy, HS, Hc⟩
    subst hy
    iapply later_step
    iapply push_spec (emb := L.emb)
    iframe I Hc
    iapply later_now
    iframe I
    isplitr
    · ipureintro
      rfl
    iexists _
    iexact HS
  · iintro %m Hm HS Hc
    iapply (L.proc _ _ _).2
    iframe Hc
    isplitr
    · ipureintro
      rfl
    isplitl [HS]
    · iexact HS
    iexists m
    iexact Hm

end Library

/-! ## The client -/

/-- The client's own contract: the context `self`, suspended at `pc`, is resumed by a direct
switch from the context `other`. -/
structure Peer where
  self : Nat
  pc : Code
  other : Nat

/-- The client's contracts: the library's and its own. -/
abbrev Contract : Type := Sched ⊕ Peer

abbrev Base : Type := HeapR Nat Word NatMap × GenMap (GhostMapR Nat Contract NatMap)
abbrev WProp := iProp Base GF

/-- A token fits at every rank, for it is ghost state of the base. -/
instance (γ : GName) (n : Nat) (φ : Contract) :
    HasRank ((tokens γ : Tokens Base GF Contract).tok n φ) (Rank.zero : Ordinal.{0}) :=
  ⟨fits_ownBaseNamed _ γ _⟩

section Client
variable (tk : Tokens Base GF Contract)

/-- The context `b` is suspended and waits for a direct switch from `a`. -/
abbrev waiting (b a : Nat) : WProp :=
  iprop(∃ pc n, cell b (.ctx pc) ∗ tk.tok n (.inr ⟨b, pc, a⟩))

/-- The conditions of the client's contracts: the library's, unchanged, and the client's own. No
condition mentions the cells of the workers and of the helpers. -/
def interp : Contract → Config Base → WProp
  | .inl φ, x => schedInterp tk .inl φ x
  | .inr p, x => iprop(⌜x = at_ p.pc⌝ ∗ cell p.self (.ctx p.pc) ∗ waiting tk p.other p.self)

theorem interp_peer (p : Peer) (x : Config Base) : interp tk (.inr p) x ⊣⊢
    ⌜x = at_ p.pc⌝ ∗ cell p.self (.ctx p.pc) ∗ waiting tk p.other p.self := .rfl

/-- The library's contracts in the client's. -/
def lib : Embedding tk (interp tk) := ⟨.inl, fun _ _ => .rfl⟩

variable {tk} {W : Config Base → WProp}

/-- A direct switch between two contexts, past the scheduler: the other instance of `swtch_spec`,
at the client's own contract. -/
theorem transfer_spec {a b : Nat} {w : Word} {ret : Code} :
    cell a w ∗ waiting tk b a ∗ entry (interp tk) W (.inr ⟨a, ret, b⟩) ⊢
      pre tk (interp tk) W (at_ (swtch a b ret)) := by
  iintro ⟨Ha, ⟨%pc, %n, Hb, Ht⟩, He⟩
  iapply swtch_spec (φ := .inr ⟨a, ret, b⟩) (ψ := .inr ⟨b, pc, a⟩)
  iframe Ha Hb Ht He
  iintro %m Hm Ha Hb
  iapply (interp_peer tk _ _).2
  iframe Hb
  isplitr
  · ipureintro
    rfl
  iexists ret, m
  iframe Ha Hm

/-- The helper at the head of its loop. Its cell `s` is private. -/
abbrev helping (c h s : Nat) (x : Config Base) : WProp :=
  iprop(∃ m, ⌜x = at_ (loop (helper c h s m))⌝ ∗ cell s (.num m) ∗ (∃ w, cell h w) ∗
    waiting tk c h)

/-- **The helper loop**, proved on its own. The helper is parked in every round with `s`. -/
theorem helper_wp {c h s : Nat} : ∀ x, helping (tk := tk) c h s x ⊢ wp tk (interp tk) x := by
  refine pkwp_coind_later fun x => ?_
  iintro ⟨%m, %hx, Hs, ⟨%w, Hh⟩, Hc⟩
  subst hx
  iapply loop_spec
  unfold body
  iapply later_step
  iapply incr_spec
  iframe Hs
  iintro Hs
  iapply later_step
  iapply transfer_spec
  iframe Hh Hc
  iintro %y Hy
  icases (interp_peer tk _ _).1 $$ Hy with ⟨%hy, Hh, Hc⟩
  subst hy
  iapply later_now
  iexists m + 1
  iframe Hs Hc
  isplitr
  · ipureintro
    rfl
  iexists _
  iexact Hh

variable [∀ n φ, HasRank (tk.tok n φ) (Rank.zero : Ordinal.{0})]

/-- A process at its entry point, or a worker at the head of its loop. The worker owns its cell
`r`, which no contract and no invariant mentions, and its suspended helper `h`. -/
abbrev running (x : Config Base) : WProp :=
  iprop(queueInv tk (lib tk).emb ∗ ∃ c, (∃ w, cell c w) ∗ sched_ready tk (lib tk).emb c ∗
    (⌜x = at_ (start c)⌝ ∨ ∃ h r n, ⌜x = at_ (loop (worker c h r n))⌝ ∗ cell r (.num n) ∗
      waiting tk h c))

/-- The entry of a process that has just been created. -/
theorem start_entry {W : Config Base → WProp} (hW : ∀ x, running (tk := tk) x ⊢ W x) (d : Nat) :
    queueInv tk (lib tk).emb ⊢ entry (interp tk) W ((lib tk).emb (.proc d (start d))) := by
  iintro #I %y Hy
  icases ((lib tk).proc _ _ _).1 $$ Hy with ⟨%hy, Hd, HS⟩
  subst hy
  iapply hW
  unfold running
  iframe I
  iexists d
  iframe HS
  isplitl [Hd]
  · iexists _
    iexact Hd
  ileft
  ipureintro
  rfl

/-- **The processes.** One coinduction covers every process, however it was created. In a round a
worker is parked twice, and both parked proofs capture the cell `r`; the second also captures the
token of the helper. The new process is parked with the coinduction hypothesis as its proof. -/
theorem process_wp : ∀ x, running (tk := tk) x ⊢ wp tk (interp tk) x := by
  refine pkwp_coind_later fun x => ?_
  iintro ⟨#I, %c, ⟨%w, Hc⟩, HS, (%hx | ⟨%h, %r, %n, %hx, Hr, Hh⟩)⟩
  · subst hx
    unfold start
    iapply alloc_spec
    iintro %r Hr
    iapply later_step
    iapply alloc_spec
    iintro %s Hs
    iapply later_step
    iapply create_spec (fun h => .inr ⟨h, loop (helper c h s 0), c⟩)
    isplitl [Hs]
    · iintro %h %y Hy
      icases (interp_peer tk _ _).1 $$ Hy with ⟨%hy, Hh, Hc⟩
      subst hy
      iapply pkwp_later
      iapply helper_wp (c := c) (h := h) (s := s)
      iexists 0
      iframe Hs Hc
      isplitr
      · ipureintro
        rfl
      iexists _
      iexact Hh
    iintro %h %m Hm Hh
    iapply later_now
    unfold running
    iframe I
    iexists c
    iframe HS
    isplitl [Hc]
    · iexists w
      iexact Hc
    iright
    iexists h, r, 0
    iframe Hr
    isplitr
    · ipureintro
      rfl
    iexists _, m
    iframe Hh Hm
  · subst hx
    iapply loop_spec
    unfold body
    iapply later_step
    iapply incr_spec
    iframe Hr
    iintro Hr
    iapply later_step
    iapply transfer_spec
    iframe Hc Hh
    iintro %y Hy
    icases (interp_peer tk _ _).1 $$ Hy with ⟨%hy, Hc, Hh⟩
    subst hy
    iapply later_step
    iapply fork_spec (lib tk)
    iframe I
    isplitl []
    · iintro %d
      iapply start_entry later_now d $$ I
    iapply later_step
    iapply yield_spec (lib tk)
    iframe Hc HS
    iintro %y Hy
    icases ((lib tk).proc _ _ _).1 $$ Hy with ⟨%hy, Hc, HS⟩
    subst hy
    iapply later_now
    unfold running
    iframe I
    iexists c
    iframe HS
    isplitl [Hc]
    · iexists _
      iexact Hc
    iright
    iexists h, r, n + 1
    iframe Hr Hh
    ipureintro
    rfl

/-- The boot code: create the first process and become the scheduler. -/
abbrev boot : Code := fork start sched

theorem boot_wp : cell Q (.queue []) ∗ cell S (.num 0) ⊢ wp tk (interp tk) (at_ boot) := by
  refine Entails.trans ?_ ((fupd_parkPre).trans (pkwp_fold _))
  iintro ⟨HQ, HS⟩
  imod invP_alloc (D := nativeOnlyInterp) (β := bound) (E := ⊤)
    (P := queueBody tk (lib tk).emb) ⊤ $$ [HQ] with #I
  · iexists []
    iframe HQ
    iapply BigSepL.bigSepL_nil.2
    iempintro
  imodintro
  iapply fork_spec (lib tk)
  iframe I
  isplitl []
  · iintro %d
    iapply start_entry process_wp d $$ I
  iapply sched_wp (lib tk)
  iframe I
  iexists _
  iexact HS

end Client

/-! ## Adequacy of the whole program -/

/-- The initial memory: an empty run queue, and a context for the scheduler that holds nothing. -/
abbrev σ₀ : Mem := PartialMap.insert (PartialMap.insert ∅ S (.num 0)) Q (.queue [])

theorem initial : ∃ u : Base, ✓ u ∧ ((ownBase u : WProp) ⊢
    stateInterp (Val := Empty) σ₀ ∗ cell Q (.queue []) ∗ cell S (.num 0)) := by
  have hQ : PartialMap.get? σ₀ Q = some (.queue []) := LawfulPartialMap.get?_insert_eq rfl
  have hS : PartialMap.get? σ₀ S = some (.num 0) := by simp [σ₀, LawfulPartialMap.get?_insert]
  obtain ⟨u, hu, init⟩ := exists_heap_init (GF := GF)
    (b' := (unit : GenMap (GhostMapR Nat Contract NatMap))) (H := NatMap) σ₀
    (ls := [Q, S]) (by decide) (fun l hl => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · rw [hQ]; exact Option.some_ne_none _
      · rw [hS]; exact Option.some_ne_none _)
    unit_valid
  refine ⟨u, hu, init.trans ?_⟩
  iintro ⟨Hσ, Hl, -⟩
  icases BigSepL.bigSepL_cons.1 $$ Hl with ⟨⟨%v, %hv, H0⟩, Hl⟩
  icases BigSepL.bigSepL_cons.1 $$ Hl with ⟨⟨%w, %hw, H1⟩, -⟩
  cases hQ.symm.trans hv
  cases hS.symm.trans hw
  iframe H0 H1
  iexact Hσ

/-- **The program is safe**, with no hypothesis left. -/
theorem safe : Adequate boot σ₀ (fun _ => True) := by
  obtain ⟨u, hu, init⟩ := initial
  refine pkwp_adequacy (B := Base) (GF := GF) (U := NativeOnly) (β := bound) (K := Contract)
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
  · have e : (fun _ : Empty => iprop(⌜True⌝)) = post (B := Base) := funext fun w => nomatch w
    rw [e]
    iapply boot_wp $$ H

/-! ## Runs of the machine: negative controls and a witness -/

/-- The hart runs from one configuration to another. -/
abbrev Runs (e : Code) (σ : Mem) (e' : Code) (σ' : Mem) : Prop := ([e], σ) -·->ₜₚ* ([e'], σ')

theorem Runs.step {e e₂ e' : Code} {σ σ₂ σ' : Mem} (h : Step e σ e₂ σ₂)
    (hs : Runs e₂ σ₂ e' σ') : Runs e σ e' σ' :=
  .head ⟨[], .atomic (show (e, σ) -<[]>-> (e₂, σ₂, []) from ⟨rfl, rfl, h⟩) [] []⟩ hs

/-- Read a concrete memory. -/
local macro "mem" : tactic =>
  `(tactic| simp [S, Q, LawfulPartialMap.get?_insert, LawfulPartialMap.get?_empty])

/-- Make one step that does not allocate. -/
local macro "run_step" : tactic =>
  `(tactic| first
    | refine .step .loop ?_
    | refine .step (.swtch (by mem; rfl)) ?_
    | refine .step (.incr (by mem)) ?_
    | refine .step (.push (by mem; rfl)) ?_
    | refine .step (.pick (by mem; exact ⟨rfl, rfl⟩)) ?_)

theorem not_adequate {e e' : Code} {σ σ' : Mem} (hr : Runs e σ e' σ')
    (hs : ∀ e₂ σ₂, ¬ Step e' σ' e₂ σ₂) : ¬ Adequate e σ (fun _ => True) := by
  intro h
  rcases h.not_stuck hr _ List.mem_cons_self with hv | ⟨_, _, _, _, -, -, k⟩
  · cases hv
  · exact hs _ _ k

/-- A process that relies on the cell `r` holding `0`. -/
abbrev sharer (r c : Nat) : Code := incr r 0 (swtch c S sched)

/-- **Negative control.** The private cell matters: two processes that both rely on one cell get
stuck, for the second one finds what the first one wrote. The machine, the scheduler and the initial
memory are those of `safe`. -/
theorem shared_cell :
    ¬ Adequate (alloc 0 fun r => fork (sharer r) (fork (sharer r) sched)) σ₀ (fun _ => True) := by
  refine not_adequate (e' := sharer 2 4) (σ' := ?σ) ?_ ?_
  case refine_1 =>
    refine .step (.alloc 2 (by mem)) ?_
    refine .step (.fork 3 (by mem; rfl) (by mem)) ?_
    refine .step (.fork 4 (by mem; rfl) (by mem)) ?_
    iterate 7 run_step
    exact .refl
  · intro e₂ σ₂ s
    cases s with | incr h =>
    revert h
    mem

/-- **Negative control.** The save area matters: the scheduler is stuck when the queue names a
context that holds nothing. -/
theorem empty_context :
    ¬ Adequate sched (PartialMap.insert σ₀ Q (.queue [2])) (fun _ => True) := by
  refine not_adequate (e' := swtch S 2 (push 2 sched)) (σ' := ?σ) ?_ ?_
  case refine_1 =>
    run_step
    exact .refl
  · intro e₂ σ₂ s
    cases s with | swtch h =>
    revert h
    mem

/-- `safe` is about a run in which things happen. The first process `2` is resumed by the scheduler
at the program point that it saved, with its counter at `1`. By then the process `6`, which it
created, has run and has created the process `10`, which waits at its entry point. -/
theorem creates : ∃ σ, Runs boot σ₀ (loop (worker 2 5 3 1)) σ ∧
    PartialMap.get? σ Q = some (.queue [10, 6]) ∧
    PartialMap.get? σ 10 = some (.ctx (start 10)) := by
  refine ⟨?σ, ?run, ?_⟩
  case run =>
    refine .step (.fork 2 (by mem; rfl) (by mem)) ?_
    iterate 2 run_step
    refine .step (.alloc 3 (by mem)) ?_
    refine .step (.alloc 4 (by mem)) ?_
    refine .step (.create 5 (by mem)) ?_
    iterate 6 run_step
    refine .step (.fork 6 (by mem; rfl) (by mem)) ?_
    iterate 4 run_step
    refine .step (.alloc 7 (by mem)) ?_
    refine .step (.alloc 8 (by mem)) ?_
    refine .step (.create 9 (by mem)) ?_
    iterate 6 run_step
    refine .step (.fork 10 (by mem; rfl) (by mem)) ?_
    iterate 4 run_step
    exact .refl
  constructor <;> mem

end NoStepIndex.CallStudy.ParkContext
