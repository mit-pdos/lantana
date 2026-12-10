import NoStepIndex.Examples.TaskQueue

/-! # Clients of the task queue: a reentrant task, a self-putting task, a helper

Three kinds of tasks of the queue of `Examples/TaskQueue.lean`, each a closure whose argument
carries the queue, and a main program that puts all three into one queue and is safe from the
empty heap.

    decr    := rec decr arg := let q := …; let x := …; let c := …; let n := snd arg;
                 if n ≤ #0 then x ← #1 else (c ← !c + #1; put q (decr, (((q, x), c), n - #1)))
    forever := rec f q := put q (f, q)
    helper  := λ q, runTask q
    wait    := rec w x := let y := !x; if y = #1 then y else w x
    main    := λ n, let q := init #(); let x := ref #0; let c := ref #0;
                 put q (helper, q); put q (forever, q); decr (((q, x), c), n); wait x

| task | its resource `P` | why it is in `TaskClass q` |
|---|---|---|
| `decr` at `(((q, x), c), n)` | `(∃ m, c ↦ #m) ∗ invP Nx (∃ v, x ↦ v)`, rank 1 | induction on `n` |
| `forever` at `q` | `True` | coinduction |
| `helper` at `q` | `True` | `RunHyp` (its call of `runTask`) |

* **`decr`**, Lantana's reentrant task: its resource is the points-to of its private counter (a
  spatial resource that travels through the queue) and the handle of the flag invariant, of rank
  zero, so the resource has rank one and the queue is at a rank `r > 0` (`hr`). It is in the
  class for every `n` (`decr_taskClass`) by *induction* on `n` with the deposit rule
  `taskClass_of_putSpec`: `decr` at `n` puts `decr` at `n - 1`, which is in the class by the
  induction hypothesis. This is the role of the Löb induction of Lantana's `decrReentrant_spec`;
  since the self-reference is well founded, no coinduction is needed. Coinduction also works,
  with the family of all `n` and no induction (`decr_taskClass_coind`).
* **`forever`** puts itself back unconditionally. Its membership has no well-founded
  justification; it is in the class by coinduction (`forever_taskClass`, `taskClass_coind` with
  the one-task family).
* **`helper`** runs another task of the queue: after its β-step it is at the call of `runTask`,
  which the contract's hypothesis `RunHyp` closes (`helper_taskClass`). Its call of `runTask` is
  in tail position, as `RunHyp` requires (see `TaskQueue.lean`).
* **`main`** creates the queue (with its worker), puts `helper` and `forever`, calls `decr`
  directly (by its contract, `task_run`, as Lantana's `main` does), and waits for the flag.
  `main_spec`: `main n` returns `1`; `main_safe` (`cwp_adequacy`, from the empty heap, at the
  ranks `Nat`, the queue at rank 1, the flag at rank 0): no thread of any reachable configuration
  is stuck (the main thread, the worker, and the tasks it runs, `decr`'s successors included),
  and a value returned by the main thread is `1`.

Safety only (partial `cwp`): `wait` may spin for ever, and nothing says that the worker ever runs
`decr`'s successors. -/

noncomputable section

namespace NoStepIndex
namespace TaskQueue
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State BaseLit)
open ToVal (ofVal)
open HeapLangNotation

/-! ## The tasks -/

/-- The reentrant task: its argument is `(((q, x), c), n)`; with `n ≤ 0` it sets the flag `x`
to `1`, otherwise it bumps its private counter `c` and puts itself back with `n - 1`. -/
def decrV : Val := hl_val(rec decr arg :=
  let q := fst(fst(fst(arg)));
  let x := snd(fst(fst(arg)));
  let c := snd(fst(arg));
  let n := snd(arg);
  if n ≤ #0 then x ← #1
  else (c ← !c + #1; v(&putV) q (decr, (((q, x), c), n - #1))))

/-- The argument of `decr`. -/
abbrev decrArg (q : Val) (x c : Loc) (n : Int) : Val := hl_val((((&q, #x), #c), #n))

/-- A task that puts itself back, unconditionally. -/
def foreverV : Val := hl_val(rec f q := v(&putV) q (f, q))

/-- A task that runs another task of the queue. -/
def helperV : Val := hl_val(λ q, v(&runTaskV) q)

/-- Wait until the flag `x` is `1`, and return it. -/
def waitV : Val := hl_val(rec w x := let y := !x; if y = #1 then y else w x)

/-- The main program: create a queue (with its worker), allocate the flag `x` and the counter
`c`, put the helper and the self-putting task, run `decr` directly, and wait for the flag. -/
def mainV : Val := hl_val(λ n,
  let q := v(&initV) #();
  let x := ref(#0);
  let c := ref(#0);
  v(&putV) q (v(&helperV), q);
  v(&putV) q (v(&foreverV), q);
  v(&decrV) (((q, x), c), n);
  v(&waitV) x)

variable {I : Type} [Rank I] {U : Type → Type}

/-! ## The flag -/

section Flag

variable {S : NSet (IName I)} {D : (r : I) → U (Carrier QBase U r) → QProp I U}
  {Nx : Name → Prop} {x : Loc}

variable (Nx x) in
/-- The invariant of the flag `x`, at rank zero. -/
abbrev flagInv : QProp I U := invP Nx (iprop(∃ v : Val, x ↦ v))

/-- The comparison with `#1` is safe for every value. -/
theorem compareSafe_one (v : Val) : v.compareSafe hl_val(#1) := by
  simp [Iris.HeapLang.Val.compareSafe, Iris.HeapLang.Val.isUnboxed,
    Iris.HeapLang.BaseLit.isUnboxed]

variable (S Nx x) in
/-- The coinduction hypothesis of `wait`: its call, with the handle of the flag. -/
abbrev waitHyp : Cfg I U → QProp I U := fun a =>
  iprop(⌜a = (S, hl(v(&waitV) #x), fun v => iprop(⌜v = hl_val(#1)⌝))⌝ ∗ flagInv Nx x)

/-- One round of `wait`: load the flag; return it if it is `1`, call `wait` again otherwise. -/
theorem waitHyp_cpwp (hNxS : NSet.Subset (nspace Rank.zero Nx) S) (a : Cfg I U) :
    waitHyp S Nx x a ⊢ cpwp S (dec D) (waitHyp S Nx x) a.1 a.2.1 a.2.2 := by
  iintro ⟨%ha, #Hx⟩
  subst ha
  hl_rec
  hl_bind
  imod invP_acc (D := D) hNxS hNxS $$ Hx with ⟨⟨%v, Hv⟩, Hclose⟩
  iapply cwp_load $$ Hv
  iintro Hv
  imod Hclose $$ [Hv]
  · iexists v
    iexact Hv
  imodintro
  hl_pures
  iapply cpwp_pure_reshape (hp := Iris.HeapLang.instPureExecEqOp) (compareSafe_one v)
  cases h : (v == hl_val(#1))
  · iapply cpwp_pure_reshape_coind trivial
    isplitr
    · ipureintro; rfl
    · iexact Hx
  · hl_pures
    hl_value
    ipureintro
    exact beq_iff_eq.mp h

/-- `wait` returns `1`, from the handle of the flag (parameterized coinduction, at its
call). -/
theorem wait_spec (hNxS : NSet.Subset (nspace Rank.zero Nx) S) :
    flagInv Nx x ⊢ cwp S (dec D) S hl(v(&waitV) #x) (fun v => iprop(⌜v = hl_val(#1)⌝)) := by
  iintro #Hx
  iapply cwp_pcoind (waitHyp_cpwp (D := D) hNxS)
  isplitr
  · ipureintro; rfl
  · iexact Hx

end Flag

/-! ## The reentrant task -/

section Decr

variable {S : NSet (IName I)} {D : (r : I) → U (Carrier QBase U r) → QProp I U} {r : I}
  {Nx : Name → Prop} {q : Val} {x c : Loc}

variable (Nx x c) in
/-- The resource of `decr`: its private counter, and the handle of the flag invariant (of rank
zero, so the resource has rank one). -/
abbrev decrRes : QProp I U := iprop((∃ m : Int, c ↦ hl_val(#m)) ∗ flagInv Nx x)

/-- The resource of `decr` has rank one: the successor of the rank of the flag's body. -/
example : HasRank (decrRes Nx x c : QProp I U) (Rank.succ Rank.zero) := inferInstance

/-- The resource of `decr` fits at every rank above zero. -/
theorem fits_decrRes (hr : Rank.zero < r) : Fits r (decrRes Nx x c : QProp I U) :=
  HasRank.fits_of_le (Rank.succ_le_of_lt hr)

/-- `decr` with the argument `n`, for a class `J` that contains `decr` with the argument `n - 1`
when `n > 0`: set the flag (opening its invariant) or bump the counter and put the successor
task with the put permission for `J`. -/
theorem decr_cwp {J : Val → Val → QProp I U → Prop}
    (hNxS : NSet.Subset (nspace Rank.zero Nx) S) {n : Int}
    (hJ : ¬n ≤ 0 → J decrV (decrArg q x c (n - 1)) (decrRes Nx x c)) :
    ⊢ PutSpec S D q J -∗ decrRes Nx x c -∗
      cwp S (dec D) S hl(v(&decrV) v(&(decrArg q x c n))) (fun _ => iprop(True)) := by
  iintro #Hput ⟨⟨%m, Hc⟩, #Hx⟩
  hl_rec
  hl_pures
  by_cases hn : n ≤ 0
  · isimp only [decide_eq_true hn]
    hl_pures
    imod invP_acc (D := D) hNxS hNxS $$ Hx with ⟨⟨%v, Hv⟩, Hclose⟩
    iapply cwp_store $$ Hv
    iintro Hv
    imod Hclose $$ [Hv]
    · iexists _
      iexact Hv
    imodintro
    itrivial
  · isimp only [decide_eq_false hn]
    hl_pures
    hl_bind
    iapply cwp_load $$ Hc
    iintro Hc
    hl_pures
    hl_bind
    iapply cwp_store $$ Hc
    iintro Hc
    hl_pures
    iapply Hput $$ %decrV %(decrArg q x c (n - 1)) %(decrRes Nx x c)
    · ipureintro
      exact hJ hn
    · isplitl [Hc]
      · iexists m + 1
        iexact Hc
      · iexact Hx

/-- `decr` with every argument `n` is in the class, by induction on `n` (through `n.toNat`): the
deposit rule `taskClass_of_putSpec` lets `decr` at `n` put any task of the class, and the
successor `decr` at `n - 1` is in the class by the induction hypothesis. No coinduction is
needed: the self-reference of `decr` is well founded. -/
theorem decr_taskClass (hr : Rank.zero < r) (hNxS : NSet.Subset (nspace Rank.zero Nx) S)
    (n : Int) : TaskClass S D r q decrV (decrArg q x c n) (decrRes Nx x c) := by
  induction h : n.toNat generalizing n with
  | zero =>
    exact taskClass_of_putSpec (fits_decrRes hr) (decr_cwp hNxS fun hn => absurd (by omega) hn)
  | succ k ih =>
    exact taskClass_of_putSpec (fits_decrRes hr)
      (decr_cwp hNxS fun _ => ih (n - 1) (by omega))

/-- The same by coinduction (`taskClass_coind`), with the family of `decr` at every argument,
which is closed under the contract with no induction on `n`. -/
theorem decr_taskClass_coind (hr : Rank.zero < r) (hNxS : NSet.Subset (nspace Rank.zero Nx) S)
    (n : Int) : TaskClass S D r q decrV (decrArg q x c n) (decrRes Nx x c) := by
  refine taskClass_coind (J := fun f a P => ∃ n : Int, f = decrV ∧ a = decrArg q x c n ∧
    P = decrRes Nx x c) ?_ ⟨n, rfl, rfl, rfl⟩
  rintro f a P ⟨n, rfl, rfl, rfl⟩
  refine ⟨fits_decrRes hr, fun X => ?_⟩
  iintro #Hput - HP
  iapply cwp_cpwp
  iapply decr_cwp hNxS (fun _ => .inl ⟨n - 1, rfl, rfl, rfl⟩) $$ Hput HP

end Decr

/-! ## The self-putting task and the helper -/

section Others

variable {S : NSet (IName I)} {D : (r : I) → U (Carrier QBase U r) → QProp I U} {r : I}
  {q : Val}

/-- The self-putting task is in the class, by coinduction: its contract needs the put
permission for the task itself. It has no well-founded justification (it puts itself back for
ever), so the deposit rules, which need the class membership of what is put, do not suffice. -/
theorem forever_taskClass : TaskClass S D r q foreverV q iprop(True) := by
  refine taskClass_coind (J := fun f a P => f = foreverV ∧ a = q ∧ P = iprop(True)) ?_
    ⟨rfl, rfl, rfl⟩
  rintro f a P ⟨rfl, ha, rfl⟩
  rw [ha]
  refine ⟨fits_true r, fun X => ?_⟩
  iintro #Hput - -
  iapply cwp_cpwp
  hl_rec
  hl_pures
  iapply Hput $$ %foreverV %q %iprop(True)
  · ipureintro
    exact .inl ⟨rfl, rfl, rfl⟩
  · itrivial

/-- The call of the helper is one pure step to the call of `runTask`. -/
theorem helper_step : hl(v(&helperV) v(&q)) -ᵖ-> hl(v(&runTaskV) v(&q)) :=
  PureExec.one_step (hp := Iris.HeapLang.instPureExecBeta) trivial

/-- The helper is in the class through the hypothesis `RunHyp`: after its first step it calls
`runTask`, which is the coinduction hypothesis of the contract. -/
theorem helper_taskClass : TaskClass S D r q helperV q iprop(True) := by
  refine taskClass_of_contract ⟨fits_true r, fun X => ?_⟩
  iintro - #Hrun -
  iapply cpwp_pure_step_coind helper_step
  iexact Hrun

end Others

/-! ## The main program -/

section Main

variable {S : NSet (IName I)} {D : (r : I) → U (Carrier QBase U r) → QProp I U} {r : I}
  {N Nx : Name → Prop}

/-- The main program returns `1`: the queue is created with its worker (`init_spec`), the three
kinds of tasks go into the one queue (the helper and the self-putting task by `put_spec`, the
successors of `decr` by `decr` itself), `decr` is called directly by its contract
(`task_run`), and `wait` returns the flag once it is `1`. The queue has a rank `r` above zero
(`hr`), the flag rank zero. -/
theorem main_spec (hr : Rank.zero < r) (hN : ∀ l : List Name, ∃ i, i ∉ l ∧ N i)
    (hNS : NSet.Subset (nspace r N) S) (hNx : ∀ l : List Name, ∃ i, i ∉ l ∧ Nx i)
    (hNxS : NSet.Subset (nspace Rank.zero Nx) S) (n : Int) :
    ⊢ cwp S (dec D) S hl(v(&mainV) #n) (fun v => iprop(⌜v = hl_val(#1)⌝)) := by
  hl_rec
  hl_bind
  iapply cwp_wand
  isplitl []
  · iapply init_spec (D := D) (r := r) hN hNS
  iintro %q #Hq
  ihave #Hput := put_spec hNS $$ Hq
  hl_pures
  hl_bind
  iapply cwp_alloc
  iintro %x Hx
  hl_pures
  hl_bind
  iapply cwp_alloc
  iintro %c Hc
  hl_pures
  imod invP_alloc (D := D) (E := S) (P := iprop(∃ v : Val, x ↦ v)) hNx hNxS $$ [Hx] with #Hflag
  · iexists _
    iexact Hx
  iapply cwp_seq
  iapply cwp_wand
  isplitl []
  · iapply Hput $$ %helperV %q %iprop(True)
    · ipureintro
      exact helper_taskClass
    · itrivial
  iintro %v -
  hl_pures
  iapply cwp_seq
  iapply cwp_wand
  isplitl []
  · iapply Hput $$ %foreverV %q %iprop(True)
    · ipureintro
      exact forever_taskClass
    · itrivial
  iintro %v -
  hl_pures
  iapply cwp_seq
  iapply cwp_wand
  isplitl [Hc]
  · iapply task_run hNS (decr_taskClass (Nx := Nx) hr hNxS n) $$ Hq
    isplitl [Hc]
    · iexists 0
      iexact Hc
    · iexact Hflag
  iintro %v -
  hl_pures
  iapply wait_spec hNxS $$ Hflag

end Main

/-! ## The closed world -/

/-- No application labels (the closed instance uses native invariants only). -/
abbrev NoLabels : Type → Type := fun _ => Empty

/-- The decoder of the closed instance: there is no application label to interpret. -/
def noLabelDec : (r : Nat) → NoLabels (Carrier QBase NoLabels r) → QProp Nat NoLabels :=
  fun _ u => nomatch u

/-- The closed-world statement: from the empty heap, however the main thread, the worker and the
tasks interleave, no thread of `main n` is ever stuck, and if the main thread returns, it returns
`1` (`cwp_adequacy`, at the ranks `Nat`, over the whole domain, with the queue at rank `1` and the
flag at rank `0`, both in the namespace of all the local names). -/
theorem main_safe (n : Int) (es' : List Exp) (σ' : State)
    (hsteps : ([hl(v(&mainV) #n)], (default : State)) -·->ₜₚ* (es', σ')) :
    (∀ e' ∈ es', NotStuck (e', σ')) ∧ (∀ v, es'.head? = some (ofVal v) → v = hl_val(#1)) := by
  refine cwp_adequacy (S := NSet.univ) (d := dec noLabelDec)
    (b := ((HeapCam.auth (heapOf default), unit) : QBase)) (φ := fun v => v = hl_val(#1))
    ⟨HeapCam.auth_valid _, unit_valid⟩ ?_ es' σ' hsteps
  iintro Hσ
  imodintro
  isplitl [Hσ]
  · rw [stateInterp_eq, heapInterp_eq]
    iexact Hσ
  · iapply main_spec (r := 1) (N := fun _ => True) (Nx := fun _ => True) Nat.zero_lt_one
      exists_not_mem nspace_subset_univ exists_not_mem nspace_subset_univ n

end TaskQueue
end NoStepIndex

end
