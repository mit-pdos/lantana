import NoStepIndex.Examples.TaskQueue

/-! # Clients of the task queue: a reentrant task, a self-putting task, helpers

Tasks of the queue of `Examples/TaskQueue.lean`, each a closure whose argument carries the
queue, and a main program that puts them into one queue and is safe from the empty heap.

    decr    := rec decr arg := let q := …; let x := …; let c := …; let n := snd arg;
                 if n ≤ #0 then x ← #1 else (c ← !c + #1; put q (decr, (((q, x), c), n - #1)))
    forever := rec f q := put q (f, q)
    helper  := λ q, runTask q
    helper2 := λ q, runTask q; runTask q
    wait    := rec w x := let y := !x; if y = #1 then y else w x
    main    := λ n, let q := init #(); let x := ref #0; let c := ref #0;
                 put q (helper, q); put q (forever, q); decr (((q, x), c), n); wait x

Every task is verified in the smallest world: over the cut at the rank `r` of the queue, against
the interface of the queue alone (`taskWp D r (queueIface r q)`), with the rules of the two
calls (`pwp_put`, `pwp_runTask`, at any coinduction hypothesis) and the ordinary rules of `pwp`.
No handle of the queue is used.

| task | from | proof |
|---|---|---|
| `decr` at `(((q, x), c), n)` | its counter `c`, the flag invariant | induction, or coinduction |
| `forever` at `q` | nothing | coinduction |
| `helper` at `q` | nothing | the call `runTask` |
| `helper2` at `q` | nothing | the call `runTask`, twice |

* **`decr`**, Lantana's reentrant task: it owns its private counter (a spatial resource that
  travels through the queue) and uses the flag invariant, of rank zero, so the queue is at a
  rank `r > 0` (`hr`). Its body (`decr_pwp`) puts `decr` at `n - 1` by the rule of `put`, which
  asks for the weakest precondition of that task: by the induction hypothesis (`decr_spec`,
  induction on `n`; the role of the Löb induction of Lantana's `decrReentrant_spec`) or by the
  coinduction hypothesis (`decr_spec_coind`, `pwp_pcoind`).
* **`forever`** puts itself back unconditionally. It has no well-founded justification; it is
  verified by the coinduction of `pwp` (`forever_spec`): the task handed to `put` is the
  coinduction hypothesis.
* **`helper`** runs another task of the queue (`helper_spec`). **`helper2`** runs two, the first
  in the evaluation context `□; runTask q` (`helper2_spec`): a call of the interface may occur
  anywhere.
* **In every larger interface.** The composition layer moves each specification, with no new
  proof, to every interface that contains the interface of the queue (`decr_spec_sub`,
  `forever_spec_sub`, `helper_spec_sub`, `helper2_spec_sub`, by `pwp_sub`): such a task can be
  stored in a queue that is one component of a bigger program, whose invariant stores tasks
  against the program's whole interface (`Examples/TaskQueueCompose.lean`).
* **`main`** creates the queue with its worker at the host (`init_spec`, the one-queue case: the
  invariant stores tasks against the interface of the queue alone); the rest of the
  program is a client of the queue, linked with it (`queue_link`): it puts `helper` and
  `forever`, calls `decr` directly, and waits for the flag (`wait_spec`, a closed proof, used
  against the interface by `pwp_of_empty`). `main_spec`: `main n` returns `1`; `main_safe`
  (`pwp_adequacy`, from the empty heap, at the ranks `Nat`, the queue at rank 1, the flag at
  rank 0, over the host domain of the queue): no thread of any reachable configuration is stuck
  (the main thread, the worker, and the tasks it runs, `decr`'s successors included), and a
  value returned by the main thread is `1`.

Safety only (partial `pwp`): `wait` may spin for ever, and nothing says that the worker ever runs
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

/-- A task that runs two other tasks of the queue: its first call of `runTask` is not in tail
position. -/
def helper2V : Val := hl_val(λ q, v(&runTaskV) q; v(&runTaskV) q)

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
theorem waitHyp_pwp (hNxS : NSet.Subset (nspace Rank.zero Nx) S) (a : Cfg I U) :
    waitHyp S Nx x a ⊢ pwp S (dec D) ∅ (waitHyp S Nx x) a.1 a.2.1 a.2.2 := by
  iintro ⟨%ha, #Hx⟩
  subst ha
  hl_rec
  hl_bind
  imod invP_acc (D := D) hNxS hNxS $$ Hx with ⟨⟨%v, Hv⟩, Hclose⟩
  iapply pwp_load $$ Hv
  iintro Hv
  imod Hclose $$ [Hv]
  · iexists v
    iexact Hv
  imodintro
  hl_pures
  iapply pwp_pure_reshape (hp := Iris.HeapLang.instPureExecEqOp) (compareSafe_one v)
  cases h : (v == hl_val(#1))
  · iapply pwp_pure_reshape_coind trivial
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
    flagInv Nx x ⊢ pwp S (dec D) ∅ ⊥ S hl(v(&waitV) #x) (fun v => iprop(⌜v = hl_val(#1)⌝)) := by
  iintro #Hx
  iapply pwp_pcoind (waitHyp_pwp (D := D) hNxS)
  isplitr
  · ipureintro; rfl
  · iexact Hx

end Flag

/-! ## The tasks, against the interface of the queue -/

section Tasks

variable {D : (r : I) → U (Carrier QBase U r) → QProp I U} {r : I}
  {Nx : Name → Prop} {q : Val} {x c : Loc}

variable (Nx x c) in
/-- The resource of `decr`: its private counter, and the handle of the flag invariant (of rank
zero). -/
abbrev decrRes : QProp I U := iprop((∃ m : Int, c ↦ hl_val(#m)) ∗ flagInv Nx x)

/-- The body of `decr` with the argument `n`, under a coinduction hypothesis `X`: set the flag
(opening its invariant), or bump the counter and put the successor task `decr` at `n - 1` by
the rule of `put`, given that task's weakest precondition (`hX`: in `X` or in `pwp`). -/
theorem decr_pwp {X : Cfg I U → QProp I U} (hNx : NSet.Subset (nspace Rank.zero Nx) (cut r))
    {n : Int}
    (hX : ¬n ≤ 0 → decrRes Nx x c ⊢
      iprop(X (cut r, hl(v(&decrV) v(&(decrArg q x c (n - 1)))), fun _ => iprop(True)) ∨
        pwp (cut r) (dec D) (queueIface r q) X (cut r)
          hl(v(&decrV) v(&(decrArg q x c (n - 1)))) (fun _ => iprop(True)))) :
    decrRes Nx x c ⊢ pwp (cut r) (dec D) (queueIface r q) X (cut r)
      hl(v(&decrV) v(&(decrArg q x c n))) (fun _ => iprop(True)) := by
  iintro ⟨⟨%m, Hc⟩, #Hx⟩
  hl_rec
  hl_pures
  by_cases hn : n ≤ 0
  · isimp only [decide_eq_true hn]
    hl_pures
    iapply pwp_of_bot
    imod invP_acc (D := D) hNx hNx $$ Hx with ⟨⟨%v, Hv⟩, Hclose⟩
    iapply pwp_store $$ Hv
    iintro Hv
    imod Hclose $$ [Hv]
    · iexists _
      iexact Hv
    imodintro
    itrivial
  · isimp only [decide_eq_false hn]
    hl_pures
    hl_bind
    iapply pwp_load $$ Hc
    iintro Hc
    hl_pures
    hl_bind
    iapply pwp_store $$ Hc
    iintro Hc
    hl_pures
    iapply pwp_put (r := r) (f := decrV) (a := decrArg q x c (n - 1))
    isplitl [Hc]
    · iapply hX hn
      isplitl [Hc]
      · iexists m + 1
        iexact Hc
      · iexact Hx
    · itrivial

/-- `decr` with every argument `n` satisfies the specification of a task, by induction on `n`
(through `n.toNat`): `decr` at `n` puts `decr` at `n - 1`, whose weakest precondition is the
induction hypothesis. No coinduction is needed: the self-reference of `decr` is well
founded. -/
theorem decr_spec (hNx : NSet.Subset (nspace Rank.zero Nx) (cut r)) (n : Int) :
    decrRes Nx x c ⊢ taskWp D r (queueIface r q) decrV (decrArg q x c n) := by
  induction h : n.toNat generalizing n with
  | zero =>
    exact (decr_pwp (X := fun a => pwp (cut r) (dec D) (queueIface r q) ⊥ a.1 a.2.1 a.2.2) hNx
      fun hn => absurd (by omega) hn).trans pwp_idem
  | succ k ih =>
    exact (decr_pwp (X := fun a => pwp (cut r) (dec D) (queueIface r q) ⊥ a.1 a.2.1 a.2.2) hNx
      fun _ => (ih (n - 1) (by omega)).trans or_intro_l).trans pwp_idem

variable (r Nx q x c) in
/-- The coinduction hypothesis of `decr`: its call at any argument `n`, with its resource. -/
abbrev decrHyp : Cfg I U → QProp I U := fun a =>
  iprop(∃ n : Int, ⌜a = (cut r, hl(v(&decrV) v(&(decrArg q x c n))), fun _ => iprop(True))⌝ ∗
    decrRes Nx x c)

/-- One call of `decr`: the successor task handed to `put` is the coinduction hypothesis. -/
theorem decrHyp_pwp (hNx : NSet.Subset (nspace Rank.zero Nx) (cut r)) (a : Cfg I U) :
    decrHyp r Nx q x c a ⊢
      pwp (cut r) (dec D) (queueIface r q) (decrHyp r Nx q x c) a.1 a.2.1 a.2.2 := by
  iintro ⟨%n, %ha, H⟩
  subst ha
  have hnext : ¬n ≤ 0 → decrRes Nx x c ⊢
      iprop(decrHyp r Nx q x c
          (cut r, hl(v(&decrV) v(&(decrArg q x c (n - 1)))), fun _ => iprop(True)) ∨
        pwp (cut r) (dec D) (queueIface r q) (decrHyp r Nx q x c) (cut r)
          hl(v(&decrV) v(&(decrArg q x c (n - 1)))) (fun _ => iprop(True))) := fun _ => by
    iintro H
    ileft
    iexists n - 1
    isplitr
    · ipureintro; rfl
    · iexact H
  iapply decr_pwp hNx hnext $$ H

/-- The same by coinduction (`pwp_pcoind`), with the family of `decr` at every argument and no
induction on `n`. -/
theorem decr_spec_coind (hNx : NSet.Subset (nspace Rank.zero Nx) (cut r)) (n : Int) :
    decrRes Nx x c ⊢ taskWp D r (queueIface r q) decrV (decrArg q x c n) := by
  iintro H
  iapply pwp_pcoind (decrHyp_pwp (D := D) hNx)
  iexists n
  isplitr
  · ipureintro; rfl
  · iexact H

variable (r q) in
/-- The coinduction hypothesis of the self-putting task: its call. -/
abbrev foreverHyp : Cfg I U → QProp I U := fun a =>
  iprop(⌜a = (cut r, hl(v(&foreverV) v(&q)), fun _ => iprop(True))⌝)

/-- One call of the self-putting task: the task handed to `put` is the coinduction
hypothesis. -/
theorem foreverHyp_pwp (a : Cfg I U) :
    foreverHyp r q a ⊢ pwp (cut r) (dec D) (queueIface r q) (foreverHyp r q) a.1 a.2.1 a.2.2 := by
  iintro %ha
  subst ha
  hl_rec
  hl_pures
  iapply pwp_put (r := r) (f := foreverV) (a := q)
  isplitl []
  · ileft
    ipureintro; rfl
  · itrivial

/-- The self-putting task satisfies the specification of a task, by the coinduction of `pwp`. It
has no well-founded justification: it puts itself back for ever. -/
theorem forever_spec : ⊢ taskWp D r (queueIface r q) foreverV q := by
  iapply pwp_pcoind (foreverHyp_pwp (D := D))
  ipureintro; rfl

/-- The helper satisfies the specification of a task: after its β-step it is at the call
`runTask`. -/
theorem helper_spec : ⊢ taskWp D r (queueIface r q) helperV q := by
  hl_rec
  iapply pwp_runTask (NSet.Subset.refl _)
  iintro %v
  itrivial

/-- The second helper satisfies the specification of a task: its first call of `runTask` is in
the evaluation context `□; runTask q`, focused by the bind rule (`pwp_seq`). -/
theorem helper2_spec : ⊢ taskWp D r (queueIface r q) helper2V q := by
  hl_rec
  iapply pwp_seq
  iapply pwp_runTask (NSet.Subset.refl _)
  iintro %v
  iapply pwp_runTask (NSet.Subset.refl _)
  iintro %v
  itrivial

/-! ### The tasks in every larger interface

The specifications above are in the smallest world: over the cut at `r`, against the interface
of the queue alone. A task stored in a queue whose ambient interface is larger (the queue is a
component of a bigger program, with other components that the task does not call) needs its
specification against that interface. The composition layer gives it with no new proof: a
specification against a composable interface is one against every interface that contains it
(`pwp_sub`, with the trivial extension of the world). -/

variable {J : QIface I U} [Iface.Sub (queueIface r q) J]

/-- `decr_spec` against every interface that contains the interface of the queue: `pwp_sub`
from the specification against the interface of the queue alone. -/
theorem decr_spec_sub (hNx : NSet.Subset (nspace Rank.zero Nx) (cut r)) (n : Int) :
    decrRes Nx x c ⊢ taskWp D r J decrV (decrArg q x c n) :=
  (decr_spec hNx n).trans (pwp_sub (.refl _ _) (NSet.Subset.refl _))

/-- `forever_spec` against every interface that contains the interface of the queue
(`pwp_sub`). -/
theorem forever_spec_sub : ⊢ taskWp D r J foreverV q :=
  forever_spec.trans (pwp_sub (.refl _ _) (NSet.Subset.refl _))

/-- `helper_spec` against every interface that contains the interface of the queue
(`pwp_sub`). -/
theorem helper_spec_sub : ⊢ taskWp D r J helperV q :=
  helper_spec.trans (pwp_sub (.refl _ _) (NSet.Subset.refl _))

/-- `helper2_spec` against every interface that contains the interface of the queue
(`pwp_sub`): the two calls of `runTask` of the queue, one of them in an evaluation context, are
calls of the larger interface. -/
theorem helper2_spec_sub : ⊢ taskWp D r J helper2V q :=
  helper2_spec.trans (pwp_sub (.refl _ _) (NSet.Subset.refl _))

end Tasks

/-! ## The main program -/

section Main

variable {D : (r : I) → U (Carrier QBase U r) → QProp I U} [Stratified D] {r : I}
  {N Nx : Name → Prop}

/-- The main program returns `1`. The queue is created with its worker at the host
(`init_spec`). The rest of the program is a client of the queue, verified against its interface
over the cut at `r` and linked with it (`queue_link`): the helper and the self-putting task go
into the queue by the rule of `put`, `decr` is called directly, and `wait` returns the flag once
it is `1`. The queue has a rank `r` above zero (`hr`), the flag rank zero. -/
theorem main_spec (hr : Rank.zero < r) (hN : ∀ l : List Name, ∃ i, i ∉ l ∧ N i)
    (hNx : ∀ l : List Name, ∃ i, i ∉ l ∧ Nx i) (n : Int) :
    ⊢ pwp (hostDom r N) (dec D) ∅ ⊥ (hostDom r N) hl(v(&mainV) #n)
      (fun v => iprop(⌜v = hl_val(#1)⌝)) := by
  have hNxS : NSet.Subset (nspace Rank.zero Nx) (cut r) := nspace_subset_cut hr
  hl_rec
  hl_bind
  iapply pwp_wand
  isplitl []
  · iapply init_spec (D := D) (r := r) hN
  iintro %q #Hq
  iapply queue_link
  isplitr
  · iexact Hq
  hl_pures
  hl_bind
  iapply pwp_alloc
  iintro %x Hx
  hl_pures
  hl_bind
  iapply pwp_alloc
  iintro %c Hc
  hl_pures
  imod invP_alloc (D := D) (E := cut r) (P := iprop(∃ v : Val, x ↦ v)) hNx hNxS $$ [Hx]
    with #Hflag
  · iexists _
    iexact Hx
  iapply pwp_seq
  iapply pwp_put (r := r)
  isplitl []
  · iright
    iapply helper_spec
  hl_pures
  iapply pwp_seq
  iapply pwp_put (r := r)
  isplitl []
  · iright
    iapply forever_spec
  hl_pures
  iapply pwp_seq
  iapply pwp_wand
  isplitl [Hc]
  · iapply decr_spec hNxS n
    isplitl [Hc]
    · iexists 0
      iexact Hc
    · iexact Hflag
  iintro %v -
  hl_pures
  iapply pwp_of_empty
  iapply wait_spec hNxS $$ Hflag

end Main

/-! ## The closed world -/

/-- No application labels (the closed instance uses native invariants only). -/
abbrev NoLabels : Type → Type := fun _ => Empty

/-- The decoder of the closed instance: there is no application label to interpret. -/
def noLabelDec : (r : Nat) → NoLabels (Carrier QBase NoLabels r) → QProp Nat NoLabels :=
  fun _ u => nomatch u

/-- With no application labels the interpretation is stratified. -/
instance noLabelDec_stratified : Stratified noLabelDec := ⟨fun _ u => nomatch u⟩

/-- The closed-world statement: from the empty heap, however the main thread, the worker and the
tasks interleave, no thread of `main n` is ever stuck, and if the main thread returns, it returns
`1` (`pwp_adequacy`, at the ranks `Nat`, over the host domain of the queue, with the queue at rank
`1` and the flag at rank `0`, both in the namespace of all the local names). -/
theorem main_safe (n : Int) (es' : List Exp) (σ' : State)
    (hsteps : ([hl(v(&mainV) #n)], (default : State)) -·->ₜₚ* (es', σ')) :
    (∀ e' ∈ es', NotStuck (e', σ')) ∧ (∀ v, es'.head? = some (ofVal v) → v = hl_val(#1)) := by
  refine pwp_adequacy (S := hostDom (I := Nat) 1 fun _ => True) (d := dec noLabelDec)
    (b := ((HeapCam.auth (heapOf default), unit) : QBase)) (φ := fun v => v = hl_val(#1))
    ⟨HeapCam.auth_valid _, unit_valid⟩ ?_ es' σ' hsteps
  iintro Hσ
  imodintro
  isplitl [Hσ]
  · rw [stateInterp_eq, heapInterp_eq]
    iexact Hσ
  · iapply main_spec (r := 1) (N := fun _ => True) (Nx := fun _ => True) Nat.zero_lt_one
      exists_not_mem exists_not_mem n

end TaskQueue
end NoStepIndex

end
