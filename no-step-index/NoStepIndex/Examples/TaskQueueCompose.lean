import NoStepIndex.Examples.TaskQueueStatic

/-! # Two task queues whose tasks call each other

The queue of `Examples/TaskQueue.lean` is a library: its tasks are specified against an ambient
interface `J`, its invariant stores them against `J`, and its implementation is stated once for
every composable `J` (`queue_implements`). This file composes two queues `q₁`, `q₂` of the same
rank `r` whose tasks call each other: the callbacks cross the libraries.

    ping  := λ p, put (snd p) (pong, p)                          -- p = (q₁, q₂), stored in q₁
    pong  := λ p, runTask (fst p); put (fst p) (helper2, fst p)  -- stored in q₂
    main2 := λ _, let q₁ := init #(); let q₂ := init #();
               put q₁ (ping, (q₁, q₂)); runTask q₁; runTask q₂; #()

(`pingV`, `pongV`, `main2V`; `helper2` is the task of `Examples/TaskQueueClient.lean` that runs
two tasks of its queue.) `main2` creates the two queues with their workers, puts `ping` into
`q₁`, runs a task of `q₁` and then one of `q₂`. When `ping` runs, it puts `pong` into `q₂`; when
`pong` runs, it runs a task of `q₁` and puts `helper2` into `q₁`.

**Per instance**, the two queues are one client against the union of their interfaces

    J  :=  queueIface r q₁ ∪ queueIface r q₂

at the level `r`, linked with both implementations at once (`queue_link_union`). The invariant of
`q₁` stores tasks against `J`, which mentions `q₂`, so it can be allocated only once `q₂` exists.
But `init` allocates the invariant of its queue and forks the queue's worker when it creates the
queue (`init_spec_of_worker`): the worker of `q₁` is forked before `q₂` exists. So **two queues
whose tasks call each other cannot be created by `init` with the per-instance interface**, and
`queue_link_union` has no closed program of its own.

**The static library** of `Examples/TaskQueueStatic.lean` has no such order: its interface
`queueLibIface r γ` is fixed before the program runs, creation is a call that returns a token,
and every queue stores tasks against the interface of the library. So the closed program is
**one proof against the static library** (`main2_spec`): the two creations by the rule of `init`
(`pwp_init`, which gives the tokens of `q₁` and `q₂`), then the bridge `pwp_of_queue`, once per
queue, to the interface `queueIface r q₂ ∪ (queueIface r q₁ ∪ queueLibIface r γ)`, which contains
`J`; against `J` the rest is the per-instance client part, with the per-instance task lemmas
(`ping_spec`, `pong_spec`), not proved again.

## What each part tests

* **Callbacks across the libraries.** `ping`, a task stored in `q₁`, calls `put` of `q₂`, and
  `pong`, a task stored in `q₂`, calls `runTask` and `put` of `q₁` (`ping_spec`, `pong_spec`).
  Each is specified against any composable `J` that contains both interfaces; the rule of each
  call is the client rule of its queue against the ambient interface (`pwp_put`, `pwp_runTask`,
  through `CallSpec.pwp_call_sub`), the containment found by instance search (`Iface.Sub`).
* **Calls in non-tail position.** In `main2` the calls `put q₁ …` and `runTask q₁` (of the first
  queue) and `runTask q₂` (of the second) are followed by more code; so is `runTask (fst p)`, a
  call of `q₁`, in `pong`. Each is focused by the bind rule against the ambient interface
  (`pwp_seq`; the union of composable interfaces is composable).
* **Reuse from the one-queue world.** `helper2`'s specification is proved once, against the
  interface of one queue (`helper2_spec`); `pong` hands it to `put` of `q₁` against `J` by
  `helper2_spec_sub`, which is `pwp_sub_iface` applied to it: no new proof.
* **Simultaneous linking, per instance.** The two implementations are linked at once by
  `CallSpec.pwpAt_link_union` from `queue_implements` used twice (`queue_link_union`): a callback
  of either queue may call both. No new proof about the queue's code.
* **The per-instance proofs, against the static library.** `main2_spec` uses the bridge
  `pwp_of_queue` twice (the interface of the library frames persistent propositions,
  `persFrame_queueLib`, and so do its unions with the interfaces of queues), then
  `pwp_sub_iface` to `J`, where the per-instance rules and task lemmas apply, the containments
  found by instance search.
* **The closed program.** `main2_spec_cut`: from the authority of the empty registry `γ`, a closed
  judgment at every level `b` above `Rank.succ r`, against every interface and at every hypothesis
  (`queueLib_closed`, then `pwpAt_mono`). `main2_safe` (`pwpAt_adequacy_init`, from the empty
  heap, at the ranks `Nat` with no application labels: the queues at rank `0`, the master
  invariant of the library at rank `1`, the level `2`): no thread of any reachable configuration
  is stuck (the main thread, the two workers and the tasks they run), and a value returned by the
  main thread is `#()`.

Safety only (partial `pwp`). -/

noncomputable section

namespace NoStepIndex
namespace TaskQueue
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State BaseLit)
open ToVal (ofVal)
open HeapLangNotation
open TaskQueueStatic (queueLibIface pwp_init pwp_of_queue queueLib_closed)

/-! ## Programs -/

/-- A task of the second queue, at `p = (q₁, q₂)`: run a task of the first queue (a call in
non-tail position), then put `helper2` into the first queue. -/
def pongV : Val :=
  hl_val(λ p, v(&runTaskV) (fst(p)); v(&putV) (fst(p)) (v(&helper2V), fst(p)))

/-- A task of the first queue, at `p = (q₁, q₂)`: put `pong` into the second queue. -/
def pingV : Val := hl_val(λ p, v(&putV) (snd(p)) (v(&pongV), p))

/-- The main program: create two queues with their workers, put `ping` into the first, run a task
of the first queue and then one of the second. -/
def main2V : Val := hl_val(λ _,
  let q₁ := v(&initV) #();
  let q₂ := v(&initV) #();
  v(&putV) q₁ (v(&pingV), (q₁, q₂));
  v(&runTaskV) q₁;
  v(&runTaskV) q₂;
  #())

variable {I : Type} [Rank I] {U : Type → Type}

/-! ## The tasks, against any interface that contains both queues -/

section Tasks

variable [InvGS I QBase U] {r : I} {q₁ q₂ : Val} {J : QIface I U} [J.Composable]

/-- `pong` satisfies the specification of a task against every composable interface that
contains the interface of the first queue: the call `runTask` of the first queue in non-tail
position, then the call `put` of the first queue with `helper2`, whose specification against
`J` is the one-queue specification moved by `pwp_sub_iface` (`helper2_spec_sub`). -/
theorem pong_spec [Iface.Sub (queueIface r q₁) J] :
    ⊢ taskWp r J pongV hl_val((&q₁, &q₂)) := by
  hl_rec
  hl_pures
  iapply pwp_seq
  iapply pwp_runTask (r := r) (q := q₁) (NSet.Subset.refl _)
  iintro %v
  hl_pures
  iapply pwp_put (r := r) (q := q₁) (f := helper2V) (a := q₁)
  isplitl []
  · iright
    iapply helper2_spec_sub
  · itrivial

/-- `ping` satisfies the specification of a task against every composable interface that
contains the interfaces of both queues: the call `put` of the second queue, with `pong`, whose
specification calls the first queue (`pong_spec`). -/
theorem ping_spec [Iface.Sub (queueIface r q₁) J] [Iface.Sub (queueIface r q₂) J] :
    ⊢ taskWp r J pingV hl_val((&q₁, &q₂)) := by
  hl_rec
  hl_pures
  iapply pwp_put (r := r) (q := q₂) (f := pongV) (a := hl_val((&q₁, &q₂)))
  isplitl []
  · iright
    iapply pong_spec
  · itrivial

end Tasks

/-! ## Linking the two queues simultaneously, per instance -/

section Link

variable [InvGS I QBase U] {r b : I} {N₁ N₂ : Name → Prop} {q₁ q₂ : Val}

/-- **Linking two queues simultaneously.** A program at the level `r` against the union of the
interfaces of two queues, with the handles of both queues whose tasks are against that union, is
a closed program at every level `b` above `r`: `CallSpec.pwpAt_link_union` with
`queue_implements` used twice. A task of either queue may call both. No closed program uses it:
the handles of two such queues cannot both come from `init`, which allocates the invariant of the
first queue, whose tasks are against an interface that mentions the second, before the second
exists (`main2_spec` is against the static library instead). -/
theorem queue_link_union (h : r < b) {e : Exp} {Φ : Val → QProp I U} :
    iprop(isQueue r N₁ q₁ (queueIface r q₁ ∪ queueIface r q₂) ∗
        isQueue r N₂ q₂ (queueIface r q₁ ∪ queueIface r q₂)) ∗
      pwpAt r (queueIface r q₁ ∪ queueIface r q₂) ⊥ (cut r) e Φ ⊢
      pwpAt b ∅ ⊥ (cut b) e Φ :=
  CallSpec.pwpAt_link_union h queue_implements queue_implements (union_cut_nspace_subset_cut h)

end Link

/-! ## The main program, one client of the static library -/

section Main

variable [InvGS I QBase U] {r b : I} {γ : Nat} {N M : Name → Prop}

/-- **The main program, one proof against the static library.** At the level `r` against the
interface of the queue library: the two creations are calls of the library (`pwp_init`), which
give the tokens of `q₁` and `q₂`; the bridge `pwp_of_queue`, once per queue, moves to the
interface `queueIface r q₂ ∪ (queueIface r q₁ ∪ queueLibIface r γ)`, which contains the union
`queueIface r q₁ ∪ queueIface r q₂` of the interfaces of the two queues (`pwp_sub_iface`). Against
that union the rest is the per-instance client part: it puts `ping` into the first queue
(`ping_spec`, a task that calls both queues) and runs a task of each queue, every call in
non-tail position. (The bind rule asks for a composable interface; instance search does not find
the composability of the three-fold union within its default size bound, hence the step to the
union of the two queues.) -/
theorem main2_spec :
    ⊢ pwpAt r (queueLibIface (U := U) r γ) ⊥ (cut r) hl(v(&main2V) #())
      (fun v => iprop(⌜v = hl_val(#())⌝)) := by
  hl_rec
  hl_bind
  iapply pwp_init r (γ := γ)
  iintro %q₁ #Htok₁
  hl_pures
  hl_bind
  iapply pwp_init r (γ := γ)
  iintro %q₂ #Htok₂
  hl_pures
  iapply pwp_of_queue r (γ := γ) (q := q₁)
  isplitr
  · iexact Htok₁
  iapply pwp_of_queue r (γ := γ) (q := q₂)
  isplitr
  · iexact Htok₂
  iapply pwp_sub_iface (J := queueIface r q₁ ∪ queueIface r q₂)
  iapply pwp_seq
  iapply pwp_put (r := r) (q := q₁) (f := pingV) (a := hl_val((&q₁, &q₂)))
  isplitl []
  · iright
    iapply ping_spec
  hl_pures
  iapply pwp_seq
  iapply pwp_runTask (r := r) (q := q₁) (NSet.Subset.refl _)
  iintro %v
  hl_pures
  iapply pwp_seq
  iapply pwp_runTask (r := r) (q := q₂) (NSet.Subset.refl _)
  iintro %v
  hl_pures
  hl_value
  ipureintro; rfl

/-- The main program, closed: from the authority of the empty registry `γ`, at every level `b`
above the rank `Rank.succ r` of the master invariant of the library, against every interface and
at every hypothesis (`queueLib_closed`, which allocates the master invariant and links the
library, then the rule for levels, `pwpAt_mono`). -/
theorem main2_spec_cut (hb : Rank.succ r < b) (hN : ∀ l : List Name, ∃ i, i ∉ l ∧ N i)
    (hM : ∀ l : List Name, ∃ i, i ∉ l ∧ M i) {J : QIface I U} {X : Cfg I U → QProp I U} :
    tokAuth γ [] ⊢
      pwpAt b J X (cut b) hl(v(&main2V) #()) (fun v => iprop(⌜v = hl_val(#())⌝)) :=
  (sep_emp.2.trans (sep_mono_right main2_spec)).trans
    ((queueLib_closed (N := N) (M := M) hb hN hM).trans
      (pwpAt_mono Rank.le_rfl (Iface.empty_le J) (NSet.Subset.refl _)))

end Main

/-! ## The closed world -/

/-- Every finite list of local names misses an even name. -/
theorem exists_not_mem_even (l : List Name) : ∃ i, i ∉ l ∧ i % 2 = 0 := by
  obtain ⟨i, hi, -⟩ := exists_not_mem (l.map (· / 2))
  refine ⟨2 * i, fun h => hi (List.mem_map.2 ⟨2 * i, h, ?_⟩), ?_⟩
  · show (2 * i : Nat) / 2 = i
    omega
  · show (2 * i : Nat) % 2 = 0
    omega

/-- Every finite list of local names misses an odd name. -/
theorem exists_not_mem_odd (l : List Name) : ∃ i, i ∉ l ∧ i % 2 = 1 := by
  obtain ⟨i, hi, -⟩ := exists_not_mem (l.map (· / 2))
  refine ⟨2 * i + 1, fun h => hi (List.mem_map.2 ⟨2 * i + 1, h, ?_⟩), ?_⟩
  · show (2 * i + 1 : Nat) / 2 = i
    omega
  · show (2 * i + 1 : Nat) % 2 = 1
    omega

/-- The closed-world statement for two queues: from the empty heap, however the main thread, the
workers of the two queues and the tasks they run interleave, no thread of any reachable
configuration of `main2 ()` is stuck, and if the main thread returns, it returns `#()`
(`pwpAt_adequacy_init` at the ranks `Nat` with no application labels, at the level `2`: the
queues at rank `0`, the master invariant of the library at rank `1`, the registry `0` taken from
the free registries of the initial base, the master invariant allocated and the library linked by
`queueLib_closed`). -/
theorem main2_safe (es' : List Exp) (σ' : State)
    (hsteps : ([hl(v(&main2V) #())], (default : State)) -·->ₜₚ* (es', σ')) :
    (∀ e' ∈ es', NotStuck (e', σ')) ∧ (∀ v, es'.head? = some (ofVal v) → v = hl_val(#())) := by
  letI : InvGS Nat QBase NoLabels := ⟨noLabelDec⟩
  refine pwpAt_adequacy_init (I := Nat) (B := QBase) (U := NoLabels) (b := 2)
    (φ := fun v => v = hl_val(#())) (heapInit_tokFree_valid (heapOf default) []) ?_ es' σ' hsteps
  refine (ownM_heapInit_tokFree List.nodup_nil (fun _ h => nomatch h)).trans ?_
  iintro ⟨Hσ, -, Hfree⟩
  ihave ⟨-, Hauth⟩ := TokenG.tokFree_take (γ := 0) List.not_mem_nil $$ Hfree
  imodintro
  isplitl [Hσ]
  · iexact Hσ
  · iapply queueLib_closed (r := 0) (N := fun _ => True) (M := fun _ => True)
      (Nat.lt_succ_self 1) exists_not_mem exists_not_mem
    isplitl [Hauth]
    · iexact Hauth
    · iapply main2_spec

end TaskQueue
end NoStepIndex

end
