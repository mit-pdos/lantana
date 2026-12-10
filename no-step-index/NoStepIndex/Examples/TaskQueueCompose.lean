import NoStepIndex.Examples.TaskQueueClient

/-! # Two task queues whose tasks call each other

The queue of `Examples/TaskQueue.lean` is a library: its tasks are specified against an ambient
interface `J`, its invariant stores them against `J`, and its implementation is stated once for
every composable `J` (`queue_implements`). This file composes two queues `q₁`, `q₂` of the same
rank `r`, in the namespaces `N₁`, `N₂`, into one program verified against the union of their
interfaces

    J  :=  queueIface r q₁ ∪ queueIface r q₂

over the cut at `r`, and linked with both implementations at once. A task of one queue calls the
other: the callbacks cross the libraries. The program is the smallest one that exercises the
composition layer (`Program/Compose.lean`, `Tower/Compose.lean`) on the queue:

    ping  := λ p, put (snd p) (pong, p)                          -- p = (q₁, q₂), stored in q₁
    pong  := λ p, runTask (fst p); put (fst p) (helper2, fst p)  -- stored in q₂
    main2 := λ _, let q₁ := newQueue #(); let q₂ := newQueue #();
               put q₁ (ping, (q₁, q₂)); runTask q₁; runTask q₂; #()

(`pingV`, `pongV`, `main2V`; `helper2` is the task of `Examples/TaskQueueClient.lean` that runs
two tasks of its queue.) `main2` puts `ping` into `q₁` and runs it: `ping` puts `pong` into `q₂`;
`main2` runs it: `pong` runs a task of `q₁` and puts `helper2` into `q₁`.

## What each part tests

* **Callbacks across the libraries.** `ping`, a task stored in `q₁`, calls `put` of `q₂`, and
  `pong`, a task stored in `q₂`, calls `runTask` and `put` of `q₁` (`ping_spec`, `pong_spec`).
  Each is specified against any composable `J` that contains both interfaces; the rule of each
  call is the client rule of its queue against the ambient interface (`pwp_put`, `pwp_runTask`,
  through `CallSpec.pwp_call_sub`), the containment found by instance search (`Iface.Sub`).
* **Calls in non-tail position.** In `main2` the calls `put q₁ …` and `runTask q₁` (of the first
  queue) and `runTask q₂` (of the second) are followed by more code; so is `runTask (fst p)`, a
  call of `q₁`, in `pong`. Each is focused by the bind rule against the union interface
  (`pwp_seq`; the union of composable interfaces is composable).
* **Reuse from the one-queue world.** `helper2`'s specification is proved once, against the
  interface of one queue (`helper2_spec`); `pong` hands it to `put` of `q₁` against `J` by
  `helper2_spec_sub`, which is `pwp_sub_iface` applied to it: no new proof.
* **Allocation after both components exist.** The invariant of `q₁` stores tasks against `J`,
  which mentions `q₂`. So both queues are created first by their physical constructor
  (`newQueue_spec`, `queueRaw`), and both invariants are then allocated at `J`
  (`isQueue_alloc`, twice).
* **Simultaneous linking.** The two implementations are linked at once by
  `CallSpec.pwp_link_union_iface_union` from `queue_implements` used twice (`queue_link_union`):
  a callback of either queue may call both. No new proof about the queue's code.
* **The closed program and its lifts.** `main2_spec` is a closed `pwp … ∅ ⊥ …` over the host
  domain `cut r ∪ (nspace r N₁ ∪ nspace r N₂)` (`hostDom2`); `main2_spec_cut` moves it to every
  cut `cut b` with `r < b`, against every interface and at every hypothesis, by `pwp_weaken` with
  the extension of worlds `subWorld_host_union` (`Tower/Compose.lean`); `main2_safe` feeds it to
  adequacy (`pwp_adequacy`, from the empty heap, at the ranks `Nat`, both queues at rank 0, in the
  even and the odd local names): no thread of any reachable configuration is stuck, and a value
  returned by the main thread is `#()`.

Safety only (partial `pwp`); no worker is forked: `main2` runs the tasks itself. -/

noncomputable section

namespace NoStepIndex
namespace TaskQueue
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State BaseLit)
open ToVal (ofVal)
open HeapLangNotation

/-! ## Programs -/

/-- A task of the second queue, at `p = (q₁, q₂)`: run a task of the first queue (a call in
non-tail position), then put `helper2` into the first queue. -/
def pongV : Val :=
  hl_val(λ p, v(&runTaskV) (fst(p)); v(&putV) (fst(p)) (v(&helper2V), fst(p)))

/-- A task of the first queue, at `p = (q₁, q₂)`: put `pong` into the second queue. -/
def pingV : Val := hl_val(λ p, v(&putV) (snd(p)) (v(&pongV), p))

/-- The main program: create two queues, put `ping` into the first, run a task of the first
queue and then one of the second. -/
def main2V : Val := hl_val(λ _,
  let q₁ := v(&newQueueV) #();
  let q₂ := v(&newQueueV) #();
  v(&putV) q₁ (v(&pingV), (q₁, q₂));
  v(&runTaskV) q₁;
  v(&runTaskV) q₂;
  #())

variable {I : Type} [Rank I] {U : Type → Type}

/-! ## The tasks, against any interface that contains both queues -/

section Tasks

variable {D : (r : I) → U (Carrier QBase U r) → QProp I U} {r : I} {q₁ q₂ : Val}
  {J : QIface I U} [J.Composable]

/-- `pong` satisfies the specification of a task against every composable interface that
contains the interface of the first queue: the call `runTask` of the first queue in non-tail
position, then the call `put` of the first queue with `helper2`, whose specification against
`J` is the one-queue specification moved by `pwp_sub_iface` (`helper2_spec_sub`). -/
theorem pong_spec [Iface.Sub (queueIface r q₁) J] :
    ⊢ taskWp D r J pongV hl_val((&q₁, &q₂)) := by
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
    ⊢ taskWp D r J pingV hl_val((&q₁, &q₂)) := by
  hl_rec
  hl_pures
  iapply pwp_put (r := r) (q := q₂) (f := pongV) (a := hl_val((&q₁, &q₂)))
  isplitl []
  · iright
    iapply pong_spec
  · itrivial

end Tasks

/-! ## Linking the two queues simultaneously -/

/-- The host domain of two queues of rank `r` in the namespaces `N₁` and `N₂`: the cut at `r`,
where their clients live, and the names of both lock invariants. -/
abbrev hostDom2 (r : I) (N₁ N₂ : Name → Prop) : NSet (IName I) :=
  NSet.union (cut r) (NSet.union (nspace r N₁) (nspace r N₂))

section Link

variable {D : (r : I) → U (Carrier QBase U r) → QProp I U} [Stratified D] {r : I}
  {N₁ N₂ : Name → Prop} {q₁ q₂ : Val}

/-- **Linking two queues simultaneously.** A program verified over the cut at `r` against the
union of the interfaces of two queues, with the handles of both queues whose tasks are against
that union, is a closed program over the host domain of both: `CallSpec.pwp_link_union_iface_union`
with `queue_implements` used twice. A task of either queue may call both. -/
theorem queue_link_union {e : Exp} {Φ : Val → QProp I U} :
    iprop(isQueue D r N₁ q₁ (queueIface r q₁ ∪ queueIface r q₂) ∗
        isQueue D r N₂ q₂ (queueIface r q₁ ∪ queueIface r q₂)) ∗
      pwp (cut r) (dec D) (queueIface r q₁ ∪ queueIface r q₂) ⊥ (cut r) e Φ ⊢
      pwp (hostDom2 r N₁ N₂) (dec D) ∅ ⊥ (hostDom2 r N₁ N₂) e Φ :=
  CallSpec.pwp_link_union_iface_union (cut_disjoint_nspace_union r N₁ N₂) queue_implements
    queue_implements (cut_disjoint_nspace_union r N₁ N₂)

/-- The main program over the host domain of its two queues, closed. Both queues are created by
their physical constructor (`newQueue_spec`); then both invariants are allocated, with tasks
against the union of the two interfaces (`isQueue_alloc`); the rest of the program is a client
of both queues, verified against the union and linked with both implementations at once
(`queue_link_union`): it puts `ping` into the first queue (`ping_spec`) and runs a task of each
queue, every call in non-tail position. -/
theorem main2_spec (hN₁ : ∀ l : List Name, ∃ i, i ∉ l ∧ N₁ i)
    (hN₂ : ∀ l : List Name, ∃ i, i ∉ l ∧ N₂ i) :
    ⊢ pwp (hostDom2 r N₁ N₂) (dec D) ∅ ⊥ (hostDom2 r N₁ N₂) hl(v(&main2V) #())
      (fun v => iprop(⌜v = hl_val(#())⌝)) := by
  have hN₁S : NSet.Subset (nspace r N₁) (hostDom2 r N₁ N₂) :=
    (NSet.subset_union_left _ _).trans (NSet.subset_union_right _ _)
  have hN₂S : NSet.Subset (nspace r N₂) (hostDom2 r N₁ N₂) :=
    (NSet.subset_union_right _ _).trans (NSet.subset_union_right _ _)
  hl_rec
  hl_bind
  iapply pwp_wand
  isplitl []
  · iapply newQueue_spec
  iintro %q₁ Hq₁
  hl_pures
  hl_bind
  iapply pwp_wand
  isplitl []
  · iapply newQueue_spec
  iintro %q₂ Hq₂
  hl_pures
  imod isQueue_alloc (D := D) (r := r) (N := N₁) (q := q₁)
    (J := queueIface r q₁ ∪ queueIface r q₂) hN₁ hN₁S $$ Hq₁ with #HQ₁
  imod isQueue_alloc (D := D) (r := r) (N := N₂) (q := q₂)
    (J := queueIface r q₁ ∪ queueIface r q₂) hN₂ hN₂S $$ Hq₂ with #HQ₂
  iapply queue_link_union
  isplitr
  · isplitl
    · iexact HQ₁
    · iexact HQ₂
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

/-- The main program over every cut above the rank of its queues, against every interface and at
every hypothesis: `main2_spec`, moved by the one monotonicity theorem (`pwp_weaken`) along the
extension of worlds from the host domain of two invariants of rank `r` to the cut at `b`
(`subWorld_host_union`). -/
theorem main2_spec_cut {b : I} (hrb : r < b) (hN₁ : ∀ l : List Name, ∃ i, i ∉ l ∧ N₁ i)
    (hN₂ : ∀ l : List Name, ∃ i, i ∉ l ∧ N₂ i) {J : QIface I U} {X : Cfg I U → QProp I U} :
    ⊢ pwp (cut b) (dec D) J X (cut b) hl(v(&main2V) #()) (fun v => iprop(⌜v = hl_val(#())⌝)) :=
  have hw : SubWorld (hostDom2 r N₁ N₂) (dec D) (cut b) (dec D) := subWorld_host_union hrb
  (main2_spec hN₁ hN₂).trans (pwp_weaken hw (Iface.empty_le J) hw.subset)

end Link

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

/-- The closed-world statement for two queues: from the empty heap, however the main thread runs
the tasks of the two queues, no thread of `main2 ()` is ever stuck, and if the main thread
returns, it returns `#()` (`pwp_adequacy`, at the ranks `Nat`, over the host domain of the two
queues, both at rank `0`, the first in the even local names and the second in the odd ones). -/
theorem main2_safe (es' : List Exp) (σ' : State)
    (hsteps : ([hl(v(&main2V) #())], (default : State)) -·->ₜₚ* (es', σ')) :
    (∀ e' ∈ es', NotStuck (e', σ')) ∧ (∀ v, es'.head? = some (ofVal v) → v = hl_val(#())) := by
  refine pwp_adequacy (S := hostDom2 (I := Nat) 0 (fun i => i % 2 = 0) (fun i => i % 2 = 1))
    (d := dec noLabelDec) (b := ((HeapCam.auth (heapOf default), unit) : QBase))
    (φ := fun v => v = hl_val(#())) ⟨HeapCam.auth_valid _, unit_valid⟩ ?_ es' σ' hsteps
  iintro Hσ
  imodintro
  isplitl [Hσ]
  · rw [stateInterp_eq, heapInterp_eq]
    iexact Hσ
  · iapply main2_spec (r := 0) exists_not_mem_even exists_not_mem_odd

end TaskQueue
end NoStepIndex

end
