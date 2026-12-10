import NoStepIndex.Examples.TaskQueueCompose
import NoStepIndex.Examples.Lock
import NoStepIndex.Examples.LabelSum

/-! # A program that uses a task queue and a lock

The two libraries verified as interfaces, the task queue of `Examples/TaskQueue.lean` (whose
call specification takes callbacks) and the lock of `Examples/Lock.lean` (first order), used by
one program, verified once, and composed in every way the composition layer offers
(`Program/Compose.lean`, `Tower/Compose.lean`). A counter cell `c`, a lock `l` that protects
`counterRes c = ∃ n, c ↦ #n`, and a queue `q`:

    main3 := λ _, let c := ref #0; let l := newLock #(); let q := newQueue #();
               put q (incr, (l, c)); put q (incr, (l, c)); runTask q; runTask q;
               acquire l; let n := !c; release l; n

(`main3V`; `incr` is the counter of `Examples/Lock.lean`: acquire `l`, add one to `c`, release
`l`.) The client part, once the three components exist, is `client3E q l c`; its interface is

    qlIface r q l c  :=  queueIface r q ∪ lockIface l (counterRes c).

## What each part tests

* **Two libraries, one ambient interface.** The client (`client3_spec`) is verified over the cut
  at `r` against `qlIface r q l c`. Every call is in non-tail position and is focused by the bind
  rule against the union (`pwp_seq`; the union of composable interfaces is composable); each is
  the client rule of its library against the ambient interface (`pwp_put`, `pwp_runTask`,
  `pwp_acquire`, `pwp_release`), the containment found by instance search (`Iface.Sub`).
* **A client of one library as a task of the other.** `incr` is verified once in
  `Examples/Lock.lean`, against every composable interface that contains the lock's
  (`pwp_incr`). At the union it is the specification of a task of the queue,
  `taskWp D r (qlIface r q l c) incr (l, c)` (`incr_taskWp`), with no new proof about `incr`: the
  queue's invariant stores tasks that call the lock through the ambient interface.
* **Allocation after all the components exist.** The queue's invariant stores tasks against
  `qlIface r q l c`, which mentions the lock and the counter. So the counter, the lock cell and
  the queue are created by programs (`pwp_alloc`, `newLock_spec`, `newQueue_spec`), and then the
  lock invariant (`isLock_alloc`) and the queue invariant at the union interface
  (`isQueue_alloc`) are allocated by ghost steps. `main3_of_link` does this once, for any way of
  linking the client with the two handles.
* **Linking in both orders**, from the same client proof and the two implementations
  (`queue_implements`, `lock_implements`), with no new proof about either library's code. Both
  give a closed weakest precondition over the host domain `hostDom2 r Nq Nl` of the two
  invariants, both of rank `r`.
  - Sequentially (`link_seq`, so `main3_spec_seq`): the queue first, with the first-order lock
    passing through as the residual interface (`CallSpec.pwp_link_residual`), then the lock
    (`CallSpec.pwp_link_implements`). This is `lock_pass_link` of `Examples/Lock.lean`, as it is:
    its client interface is the interface of the union of the call specifications, to which
    `queue_implements` is moved by `CallSpec.Implements.congr_client`, and the client's weakest
    precondition by `CallSpec.pwp_iface_union`. The namespaces must be disjoint, and the host
    domain `(cut r ∪ nspace r Nq) ∪ nspace r Nl` is reassociated (`NSet.union_assoc`).
  - Simultaneously (`link_union`, so `main3_spec`): `CallSpec.pwp_link_union_iface_union`. The
    namespaces need not be disjoint.
* **Worlds.** The closed result moves to every cut above `r`, against every interface and at
  every hypothesis (`main3_spec_cut`, by `pwp_weaken_host_union`). It does not depend on the
  interpretation of the application labels above `r`: at the decoder of every interpretation
  `D'`, stratified or not, that agrees with `D` up to the rank `r`, it holds over the host domain
  (`main3_spec_host_dec`, by `pwp_congr_dec_host_union`) and over every cut above `r`
  (`main3_spec_dec`, by `pwp_weaken_host_union_dec`).
* **Decoders.** Everything above is generic in the stratified interpretation `D`. At the
  decoders assembled from two label libraries by a sum in `Examples/LabelSum.lean` (saved
  propositions and lookups, `savedLookupBlock`, generic in the base camera, here `QBase`), in
  one world, one update allocates a saved proposition and the lookup invariant of its name, an
  invariant of the second library whose label names the first (`savedProp_lookup_alloc`); then
  the program runs, with its native invariants of rank `r` above them, and both label resources
  are still there at the end (`main3_labels`).
* **Adequacy.** From the empty heap, no thread of a reachable configuration is stuck, and a value
  returned by the main thread is an integer: `main3_safe` (no application labels, the queue and
  the lock at rank `0`, through the sequential link) and `main3_safe_labels` (at the greatest
  solution `savedLookupGfp` of the sum of the two open blocks, through `main3_labels` and the
  simultaneous link: the label resources at rank `0`, the queue and the lock at rank `1`).

## What is not shown

The value read is not shown to be `2`. The queue's interface says nothing of which task, if any,
`runTask` runs (the call returns any value, and the postcondition of a stored task is `True`), so
the client does not learn that the two increments happened; that needs a queue interface that
tracks the content of the queue. Safety only (partial `pwp`): `acquire` may spin for ever. -/

noncomputable section

namespace NoStepIndex
namespace TaskQueueLock
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State BaseLit)
open ToVal (ofVal)
open HeapLangNotation
open TaskQueue (QBase QProp Cfg QIface acquireV releaseV putV runTaskV newQueueV queueCalls
  queueIface taskWp isQueue hostDom2 pwp_put pwp_runTask newQueue_spec isQueue_alloc
  queue_implements exists_not_mem_even exists_not_mem_odd)
open Lock (newLockV incrV lockIface isLock counterRes fits_counterRes pwp_incr pwp_acquire
  pwp_release newLock_spec isLock_alloc lock_implements lock_pass_link)

/-! ## The program -/

/-- The main program: allocate the counter `c`, the lock `l` that protects it and the queue `q`;
put two tasks that increment the counter under the lock; run two tasks of the queue; then read
the counter under the lock and return what it read. -/
def main3V : Val := hl_val(λ _,
  let c := ref(#0);
  let l := v(&newLockV) #();
  let q := v(&newQueueV) #();
  v(&putV) q (v(&incrV), (l, c));
  v(&putV) q (v(&incrV), (l, c));
  v(&runTaskV) q;
  v(&runTaskV) q;
  v(&acquireV) l;
  let n := !c;
  v(&releaseV) l;
  n)

/-- The client part of the main program, once the counter `c`, the lock `l` and the queue `q`
exist. -/
abbrev client3E (q l : Val) (c : Loc) : Exp := hl(
  v(&putV) v(&q) (v(&incrV), (v(&l), #c));
  v(&putV) v(&q) (v(&incrV), (v(&l), #c));
  v(&runTaskV) v(&q);
  v(&runTaskV) v(&q);
  v(&acquireV) v(&l);
  let n := !#c;
  v(&releaseV) v(&l);
  n)

/-- The result of the main program: an integer, the value read from the counter. -/
abbrev result3 (v : Val) : Prop := ∃ n : Int, v = hl_val(#n)

variable {I : Type} [Rank I] {U : Type → Type}

/-- The interface of the program: the calls of the queue `q` of rank `r` and those of the lock
`l` that protects the counter `c`. -/
abbrev qlIface (r : I) (q l : Val) (c : Loc) : QIface I U :=
  queueIface r q ∪ lockIface l (counterRes c)

/-! ## The client, against the union of the two interfaces -/

section Client

variable {D : (r : I) → U (Carrier QBase U r) → QProp I U} {r : I} {q l : Val} {c : Loc}

/-- The task `incr (l, c)` against every composable interface that contains the lock's: the
rule `pwp_incr` of `Examples/Lock.lean`, with no new proof about `incr`. -/
theorem incr_taskWp {J : QIface I U} [J.Composable] [Iface.Sub (lockIface l (counterRes c)) J] :
    ⊢ taskWp D r J incrV hl_val((&l, #c)) := by
  iapply pwp_incr
  itrivial

/-- The client part of the main program, over the cut at `r` against the union of the interfaces
of the queue and the lock: it puts two tasks `incr (l, c)` (`incr_taskWp`, at the union), runs
two tasks of the queue and reads the counter under the lock, every call in non-tail position. -/
theorem client3_spec :
    ⊢ pwp (cut r) (dec D) (qlIface r q l c) ⊥ (cut r) (client3E q l c)
      (fun v => iprop(⌜result3 v⌝)) := by
  hl_pures
  iapply pwp_seq
  iapply pwp_put (r := r) (q := q) (f := incrV) (a := hl_val((&l, #c)))
  isplitl []
  · iright
    iapply incr_taskWp
  hl_pures
  iapply pwp_seq
  iapply pwp_put (r := r) (q := q) (f := incrV) (a := hl_val((&l, #c)))
  isplitl []
  · iright
    iapply incr_taskWp
  hl_pures
  iapply pwp_seq
  iapply pwp_runTask (r := r) (q := q) (NSet.Subset.refl _)
  iintro %v
  hl_pures
  iapply pwp_seq
  iapply pwp_runTask (r := r) (q := q) (NSet.Subset.refl _)
  iintro %v
  hl_pures
  iapply pwp_seq
  iapply pwp_acquire (P := counterRes c)
  iintro ⟨%n, Hc⟩
  hl_pures
  hl_bind
  iapply pwp_load $$ Hc
  iintro Hc
  hl_pures
  iapply pwp_seq
  iapply pwp_release (P := counterRes c)
  isplitl [Hc]
  · iexists n
    iexact Hc
  hl_pures
  hl_value
  ipureintro
  exact ⟨n, rfl⟩

end Client

/-! ## Linking, in both orders -/

section Link

variable {D : (r : I) → U (Carrier QBase U r) → QProp I U} [Stratified D] {r : I}
  {Nq Nl : Name → Prop} {q l : Val} {c : Loc} [HasRank (counterRes (U := U) c) r]

/-- **Sequential linking.** First the queue, whose implementation is for clients against the
union (`queue_implements`, its client interface rewritten by `CallSpec.Implements.congr_client`),
with the first-order lock passing through as the residual interface; then the lock: this is
`lock_pass_link` of `Examples/Lock.lean`. The namespaces of the two invariants must be disjoint
(`hN`), and the host domain `(cut r ∪ nspace r Nq) ∪ nspace r Nl` is reassociated
(`NSet.union_assoc`). -/
theorem link_seq (hN : ∀ i, Nq i → Nl i → False) {e : Exp} {Φ : Val → QProp I U} :
    iprop(isQueue D r Nq q (qlIface r q l c) ∗ isLock r Nl l (counterRes c)) ∗
      pwp (cut r) (dec D) (qlIface r q l c) ⊥ (cut r) e Φ ⊢
      pwp (hostDom2 r Nq Nl) (dec D) ∅ ⊥ (hostDom2 r Nq Nl) e Φ := by
  have hql : NSet.Disjoint (NSet.union (cut r) (nspace r Nq)) (nspace r Nl) :=
    NSet.Disjoint.union_left (cut_disjoint_nspace r Nl) (nspace_disjoint_of_disjoint hN)
  have h := lock_pass_link (C₁ := queueCalls r q) (R := isQueue D r Nq q (qlIface r q l c))
    (e := e) (Φ := Φ) (cut_disjoint_nspace r Nq) hql
    (queue_implements.congr_client CallSpec.union_iface_le CallSpec.iface_union_le)
    (cut_disjoint_nspace r Nq) hql
  rw [NSet.union_assoc] at h
  iintro ⟨⟨#HQ, #HL⟩, Hwp⟩
  iapply h
  isplitl []
  · iexact HL
  isplitl []
  · iexact HQ
  iapply CallSpec.pwp_iface_union.2
  iexact Hwp

/-- **Simultaneous linking.** The queue and the lock at once, both implementations for clients
against the union (`queue_implements`, `lock_implements`): `CallSpec.pwp_link_union_iface_union`.
The namespaces of the two invariants need not be disjoint. -/
theorem link_union {e : Exp} {Φ : Val → QProp I U} :
    iprop(isQueue D r Nq q (qlIface r q l c) ∗ isLock r Nl l (counterRes c)) ∗
      pwp (cut r) (dec D) (qlIface r q l c) ⊥ (cut r) e Φ ⊢
      pwp (hostDom2 r Nq Nl) (dec D) ∅ ⊥ (hostDom2 r Nq Nl) e Φ :=
  CallSpec.pwp_link_union_iface_union (cut_disjoint_nspace_union r Nq Nl) queue_implements
    lock_implements (cut_disjoint_nspace_union r Nq Nl)

end Link

/-! ## The main program, closed -/

section Main

variable {D : (r : I) → U (Carrier QBase U r) → QProp I U} [Stratified D] {r : I}
  {Nq Nl : Name → Prop}

/-- The main program over a domain `H` that contains the namespaces of the two invariants, from
any way `link` of linking the client with the handles of the queue and the lock. The counter,
the lock cell and the queue are created by programs (`newLock_spec`, `newQueue_spec`); then the
lock invariant (`isLock_alloc`) and the queue invariant, with tasks against the union of the two
interfaces (`isQueue_alloc`), are allocated; the rest is the client (`client3_spec`), linked. -/
theorem main3_of_link {H : NSet (IName I)} (hNq : ∀ l : List Name, ∃ i, i ∉ l ∧ Nq i)
    (hNl : ∀ l : List Name, ∃ i, i ∉ l ∧ Nl i) (hNqH : NSet.Subset (nspace r Nq) H)
    (hNlH : NSet.Subset (nspace r Nl) H)
    (link : ∀ (q l : Val) (c : Loc) [HasRank (counterRes (U := U) c) r],
      iprop(isQueue D r Nq q (qlIface r q l c) ∗ isLock r Nl l (counterRes c)) ∗
        pwp (cut r) (dec D) (qlIface r q l c) ⊥ (cut r) (client3E q l c)
          (fun v => iprop(⌜result3 v⌝)) ⊢
        pwp H (dec D) ∅ ⊥ H (client3E q l c) (fun v => iprop(⌜result3 v⌝))) :
    ⊢ pwp H (dec D) ∅ ⊥ H hl(v(&main3V) #()) (fun v => iprop(⌜result3 v⌝)) := by
  hl_rec
  hl_bind
  iapply pwp_alloc
  iintro %c Hc
  hl_pures
  hl_bind
  iapply newLock_spec
  iintro %lc Hl
  hl_pures
  hl_bind
  iapply pwp_wand
  isplitl []
  · iapply newQueue_spec
  iintro %q Hq
  hl_pure
  hl_pure
  haveI : HasRank (counterRes (U := U) c) r := ⟨fits_counterRes r c⟩
  imod isLock_alloc (D := D) (r := r) (N := Nl) (P := counterRes c) (c := lc) hNl hNlH
    $$ [Hl Hc] with #Hlock
  · isplitl [Hl]
    · iexact Hl
    · iexists 0
      iexact Hc
  imod isQueue_alloc (D := D) (r := r) (N := Nq) (q := q) (J := qlIface r q hl_val(#lc) c)
    hNq hNqH $$ Hq with #HQ
  iapply link q hl_val(#lc) c
  isplitr
  · isplitl
    · iexact HQ
    · iexact Hlock
  iapply client3_spec

/-- **The main program, linked simultaneously.** A closed weakest precondition over the host
domain of the queue and the lock, both of rank `r`: `main3_of_link` with `link_union`. -/
theorem main3_spec (hNq : ∀ l : List Name, ∃ i, i ∉ l ∧ Nq i)
    (hNl : ∀ l : List Name, ∃ i, i ∉ l ∧ Nl i) :
    ⊢ pwp (hostDom2 r Nq Nl) (dec D) ∅ ⊥ (hostDom2 r Nq Nl) hl(v(&main3V) #())
      (fun v => iprop(⌜result3 v⌝)) :=
  main3_of_link hNq hNl ((NSet.subset_union_left _ _).trans (NSet.subset_union_right _ _))
    ((NSet.subset_union_right _ _).trans (NSet.subset_union_right _ _))
    fun _ _ _ _ => link_union

/-- **The main program, linked sequentially.** The same closed weakest precondition, for disjoint
namespaces, from the same client proof: `main3_of_link` with `link_seq`. -/
theorem main3_spec_seq (hNq : ∀ l : List Name, ∃ i, i ∉ l ∧ Nq i)
    (hNl : ∀ l : List Name, ∃ i, i ∉ l ∧ Nl i) (hN : ∀ i, Nq i → Nl i → False) :
    ⊢ pwp (hostDom2 r Nq Nl) (dec D) ∅ ⊥ (hostDom2 r Nq Nl) hl(v(&main3V) #())
      (fun v => iprop(⌜result3 v⌝)) :=
  main3_of_link hNq hNl ((NSet.subset_union_left _ _).trans (NSet.subset_union_right _ _))
    ((NSet.subset_union_right _ _).trans (NSet.subset_union_right _ _))
    fun _ _ _ _ => link_seq hN

end Main

/-! ## The closed world -/

/-- The closed-world statement: from the empty heap, no thread of `main3 #()` is ever stuck, and
if the main thread returns, it returns an integer (`pwp_adequacy`, at the ranks `Nat`, with no
application labels, from the sequentially linked `main3_spec_seq`, over the host domain of the
queue and the lock, both at rank `0`, the queue in the even local names and the lock in the odd
ones). -/
theorem main3_safe (es' : List Exp) (σ' : State)
    (hsteps : ([hl(v(&main3V) #())], (default : State)) -·->ₜₚ* (es', σ')) :
    (∀ e' ∈ es', NotStuck (e', σ')) ∧ (∀ v, es'.head? = some (ofVal v) → result3 v) := by
  refine pwp_adequacy (S := hostDom2 (I := Nat) 0 (fun i => i % 2 = 0) (fun i => i % 2 = 1))
    (d := dec TaskQueue.noLabelDec) (b := ((HeapCam.auth (heapOf default), unit) : QBase))
    (φ := result3) ⟨HeapCam.auth_valid _, unit_valid⟩ ?_ es' σ' hsteps
  iintro Hσ
  imodintro
  isplitl [Hσ]
  · rw [stateInterp_eq, heapInterp_eq]
    iexact Hσ
  · iapply main3_spec_seq (r := 0) exists_not_mem_even exists_not_mem_odd
      fun (i : Nat) (h₀ : i % 2 = 0) (h₁ : i % 2 = 1) => by omega

/-! ## Larger worlds and other decoders -/

section Worlds

variable {D : (r : I) → U (Carrier QBase U r) → QProp I U} [Stratified D] {r : I}
  {Nq Nl : Name → Prop}

/-- The main program over every cut above the rank of its two components, against every
interface and at every hypothesis: `main3_spec`, moved by the one monotonicity theorem along the
extension of worlds from the host domain of two invariants of rank `r` to the cut at `b`
(`pwp_weaken_host_union`). -/
theorem main3_spec_cut {b : I} (hrb : r < b) (hNq : ∀ l : List Name, ∃ i, i ∉ l ∧ Nq i)
    (hNl : ∀ l : List Name, ∃ i, i ∉ l ∧ Nl i) {J : QIface I U} {X : Cfg I U → QProp I U} :
    ⊢ pwp (cut b) (dec D) J X (cut b) hl(v(&main3V) #()) (fun v => iprop(⌜result3 v⌝)) :=
  (main3_spec hNq hNl).trans
    (pwp_weaken_host_union hrb (Iface.empty_le J)
      (subWorld_host_union (d := dec D) hrb).subset)

/-- The closed main program does not depend on the interpretation of the application labels
above the rank `r` of its components: at the decoder of every interpretation `D'`, stratified or
not, that agrees with `D` on the labels of the ranks up to `r`, it holds over the same host
domain (`pwp_congr_dec_host_union`). -/
theorem main3_spec_host_dec {D' : (r : I) → U (Carrier QBase U r) → QProp I U}
    (hD : ∀ s, s ≤ r → ∀ u, D s u ⊣⊢ D' s u) (hNq : ∀ l : List Name, ∃ i, i ∉ l ∧ Nq i)
    (hNl : ∀ l : List Name, ∃ i, i ∉ l ∧ Nl i) :
    ⊢ pwp (hostDom2 r Nq Nl) (dec D') ∅ ⊥ (hostDom2 r Nq Nl) hl(v(&main3V) #())
      (fun v => iprop(⌜result3 v⌝)) :=
  (main3_spec (D := D) hNq hNl).trans (pwp_congr_dec_host_union hD).1

/-- `main3_spec_cut` at the decoder of every interpretation `D'`, stratified or not, that agrees
with `D` on the labels of the ranks up to `r` (`pwp_weaken_host_union_dec`). -/
theorem main3_spec_dec {D' : (r : I) → U (Carrier QBase U r) → QProp I U} {b : I} (hrb : r < b)
    (hD : ∀ s, s ≤ r → ∀ u, D s u ⊣⊢ D' s u) (hNq : ∀ l : List Name, ∃ i, i ∉ l ∧ Nq i)
    (hNl : ∀ l : List Name, ∃ i, i ∉ l ∧ Nl i) {J : QIface I U} {X : Cfg I U → QProp I U} :
    ⊢ pwp (cut b) (dec D') J X (cut b) hl(v(&main3V) #()) (fun v => iprop(⌜result3 v⌝)) :=
  (main3_spec (D := D) hNq hNl).trans
    (pwp_weaken_host_union_dec hrb hD (Iface.empty_le J)
      (subWorld_host_union (d := dec D) hrb).subset)

end Worlds

/-! ## At a decoder assembled from label libraries -/

section Labels

open LabelSumExamples (SavedLookupU savedLookupBlock savedLookupGfp savedProp_lookup_alloc)
open LookupExamples (LookupU)

variable {D : (r : I) → SavedLookupU (Carrier QBase SavedLookupU r) → QProp I SavedLookupU}
  [savedLookupBlock.Ambient D] [Stratified D] {r₀ r : I} {N₀ N Nq Nl : Name → Prop}
  {P : QProp I SavedLookupU} [HasRank P r₀]

/-- The decoders assembled by a sum of label libraries in `Examples/LabelSum.lean`, at the base
camera of the queue, are stratified and solve the sum of the two open blocks. -/
example : Stratified (savedLookupGfp (I := I) (B := QBase)) ∧
    savedLookupBlock.Ambient (savedLookupGfp (I := I) (B := QBase)) :=
  ⟨inferInstance, inferInstance⟩

/-- **One world, the program and two label libraries.** At every stratified solution `D` of the
sum of the open blocks of saved propositions and lookups (`savedLookupBlock`, at the base camera
of the queue), one update allocates a saved proposition for `P` at a fresh name `(r₀, i)` and the
lookup invariant of `(r₀, i)`, whose label names the saved proposition
(`savedProp_lookup_alloc`); then the program runs (`main3_spec`) in the same world, with its own
native invariants of rank `r > r₀`; at the end both label resources are still there. -/
theorem main3_labels (hr : r₀ < r) (hN₀ : ∀ l : List Name, ∃ i, i ∉ l ∧ N₀ i)
    (hN : ∀ l : List Name, ∃ i, i ∉ l ∧ N i) (hNq : ∀ l : List Name, ∃ i, i ∉ l ∧ Nq i)
    (hNl : ∀ l : List Name, ∃ i, i ∉ l ∧ Nl i) :
    ⊢ pwp (hostDom2 r Nq Nl) (dec D) ∅ ⊥ (hostDom2 r Nq Nl) hl(v(&main3V) #())
      (fun v => iprop(⌜result3 v⌝ ∗ ∃ i, savedProp (r₀, i) P ∗
        invU N r₀ (LabelIn.inj (LookupU.lookup i)))) := by
  have hS : ∀ M : Name → Prop, NSet.Subset (nspace r₀ M) (hostDom2 r Nq Nl) := fun _ =>
    (nspace_subset_cut hr).trans (NSet.subset_union_left _ _)
  imod savedProp_lookup_alloc (D := D) (P := P) hN₀ hN (hS N₀) (hS N) with ⟨%i, #Hs, #Hinv⟩
  iapply pwp_wand
  isplitl []
  · iapply main3_spec hNq hNl
  iintro %v %hv
  isplitl []
  · ipureintro; exact hv
  iexists i
  isplitl []
  · iexact Hs
  · iexact Hinv

/-- The closed-world statement at the decoder assembled from the two label libraries: from the
empty heap, no thread of `main3 #()` is ever stuck, and if the main thread returns, it returns an
integer (`pwp_adequacy` at the greatest solution `savedLookupGfp` of the sum of the open blocks,
at the ranks `Nat`, from `main3_labels`: a saved proposition and its lookup invariant of rank `0`,
the queue and the lock of rank `1`, the queue in the even local names and the lock in the odd
ones). -/
theorem main3_safe_labels (es' : List Exp) (σ' : State)
    (hsteps : ([hl(v(&main3V) #())], (default : State)) -·->ₜₚ* (es', σ')) :
    (∀ e' ∈ es', NotStuck (e', σ')) ∧ (∀ v, es'.head? = some (ofVal v) → result3 v) := by
  refine pwp_adequacy (S := hostDom2 (I := Nat) 1 (fun i => i % 2 = 0) (fun i => i % 2 = 1))
    (d := dec (savedLookupGfp (I := Nat) (B := QBase)))
    (b := ((HeapCam.auth (heapOf default), unit) : QBase)) (φ := result3)
    ⟨HeapCam.auth_valid _, unit_valid⟩ ?_ es' σ' hsteps
  iintro Hσ
  imodintro
  isplitl [Hσ]
  · rw [stateInterp_eq, heapInterp_eq]
    iexact Hσ
  · iapply pwp_wand
    isplitl []
    · iapply main3_labels (r₀ := 0) (r := 1) (P := iprop(True)) (N₀ := fun _ => True)
        (N := fun _ => True) Nat.zero_lt_one exists_not_mem exists_not_mem exists_not_mem_even
        exists_not_mem_odd
    iintro %v ⟨%hv, -⟩
    ipureintro
    exact hv

end Labels

end TaskQueueLock
end NoStepIndex

end
