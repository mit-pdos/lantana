module

public import NoStepIndex.Examples.ProgramLogic.Library.TaskQueue
public import NoStepIndex.Examples.ProgramLogic.Library.Lock
public import NoStepIndex.Examples.Model.Labels.LabelSum

/-! # A program that uses a task queue and a lock

The two libraries verified as interfaces, the task queue of `Examples/ProgramLogic/Library/TaskQueue.lean` (whose
call specification takes callbacks) and the lock of `Examples/ProgramLogic/Library/Lock.lean` (first order), used
by one program, verified once, and composed in every way the composition layer offers
(`ProgramLogic/Judgment/Compose.lean`, `ProgramLogic/Level/Compose.lean`). A counter cell `c`, a lock `l` that
protects `counterRes c = ∃ n, c ↦ #n`, and a queue `q`:

    main3 := λ _, let c := ref #0; let l := newLock #(); let q := init #();
               put q (incr, (l, c)); put q (incr, (l, c)); runTask q; runTask q;
               acquire l; let n := !c; release l; n

(`main3V`; `incr` is the counter of `Examples/ProgramLogic/Library/Lock.lean`: acquire `l`, add one to `c`,
release `l`; `init` creates the queue and forks its worker.) The client part, once the three
components exist, is `client3E q l c`; its interface is

    qlIface r q l c  :=  queueIface r q ∪ lockIface l (counterRes c).

## What each part tests

* **Two libraries, one ambient interface.** The client (`client3_spec`) is verified at the level
  `r` against `qlIface r q l c`. Every call is in non-tail position and is focused by the bind
  rule against the union (`pwp_seq`); each is
  the client rule of its library against the ambient interface (`pwp_put`, `pwp_runTask`,
  `pwp_acquire`, `pwp_release`), the containment found by instance search (`Iface.Sub`).
* **A client of one library as a task of the other.** `incr` is verified once in
  `Examples/ProgramLogic/Library/Lock.lean`, against every interface that contains the lock's
  (`pwp_incr`). At the union it is the specification of a task of the queue,
  `taskWp r (qlIface r q l c) incr (l, c)` (`incr_taskWp`), with no new proof about `incr`: the
  queue's invariant stores tasks that call the lock through the ambient interface.
* **The queue created last, with its worker.** The queue's invariant stores tasks against
  `qlIface r q l c`, which mentions the lock and the counter. So the counter and the lock are
  created first (`gwp_alloc`, `newLock_spec`, and the lock invariant by a ghost step,
  `isLock_alloc`), and then the queue by `init` (`init_spec_of_worker`), which allocates the queue
  invariant at the union interface at `q` and forks the worker. The worker is client code
  against the union (`pwp_worker`), linked with the two handles as the rest of the program is.
  `main3_of_link` does this once, for any way of linking clients with the two handles.
* **Linking in both orders**, from the same client proofs (the worker and the client part) and
  the two implementations (`queue_implements`, `Lock.implements`), with no new proof about either
  library's code. Both give a closed judgment at every level `b` above the rank `r` of the two
  invariants.
  - Sequentially (`link_seq`, so `main3_spec_seq`): the queue first, with the first-order lock
    passing through as the residual interface (`CallSpec.pwp_link_residual`), then the lock
    (`CallSpec.pwp_link_implements`). This is `Lock.pass_link` of `Examples/ProgramLogic/Library/Lock.lean`, as
    it is: its client interface is the interface of the union of the call specifications, to which
    `queue_implements` is moved by `CallSpec.Implements.congr_client`, and the client's weakest
    precondition by `CallSpec.gwp_iface_union`. The domain `(cut r ∪ nspace r Nq) ∪ nspace r Nl`
    of the result is in the cut at `b`, so the result is a judgment at the level `b`
    (`pwp_weaken`). Partial linking has no form with levels; the raw rules serve it.
  - Simultaneously (`link_union`, so `main3_spec`): `CallSpec.pwpAt_link_union`.

  In neither order need the namespaces of the two invariants be disjoint.
* **Worlds.** The closed result holds against every interface and at every hypothesis
  (`main3_spec_cut`, by `pwpAt_mono`). At the level `b` it does not depend on the interpretation
  of the names from the rank `b` on: at the decoder of every interpretation `D'`,
  stratified or not, that agrees with the development's below `b`, it holds over the cut at `b`
  (`main3_spec_dec`, by `pwp_weaken_cut_dec`; a statement of the raw layer, since its decoder is
  not the development's).
* **Decoders.** Everything above is generic in the base (any base `B` with a heap), in the world
  (any `GF` with invariants over a signature `U`, `[InvIn GF U]`) and in the decoder of the
  development (`LabelGS`). At the
  decoders assembled from two libraries of names by a sum in
  `Examples/Model/Labels/LabelSum.lean` (references to saved propositions and lookups,
  `savedLookupBlock`, generic in the base), in the world of invariants and saved propositions
  over these names (`SavedLookupGF`), one update allocates a saved
  proposition, an invariant name registered with the reference to it, and the lookup invariant
  of that name, an invariant of the second library whose label names the first
  (`savedProp_lookup_alloc`); then the program runs, with its native invariants of rank `r` above
  them, and the saved proposition, the tag and the lookup invariant are still there at the end
  (`main3_labels`).
* **Adequacy.** From the empty heap, no thread of a reachable configuration is stuck (the main
  thread, the worker and the tasks it runs), and a value returned by the main thread is an
  integer, at the base `QBase`: `main3_safe` (no names, in the world `Over NoLabels RegF`, the
  queue and the lock at rank `0`, the level `1`, through the sequential link) and
  `main3_safe_labels` (in the world
  `SavedLookupGF`, at the greatest solution `savedLookupGfp` of the sum of the two open blocks,
  through `main3_labels` and the simultaneous link: the saved proposition, its reference and the
  lookup invariant at rank `0`, the queue and the lock at rank `1`, the level `2`).

## What is not shown

The value read is not shown to be `2`. The queue's interface says nothing of which task, if any,
`runTask` runs (the call returns any value, and the postcondition of a stored task is `True`), so
the client does not learn that the two increments happened; that needs a queue interface that
tracks the content of the queue. Safety only (partial `pwp`): `acquire` may spin for ever. -/

@[expose] public noncomputable section

noncomputable section

namespace NoStepIndex
namespace TaskQueueLock
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State BaseLit)
open ToVal (ofVal)
open HeapLangNotation
open TaskQueue (QBase QProp Cfg QIface acquireV releaseV putV runTaskV initV queueCalls
  queueIface taskWp isQueue pwp_put pwp_runTask pwp_worker init_spec_of_worker queue_implements)
open Lock (newLockV incrV lockIface isLock counterRes fits_counterRes pwp_incr pwp_acquire
  pwp_release newLock_spec isLock_alloc)

/-! ## The program -/

/-- The main program: allocate the counter `c`, the lock `l` that protects it and the queue `q`
(with its worker); put two tasks that increment the counter under the lock; run two tasks of the
queue; then read the counter under the lock and return what it read. -/
def main3V : Val := hl_val(λ _,
  let c := ref(#0);
  let l := v(&newLockV) #();
  let q := v(&initV) #();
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

variable {I : Type} [Rank I] {B : Type} [UCMRA B] [HeapIn Loc (Option Val) B]
  {GF : Type → Type} [∀ X, UCMRA (GF X)] {U : Type → Type} [InvIn GF U]

/-- The interface of the program: the calls of the queue `q` of rank `r` and those of the lock
`l` that protects the counter `c`. -/
abbrev qlIface (r : I) (q l : Val) (c : Loc) : QIface I B GF :=
  queueIface r q ∪ lockIface l (counterRes c)

/-! ## The client, against the union of the two interfaces -/

section Client

variable [LabelGS I B GF U] {r : I} {q l : Val} {c : Loc}

/-- The task `incr (l, c)` against every interface that contains the lock's: the
rule `pwp_incr` of `Examples/ProgramLogic/Library/Lock.lean`, with no new proof about `incr`. -/
theorem incr_taskWp {J : QIface I B GF} [Iface.Sub (lockIface l (counterRes c)) J] :
    ⊢ taskWp r J incrV hl_val((&l, #c)) := by
  iapply pwp_incr
  itrivial

/-- The client part of the main program, at the level `r` against the union of the interfaces of
the queue and the lock: it puts two tasks `incr (l, c)` (`incr_taskWp`, at the union), runs two
tasks of the queue and reads the counter under the lock, every call in non-tail position. -/
theorem client3_spec :
    ⊢ pwpAt r (qlIface (B := B) (GF := GF) r q l c) ⊥ (cut r) (client3E q l c)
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
  iapply gwp_load $$ Hc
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

variable [LabelGS I B GF U] {r b : I} {Nq Nl : Name → Prop} {q l : Val} {c : Loc}
  [HasRank (counterRes (B := B) (GF := GF) c) r]

/-- **Sequential linking.** First the queue, whose implementation is for clients against the
union (`queue_implements`, its client interface rewritten by `CallSpec.Implements.congr_client`),
with the first-order lock passing through as the residual interface; then the lock: this is
`Lock.pass_link` of `Examples/ProgramLogic/Library/Lock.lean`. The domain `(cut r ∪ nspace r Nq) ∪ nspace r Nl`
of the result is in the cut at every level `b` above `r` (`pwp_weaken`); the namespaces of the two
invariants need not be disjoint. -/
theorem link_seq (h : r < b) {e : Exp} {Φ : Val → QProp I B GF} :
    iprop(isQueue r Nq q (qlIface r q l c) ∗ isLock r Nl l (counterRes c)) ∗
      pwpAt r (qlIface r q l c) ⊥ (cut r) e Φ ⊢ pwpAt b ∅ ⊥ (cut b) e Φ := by
  have hS : NSet.Subset (NSet.union (NSet.union (cut r) (nspace r Nq)) (nspace r Nl)) (cut b) :=
    fun k hk => hk.elim (union_cut_nspace_subset_cut h k) (nspace_subset_cut h k)
  have hl := Lock.pass_link (C₁ := queueCalls r q) (R := isQueue r Nq q (qlIface r q l c))
    (e := e) (Φ := Φ) (N := Nl) (E := cut r)
    (CallSpec.Implements.congr_client CallSpec.union_iface_le CallSpec.iface_union_le
      queue_implements)
  iintro ⟨⟨#HQ, #HL⟩, Hwp⟩
  iapply pwp_weaken (.of_subset hS) (Iface.le_refl _) hS
  iapply hl
  isplitl []
  · iexact HL
  isplitl []
  · iexact HQ
  iapply CallSpec.gwp_iface_union.2
  iexact Hwp

/-- **Simultaneous linking.** The queue and the lock at once, both implementations for clients
against the union (`queue_implements`, `Lock.implements`): `CallSpec.pwpAt_link_union`, into a
judgment at every level `b` above `r`, against every composable interface and at every
hypothesis. The namespaces of the two invariants need not be disjoint. -/
theorem link_union (h : r < b) {J' : QIface I B GF} [J'.Composable] {X : Cfg I B GF → QProp I B GF}
    {e : Exp} {Φ : Val → QProp I B GF} :
    iprop(isQueue r Nq q (qlIface r q l c) ∗ isLock r Nl l (counterRes c)) ∗
      pwpAt r (qlIface r q l c) ⊥ (cut r) e Φ ⊢ pwpAt b J' X (cut b) e Φ :=
  CallSpec.pwpAt_link_union h queue_implements Lock.implements (union_cut_nspace_subset_cut h)

end Link

/-! ## The main program, closed -/

section Main

variable [LabelGS I B GF U] {r b : I} {Nq Nl : Name → Prop}

/-- The main program at every level `b` above `r`, from any way `link` of linking clients (every
expression, every postcondition), at the level `r`, with the handles of the queue and the lock,
both of rank `r`. The counter and the lock cell are created by programs (`newLock_spec`) and the
lock invariant is allocated (`isLock_alloc`); then `init` creates the queue
(`init_spec_of_worker`), with its invariant whose tasks are against the union of the two
interfaces at the new queue, and forks the worker, a client (`pwp_worker`), linked; the rest is
the client (`client3_spec`), linked. -/
theorem main3_of_link (hrb : r < b) (hNq : NSet.Infinite Nq)
    (hNl : NSet.Infinite Nl)
    (link : ∀ (q l : Val) (c : Loc) [HasRank (counterRes (B := B) (GF := GF) c) r] (e : Exp)
      (Φ : Val → QProp I B GF),
      iprop(isQueue r Nq q (qlIface r q l c) ∗ isLock r Nl l (counterRes (B := B) (GF := GF) c)) ∗
        pwpAt r (qlIface r q l c) ⊥ (cut r) e Φ ⊢ pwpAt b ∅ ⊥ (cut b) e Φ) :
    ⊢ pwpAt b (∅ : QIface I B GF) ⊥ (cut b) hl(v(&main3V) #()) (fun v => iprop(⌜result3 v⌝)) := by
  have hNlH : NSet.Subset (nspace r Nl) (cut b) := nspace_subset_cut hrb
  hl_rec
  hl_bind
  iapply gwp_alloc
  iintro %c Hc
  hl_pures
  hl_bind
  iapply newLock_spec
  iintro %lc Hl
  haveI : HasRank (counterRes (B := B) (GF := GF) c) r := ⟨fits_counterRes r c⟩
  imod isLock_alloc (D := LabelGS.interp) (r := r) (N := Nl) (P := counterRes c) (c := lc) hNl
    hNlH $$ [Hl Hc] with #Hlock
  · isplitl [Hl]
    · iexact Hl
    · iexists 0
      iexact Hc
  hl_pures
  hl_bind
  iapply init_spec_of_worker (N := Nq) (J := fun q => qlIface r q hl_val(#lc) c) hrb hNq
  iintro %q #HQ
  isplitl []
  · iapply link q hl_val(#lc) c
    isplitr
    · isplitl
      · iexact HQ
      · iexact Hlock
    iapply pwp_wand
    isplitl []
    · iapply pwp_worker (r := r) (q := q) (NSet.Subset.refl _)
    · iintro %v H
      iexfalso
      iexact H
  hl_pure
  hl_pure
  iapply link q hl_val(#lc) c
  isplitr
  · isplitl
    · iexact HQ
    · iexact Hlock
  iapply client3_spec

/-- **The main program, linked simultaneously.** A closed judgment at every level `b` above the
rank `r` of the queue and the lock: `main3_of_link` with `link_union` (for the worker and for the
rest of the program). -/
theorem main3_spec (hrb : r < b) (hNq : NSet.Infinite Nq)
    (hNl : NSet.Infinite Nl) :
    ⊢ pwpAt b (∅ : QIface I B GF) ⊥ (cut b) hl(v(&main3V) #()) (fun v => iprop(⌜result3 v⌝)) :=
  main3_of_link hrb hNq hNl fun _ _ _ _ _ _ => link_union hrb

/-- **The main program, linked sequentially.** The same closed judgment, from the same client
proofs: `main3_of_link` with `link_seq`. -/
theorem main3_spec_seq (hrb : r < b) (hNq : NSet.Infinite Nq)
    (hNl : NSet.Infinite Nl) :
    ⊢ pwpAt b (∅ : QIface I B GF) ⊥ (cut b) hl(v(&main3V) #()) (fun v => iprop(⌜result3 v⌝)) :=
  main3_of_link hrb hNq hNl fun _ _ _ _ _ _ => link_seq hrb

end Main

/-! ## The closed world -/

/-- The closed-world statement: from the empty heap, no thread of `main3 #()` is ever stuck (the
main thread, the worker of the queue and the tasks it runs), and if the main thread returns, it
returns an integer (`pwpAt_adequacy_noLabels` at the base `QBase`, in the world
`Over NoLabels RegF`, at the ranks `Nat`, with no names, from the sequentially linked
`main3_spec_seq`, at the level `1`, the queue and the lock both at rank `0`, the queue in the even
local names and the lock in the odd ones). -/
theorem main3_safe (es' : List Exp) (σ' : State)
    (hsteps : ([hl(v(&main3V) #())], (default : State)) -·->ₜₚ* (es', σ')) :
    (∀ e' ∈ es', NotStuck (e', σ')) ∧ (∀ v, es'.head? = some (ofVal v) → result3 v) :=
  pwpAt_adequacy_noLabels (I := Nat) (b := 1) (φ := result3) (GF := Over NoLabels RegF)
    (main3_spec_seq (B := QBase) (r := 0) Nat.zero_lt_one NSet.infinite_even NSet.infinite_odd)
    es' σ' hsteps

/-! ## Larger worlds and other decoders -/

section Worlds

variable [LabelGS I B GF U] {r b : I} {Nq Nl : Name → Prop}

/-- The main program at every level above the rank of its two components, against every
interface and at every hypothesis: `main3_spec`, moved by the rule for levels (`pwpAt_mono`). -/
theorem main3_spec_cut (hrb : r < b) (hNq : NSet.Infinite Nq)
    (hNl : NSet.Infinite Nl) {J : QIface I B GF} {X : Cfg I B GF → QProp I B GF} :
    ⊢ pwpAt b J X (cut b) hl(v(&main3V) #()) (fun v => iprop(⌜result3 v⌝)) :=
  (main3_spec hrb hNq hNl).trans (pwpAt_mono Rank.le_rfl (Iface.empty_le J) (NSet.Subset.refl _))

/-- At the level `b`, the closed main program does not depend on the interpretation of the
names from the rank `b` on: at the decoder of every interpretation `D'`, stratified or not, that
agrees with the development's on the names of the ranks below `b`, it holds over
the cut at `b`, against every interface and at every hypothesis (`pwp_weaken_cut_dec`). The
statement is in the raw layer, since its decoder is not the development's. -/
theorem main3_spec_dec {D' : (r : I) → U (Carrier B GF r) → QProp I B GF} (hrb : r < b)
    (hD : ∀ s, s < b → ∀ u, LabelGS.interp s u ⊣⊢ D' s u)
    (hNq : NSet.Infinite Nq) (hNl : NSet.Infinite Nl)
    {J : QIface I B GF} {X : Cfg I B GF → QProp I B GF} :
    ⊢ pwp (cut b) (dec D') J X (cut b) hl(v(&main3V) #()) (fun v => iprop(⌜result3 v⌝)) :=
  (main3_spec hrb hNq hNl).trans
    (pwp_weaken_cut_dec Rank.le_rfl hD (Iface.empty_le J) (NSet.Subset.refl _))

end Worlds

/-! ## At a decoder assembled from libraries of names -/

section Labels

open LabelSumExamples (SavedLookupU SavedLookupGF SavedRefU savedLookupBlock savedLookupGfp
  savedProp_lookup_alloc)
open LookupExamples (LookupU)

/-- The decoders assembled by a sum of libraries of names in `Examples/Model/Labels/LabelSum.lean`,
at the base `B`, in the world of invariants and saved propositions over their names, are
stratified and solve the sum of the two open blocks. -/
example {I : Type} [Rank I] :
    Stratified (savedLookupGfp (I := I) (B := B) (GF := SavedLookupGF)) ∧
    savedLookupBlock.IsFixedPoint (savedLookupGfp (I := I) (B := B) (GF := SavedLookupGF)) :=
  ⟨inferInstance, inferInstance⟩

variable [LabelGS I B SavedLookupGF SavedLookupU]
  [savedLookupBlock.IsFixedPoint
    (LabelGS.interp (I := I) (B := B) (GF := SavedLookupGF) (U := SavedLookupU))]
  {r₀ r b : I} {N₀ N Nq Nl : Name → Prop} {P : QProp I B SavedLookupGF} [HasRank P r₀]

/-- **One world, the program and two libraries of names.** At a decoder of the development that
solves the sum of the open blocks of references to saved propositions and lookups
(`savedLookupBlock`, at the base camera of the queue), one update allocates a saved proposition
for `P` at a fresh ghost name `γ` of rank `r₀`, a fresh invariant name `(r₀, i)` registered with
the reference to `γ`, and the lookup invariant of `(r₀, i)`, whose label names the reference
(`savedProp_lookup_alloc`); then the program runs (`main3_spec`) at the same level `b`, with its
own native invariants of rank `r > r₀`; at the end the saved proposition, the tag and the lookup
invariant are still there. -/
theorem main3_labels (hr : r₀ < r) (hrb : r < b) (hN₀ : NSet.Infinite N₀)
    (hN : NSet.Infinite N) (hNq : NSet.Infinite Nq)
    (hNl : NSet.Infinite Nl) :
    ⊢ pwpAt b (∅ : QIface I B SavedLookupGF) ⊥ (cut b) hl(v(&main3V) #())
      (fun v => iprop(⌜result3 v⌝ ∗ ∃ γ i, savedProp LabelGS.interp r₀ γ P ∗
        Registry.tag (r₀, i) ⟨r₀, .inr (LabelIn.inj (SavedRefU.ref γ))⟩ ∗
        invU N r₀ (LabelIn.inj (LookupU.lookup i)))) := by
  have hS : ∀ M : Name → Prop, NSet.Subset (nspace r₀ M) (cut b) := fun _ =>
    nspace_subset_cut (Rank.lt_trans hr hrb)
  imod savedProp_lookup_alloc (D := LabelGS.interp) (P := P) hN₀ hN (hS N₀) (hS N)
    with ⟨%γ, %i, #Hs, #Ht, #Hinv⟩
  iapply pwp_wand
  isplitl []
  · iapply main3_spec hrb hNq hNl
  iintro %v %hv
  isplitl []
  · ipureintro; exact hv
  iexists γ, i
  isplitl []
  · iexact Hs
  isplitl []
  · iexact Ht
  · iexact Hinv

/-- The closed-world statement at the decoder assembled from the two libraries of names: from the
empty heap, no thread of `main3 #()` is ever stuck, and if the main thread returns, it returns an
integer (`pwpAt_adequacy_heap` at the base `QBase`, in the world `SavedLookupGF`, at the greatest
solution `savedLookupGfp` of the sum of the open blocks, at the ranks `Nat`, from `main3_labels`
at the level `2`: a saved proposition, its reference and the lookup invariant of rank `0`, the
queue and the lock of rank `1`, the queue in the even local names and the lock in the odd
ones). -/
theorem main3_safe_labels (es' : List Exp) (σ' : State)
    (hsteps : ([hl(v(&main3V) #())], (default : State)) -·->ₜₚ* (es', σ')) :
    (∀ e' ∈ es', NotStuck (e', σ')) ∧ (∀ v, es'.head? = some (ofVal v) → result3 v) := by
  letI : LabelGS Nat QBase SavedLookupGF SavedLookupU := ⟨savedLookupGfp⟩
  haveI : savedLookupBlock.IsFixedPoint
      (LabelGS.interp (I := Nat) (B := QBase) (GF := SavedLookupGF) (U := SavedLookupU)) :=
    inferInstanceAs (savedLookupBlock.IsFixedPoint
      (savedLookupGfp (I := Nat) (B := QBase) (GF := SavedLookupGF)))
  refine pwpAt_adequacy_heap (I := Nat) (G := RegCam Val) (GF := SavedLookupGF)
    (U := SavedLookupU) (b := 2) (φ := result3) ?_ es' σ' hsteps
  iapply pwp_wand
  isplitl []
  · iapply main3_labels (r₀ := 0) (r := 1) (P := iprop(True)) (N₀ := fun _ => True)
      (N := fun _ => True) Nat.zero_lt_one Nat.one_lt_two NSet.infinite_univ NSet.infinite_univ
      NSet.infinite_even NSet.infinite_odd
  iintro %v ⟨%hv, -⟩
  ipureintro
  exact hv

end Labels

end TaskQueueLock
end NoStepIndex

end

end
