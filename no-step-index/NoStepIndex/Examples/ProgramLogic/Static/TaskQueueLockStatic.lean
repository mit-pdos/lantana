module

public import NoStepIndex.Examples.ProgramLogic.Static.TaskQueueStatic
public import NoStepIndex.Examples.ProgramLogic.Compose.TaskQueueLock
public import NoStepIndex.Examples.ProgramLogic.Static.LockStatic

/-! # Two static libraries in one program: the task queue and the lock

The program `main3` of `Examples/ProgramLogic/Compose/TaskQueueLock.lean` (`main3V`, the same program), a counter
`c`, a lock `l` that protects it and a queue `q`, with the two libraries in *static* form: the queue
library of `Examples/ProgramLogic/Static/TaskQueueStatic.lean` (`queueLib r γq`) and the lock library of
`Examples/ProgramLogic/Static/LockStatic.lean` (`lockLib γl Res`). The program uses only the libraries' own
operations, and both creations are calls of their libraries:

    main3 := λ _, let c := ref #0; let l := newLock #(); let q := init #();
               put q (incr, (l, c)); put q (incr, (l, c)); runTask q; runTask q;
               acquire l; let n := !c; release l; n

(`incr` is the counter of `Examples/ProgramLogic/Library/Lock.lean`.) Its interface is the union of the two
static interfaces, over two registries (the queues in `γq`, the locks in `γl`):

    qlLibIface r γq γl Res  :=  queueLibIface r γq ∪ lockLibIface γl Res

**The table** of the lock library is `counterTab`: the entry at a location value `#c` is the
counter resource `counterRes c`, every other entry is `True`. It has rank zero (every entry fits at
every rank), so the lock library over it preserves fitting at every rank
(`lockLib_counterTab_fitsAt`), in particular at the rank `r` of the queues, whose tasks are stored
against the union. The entry `#c` is chosen at run time: `newLock` is called with the counter just
allocated.

**One client proof** (`main3S_spec`, at the level `r` against the union): `ref`, then `newLock`
at the entry `#c` (`pwp_newLock`, giving the token of `(l, #c)`) and `init` (`pwp_init`, giving the
token of `q`), calls of the two libraries; then `put` and `runTask` with the token of `q`
(`pwp_put_tok`, `pwp_runTask_tok`) and `acquire`, `release` with the token of `(l, #c)`
(`pwp_acquire_tok`, `pwp_release_tok`). The tasks are not proved again: `incr_taskWp` of
`Examples/ProgramLogic/Compose/TaskQueueLock.lean`, at `lockIface l (counterRes c) ∪ J`, is moved to the static
interface `J` by the bridge of the lock library (`incr_taskWp_tok`, by `pwp_of_lock`). The whole
per-instance client part `client3_spec` of `Examples/ProgramLogic/Compose/TaskQueueLock.lean` is moved in the
same way, by the bridges of both libraries, from the two tokens (`client3_static`).

**Linking** (`qlLib_link`): the implementations of the two libraries are each stated once for
every ambient interface (`queueLib_implements`, `lockLib_implements`); at the union they have
different names (`nspace r Nq ∪ nspace (Rank.succ r) Mq` and `nspace rl Nl ∪ nspace (Rank.succ rl)
Ml`) and different handles (the two master invariants `queueFam`, `lockFam`), and they are
combined by `Implements.union` and linked at once at every level `b` above `Rank.succ r`, the rank
of the higher master invariant (`CallSpec.pwpAt_link_union_names`, `ProgramLogic/Level/Level.lean`). The
lock library may be of a rank `rl ≤ r` (here the rank zero of its table). With the allocation of the
two master invariants: `qlLib_closed`, from the authorities of the two empty registries.

**The closed world** (`main3S_safe`, `pwpAt_adequacy_tokFree_noLabels` at the base `QBase`, in
the world `Over NoLabels RegF` at the ranks `Nat`, no names, the level `3`): from the empty heap,
no thread of any reachable configuration of `main3 #()` is stuck (the main thread, the worker of
the queue and the tasks it runs), and if the main thread returns, it returns an integer. The free
registries of the initial base give the authorities of the registries `0` (queues) and `1`
(locks), by two `tokFree_take`. Everything else is stated over any base `B` that has a heap and
tokens (`TokenIn Val B`).

## What is shown

* The table `counterTab` (`Table.ofLoc counterRes`, rank zero, `lockLib_counterTab_fitsAt`); the
  interface `qlLibIface` (composable, framing, fitting).
* The client: `pwp_of_counterLock` (the bridge of the lock library at an entry of the table),
  `incr_taskWp_tok`, `main3S_spec`, `client3_static`.
* Linking: `qlLib_link`, `qlLib_closed`; the closed theorem `main3S_safe`.

## What is not shown

* As in `Examples/ProgramLogic/Compose/TaskQueueLock.lean`, the value read is not shown to be `2`: the queue's
  interface says nothing of which task `runTask` runs. Safety only (partial `pwp`).
* The resources of the locks are the entries of a table fixed when the development is written
  (`counterTab`); see `Examples/ProgramLogic/Static/LockStatic.lean` for what a table of saved propositions would
  add.

## Composing two static libraries: what it costs

* The entry `counterTab #c` is `counterRes c` by definition (a `match` on the value), not
  syntactically, so instance search does not see `lockIface l (counterRes c)` in
  `lockIface l (counterTab #c) ∪ J`: the bridge is restated at the entries of the table
  (`pwp_of_counterLock`, by unfolding), and the resources taken and given by `newLock`, `acquire`
  and `release` are rewritten by `Table.ofLoc_loc` in the proof.
* The rank found for a proposition is an output of instance search (`HasRank`), so the table has
  its own rank (zero), not the rank `r` of the queues: the lock library is of the rank `rl` of its
  table, `rl ≤ r`, and its fitting at `r` is a separate hypothesis of the linking theorems
  (`[(lockLib γl Res).FitsAt r]`), here an instance for every rank.
* The bridge of one library needs the whole ambient interface to frame persistent propositions,
  hence also the other library (`persFrame_queueLib` of `Examples/ProgramLogic/Static/TaskQueueStatic.lean` for
  the queue library, whose creation is first order; the bridge of the queue is `pwp_of_queue`
  there).
* The rules of the clients do not determine the registry, the rank or the table from the expression
  of the call, so they are given (`pwp_init r (γ := γq)`, `pwp_newLock counterTab (γ := γl)`, …).
* The two registries need not be distinct as a hypothesis: two authorities of one registry cannot
  be owned together; the initial resources give two different ones. -/

@[expose] public noncomputable section

noncomputable section

namespace NoStepIndex
namespace TaskQueueLockStatic
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State BaseLit)
open ToVal (ofVal)
open HeapLangNotation
open TaskQueue (QProp Cfg QIface queueIface taskWp)
open TaskQueueStatic (initCalls queueLib queueLibIface queueFam pwp_init pwp_put_tok
  pwp_runTask_tok queueLib_implements queueFam_alloc pwp_of_queue)
open Lock (incrV lockIface counterRes fits_counterRes)
open LockStatic (lockLib lockLibIface lockFam pwp_newLock pwp_acquire_tok pwp_release_tok
  pwp_of_lock lockLib_fitsAt_of_fits lockLib_implements lockFam_alloc)
open TaskQueueLock (main3V client3E result3 qlIface incr_taskWp client3_spec)

variable {I : Type} [Rank I] {B : Type} [UCMRA B] [HeapIn Loc (Option Val) B] [TokenIn Val B]
  {GF : Type → Type} [∀ X, UCMRA (GF X)] {U : Type → Type} [InvIn GF U]

/-! ## The table of resources -/

/-- The table of the program: the entry at a location value `#c` is the counter resource
`counterRes c` of `Examples/ProgramLogic/Library/Lock.lean`, every other entry is `True` (`Table.ofLoc` of
`Examples/ProgramLogic/Static/LockStatic.lean`, with its lemmas: the entry `Table.ofLoc_loc`, the fitting
`Table.fits_ofLoc`, and the rank zero found by instance search, `Table.hasRank_ofLoc`). -/
abbrev counterTab : Val → QProp I B GF := LockStatic.Table.ofLoc counterRes

/-- The table has rank zero, by instance search (`Table.hasRank_ofLoc`). -/
example (x : Val) : HasRank (counterTab (I := I) (B := B) (GF := GF) x) Rank.zero := inferInstance

/-- The lock library over the table preserves fitting at every rank: every entry fits at every
rank (`Table.fits_ofLoc`, `fits_counterRes`). -/
instance lockLib_counterTab_fitsAt {γ : Nat} {b : I} :
    (lockLib γ (counterTab (I := I) (B := B) (GF := GF))).FitsAt b :=
  lockLib_fitsAt_of_fits (LockStatic.Table.fits_ofLoc (fits_counterRes b))

/-! ## The interface of the program -/

/-- The interface of the program: the queue library of rank `r` over the registry `γq` and the
lock library over the table `Res` and the registry `γl`. -/
abbrev qlLibIface (r : I) (γq γl : Nat) (Res : Val → QProp I B GF) : QIface I B GF :=
  queueLibIface r γq ∪ lockLibIface γl Res

/-- The interface of the program is composable, frames persistent propositions and, over the table
of the counters, preserves fitting at every rank. -/
example {r : I} {γq γl : Nat} : (qlLibIface (B := B) (GF := GF) r γq γl counterTab).Composable ∧
    (qlLibIface (B := B) (GF := GF) r γq γl counterTab).PersFrame ∧
    (qlLibIface (B := B) (GF := GF) r γq γl counterTab).FitsAt r :=
  ⟨inferInstance, inferInstance, inferInstance⟩

/-- The bridge of the lock library at an entry `#c` of the table: the per-instance interface is
that of the lock `l` protecting `counterRes c` (`pwp_of_lock`, with the entry `counterTab #c`
unfolded to `counterRes c`, which instance search does not do). -/
theorem pwp_of_counterLock {γl : Nat} {S : NSet (IName I)} {d : Label I B GF U → QProp I B GF}
    {J : QIface I B GF} [Iface.Sub (lockLibIface γl counterTab) J] [J.PersFrame]
    {X : Cfg I B GF → QProp I B GF} {E : NSet (IName I)} {e : Exp} {Φ : Val → QProp I B GF}
    {l : Val} {c : Loc} :
    tok γl hl_val((&l, #c)) ∗ pwp S d (lockIface l (counterRes c) ∪ J) X E e Φ ⊢
      pwp S d J X E e Φ :=
  pwp_of_lock counterTab (x := hl_val(#c))

/-! ## The client -/

section Client

variable [LabelGS I B GF U] {r : I} {γq γl : Nat}

/-- The task `incr (l, c)` against every interface `J` that contains the interface of
the lock library over the table and frames persistent propositions, from the token of `(l, #c)`:
`incr_taskWp` of `Examples/ProgramLogic/Compose/TaskQueueLock.lean` at `lockIface l (counterRes c) ∪ J`, moved to
`J` by the bridge of the lock library. -/
theorem incr_taskWp_tok {J : QIface I B GF} [J.PersFrame]
    [Iface.Sub (lockLibIface γl counterTab) J] {l : Val} {c : Loc} :
    tok γl hl_val((&l, #c)) ⊢ taskWp r J incrV hl_val((&l, #c)) := by
  iintro #Htok
  iapply pwp_of_counterLock (γl := γl)
  isplitr
  · iexact Htok
  iapply incr_taskWp

/-- **The client, one proof.** `main3` at the level `r` against the union of the interfaces of the
two libraries: `newLock` and `init` are calls of the libraries, `put`, `runTask`, `acquire` and
`release` are calls with the tokens, and the tasks are `incr_taskWp`, moved by the bridge of the
lock library (`incr_taskWp_tok`). -/
theorem main3S_spec :
    ⊢ pwpAt r (qlLibIface (B := B) (GF := GF) r γq γl counterTab) ⊥ (cut r) hl(v(&main3V) #())
      (fun v => iprop(⌜result3 v⌝)) := by
  hl_rec
  hl_bind
  iapply gwp_alloc
  iintro %c Hc
  hl_pures
  hl_bind
  iapply pwp_newLock counterTab (γ := γl) hl_val(#c)
  isplitl [Hc]
  · rw [counterTab, LockStatic.Table.ofLoc_loc]
    iexists 0
    iexact Hc
  iintro %l #Htokl
  hl_pures
  hl_bind
  iapply pwp_init r (γ := γq)
  iintro %q #Htokq
  hl_pures
  iapply pwp_seq
  iapply pwp_put_tok r (γ := γq) (q := q) (f := incrV) (a := hl_val((&l, #c)))
  isplitl []
  · iexact Htokq
  isplitl []
  · iright
    iapply incr_taskWp_tok (γl := γl)
    iexact Htokl
  hl_pures
  iapply pwp_seq
  iapply pwp_put_tok r (γ := γq) (q := q) (f := incrV) (a := hl_val((&l, #c)))
  isplitl []
  · iexact Htokq
  isplitl []
  · iright
    iapply incr_taskWp_tok (γl := γl)
    iexact Htokl
  hl_pures
  iapply pwp_seq
  iapply pwp_runTask_tok (r := r) (γ := γq) (q := q) (NSet.Subset.refl _)
  isplitl []
  · iexact Htokq
  iintro %v
  hl_pures
  iapply pwp_seq
  iapply pwp_runTask_tok (r := r) (γ := γq) (q := q) (NSet.Subset.refl _)
  isplitl []
  · iexact Htokq
  iintro %v
  hl_pures
  iapply pwp_seq
  iapply pwp_acquire_tok counterTab (γ := γl) (l := l) (x := hl_val(#c))
  isplitl []
  · iexact Htokl
  rw [counterTab, LockStatic.Table.ofLoc_loc]
  iintro ⟨%n, Hc⟩
  hl_pures
  hl_bind
  iapply gwp_load $$ Hc
  iintro Hc
  hl_pures
  iapply pwp_seq
  iapply pwp_release_tok counterTab (γ := γl) (l := l) (x := hl_val(#c))
  isplitl []
  · iexact Htokl
  isplitl [Hc]
  · rw [counterTab, LockStatic.Table.ofLoc_loc]
    iexists n
    iexact Hc
  hl_pures
  hl_value
  ipureintro
  exact ⟨n, rfl⟩

/-- The per-instance client part of `Examples/ProgramLogic/Compose/TaskQueueLock.lean` (`client3_spec`, against
`qlIface r q l c`), moved as it is to the static interface by the bridges of the two libraries,
from the tokens of the queue and of the lock: the per-instance interface grows into
`lockIface l (counterRes c) ∪ (queueIface r q ∪ qlLibIface r γq γl counterTab)`
(`pwp_sub_iface`), then the bridge of the lock library and the bridge of the queue library
remove the two per-instance interfaces. -/
theorem client3_static {q l : Val} {c : Loc} :
    tok γq q ∗ tok γl hl_val((&l, #c)) ⊢
      pwpAt r (qlLibIface (B := B) (GF := GF) r γq γl counterTab) ⊥ (cut r) (client3E q l c)
        (fun v => iprop(⌜result3 v⌝)) := by
  iintro ⟨#Hq, #Hl⟩
  iapply pwp_of_queue (r := r) (γ := γq) (q := q)
  isplitr
  · iexact Hq
  iapply pwp_of_counterLock (γl := γl) (l := l) (c := c)
  isplitr
  · iexact Hl
  iapply pwp_sub_iface (J := qlIface r q l c)
  iapply client3_spec

end Client

/-! ## The two implementations, linked at once -/

section Link

variable [LabelGS I B GF U] {rl r b : I} {γq γl : Nat} {Nq Mq Nl Ml : Name → Prop}
  {Res : Val → QProp I B GF} [∀ x, HasRank (Res x) rl] [(lockLib γl Res).FitsAt r]

/-- **Linking the two libraries at once.** A client at the level `r` against the union of the
interfaces of the queue library (rank `r`) and of the lock library over a table of rank `rl ≤ r`
whose library preserves fitting at `r`, with the two master invariants (the queues store tasks
against the union), is a closed program at every level `b` above `Rank.succ r`, the rank of the
higher master invariant. The two implementations are each stated for every ambient interface
(`queueLib_implements`, `lockLib_implements`), here at the union; they have different names and
different handles, and are combined by `Implements.union` in `CallSpec.pwpAt_link_union_names`. -/
theorem qlLib_link (hl : rl ≤ r) (hb : Rank.succ r < b)
    (hNq : NSet.Infinite Nq) (hNl : NSet.Infinite Nl)
    {e : Exp} {Φ : Val → QProp I B GF} :
    iprop(queueFam r Nq Mq γq (qlLibIface r γq γl Res) ∗ lockFam rl Nl Ml γl Res) ∗
      pwpAt r (qlLibIface r γq γl Res) ⊥ (cut r) e Φ ⊢ pwpAt b ∅ ⊥ (cut b) e Φ :=
  have hrb : r < b := Rank.lt_trans (Rank.lt_succ r) hb
  have hlb : rl < b := Rank.lt_of_le_of_lt hl hrb
  have hslb : Rank.succ rl < b :=
    Rank.lt_of_le_of_lt (Rank.succ_le_iff.2 (Rank.lt_succ_iff.2 hl)) hb
  have hT : NSet.Subset
      (NSet.union (NSet.union (nspace r Nq) (nspace (Rank.succ r) Mq))
        (NSet.union (nspace rl Nl) (nspace (Rank.succ rl) Ml))) (cut b) :=
    fun k hk => hk.elim (fun hk => hk.elim (nspace_subset_cut hrb k) (nspace_subset_cut hb k))
      (fun hk => hk.elim (nspace_subset_cut hlb k) (nspace_subset_cut hslb k))
  CallSpec.pwpAt_link_union_names (Rank.le_of_lt hrb) hT (queueLib_implements hNq)
    (lockLib_implements hNl) fun k hk => hk.elim (cut_mono (Rank.le_of_lt hrb) k) (hT k)

/-- **A closed program from a client of the two libraries.** From the authorities of the two
empty registries `γq` and `γl`, a client at the level `r` against the union of the interfaces of
the two libraries is a closed program at every level `b` above `Rank.succ r`: allocate the two
master invariants (`queueFam_alloc`, with tasks against the union; `lockFam_alloc`) and link
(`qlLib_link`). -/
theorem qlLib_closed (hl : rl ≤ r) (hb : Rank.succ r < b)
    (hNq : NSet.Infinite Nq) (hMq : NSet.Infinite Mq)
    (hNl : NSet.Infinite Nl) (hMl : NSet.Infinite Ml)
    {e : Exp} {Φ : Val → QProp I B GF} :
    tokAuth γq [] ∗ tokAuth γl [] ∗ pwpAt r (qlLibIface r γq γl Res) ⊥ (cut r) e Φ ⊢
      pwpAt b ∅ ⊥ (cut b) e Φ := by
  have hslb : Rank.succ rl < b :=
    Rank.lt_of_le_of_lt (Rank.succ_le_iff.2 (Rank.lt_succ_iff.2 hl)) hb
  iintro ⟨Hq, Hl, Hwp⟩
  iapply fupd_gwp
  imod queueFam_alloc (N := Nq) (J := qlLibIface r γq γl Res) hb hMq $$ Hq with #HQ
  imod lockFam_alloc (N := Nl) (Res := Res) hslb hMl $$ Hl with #HL
  imodintro
  iapply qlLib_link (γq := γq) (γl := γl) (Res := Res) (Mq := Mq) (Ml := Ml) hl hb hNq hNl
  isplitr
  · isplitl []
    · iexact HQ
    · iexact HL
  · iexact Hwp

end Link

/-! ## The closed world -/

/-- `main3` is safe, as a client of the two static libraries: from the empty heap, however the
main thread, the worker of the queue and the tasks it runs interleave, no thread of any reachable
configuration is stuck, and if the main thread returns, it returns an integer (the statement of
`TaskQueueLock.main3_safe`; `pwpAt_adequacy_tokFree_noLabels` at the base `QBase`, in the world
`Over NoLabels RegF` at the ranks `Nat`, with no names, at the level `3`: the locks at rank `0` and
their master invariant at rank `1`, the queues at rank `1` and their master invariant at rank `2`;
the registries `0` (queues) and `1` (locks) taken from the free registries of the initial base; both
master invariants allocated and both libraries linked at once by `qlLib_closed`). -/
theorem main3S_safe (es' : List Exp) (σ' : State)
    (hsteps : ([hl(v(&main3V) #())], (default : State)) -·->ₜₚ* (es', σ')) :
    (∀ e' ∈ es', NotStuck (e', σ')) ∧ (∀ v, es'.head? = some (ofVal v) → result3 v) := by
  refine pwpAt_adequacy_tokFree_noLabels (I := Nat) (G := RegCam Val) (b := 3) (φ := result3)
    (GF := Over NoLabels RegF) ?_ es' σ' hsteps
  intro _
  iintro Hfree
  ihave ⟨Hfree, Hq⟩ := TokenG.tokFree_take (γ := 0) List.not_mem_nil $$ Hfree
  ihave ⟨-, Hl⟩ := TokenG.tokFree_take (γ := 1) (γs := [0]) (by decide) $$ Hfree
  iapply qlLib_closed (r := 1) (Res := counterTab) (Nq := fun _ => True) (Mq := fun _ => True)
    (Nl := fun _ => True) (Ml := fun _ => True) (Rank.zero_le 1) (Nat.lt_succ_self 2)
    NSet.infinite_univ NSet.infinite_univ NSet.infinite_univ NSet.infinite_univ
  isplitl [Hq]
  · iexact Hq
  isplitl [Hl]
  · iexact Hl
  · iapply main3S_spec

end TaskQueueLockStatic
end NoStepIndex

end

end
