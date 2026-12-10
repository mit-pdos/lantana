import NoStepIndex.Examples.TaskQueueClient
import NoStepIndex.Tower.Floor

/-! # A task queue that stores floors

The queue of `Examples/TaskQueue.lean`, with the same code, whose lock invariant stores for every
queued task `(f, a)` the **floor at the queue's rank `r`** of the task's judgment at the ambient
level `b > r`:

    storedTask r b E₀ J f a  :=  floor r (pwpAt b J ⊥ E₀ (f a) (λ _, True))

instead of a judgment over the cut at `r` (`taskWp r J f a = pwpAt r J ⊥ (cut r) (f a) True`).

**What changes.** The floor fits at `r` by construction (`HasRank.floor`): no condition on the
interface (`Iface.FitsAt`), the mask, the postcondition or the state interpretation, and the rank
of the lock invariant is found by instance search (`queueBodyF`, an `abbrev`). The stored code runs
at the ambient level: client and implementation share one domain, the cut at `b`, and linking is at
one level (`queue_linkF`, by `CallSpec.pwpAt_link_same_level`). A task may open and *allocate*
invariants of any rank below `b`, including the rank `r` of the queue and the ranks above it
(`oneShot_spec`). The restriction that prevents circularity moves from what the stored code may
open to what the proof of the stored judgment may assume: the floor is introduced (`imodintro`,
`Tower/Floor.lean`) on a context of rank `≤ r`, which cannot hold the handle of the queue (rank
`Rank.succ r`, `not_fits_isQueueF`; the floor of the handle is `False`, `floor_isQueueF`).
Reentrant calls go through the interface.

**The call specification** (`queueCallsF r E₀ q`):

    put q (f, a)   at any mask,                 from  floor r (W (E₀, f a, λ _, True)),  returns `#()`
    runTask q      at a mask that contains E₀,                                           returns any value

`E₀` is the mask at which a stored task runs; the clients below take `E₀ = cut b`, the full mask
of the ambient level, so a task may open every invariant of the level. The worker runs at the mask
`cut b`.

**Proofs.** The host-side code (`acquire`, `release`, `put`, `take`) is that of `TaskQueue.lean`,
reproved for the new body (the content of the invariant changed; the proofs did not). `runTask`
runs the task it takes out: the floor is eliminated (`floor_elim`, used by `iexact` through
`fromAssumption_floor`) and the judgment, at the mask `E₀`, raised to the mask of the call.

**Clients** (`mainFV`), each stored by `imodintro` for the floor:

1. `decr` (the reentrant task of `TaskQueueClient.lean`): it puts its successor from a context
   that holds its counter `c ↦ #(m+1)` (rank `0`) and the handle of the flag invariant (rank `1`),
   so the queue's rank `r` is at least `1` (`[RankLe (Rank.succ Rank.zero) r]`). Coinduction by
   `pwp_pcoind` with the Lean-level family `decrHypF`; `forever` (a self-putting task, empty
   context) likewise, with `TaskQueue.foreverHyp b q`.
2. `incr y`: the handle of the counter invariant `invP Ny (∃ n, y ↦ #n)` (rank `1`) stays in the
   proof context across the introduction of the floor, and the task opens the invariant twice.
3. `oneShot q`: allocates a cell `y` and an invariant **of rank `r`** whose body stores the floor of
   the judgment of `helper q` (a task that calls `runTask` of the queue), opens it around an
   exchange, takes the stored judgment out and runs it. Not expressible with a judgment over the
   cut at `r`: the names of an invariant of rank `r` are not in the cut at `r`, so a task verified
   over that cut can neither allocate nor open it (`invP_alloc` and `invP_acc` ask for
   `nspace r N ⊆ cut r`, which is false for a nonempty namespace).

`main_specF`: `main n` creates the queue with its worker (`init`), puts `decr`, `incr`, `oneShot`
and `forever`, and waits for the flag; it returns `1`. `main_safeF`: closed safety from the empty
heap, at the ranks `Nat` (the flag and the counter at rank `0`, the queue and `oneShot`'s invariant
at rank `1`, the level `2`), by `pwpAt_adequacy`. -/

noncomputable section

namespace NoStepIndex
namespace TaskQueueFloor
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State BaseLit)
open ToVal (ofVal)
open HeapLangNotation
open TaskQueue

variable {I : Type} [Rank I] {U : Type → Type}

/-! ## The call specification -/

/-- The call specification of the queue `q` of rank `r`: `put q (f, a)`, at any mask, takes the
floor at `r` of the judgment of the task `f a` at the mask `E₀` (in the family `W`) and returns
`#()`; `runTask q`, at a mask that contains `E₀`, returns any value. -/
def queueCallsF (r : I) (E₀ : NSet (IName I)) (q : Val) :
    CallSpec (QProp I U) (IName I) Exp Val where
  spec W E e Q := iprop(
    (∃ f a : Val, ⌜e = hl(v(&putV) v(&q) v((&f, &a)))⌝ ∗
      floor r (W (E₀, hl(v(&f) v(&a)), fun _ => iprop(True))) ∗ Q hl_val(#())) ∨
    (⌜e = hl(v(&runTaskV) v(&q)) ∧ NSet.Subset E₀ E⌝ ∗ ∀ v, Q v))
  mono := by
    intro W W' h E e Q
    exact or_mono (exists_mono fun f => exists_mono fun a =>
      sep_mono_right (sep_mono_left (floor_mono (h _)))) .rfl
  wand := by
    intro W E e Q Q'
    iintro ⟨(⟨%f, %a, %h, HW, HQ⟩ | ⟨%h, HQ⟩), HQQ⟩
    · ileft
      iexists f, a
      isplitr
      · ipureintro; exact h
      isplitl [HW]
      · iexact HW
      · iapply HQQ $$ HQ
    · iright
      isplitr
      · ipureintro; exact h
      · iintro %v
        iapply HQQ
        iapply HQ
  not_value := by
    intro W E e Q
    iintro (⟨%f, %a, %h, -⟩ | ⟨%h, -⟩)
    · ipureintro; rw [h]; rfl
    · ipureintro; rw [h.1]; rfl
  mask_mono := by
    intro W E E' e Q hE
    exact or_mono .rfl (sep_mono_left (pure_mono fun h => ⟨h.1, h.2.trans hE⟩))

/-- The call specification, unfolded. -/
theorem queueCallsF_spec {r : I} {E₀ : NSet (IName I)} {q : Val} {W : Cfg I U → QProp I U}
    {E : NSet (IName I)} {e : Exp} {Q : Val → QProp I U} :
    (queueCallsF r E₀ q).spec W E e Q = iprop(
      (∃ f a : Val, ⌜e = hl(v(&putV) v(&q) v((&f, &a)))⌝ ∗
        floor r (W (E₀, hl(v(&f) v(&a)), fun _ => iprop(True))) ∗ Q hl_val(#())) ∨
      (⌜e = hl(v(&runTaskV) v(&q)) ∧ NSet.Subset E₀ E⌝ ∗ ∀ v, Q v)) :=
  rfl

/-- The interface of the queue `q`. -/
abbrev queueIfaceF (r : I) (E₀ : NSet (IName I)) (q : Val) : QIface I U :=
  (queueCallsF r E₀ q).iface

/-! ## The rules of the calls for clients -/

section Client

variable {r : I} {E₀ : NSet (IName I)} {q : Val} {S : NSet (IName I)}
  {d : Label I QBase U → QProp I U} {J : QIface I U}

/-- The rule of `put`, over any domain, against an ambient interface that contains the interface
of the queue, at any mask and coinduction hypothesis `X`: the task is handed over as the floor at
`r` of its judgment at the mask `E₀`, which may be in `X`. -/
theorem pwp_putF [Iface.Sub (queueIfaceF r E₀ q) J] {X : Cfg I U → QProp I U}
    {E : NSet (IName I)} {f a : Val} {Φ : Val → QProp I U} :
    iprop(floor r iprop(X (E₀, hl(v(&f) v(&a)), fun _ => iprop(True)) ∨
        pwp S d J X E₀ hl(v(&f) v(&a)) (fun _ => iprop(True))) ∗ Φ hl_val(#())) ⊢
      pwp S d J X E hl(v(&putV) v(&q) v((&f, &a))) Φ := by
  refine Entails.trans ?_ (CallSpec.pwp_call_sub (C := queueCallsF r E₀ q))
  rw [queueCallsF_spec]
  iintro ⟨Hwp, HΦ⟩
  ileft
  iexists f, a
  isplitr
  · ipureintro; rfl
  isplitl [Hwp]
  · iexact Hwp
  · iexact HΦ

/-- The rule of `runTask`, at a mask that contains `E₀`. -/
theorem pwp_runTaskF [Iface.Sub (queueIfaceF r E₀ q) J] {X : Cfg I U → QProp I U}
    {E : NSet (IName I)} {Φ : Val → QProp I U} (hE : NSet.Subset E₀ E) :
    iprop(∀ v, Φ v) ⊢ pwp S d J X E hl(v(&runTaskV) v(&q)) Φ := by
  refine Entails.trans ?_ (CallSpec.pwp_call_sub (C := queueCallsF r E₀ q))
  rw [queueCallsF_spec]
  iintro HΦ
  iright
  isplitr
  · ipureintro; exact ⟨rfl, hE⟩
  · iexact HΦ

/-- One round of the worker as a client (the coinduction hypothesis `workerHyp` of
`TaskQueue.lean`). -/
theorem workerHypF_pwp [J.Composable] [Iface.Sub (queueIfaceF r E₀ q) J] {E : NSet (IName I)}
    (hE : NSet.Subset E₀ E) (a : Cfg I U) :
    workerHyp q E a ⊢ pwp S d J (workerHyp q E) a.1 a.2.1 a.2.2 := by
  iintro %ha
  subst ha
  hl_rec
  hl_bind
  iapply pwp_wand (Φ := fun _ => iprop(True))
  isplitl []
  · iapply pwp_runTaskF (r := r) hE
    iintro %v
    itrivial
  iintro %v -
  hl_pure_step
  iapply pwp_pure_reshape_coind trivial
  ipureintro; rfl

/-- The worker as a client, at a mask that contains `E₀`: it calls `runTask` for ever. -/
theorem pwp_workerF [J.Composable] [Iface.Sub (queueIfaceF r E₀ q) J] {E : NSet (IName I)}
    (hE : NSet.Subset E₀ E) :
    ⊢ pwp S d J ⊥ E hl(v(&workerV) v(&q)) (fun _ => iprop(False)) := by
  iapply pwp_pcoind (workerHypF_pwp (S := S) (d := d) (J := J) (r := r) (q := q) hE)
  ipureintro; rfl

end Client

/-! ## The lock invariant -/

section Inv

variable [InvGS I QBase U] (r b : I) (E₀ : NSet (IName I))

/-- A stored task: the floor at the queue's rank `r` of the judgment of `f a` at the level `b`,
at the mask `E₀`, against the ambient interface `J`. -/
abbrev storedTask (J : QIface I U) (f a : Val) : QProp I U :=
  floor r (pwpAt b J ⊥ E₀ hl(v(&f) v(&a)) (fun _ => iprop(True)))

/-- A queued task `t = (f, a)` with its stored judgment. -/
abbrev taskResF (J : QIface I U) (t : Val) : QProp I U :=
  iprop(∃ f a : Val, ⌜t = hl_val((&f, &a))⌝ ∗ storedTask r b E₀ J f a)

/-- The content of the queue: the cell `c` holds a list of tasks, each with its stored
judgment. -/
abbrev queueContentF (J : QIface I U) (c : Loc) : QProp I U :=
  iprop(∃ ts : List Val, c ↦ listVal ts ∗ [∗list] t ∈ ts, taskResF r b E₀ J t)

/-- The body of the lock invariant. -/
abbrev queueBodyF (J : QIface I U) (l c : Loc) : QProp I U :=
  iprop(l ↦ hl_val(#true) ∨ (l ↦ hl_val(#false) ∗ queueContentF r b E₀ J c))

/-- The rank of the body is `r`, found by instance search, for every interface. -/
example (J : QIface I U) (l c : Loc) : HasRank (queueBodyF r b E₀ J l c) r := inferInstance

/-- The handle of the queue `q`: the lock invariant at the rank `r`, in the namespace `N`.
Persistent, of rank `Rank.succ r`. -/
abbrev isQueueF (N : Name → Prop) (q : Val) (J : QIface I U) : QProp I U :=
  iprop(∃ l c : Loc, ⌜q = hl_val((#l, #c))⌝ ∗ invP N (queueBodyF r b E₀ J l c))

example (N : Name → Prop) (q : Val) (J : QIface I U) :
    HasRank (isQueueF r b E₀ N q J) (Rank.succ r) := inferInstance

end Inv

/-! ## The implementation: the lock, `put` and `take`

The proofs of `TaskQueue.lean` for the new body, over any domain `S` and at any mask `E` that
contain the names of the lock invariant. -/

section Ops

variable {S E : NSet (IName I)} [InvGS I QBase U] {r b : I} {E₀ : NSet (IName I)}
  {N : Name → Prop} {J : QIface I U} {l c : Loc} {q : Val}

/-- The accessor of the lock invariant. -/
theorem queueInvF_acc (hNS : NSet.Subset (nspace r N) S) (hNE : NSet.Subset (nspace r N) E) :
    invP N (queueBodyF r b E₀ J l c) ⊢ fupd S (dec InvGS.interp) E (NSet.diff E (nspace r N))
      iprop(queueBodyF r b E₀ J l c ∗
        (queueBodyF r b E₀ J l c -∗ fupd S (dec InvGS.interp) (NSet.diff E (nspace r N)) E emp)) :=
  invP_acc hNS hNE

/-- The ghost allocation of a queue from its raw resources, for any ambient interface. -/
theorem isQueueF_alloc (hN : ∀ l : List Name, ∃ i, i ∉ l ∧ N i)
    (hNS : NSet.Subset (nspace r N) S) :
    queueRaw q ⊢ fupd S (dec InvGS.interp) E E (isQueueF r b E₀ N q J) := by
  iintro ⟨%l, %c, %hq, Hl, Hc⟩
  imod invP_alloc (P := queueBodyF r b E₀ J l c) hN hNS $$ [Hl Hc] with #Hinv
  · iright
    isplitl [Hl]
    · iexact Hl
    · iexists []
      isplitl [Hc]
      · iexact Hc
      · iempintro
  imodintro
  iexists l, c
  isplitr
  · ipureintro; exact hq
  · iexact Hinv

variable (E r b E₀ N J l c) in
/-- The coinduction hypothesis of `acquire`. -/
abbrev acquireHypF : Cfg I U → QProp I U := fun a =>
  iprop(⌜a = (E, hl(v(&acquireV) #l),
    fun v => iprop(⌜v = hl_val(#())⌝ ∗ queueContentF r b E₀ J c))⌝ ∗
    invP N (queueBodyF r b E₀ J l c))

/-- One round of `acquire`. -/
theorem acquireHypF_pwp (hNS : NSet.Subset (nspace r N) S) (hNE : NSet.Subset (nspace r N) E)
    (a : Cfg I U) :
    acquireHypF E r b E₀ N J l c a ⊢
      pwp S (dec InvGS.interp) ∅ (acquireHypF E r b E₀ N J l c) a.1 a.2.1 a.2.2 := by
  iintro ⟨%ha, #Hinv⟩
  subst ha
  hl_rec
  hl_bind
  imod queueInvF_acc hNS hNE $$ Hinv with ⟨(Hl | ⟨Hl, Hcont⟩), Hclose⟩
  · iapply pwp_xchg $$ Hl
    iintro Hl
    imod Hclose $$ [Hl]
    · ileft; iexact Hl
    imodintro
    iapply pwp_pure_reshape_coind trivial
    isplitr
    · ipureintro; rfl
    · iexact Hinv
  · iapply pwp_xchg $$ Hl
    iintro Hl
    imod Hclose $$ [Hl]
    · ileft; iexact Hl
    imodintro
    hl_pures
    hl_value
    isplitr
    · ipureintro; rfl
    · iexact Hcont

/-- `acquire` spins until the lock is free and then holds the content of the queue. -/
theorem acquire_specF (hNS : NSet.Subset (nspace r N) S) (hNE : NSet.Subset (nspace r N) E) :
    invP N (queueBodyF r b E₀ J l c) ⊢ pwp S (dec InvGS.interp) ∅ ⊥ E hl(v(&acquireV) #l)
      (fun v => iprop(⌜v = hl_val(#())⌝ ∗ queueContentF r b E₀ J c)) := by
  iintro #Hinv
  iapply pwp_pcoind (acquireHypF_pwp (J := J) hNS hNE)
  isplitr
  · ipureintro; rfl
  · iexact Hinv

/-- `release` puts the content back and frees the lock. -/
theorem release_specF (hNS : NSet.Subset (nspace r N) S) (hNE : NSet.Subset (nspace r N) E) :
    invP N (queueBodyF r b E₀ J l c) ⊢ queueContentF r b E₀ J c -∗
      pwp S (dec InvGS.interp) ∅ ⊥ E hl(v(&releaseV) #l) (fun v => iprop(⌜v = hl_val(#())⌝)) := by
  iintro #Hinv Hcont
  hl_rec
  imod queueInvF_acc hNS hNE $$ Hinv with ⟨(Hl | ⟨Hl, -⟩), Hclose⟩ <;>
  · iapply pwp_store $$ Hl
    iintro Hl
    imod Hclose $$ [Hl Hcont]
    · iright
      isplitl [Hl]
      · iexact Hl
      · iexact Hcont
    imodintro
    ipureintro; rfl

/-- `put` at the host: acquire, push the task with its stored judgment, release. -/
theorem put_specF (hNS : NSet.Subset (nspace r N) S) (hNE : NSet.Subset (nspace r N) E)
    {f a : Val} :
    isQueueF r b E₀ N q J ⊢ storedTask r b E₀ J f a -∗ pwp S (dec InvGS.interp) ∅ ⊥ E
      hl(v(&putV) v(&q) v((&f, &a))) (fun v => iprop(⌜v = hl_val(#())⌝)) := by
  iintro ⟨%l, %c, %hq, #Hinv⟩ HP
  subst hq
  hl_rec
  hl_pures
  hl_bind
  iapply pwp_wand
  isplitl []
  · iapply acquire_specF hNS hNE
    iexact Hinv
  iintro %v ⟨%hv, ⟨%ts, Hc, Hts⟩⟩
  subst hv
  hl_pures
  hl_bind
  iapply pwp_load $$ Hc
  iintro Hc
  hl_pures
  hl_bind
  iapply pwp_store $$ Hc
  iintro Hc
  hl_pures
  iapply release_specF hNS hNE $$ Hinv
  iexists hl_val((&f, &a)) :: ts
  isplitl [Hc]
  · rw [listVal_cons]
    iexact Hc
  isplitl [HP]
  · iexists f, a
    isplitr
    · ipureintro; rfl
    · iexact HP
  · iexact Hts

variable (r b E₀ J) in
/-- The postcondition of `take`. -/
abbrev takePostF (v : Val) : QProp I U :=
  iprop(⌜v = hl_val(injl(#()))⌝ ∨ ∃ t : Val, ⌜v = hl_val(injr(&t))⌝ ∗ taskResF r b E₀ J t)

/-- `take`: acquire, pop the first task if there is one, release. -/
theorem take_specF (hNS : NSet.Subset (nspace r N) S) (hNE : NSet.Subset (nspace r N) E) :
    isQueueF r b E₀ N q J ⊢
      pwp S (dec InvGS.interp) ∅ ⊥ E hl(v(&takeV) v(&q)) (takePostF r b E₀ J) := by
  iintro ⟨%l, %c, %hq, #Hinv⟩
  subst hq
  hl_rec
  hl_pures
  hl_bind
  iapply pwp_wand
  isplitl []
  · iapply acquire_specF hNS hNE
    iexact Hinv
  iintro %v ⟨%hv, ⟨%ts, Hc, Hts⟩⟩
  subst hv
  hl_pures
  hl_bind
  iapply pwp_load $$ Hc
  iintro Hc
  rcases ts with _ | ⟨t, ts⟩
  · rw [listVal_nil]
    hl_pures
    hl_bind
    iapply pwp_wand
    isplitl [Hc Hts]
    · iapply release_specF hNS hNE $$ Hinv
      iexists []
      isplitl [Hc]
      · rw [listVal_nil]
        iexact Hc
      · iexact Hts
    · iintro %v %hv
      subst hv
      hl_pures
      hl_value
      ileft
      ipureintro; rfl
  · rw [listVal_cons]
    icases Hts with ⟨Ht, Hts⟩
    hl_pures
    hl_bind
    iapply pwp_store $$ Hc
    iintro Hc
    hl_pures
    hl_bind
    iapply pwp_wand
    isplitl [Hc Hts]
    · iapply release_specF hNS hNE $$ Hinv
      iexists ts
      isplitl [Hc]
      · iexact Hc
      · iexact Hts
    · iintro %v %hv
      subst hv
      hl_pures
      hl_value
      iright
      iexists t
      isplitr
      · ipureintro; rfl
      · iexact Ht

end Ops

/-! ## The implementation of the calls, and linking at one level -/

section Impl

variable [InvGS I QBase U] {r b : I} {E₀ : NSet (IName I)} {N : Name → Prop} {q : Val}

/-- **The implementation**, for clients at the level `b` against any ambient interface `J`, with
the names of the lock invariant: `put` is `put_specF`; `runTask` takes a task out, eliminates the
floor (`iexact`) and runs the stored judgment, at the mask `E₀`, raised to the mask of the call and
handed back to the linking theorem in tail position (`linked_intro`). No condition on `J`. -/
theorem queue_implementsF {J J' : QIface I U} [J.Composable] :
    (queueCallsF r E₀ q).Implements (cut b) (dec InvGS.interp) J (nspace r N)
      (isQueueF r b E₀ N q J) J' := by
  intro T R hR hT hRR E e Q hE
  refine Entails.trans ?_ pwp_of_empty
  have hNS : NSet.Subset (nspace r N) (NSet.union (cut b) T) :=
    hT.trans (NSet.subset_union_right _ _)
  have hNE : NSet.Subset (nspace r N) E := hT.trans hE
  have hRq : R ⊢ iprop(R ∗ isQueueF r b E₀ N q J) := persistent_entails_left hRR
  rw [queueCallsF_spec]
  refine (sep_mono_left hRq).trans ?_
  iintro ⟨⟨#HR, #Hq⟩, (⟨%f, %a, %h, Hwp, HQ⟩ | ⟨%h, HQ⟩)⟩
  · subst h
    iapply pwp_wand
    isplitl [Hwp]
    · iapply put_specF hNS hNE $$ Hq Hwp
    · iintro %v %hv
      subst hv
      iexact HQ
  · obtain ⟨rfl, hE₀E⟩ := h
    hl_rec
    hl_bind
    iapply pwp_wand
    isplitl []
    · iapply take_specF hNS hNE
      iexact Hq
    iintro %v (%hv | ⟨%t, %hv, ⟨%f, %x, %ht, Hwp⟩⟩)
    · subst hv
      hl_pures
      hl_value
      iapply HQ
    · subst hv ht
      hl_pure
      hl_pure
      hl_pure
      hl_pure
      iapply pwp_pure_reshape_coind trivial
      iapply linked_intro hE
      isplitr
      · iexact HR
      · iapply pwp_mask_mono hE₀E
        iapply pwp_wand
        isplitl [Hwp]
        · iexact Hwp
        · iintro %v -
          iapply HQ

/-- **Linking at one level.** A client at the level `b` against the interface of the queue, with
the handle of the queue whose tasks are against that interface, is a judgment at the same level
`b`, at the same mask, against any composable residual interface. -/
theorem queue_linkF {J' : QIface I U} [J'.Composable] (hrb : r < b) {E : NSet (IName I)}
    (hE : NSet.Subset (nspace r N) E) {e : Exp} {Φ : Val → QProp I U} :
    isQueueF r b E₀ N q (queueIfaceF r E₀ q) ∗ pwpAt b (queueIfaceF r E₀ q) ⊥ E e Φ ⊢
      pwpAt b J' ⊥ E e Φ :=
  CallSpec.pwpAt_link_same_level hrb queue_implementsF hE

/-- The worker, linked: it runs the tasks of the queue for ever at the level `b`. -/
theorem worker_specF (hrb : r < b) (hE₀ : NSet.Subset E₀ (cut b)) :
    isQueueF (U := U) r b E₀ N q (queueIfaceF r E₀ q) ⊢
      pwpAt b ∅ ⊥ (cut b) hl(v(&workerV) v(&q)) (fun _ => iprop(False)) := by
  iintro #Hq
  iapply queue_linkF hrb (nspace_subset_cut hrb)
  isplitr
  · iexact Hq
  · iapply pwp_workerF (r := r) hE₀

/-- Creating a queue with its worker in a larger program, at the level `b`: as
`TaskQueue.init_spec_of_worker`, with the handle of the floor queue. -/
theorem init_spec_of_workerF {J : Val → QIface I U} {J₀ : QIface I U} [J₀.Composable]
    {X : Cfg I U → QProp I U} {E : NSet (IName I)} {Φ : Val → QProp I U}
    (h : r < b) (hN : ∀ l : List Name, ∃ i, i ∉ l ∧ N i) :
    iprop(∀ q, isQueueF (U := U) r b E₀ N q (J q) -∗
        pwpAt b J₀ X (cut b) hl(v(&workerV) v(&q)) (fun _ => iprop(True)) ∗ Φ q) ⊢
      pwpAt b J₀ X E hl(v(&initV) #()) Φ := by
  have hNS : NSet.Subset (nspace r N) (cut b) := nspace_subset_cut h
  iintro H
  hl_rec
  hl_pures
  hl_bind
  iapply pwp_alloc
  iintro %c Hc
  hl_bind
  iapply pwp_alloc
  iintro %l Hl
  hl_pures
  imod isQueueF_alloc (q := hl_val((#l, #c))) (E₀ := E₀) (J := J hl_val((#l, #c))) hN hNS
    $$ [Hl Hc] with #Hq
  · iexists l, c
    isplitr
    · ipureintro; rfl
    isplitl [Hl]
    · iexact Hl
    · rw [listVal_nil]
      iexact Hc
  ihave ⟨Hw, HΦ⟩ := H $$ %hl_val((#l, #c)) Hq
  iapply pwp_fork_hyp_reshape $$ [Hw]
  · iright
    iexact Hw
  · hl_pures
    hl_value
    iexact HΦ

/-- Creating one queue linked alone, with the worker linked, at the level `b`. -/
theorem init_specF (h : r < b) (hN : ∀ l : List Name, ∃ i, i ∉ l ∧ N i)
    (hE₀ : NSet.Subset E₀ (cut b)) :
    ⊢ pwpAt b ∅ ⊥ (cut b) hl(v(&initV) #())
      (fun q => isQueueF (U := U) r b E₀ N q (queueIfaceF r E₀ q)) := by
  iapply init_spec_of_workerF (J := queueIfaceF r E₀) h hN
  iintro %q #Hq
  isplitl []
  · iapply pwp_wand
    isplitl []
    · iapply worker_specF h hE₀
      iexact Hq
    · iintro %v H
      iexfalso
      iexact H
  · iexact Hq

end Impl

/-! ## The tasks and the main program -/

/-- A task that increments a counter: `y ← !y + 1` (two accesses, each in the counter's
invariant). -/
def incrV : Val := hl_val(λ y, y ← !y + #1)

/-- A task that allocates a one-shot cell `y` (and, in its proof, an invariant of rank `r` that
stores the floor of the judgment of `helper q`), exchanges `#true` into it, and runs `helper q`
if it got `#false` out. -/
def oneShotV : Val :=
  hl_val(λ q, let y := ref(#false); if xchg(y, #true) then #() else v(&helperV) q)

/-- The main program: create a queue (with its worker), allocate the flag `x`, the counter `y`
and `decr`'s counter `c`, put the four tasks, and wait for the flag. -/
def mainFV : Val := hl_val(λ n,
  let q := v(&initV) #();
  let x := ref(#0);
  let y := ref(#0);
  let c := ref(#0);
  v(&putV) q (v(&decrV), (((q, x), c), n));
  v(&putV) q (v(&incrV), y);
  v(&putV) q (v(&oneShotV), q);
  v(&putV) q (v(&foreverV), q);
  v(&waitV) x)

/-- The ambient interface of the tasks of the queue `q` of rank `r` at the level `b`: the
interface of the queue, whose stored tasks run at the mask `cut b`. -/
abbrev taskIface (r b : I) (q : Val) : QIface I U := queueIfaceF r (cut b) q

section Tasks

variable [InvGS I QBase U] {r b : I} {q : Val} {Nx Ny : Name → Prop} {x y c : Loc}

/-! ### 1. A reentrant task, stored from a context that holds a points-to -/

variable (b Nx q x c) in
/-- The coinduction hypothesis of `decr`: a Lean-level family (its call at any argument, with its
resource), so it survives the introduction of the floor. -/
abbrev decrHypF : Cfg I U → QProp I U := fun a =>
  iprop(∃ n : Int, ⌜a = (cut b, hl(v(&decrV) v(&(decrArg q x c n))), fun _ => iprop(True))⌝ ∗
    decrRes Nx x c)

/-- One call of `decr`: set the flag (opening its invariant at the level `b`), or bump the counter
and put the successor, stored as a floor from the context `c ↦ #(m+1)` (rank `0`) and the flag's
handle (rank `1 ≤ r`); the stored judgment is the coinduction hypothesis. -/
theorem decrHypF_pwp [RankLe (Rank.succ Rank.zero) r] (hrb : r < b) (a : Cfg I U) :
    decrHypF b q Nx x c a ⊢
      pwpAt b (taskIface r b q) (decrHypF b q Nx x c) a.1 a.2.1 a.2.2 := by
  have hzb : Rank.zero < b := Rank.lt_of_le_of_lt (Rank.zero_le r) hrb
  iintro ⟨%n, %ha, ⟨⟨%m, Hc⟩, #Hx⟩⟩
  subst ha
  hl_rec
  hl_pures
  by_cases hn : n ≤ 0
  · isimp only [decide_eq_true hn]
    hl_pures
    iapply pwp_of_bot
    imod invP_acc_level hzb (nspace_subset_cut hzb) $$ Hx with ⟨⟨%v, Hv⟩, Hclose⟩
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
    iapply pwp_putF (r := r) (E₀ := cut b) (f := decrV) (a := decrArg q x c (n - 1))
    isplitl [Hc]
    · imodintro
      ileft
      iexists n - 1
      isplitr
      · ipureintro; rfl
      isplitl [Hc]
      · iexists m + 1
        iexact Hc
      · iexact Hx
    · itrivial

/-- `decr` at every argument, by parameterized coinduction. -/
theorem decr_specF [RankLe (Rank.succ Rank.zero) r] (hrb : r < b) (n : Int) :
    decrRes (U := U) Nx x c ⊢
      pwpAt b (taskIface r b q) ⊥ (cut b) hl(v(&decrV) v(&(decrArg q x c n)))
        (fun _ => iprop(True)) := by
  iintro H
  iapply pwp_pcoind (decrHypF_pwp (U := U) (Nx := Nx) (q := q) (x := x) (c := c) hrb)
  iexists n
  isplitr
  · ipureintro; rfl
  · iexact H

/-- One call of the self-putting task: the stored judgment, from the empty context, is the
coinduction hypothesis `TaskQueue.foreverHyp b q`. -/
theorem foreverHypF_pwp (a : Cfg I U) :
    foreverHyp b q a ⊢ pwpAt b (taskIface r b q) (foreverHyp b q) a.1 a.2.1 a.2.2 := by
  iintro %ha
  subst ha
  hl_rec
  hl_pures
  iapply pwp_putF (r := r) (E₀ := cut b) (f := foreverV) (a := q)
  isplitl []
  · imodintro
    ileft
    ipureintro; rfl
  · itrivial

/-- The self-putting task, by parameterized coinduction. -/
theorem forever_specF :
    ⊢ pwpAt b (taskIface (U := U) r b q) ⊥ (cut b) hl(v(&foreverV) v(&q))
      (fun _ => iprop(True)) := by
  iapply pwp_pcoind (foreverHypF_pwp (U := U) (r := r))
  ipureintro; rfl

/-- The helper runs another task of the queue. -/
theorem helper_specF :
    ⊢ pwpAt b (taskIface (U := U) r b q) ⊥ (cut b) hl(v(&helperV) v(&q))
      (fun _ => iprop(True)) := by
  hl_rec
  iapply pwp_runTaskF (r := r) (E₀ := cut b) (NSet.Subset.refl _)
  iintro %v
  itrivial

/-! ### 2. A persistent hypothesis of rank `≤ r` across the introduction -/

variable (Ny y) in
/-- The invariant of the counter `y`, of rank zero (its handle has rank `1`). -/
abbrev counterInv : QProp I U := invP Ny (iprop(∃ n : Int, y ↦ hl_val(#n)))

/-- `incr y` opens the counter's invariant twice (at the load and at the store), at the level
`b`, against any interface. -/
theorem incr_spec {J : QIface I U} [J.Composable] (hzb : Rank.zero < b) :
    counterInv Ny y ⊢ pwpAt b J ⊥ (cut b) hl(v(&incrV) #y) (fun _ => iprop(True)) := by
  iintro #Hy
  hl_rec
  hl_bind
  imod invP_acc_level hzb (nspace_subset_cut hzb) $$ Hy with ⟨⟨%n, Hn⟩, Hclose⟩
  iapply pwp_load $$ Hn
  iintro Hn
  imod Hclose $$ [Hn]
  · iexists n
    iexact Hn
  imodintro
  hl_pures
  imod invP_acc_level hzb (nspace_subset_cut hzb) $$ Hy with ⟨⟨%n', Hn'⟩, Hclose⟩
  iapply pwp_store $$ Hn'
  iintro Hn'
  imod Hclose $$ [Hn']
  · iexists n + 1
    iexact Hn'
  imodintro
  itrivial

/-! ### 3. A task that allocates and opens an invariant of rank `r`

The body of `oneShot`'s invariant stores the floor of a judgment, so it has the rank `r` of the
queue (found by instance search). A task verified over the cut at `r` (`TaskQueue.taskWp`) could
not allocate it, nor open it: its names `nspace r N₃` are not in the cut at `r`
(`invP_alloc`/`invP_acc` ask for them in the domain). At the ambient level `b > r` they are. -/

variable (r b q y) in
/-- The body of the one-shot invariant: the cell is `#false` and the judgment of `helper q` is
stored, or the cell is `#true`. -/
abbrev shotBody : QProp I U :=
  iprop((y ↦ hl_val(#false) ∗ storedTask r b (cut b) (taskIface r b q) helperV q) ∨
    y ↦ hl_val(#true))

example : HasRank (shotBody (U := U) r b q y) r := inferInstance

/-- `oneShot q` allocates the cell and an invariant of rank `r` storing the floor of the helper's
judgment (introduced from the empty context), opens it around the exchange, and runs the stored
judgment, which calls `runTask` of the queue. -/
theorem oneShot_spec (hrb : r < b) {N₃ : Name → Prop} (hN₃ : ∀ l : List Name, ∃ i, i ∉ l ∧ N₃ i) :
    ⊢ pwpAt b (taskIface (U := U) r b q) ⊥ (cut b) hl(v(&oneShotV) v(&q))
      (fun _ => iprop(True)) := by
  hl_rec
  hl_bind
  iapply pwp_alloc
  iintro %y Hy
  hl_pures
  imod invP_alloc_level (E := cut b) (P := shotBody r b q y) (N := N₃) hrb hN₃ $$ [Hy]
    with #Hinv
  · ileft
    isplitl [Hy]
    · iexact Hy
    · imodintro
      iapply helper_specF
  hl_bind
  imod invP_acc_level hrb (nspace_subset_cut hrb) $$ Hinv with ⟨(⟨Hy, Hstored⟩ | Hy), Hclose⟩
  · iapply pwp_xchg $$ Hy
    iintro Hy
    imod Hclose $$ [Hy]
    · iright
      iexact Hy
    imodintro
    hl_pures
    iexact Hstored
  · iapply pwp_xchg $$ Hy
    iintro Hy
    imod Hclose $$ [Hy]
    · iright
      iexact Hy
    imodintro
    hl_pures
    hl_value
    itrivial

end Tasks

/-! ### 4. The main program -/

section Main

variable [InvGS I QBase U] {r b : I} {N Nx Ny N₃ : Name → Prop}

/-- **The main program returns `1`**, at the level `b`, with the queue at a rank `r` with
`1 ≤ r < b`. The queue is created with its worker (`init_specF`); the rest of the program is a
client of the queue at the same level, linked with it (`queue_linkF`). Each task is stored by
`imodintro`, after clearing the handle of the queue (with it in the context the introduction
fails). -/
theorem main_specF [RankLe (Rank.succ Rank.zero) r] (hrb : r < b)
    (hN : ∀ l : List Name, ∃ i, i ∉ l ∧ N i) (hNx : ∀ l : List Name, ∃ i, i ∉ l ∧ Nx i)
    (hNy : ∀ l : List Name, ∃ i, i ∉ l ∧ Ny i) (hN₃ : ∀ l : List Name, ∃ i, i ∉ l ∧ N₃ i)
    (n : Int) :
    ⊢ pwpAt b (∅ : QIface I U) ⊥ (cut b) hl(v(&mainFV) #n)
      (fun v => iprop(⌜v = hl_val(#1)⌝)) := by
  have hzb : Rank.zero < b := Rank.lt_of_le_of_lt (Rank.zero_le r) hrb
  hl_rec
  hl_bind
  iapply pwp_wand
  isplitl []
  · iapply init_specF (r := r) (E₀ := cut b) hrb hN (NSet.Subset.refl _)
  iintro %q #Hq
  iapply queue_linkF hrb (nspace_subset_cut hrb)
  isplitr
  · iexact Hq
  hl_pures
  hl_bind
  iapply pwp_alloc
  iintro %x Hx
  hl_pures
  hl_bind
  iapply pwp_alloc
  iintro %y Hy
  hl_pures
  hl_bind
  iapply pwp_alloc
  iintro %c Hc
  hl_pures
  imod invP_alloc_level (E := cut b) (P := iprop(∃ v : Val, x ↦ v)) hzb hNx $$ [Hx]
    with #Hflag
  · iexists _
    iexact Hx
  imod invP_alloc_level (E := cut b) (P := iprop(∃ m : Int, y ↦ hl_val(#m))) hzb hNy $$ [Hy]
    with #Hcnt
  · iexists 0
    iexact Hy
  -- 1. `decr`, stored from its counter and the flag's handle
  iapply pwp_seq
  iapply pwp_putF (r := r) (E₀ := cut b)
  isplitl [Hc]
  · fail_if_success imodintro
    iclear Hq
    imodintro
    iright
    iapply decr_specF hrb n
    isplitl [Hc]
    · iexists 0
      iexact Hc
    · iexact Hflag
  hl_pures
  -- 2. `incr`, with the counter's handle in the context across the introduction
  iapply pwp_seq
  iapply pwp_putF (r := r) (E₀ := cut b)
  isplitl []
  · iclear Hq
    imodintro
    iright
    iapply incr_spec hzb
    iexact Hcnt
  hl_pures
  -- 3. `oneShot`
  iapply pwp_seq
  iapply pwp_putF (r := r) (E₀ := cut b)
  isplitl []
  · iclear Hq
    imodintro
    iright
    iapply oneShot_spec hrb hN₃
  hl_pures
  -- the self-putting task
  iapply pwp_seq
  iapply pwp_putF (r := r) (E₀ := cut b)
  isplitl []
  · iclear Hq
    imodintro
    iright
    iapply forever_specF
  hl_pures
  iapply pwp_of_empty
  iapply wait_spec (nspace_subset_cut hzb) $$ Hflag

end Main

/-- **Closed safety.** From the empty heap, however the main thread, the worker and the tasks it
runs interleave (`decr`'s successors, `forever`'s, the helper run by `oneShot`), no thread of
`main n` is ever stuck, and if the main thread returns, it returns `1` (`pwpAt_adequacy`, at the
ranks `Nat` with no application labels, at the level `2`, with the queue and `oneShot`'s
invariants at rank `1` and the flag and the counter at rank `0`). -/
theorem main_safeF (n : Int) (es' : List Exp) (σ' : State)
    (hsteps : ([hl(v(&mainFV) #n)], (default : State)) -·->ₜₚ* (es', σ')) :
    (∀ e' ∈ es', NotStuck (e', σ')) ∧ (∀ v, es'.head? = some (ofVal v) → v = hl_val(#1)) := by
  letI : InvGS Nat QBase NoLabels := ⟨noLabelDec⟩
  have hx : ✓ ((HeapCam.auth (heapOf default), unit) : QBase) :=
    ⟨HeapCam.auth_valid _, unit_valid⟩
  refine pwpAt_adequacy (U := NoLabels) (b := 2) (φ := fun v => v = hl_val(#1)) hx .rfl ?_
    es' σ' hsteps
  iapply main_specF (r := 1) (N := fun _ => True) (Nx := fun _ => True) (Ny := fun _ => True)
    (N₃ := fun _ => True) Nat.one_lt_two exists_not_mem exists_not_mem exists_not_mem
    exists_not_mem n

/-! ## The boundary: the handle of the queue is not storable at its rank -/

section Boundary

variable [InvGS I QBase U] {r b : I} {E₀ : NSet (IName I)} {N : Name → Prop} {q : Val}
  {J : QIface I U}

/-- The handle of a queue owns a tag of a name of rank `r`. -/
theorem isQueueF_entails_tag :
    isQueueF r b E₀ N q J ⊢
      ∃ (k : IName I) (c : Label I QBase U), ⌜k.1 = r⌝ ∧ Registry.tag k c := by
  iintro ⟨%l, %c, -, Hinv⟩
  icases invP_nspace.1 $$ Hinv with ⟨%i, -, #Ht⟩
  iexists (r, i), _
  isplit
  · ipureintro; rfl
  · iexact Ht

/-- The handle of a queue holds at the point world of its tag, for a name `i ∈ N`. -/
theorem isQueueF_holds_cell {l c : Loc} {i : Name} (hi : N i) :
    (isQueueF r b E₀ N hl_val((#l, #c)) J).holds
      (World.cell r i (Cell.tag (.inl (repr r (queueBodyF r b E₀ J l c))))) := by
  refine (?_ : invP N (queueBodyF r b E₀ J l c) ⊢ isQueueF r b E₀ N hl_val((#l, #c)) J)
    _ (invP_holds_cell hi)
  iintro #H
  iexists l, c
  isplitr
  · ipureintro; rfl
  · iexact H

/-- **The boundary.** The handle of a queue (`q = (#l, #c)`, a nonempty namespace) does not fit at
the rank `r` of the queue: `imodintro` for `floor r` fails with it in the context. A task reaches
its own queue through the interface only. -/
theorem not_fits_isQueueF {l c : Loc} (hN : ∃ i, N i) :
    ¬Fits r (isQueueF r b E₀ N hl_val((#l, #c)) J) :=
  let ⟨_, hi⟩ := hN
  not_fits_of_entails_exists_tag isQueueF_entails_tag (isQueueF_holds_cell hi)

/-- Storing the handle as a floor is possible but useless: the floor of the handle at `r` is
`False` (the truncation below `r` erases the tag of rank `r`). -/
theorem floor_isQueueF : floor r (isQueueF r b E₀ N q J) ⊢ iprop(False) := fun w hw => by
  obtain ⟨-, hP⟩ := floor_holds_sect.mp hw
  obtain ⟨k, hk⟩ := Pred.exists_holds.mp (isQueueF_entails_tag _ hP)
  obtain ⟨⟨s, x⟩, hc⟩ := Pred.exists_holds.mp hk
  obtain ⟨hkr, ht⟩ := Pred.and_holds.mp hc
  obtain ⟨hkr, -⟩ := Pred.pure_holds.mp hkr
  subst hkr
  obtain ⟨he, ho⟩ := Pred.and_holds.mp ht
  obtain ⟨e, -⟩ := Pred.pure_holds.mp he
  change s = k.1 at e
  subst e
  have h := (World.ord_iff.mp (Pred.ownM_holds.mp ho).2).2 k.1 k.2
  rw [World.cell_apply_self, sect_eq_glue, glue_snd_of_not_lt _ _ (Rank.lt_irrefl k.1)] at h
  exact (Cell.not_tag_ord_unit x h).elim

/-- Instance search finds the rank `Rank.succ r` for the handle, so `FitsBelow r` fails for it:
this is why `imodintro` fails. -/
example : True := by
  fail_if_success have : FitsBelow r (isQueueF r b E₀ N q J) := inferInstance
  trivial

end Boundary

end TaskQueueFloor
end NoStepIndex

end
