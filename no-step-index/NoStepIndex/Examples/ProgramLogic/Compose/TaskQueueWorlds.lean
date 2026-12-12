module

public import NoStepIndex.Examples.ProgramLogic.Compose.TaskQueueLock

/-! # An open specification moved to a larger world

The one monotonicity theorem of the layer (`pwp_weaken`; in the tower `pwp_weaken_cut_dec`)
applied to an *open* specification, against a non-empty interface, whose domain really grows.
The test is of the raw layer under the levels of `ProgramLogic/Level/Level.lean`: the small world has a
decoder of its own, which is not the decoder of the development, and the larger world is a level of
the development (`LabelGS`).

**The component.** A task `tick` on `((l, c), s)`: increment the counter `c` under the lock `l`
by the lock library's `incr` (calls of the lock's interface), then write into a cell `s`
protected by an invariant of rank zero, opened around the store:

    tick := λ p, incr (fst p); snd p ← #1
    cellRes s := ∃ v, s ↦ v                       (rank `Rank.zero`, the invariant `invP N₀`)

The setting is that of `Examples/ProgramLogic/Library/TaskQueueCode.lean`: the propositions
`QProp I B GF` over any base `B` that has a heap. The closed-world statement fixes the base
`QBase`.

**Item 1: a small, concrete world** (`tick_spec`). Over the cut at a rank `r₀` above zero (it
must contain the names of the invariant: the domain is not empty), at the decoder of any
interpretation `D₀`, against the lock's interface alone, at the mask `cut r₀`:

    invP N₀ (cellRes s) ⊢
      pwp (cut r₀) (dec D₀) (lockIface l (counterRes c)) ⊥ (cut r₀) (tick ((l, c), s))
        (λ _, True)

This is the only proof about `tick`.

**Item 2: the same specification in a larger world, by the layer alone** (`tick_taskWp`). For
`r₀ ≤ r`, a decoder of the development that agrees with `D₀` at the ranks below `r₀` and any
interface `J` that contains the lock's, the specification of a task of a queue of rank
`r`:

    invP N₀ (cellRes s) ⊢ taskWp r J tick ((l, c), s)

One application of `pwp_weaken_cut_dec`, in which the four parameters of the world change at
once: the domain (`cut r₀` to `cut r`), the decoder (`dec D₀` to the development's), the
interface (`lockIface l (counterRes c)` to `J`) and the mask (`cut r₀` to `cut r`).

**Item 3: use** (`client4_spec`, `main4_spec`). The main program

    main4 := λ _, let c := ref #0; let s := ref #0; let l := newLock #(); let q := init #();
               put q (tick, ((l, c), s)); tick ((l, c), s); runTask q; #()

allocates the counter, the cell `s` and the lock, and then creates the queue with its worker. Its
client part (`client4E`) is verified at the level `r` against `qlIface r q l c = queueIface r q ∪
lockIface l (counterRes c)` of `Examples/ProgramLogic/Compose/TaskQueueLock.lean`: the task handed to `put` is
item 2 at the union, and the direct call of `tick`, in non-tail position, is item 2 at the client's
own mask, focused by the bind rule (`pwp_seq`) and weakened in its postcondition (`pwp_wand`). The
client is linked with both implementations at once (`TaskQueueLock.link_union`) into a judgment
at a level `b` above `r`; so is the worker, a client against the same union (`pwp_worker`). The
invariants of `s` and of the lock are allocated at the level `b` before the queue is created;
the queue's invariant, whose tasks are against the union at the new queue, is allocated by `init`
(`init_spec_of_worker`).

**Item 4: adequacy** (`main4_safe`). At the base `QBase`, at the ranks `Nat`, with the small
world at `r₀ = 1`, the queue and the lock at `r = 2` and the main program at the level `3`, so the
weakening of item 2 goes from `cut 1` to `cut 2`. The program runs in the world `SavedLookupGF` of
invariants and saved propositions, at the greatest decoder `savedLookupGfp`, the decoder of the
development, assembled from two libraries of names in `Examples/Model/Labels/LabelSum.lean`, and
`tick` is verified at its truncation below `1` (`truncDec`: the same interpretation at rank `0`,
`False` from rank `1` on; the two differ at rank `1`, `truncDec_savedLookupGfp_ne`). From the empty
heap, no thread of a reachable configuration is stuck (the main thread, the worker and the tasks it
runs) and a value returned by the main thread is `#()`.

## What is not shown

Safety only: `acquire` may spin for ever. The queue's interface does not say which task, if any,
`runTask` runs, and the postcondition of `tick` is `True`, so nothing is shown about the values of
the counter and the cell. -/

@[expose] public noncomputable section

noncomputable section

namespace NoStepIndex
namespace TaskQueueWorlds
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State BaseLit)
open ToVal (ofVal)
open HeapLangNotation
open TaskQueue (QBase QProp QIface putV runTaskV initV queueIface taskWp pwp_put
  pwp_runTask pwp_worker init_spec_of_worker)
open Lock (newLockV incrV lockIface counterRes fits_counterRes pwp_incr newLock_spec
  isLock_alloc)
open TaskQueueLock (qlIface link_union)

/-! ## The programs -/

/-- The task: on `((l, c), s)`, increment the counter `c` under the lock `l` (`incr`), then write
`#1` into the cell `s`. -/
def tickV : Val := hl_val(λ p, v(&incrV) (fst(p)); snd(p) ← #1)

/-- The argument of the task: the lock `l`, the counter `c` and the cell `s`. -/
abbrev tickArg (l : Val) (c s : Loc) : Val := hl_val(((&l, #c), #s))

/-- The main program: allocate the counter `c`, the cell `s`, the lock `l` and the queue `q` (with
its worker); put a task `tick ((l, c), s)` into the queue, call `tick ((l, c), s)` directly, run
a task of the queue, and return `#()`. -/
def main4V : Val := hl_val(λ _,
  let c := ref(#0);
  let s := ref(#0);
  let l := v(&newLockV) #();
  let q := v(&initV) #();
  v(&putV) q (v(&tickV), ((l, c), s));
  v(&tickV) ((l, c), s);
  v(&runTaskV) q;
  #())

/-- The client part of the main program, once the counter `c`, the cell `s`, the lock `l` and
the queue `q` exist. -/
abbrev client4E (q l : Val) (c s : Loc) : Exp := hl(
  v(&putV) v(&q) (v(&tickV), ((v(&l), #c), #s));
  v(&tickV) ((v(&l), #c), #s);
  v(&runTaskV) v(&q);
  #())

variable {I : Type} [Rank I] {B : Type} [UCMRA B] [HeapIn Loc (Option Val) B]
  {GF : Type → Type} [∀ X, UCMRA (GF X)] {U : Type → Type} [InvIn GF U]

/-- The body of the invariant of the cell `s`: it holds some value. Its rank is `Rank.zero`. -/
abbrev cellRes (s : Loc) : QProp I B GF := iprop(∃ v : Val, s ↦ v)

/-- The invariant of the cell has rank zero: its names are in every cut above zero. -/
example (s : Loc) : HasRank (cellRes (I := I) (B := B) (GF := GF) s) Rank.zero := inferInstance

/-! ## Item 1: the task, in a small world -/

section Tick

variable {D₀ : (r : I) → U (Carrier B GF r) → QProp I B GF} {r₀ : I} {N₀ : Name → Prop}
  {l : Val} {c s : Loc}

/-- **The task in a small world.** Over the cut at `r₀` above zero, at the decoder of the
interpretation `D₀`, against the interface of the lock alone, at the mask `cut r₀`: `incr` by
`pwp_incr`, then the store into `s` with the invariant of the cell opened around it (its names,
of rank zero, are in the cut and in the mask). -/
theorem tick_spec (h₀ : Rank.zero < r₀) :
    invP N₀ (cellRes (B := B) (GF := GF) s) ⊢
      pwp (cut r₀) (dec D₀) (lockIface l (counterRes c)) ⊥ (cut r₀)
        hl(v(&tickV) v(&(tickArg l c s))) (fun _ => iprop(True)) := by
  iintro #Hs
  hl_rec
  hl_pures
  iapply pwp_seq
  iapply pwp_incr
  hl_pures
  imod invP_acc (nspace_subset_cut h₀) (nspace_subset_cut h₀) $$ Hs with ⟨⟨%v, Hv⟩, Hclose⟩
  iapply gwp_store $$ Hv
  iintro Hv
  imod Hclose $$ [Hv]
  · iexists _
    iexact Hv
  imodintro
  itrivial

/-! ## Item 2: the same specification, in a larger world -/

/-- **The task in a larger world, by the layer alone.** For a rank `r ≥ r₀`, a decoder of the
development that agrees with `D₀` at the ranks below `r₀` and every interface `J` that
contains the lock's: the specification of a task of a queue of rank `r`. It is `tick_spec`
moved by one application of `pwp_weaken_cut_dec`, which changes the domain (`cut r₀` to
`cut r`), the decoder (`dec D₀` to the development's), the interface (the lock's to `J`) and the
mask (`cut r₀` to `cut r`) at once. -/
theorem tick_taskWp [LabelGS I B GF U] {r : I} (h₀ : Rank.zero < r₀) (hr : r₀ ≤ r)
    (hD : ∀ t, t < r₀ → ∀ u, D₀ t u ⊣⊢ LabelGS.interp t u)
    {J : QIface I B GF} [Iface.Sub (lockIface l (counterRes c)) J] :
    invP N₀ (cellRes (B := B) (GF := GF) s) ⊢ taskWp r J tickV (tickArg l c s) :=
  (tick_spec (D₀ := D₀) h₀).trans (pwp_weaken_cut_dec hr hD Iface.Sub.le (cut_mono hr))

end Tick

/-! ## Item 3: the client, the link and the main program -/

section Client

variable {D₀ : (r : I) → U (Carrier B GF r) → QProp I B GF} [LabelGS I B GF U] {r₀ r : I}
  {N₀ : Name → Prop} {q l : Val} {c s : Loc}

/-- The client part of the main program, at the level `r` against the union of the interfaces of
the queue and the lock: it puts the task `tick ((l, c), s)` (`tick_taskWp` at the union),
calls `tick ((l, c), s)` directly in non-tail position (`tick_taskWp` at the client's own mask,
under the bind rule) and runs a task of the queue. -/
theorem client4_spec (h₀ : Rank.zero < r₀) (hr : r₀ ≤ r)
    (hD : ∀ t, t < r₀ → ∀ u, D₀ t u ⊣⊢ LabelGS.interp t u) :
    invP N₀ (cellRes (B := B) (GF := GF) s) ⊢
      pwpAt r (qlIface r q l c) ⊥ (cut r) (client4E q l c s)
        (fun v => iprop(⌜v = hl_val(#())⌝)) := by
  iintro #Hs
  hl_pures
  iapply pwp_seq
  iapply pwp_put (r := r) (q := q) (f := tickV) (a := tickArg l c s)
  isplitl []
  · iright
    iapply tick_taskWp (D₀ := D₀) h₀ hr hD
    iexact Hs
  hl_pures
  iapply pwp_seq
  iapply pwp_wand
  isplitl []
  · iapply tick_taskWp (D₀ := D₀) h₀ hr hD
    iexact Hs
  iintro %v -
  hl_pures
  iapply pwp_seq
  iapply pwp_runTask (r := r) (q := q) (NSet.Subset.refl _)
  iintro %v
  hl_pures
  hl_value
  ipureintro
  rfl

end Client

section Main

variable {D₀ : (r : I) → U (Carrier B GF r) → QProp I B GF} [LabelGS I B GF U] {r₀ r b : I}
  {N₀ Nq Nl : Name → Prop}

/-- **The main program, linked simultaneously.** A closed judgment at every level `b` above the
rank `r` of the queue and the lock. The counter, the cell and the lock cell are created by
programs, and the invariant of the cell (rank zero, `invP_alloc_level`) and the lock invariant
are allocated; then `init` creates the queue (`init_spec_of_worker`), with its invariant whose
tasks are against the union of the two interfaces at the new queue, and forks the worker, a
client (`pwp_worker`); the worker and the rest of the program (`client4_spec`) are each linked
with both implementations at once (`TaskQueueLock.link_union`). -/
theorem main4_spec (h₀ : Rank.zero < r₀) (hr : r₀ ≤ r) (hrb : r < b)
    (hD : ∀ t, t < r₀ → ∀ u, D₀ t u ⊣⊢ LabelGS.interp t u) (hN₀ : NSet.Infinite N₀)
    (hNq : NSet.Infinite Nq) (hNl : NSet.Infinite Nl) :
    ⊢ pwpAt b (∅ : QIface I B GF) ⊥ (cut b) hl(v(&main4V) #())
      (fun v => iprop(⌜v = hl_val(#())⌝)) := by
  have hNlH : NSet.Subset (nspace r Nl) (cut b) := nspace_subset_cut hrb
  hl_rec
  hl_bind
  iapply gwp_alloc
  iintro %c Hc
  hl_pures
  hl_bind
  iapply gwp_alloc
  iintro %s Hs
  hl_pures
  hl_bind
  iapply newLock_spec
  iintro %lc Hl
  haveI : HasRank (counterRes (B := B) (GF := GF) c) r := ⟨fits_counterRes r c⟩
  imod invP_alloc_level (P := cellRes (B := B) (GF := GF) s)
    (Rank.lt_trans (Rank.lt_of_lt_of_le h₀ hr) hrb) hN₀ $$ [Hs] with #Hinv
  · iexists _
    iexact Hs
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
  · iapply link_union (q := q) (l := hl_val(#lc)) (c := c) (Nq := Nq) (Nl := Nl) hrb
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
  iapply link_union (q := q) (l := hl_val(#lc)) (c := c) (Nq := Nq) (Nl := Nl) hrb
  isplitr
  · isplitl
    · iexact HQ
    · iexact Hlock
  iapply client4_spec (D₀ := D₀) h₀ hr hD
  iexact Hinv

end Main

/-! ## Item 4: the closed world -/

section Closed

open LabelSumExamples (SavedLookupU SavedLookupGF savedLookupGfp savedRef_alloc)

omit [InvIn GF U] in
/-- The interpretation `D` at the ranks below `b`, and `False` from `b` on. -/
def truncDec (D : (r : I) → U (Carrier B GF r) → QProp I B GF) (b : I) :
    (r : I) → U (Carrier B GF r) → QProp I B GF :=
  fun t u => open Classical in if t < b then D t u else iprop(False)

omit [HeapIn Loc (Option Val) B] [InvIn GF U] in
/-- The truncation of `D` below `b` agrees with `D` at the ranks below `b`. -/
theorem truncDec_agree {D : (r : I) → U (Carrier B GF r) → QProp I B GF} {b : I} :
    ∀ t, t < b → ∀ u, truncDec D b t u ⊣⊢ D t u := fun t ht u => by
  simp only [truncDec, ht, ↓reduceIte]
  exact .rfl

omit [HeapIn Loc (Option Val) B] in
/-- The two decoders of `main4_safe` differ at the rank `1`: at the reference `ref γ` of rank `1`
to a saved proposition, the greatest solution `savedLookupGfp` holds after an update that
allocates `γ` (`savedRef_alloc`), and its truncation below `1` is `False`; a basic update to
`False` is impossible (`Pred.bupd_soundness`). -/
theorem truncDec_savedLookupGfp_ne :
    ¬∀ u, truncDec (savedLookupGfp (I := Nat) (B := B) (GF := SavedLookupGF)) 1 1 u ⊣⊢
      savedLookupGfp 1 u := by
  intro h
  refine Pred.bupd_soundness (φ := False) ((savedRef_alloc
    (D := savedLookupGfp (I := Nat) (B := B) (GF := SavedLookupGF)) 1).trans
    (BIUpdate.mono (exists_elim fun _ => (h _).2.trans ?_)))
  simp only [truncDec, Nat.lt_irrefl, ↓reduceIte]
  exact .rfl

/-- The closed-world statement: from the empty heap, no thread of `main4 #()` is ever stuck (the
main thread, the worker of the queue and the tasks it runs), and if the main thread returns, it
returns `#()` (`pwpAt_adequacy_heap` at the base `QBase`, in the world `SavedLookupGF` of
invariants and saved propositions, at the ranks `Nat`, at the greatest solution `savedLookupGfp`
of the sum of the open blocks of `Examples/Model/Labels/LabelSum.lean` as the decoder of the
development, from `main4_spec` at the level `3`: the invariant of the cell at rank `0` in all the
local names, the task verified over the cut at `1` at the truncation of `savedLookupGfp` below
`1`, the queue and the lock at rank `2`, the queue in the even local names and the lock in the
odd ones). -/
theorem main4_safe (es' : List Exp) (σ' : State)
    (hsteps : ([hl(v(&main4V) #())], (default : State)) -·->ₜₚ* (es', σ')) :
    (∀ e' ∈ es', NotStuck (e', σ')) ∧ (∀ v, es'.head? = some (ofVal v) → v = hl_val(#())) := by
  letI : LabelGS Nat QBase SavedLookupGF SavedLookupU := ⟨savedLookupGfp⟩
  refine pwpAt_adequacy_heap (I := Nat) (G := RegCam Val) (GF := SavedLookupGF)
    (U := SavedLookupU) (b := 3) (φ := fun v => v = hl_val(#())) ?_ es' σ' hsteps
  iapply main4_spec (r₀ := 1) (r := 2) (N₀ := fun _ => True)
    (D₀ := truncDec (savedLookupGfp (I := Nat) (B := QBase) (GF := SavedLookupGF)) 1)
    Nat.zero_lt_one (by decide) (by decide) truncDec_agree NSet.infinite_univ NSet.infinite_even
    NSet.infinite_odd

end Closed

end TaskQueueWorlds
end NoStepIndex

end

end
