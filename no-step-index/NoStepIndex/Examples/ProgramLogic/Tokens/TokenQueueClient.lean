import NoStepIndex.Examples.ProgramLogic.Tokens.TokenQueue
import NoStepIndex.Examples.ProgramLogic.Library.TaskQueueClient

/-! # A client of the token queue: one table, one link

A closed program over the queue of code tokens of `Examples/ProgramLogic/Tokens/TokenQueue.lean`. Its closures
are created at run time through the closures table of `Examples/ProgramLogic/Tokens/Closures.lean`; the whole
program is one client of the table's interface, closed by the table's adequacy theorem.

    mainT := λ n,
      let q  := init #();                     -- the queue and its worker exist first
      let x  := ref #0;                       -- the flag
      let lk := newLock #();                  -- a lock created after the queue and its worker
      let c  := ref #0;                       -- protected by lk
      let p  := ref #0;                       -- the private cell of the task chain
      let decr := (rec decr arg :=            -- created at run time, captures q, x, lk, c
        let pp := fst arg; let k := snd arg;
        if k ≤ #0 then x ← #1
        else (pp ← !pp + #1;
              acquire lk; c ← !c + #1; release lk;
              put q (decr, (pp, k - #1))));
      let helper := (λ _, runTask q);
      put q (helper, #()); put q (decr, (p, n));
      wait x

**The table** (`tPre`, `tPost`): at the entry `#()` (the helper) the precondition is trivial; at
every other entry (the entry `#1` of `decr`) it is a private cell that travels with the task,
`a = (#p, #n)` and `p ↦ #m`. The postcondition is `True`.

## What is shown

1. **A stored task takes the lock that protects the queue it is stored in.** `decr_create`: the
   body of `decr`, a task stored in `q`, calls `put q`, which acquires the lock of `q`
   (`TokenQueue.put_spec`), with its own token (recursion through the table, no induction).
   `helper_create`: the body of `helper`, stored in `q`, calls `runTask q`, which acquires the
   lock of `q`, takes a token out and calls it (`TokenQueue.runTask_spec`). Both bodies hold the
   handle `isTQ` of the queue, which fits at the level of the table: the queue's resource is
   tokens and preconditions, not judgments.
2. **Creation order is free.** `mainT_spec`: the lock `lk` is created after the queue and its
   running worker (`TokenQueue.init_spec`), and the closure `decr`, created after both, captures
   both handles (`decr_create` takes `isTQ … q` and `isLock … lk` from the context of the
   creation).
3. **One interface, one link.** `mainT_spec : ⊢ pwpAt r (fnIface r γ tPre tPost) ⊥ (cut r)
   (mainT #n) (fun v => ⌜v = #1⌝)`; `mainT_safe` by `Closures.fn_adequacy`. No other
   implementation, no order of links.
4. **Ranks** (`ranks`): the preconditions, the content of the queue's lock, the resource of `lk`
   and the body of the flag have rank `0` (the two lock handles and the flag's handle rank `1`);
   the table fits at the level `1` (`tableFits_t`); the bodies open invariants of rank `0`, so
   the table's level is above `0` (`hr`); the closed program is at the level `2`
   (`fn_adequacy` links at `r + 1`). The rank of the queue's lock is that of the preconditions,
   whatever code the tokens name.

The main program is stepped with `hl_pures_to_closure`, which stops before each closure
expression that is not applied at once: there the creation rule (`decr_create`,
`helper_create`) applies. `hl_pures` would step the closure expression to its value, with no
token made.

Everything is stated at any base `B` with a heap and a registry of values (`FProp I B GF`, the
setting of `Examples/ProgramLogic/Tokens/ClosuresSpec.lean`), except `ranks` and `mainT_safe`, at
the base `FBase` of `fn_adequacy`. -/

noncomputable section

namespace NoStepIndex
namespace TokenQueueClient
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State BaseLit Binder)
open ToVal (ofVal)
open HeapLangNotation
open Closures (FBase FProp Cfg FIface fnTok fnIface pwp_fn_create TableFits fn_adequacy)
open TaskQueue (acquireV releaseV putV runTaskV initV waitV flagInv wait_spec)
open Lock (isLock newLockV newLock_spec isLock_alloc counterRes gwp_acquire gwp_release)
open TokenQueue (tqContent isTQ put_spec runTask_spec init_spec)

/-! ## Programs -/

/-- The closure expression `decr` of the main program once the values it captures are known: the
queue `q`, the flag `x`, the lock `lk` and the cell `c` protected by `lk`. -/
abbrev decrE (q x lk c : Val) : Exp := hl(rec decr arg :=
  let pp := fst(arg);
  let k := snd(arg);
  if k ≤ #0 then v(&x) ← #1
  else (pp ← !pp + #1;
    v(&acquireV) v(&lk);
    v(&c) ← !v(&c) + #1;
    v(&releaseV) v(&lk);
    v(&putV) v(&q) (decr, (pp, k - #1))))

/-- The main program. -/
def mainTV : Val := hl_val(λ n,
  let q := v(&initV) #();
  let x := ref(#0);
  let lk := v(&newLockV) #();
  let c := ref(#0);
  let p := ref(#0);
  let decr := (rec decr arg :=
    let pp := fst(arg);
    let k := snd(arg);
    if k ≤ #0 then x ← #1
    else (pp ← !pp + #1;
      v(&acquireV) lk;
      c ← !c + #1;
      v(&releaseV) lk;
      v(&putV) q (decr, (pp, k - #1))));
  let helper := (λ _, v(&runTaskV) q);
  v(&putV) q (helper, #());
  v(&putV) q (decr, (p, n));
  v(&waitV) x)

variable {I : Type} [Rank I] {B : Type} [UCMRA B] [HeapIn Loc (Option Val) B] [TokenIn Val B]
  {GF : Type → Type} [∀ X, UCMRA (GF X)] {U : Type → Type} [InvIn GF U]

/-! ## The table -/

/-- The preconditions of the table: trivial at the entry `#()`; elsewhere a private cell `p`,
passed with a counter `n` as the argument `(#p, #n)`. -/
abbrev tPre : Val → Val → FProp I B GF := fun x a =>
  iprop(⌜x = hl_val(#())⌝ ∨ ∃ (p : Loc) (n m : Int), ⌜a = hl_val((#p, #n))⌝ ∗ p ↦ hl_val(#m))

/-- The postconditions of the table: `True`. -/
abbrev tPost : Val → Val → Val → FProp I B GF := fun _ _ _ => iprop(True)

/-- The preconditions have rank zero. -/
instance hasRank_tPre (x a : Val) : HasRank (tPre (I := I) (B := B) (GF := GF) x a) Rank.zero :=
  inferInstance

/-- The table fits at every rank. -/
instance tableFits_t (r : I) : TableFits r (tPre (I := I) (B := B) (GF := GF)) tPost :=
  ⟨fun _ _ => HasRank.fits_of_le (Rank.zero_le r), fun _ _ _ => fits_true r⟩

/-! ## The closures -/

section Closures

variable [LabelGS I B GF U] {r : I} {γ : Nat} {N : Name → Prop} {J : FIface I B GF}
  [Iface.Sub (fnIface r γ tPre tPost) J] {X : Cfg I B GF → FProp I B GF} {E : NSet (IName I)}
  {Φ : Val → FProp I B GF}

/-- **Creating `decr`**, a task that puts itself into the queue it is stored in. The body, at
every argument `(#p, #k)` with its private cell, sets the flag (`k ≤ 0`) or bumps its cell, bumps
`c` under the lock `lk` (by the handle of `lk`), and puts `decr` at `k - 1` into `q` by `put`,
which acquires the lock of `q`, with the token of `decr` that the body is given. The handles of
`q`, `lk` and the flag are those of the context of the creation. -/
theorem decr_create (hr : Rank.zero < r) {q : Val} {x lk c : Loc} :
    iprop(isTQ Rank.zero N γ tPre q ∗ isLock Rank.zero N hl_val(#lk) (counterRes c) ∗
        flagInv N x ∗ (∀ f, fnTok γ f hl_val(#1) -∗ Φ f)) ⊢
      pwpAt r J X E (decrE q hl_val(#x) hl_val(#lk) hl_val(#c)) Φ := by
  have h0 : NSet.Subset (nspace Rank.zero N) (cut r) := nspace_subset_cut hr
  iintro ⟨#Hq, #Hlk, #Hx, HΦ⟩
  iapply pwp_fn_create (r := r) (γ := γ) (Pre := tPre) (Post := tPost) (x := hl_val(#1))
  isplitr [HΦ]
  · iintro !> %a #Htok HP
    icases HP with (%h | ⟨%pp, %k, %m, %ha, Hp⟩)
    · cases h
    subst ha
    hl_norm
    hl_pures
    by_cases hk : k ≤ 0
    · isimp only [decide_eq_true hk]
      hl_pures
      imod invP_acc_level hr h0 $$ Hx with ⟨⟨%v, Hv⟩, Hclose⟩
      iapply gwp_store $$ Hv
      iintro Hv
      imod Hclose $$ [Hv]
      · iexists _
        iexact Hv
      imodintro
      itrivial
    · isimp only [decide_eq_false hk]
      hl_pures
      hl_bind
      iapply gwp_load $$ Hp
      iintro Hp
      hl_pures
      hl_bind
      iapply gwp_store $$ Hp
      iintro Hp
      hl_pures
      iapply pwp_seq
      iapply gwp_acquire (Lock.callable h0) h0
      isplitl []
      · iexact Hlk
      iintro ⟨%j, Hc⟩
      hl_pures
      hl_bind
      iapply gwp_load $$ Hc
      iintro Hc
      hl_pures
      hl_bind
      iapply gwp_store $$ Hc
      iintro Hc
      hl_pures
      iapply pwp_seq
      iapply gwp_release (Lock.callable h0) h0
      isplitl []
      · iexact Hlk
      isplitl [Hc]
      · iexists j + 1
        iexact Hc
      hl_pures
      iapply put_spec h0 h0
      isplitr
      · iexact Hq
      isplitr
      · iexact Htok
      isplitl [Hp]
      · iright
        iexists pp, k - 1, m + 1
        isplitr
        · ipureintro; rfl
        · iexact Hp
      · itrivial
  · iexact HΦ

/-- **Creating `helper`**, a task that runs another task of the queue it is stored in: its body
calls `runTask q`, which acquires the lock of `q`, takes a token out and calls it. -/
theorem helper_create (hr : Rank.zero < r) {q : Val} :
    iprop(isTQ Rank.zero N γ tPre q ∗ (∀ f, fnTok γ f hl_val(#()) -∗ Φ f)) ⊢
      pwpAt r J X E hl(λ _, v(&runTaskV) v(&q)) Φ := by
  have h0 : NSet.Subset (nspace Rank.zero N) (cut r) := nspace_subset_cut hr
  iintro ⟨#Hq, HΦ⟩
  iapply pwp_fn_create (r := r) (γ := γ) (Pre := tPre) (Post := tPost) (x := hl_val(#()))
  isplitr [HΦ]
  · iintro !> %a #Htok -
    hl_norm
    iapply runTask_spec (γ := γ) (Pre := tPre) (Post := tPost) (fun _ _ => .rfl) h0 h0
      (NSet.Subset.refl _)
    isplitr
    · iexact Hq
    isplit
    · itrivial
    · iintro %x %a %v -
      itrivial
  · iexact HΦ

end Closures

/-! ## The main program -/

section Main

variable [LabelGS I B GF U] {r : I} {γ : Nat} {N : Name → Prop}

/-- **The main program, one client of the table**: at the level `r` of the table, against the
table's interface alone. The queue and its worker are created first (`init_spec`), then the flag,
then the lock `lk` and its cell; the closures are created after all of them and capture their
handles (`decr_create`, `helper_create`); both are put into the queue (`put_spec`), and `wait`
returns the flag once it is `1`. -/
theorem mainT_spec (hr : Rank.zero < r) (hN : NSet.Infinite N) (n : Int) :
    ⊢ pwpAt r (fnIface (B := B) (GF := GF) r γ tPre tPost) ⊥ (cut r) hl(v(&mainTV) #n)
      (fun v => iprop(⌜v = hl_val(#1)⌝)) := by
  have h0 : NSet.Subset (nspace Rank.zero N) (cut r) := nspace_subset_cut hr
  hl_rec
  hl_bind
  iapply init_spec (r := r) (s := Rank.zero) (N := N) (γ := γ) (Pre := tPre) (Post := tPost)
    (fun _ _ => .rfl) hN h0 (NSet.Subset.refl _)
  iintro %q #Hq
  hl_pures_to_closure
  hl_bind
  iapply gwp_alloc
  iintro %x Hx
  imod invP_alloc_level (E := cut r) (P := iprop(∃ v : Val, x ↦ v)) hr hN $$ [Hx] with #Hflag
  · iexists _
    iexact Hx
  hl_pures_to_closure
  hl_bind
  iapply newLock_spec
  iintro %lc Hlc
  hl_pures_to_closure
  hl_bind
  iapply gwp_alloc
  iintro %c Hc
  imod isLock_alloc (D := LabelGS.interp) (r := Rank.zero) (N := N) (P := counterRes c) (c := lc) hN
    h0 $$ [Hlc Hc] with #Hlk
  · isplitl [Hlc]
    · iexact Hlc
    · iexists 0
      iexact Hc
  hl_pures_to_closure
  hl_bind
  iapply gwp_alloc
  iintro %p Hp
  hl_pures_to_closure
  hl_bind
  iapply decr_create (γ := γ) (q := q) (x := x) (lk := lc) (c := c) hr
  isplitr
  · iexact Hq
  isplitr
  · iexact Hlk
  isplitr
  · iexact Hflag
  iintro %fd #Htd
  hl_pures_to_closure
  hl_bind
  iapply helper_create (γ := γ) (q := q) hr
  isplitr
  · iexact Hq
  iintro %fh #Hth
  hl_pures_to_closure
  iapply pwp_seq
  iapply put_spec h0 h0
  isplitr
  · iexact Hq
  isplitr
  · iexact Hth
  isplitr
  · ileft
    ipureintro; rfl
  hl_pures_to_closure
  iapply pwp_seq
  iapply put_spec h0 h0
  isplitr
  · iexact Hq
  isplitr
  · iexact Htd
  isplitl [Hp]
  · iright
    iexists p, n, 0
    isplitr
    · ipureintro; rfl
    · iexact Hp
  hl_pures_to_closure
  iapply wait_spec h0 $$ Hflag

end Main

/-! ## The ranks and the closed program -/

/-- **The ranks**, at the base `FBase` and the ranks `Nat`: the preconditions, the content of the
queue's lock, the resource of the later lock `lk` and the body of the flag have rank `0`; the
handles of the two locks rank `1`; the table fits at the level `1`. -/
theorem ranks (γ : Nat) (N : Name → Prop) (x a q : Val) (c l : Loc) :
    HasRank (tPre (I := Nat) (B := FBase) (GF := Over NoLabels RegF) x a) 0 ∧
      HasRank (tqContent (I := Nat) (B := FBase) (GF := Over NoLabels RegF) γ tPre c) 0 ∧
      HasRank (isTQ (I := Nat) (B := FBase) (GF := Over NoLabels RegF) (U := NoLabels) 0 N γ tPre
        q) 1 ∧
      HasRank (counterRes (I := Nat) (B := FBase) (GF := Over NoLabels RegF) c) 0 ∧
      HasRank (isLock (I := Nat) (B := FBase) (GF := Over NoLabels RegF) (U := NoLabels) 0 N
        hl_val(#l) (counterRes c)) 1 ∧
      HasRank (iprop(∃ v : Val, l ↦ v) : FProp Nat FBase (Over NoLabels RegF)) 0 ∧
      TableFits 1 (tPre (I := Nat) (B := FBase) (GF := Over NoLabels RegF)) tPost :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance⟩

/-- **The closed program is safe**: from the empty heap, no thread of any reachable configuration
of `mainT n` (the main thread, the worker, and the tasks it runs, `decr`'s successors included) is
stuck, and a value returned by the main thread is `1`. One link: `fn_adequacy`, the table at the
level `1`, the program at the level `2`. -/
theorem mainT_safe (n : Int) (es' : List Exp) (σ' : State)
    (hsteps : ([hl(v(&mainTV) #n)], (default : State)) -·->ₜₚ* (es', σ')) :
    (∀ e' ∈ es', NotStuck (e', σ')) ∧ (∀ v, es'.head? = some (ofVal v) → v = hl_val(#1)) :=
  fn_adequacy (r := 1) tPre tPost (φ := fun v => v = hl_val(#1))
    (mainT_spec (N := fun _ => True) Nat.zero_lt_one NSet.infinite_univ n) es' σ' hsteps

end TokenQueueClient
end NoStepIndex

end
