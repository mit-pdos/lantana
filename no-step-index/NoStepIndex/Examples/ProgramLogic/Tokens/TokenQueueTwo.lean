module

public import NoStepIndex.Examples.ProgramLogic.Tokens.TokenQueue
public import NoStepIndex.Examples.ProgramLogic.Library.TaskQueueClient

/-! # Two token queues from `init`, whose tasks put into each other

`Examples/ProgramLogic/Static/TaskQueueCompose.lean` links two queues of the storing kind whose tasks call each
other (`queue_link_union`), and notes that no closed program uses it: the handles of two such queues
cannot both come from `init`, which allocates the invariant of the first queue, whose tasks are
against an interface that mentions the second, before the second exists. The queues of code
tokens (`Examples/ProgramLogic/Tokens/TokenQueue.lean`) store no judgment and fix no interface, and the program
below is immediate.

    mainTwo := λ n,
      let q1 := init #();              -- the first queue and its worker
      let q2 := init #();              -- the second queue and its worker, created after
      let x  := ref #0;                -- the flag
      let ping := (rec ping arg :=     -- created at run time, captures q1, q2 and x
        let k := fst arg; let b := snd arg;
        if k ≤ #0 then x ← #1
        else if b then put q2 (ping, (k - #1, #false))
        else put q1 (ping, (k - #1, #true)));
      put q1 (ping, (n, #true));
      wait x

**Both queues come from `init`, in sequence** (`TokenQueue.init_spec`, twice, in `mainTwo_spec`),
each with its own worker, and **a task of either puts into the other**: `ping` at `(k, true)` is
put into `q1` and puts its successor into `q2`; at `(k, false)` it is put into `q2` and puts its
successor into `q1` (`ping_create`). The closure is created after both queues and captures both
handles. The table (`pPre`, `pPost`) has one entry: the argument is a pair of an integer and a
boolean, the postcondition `True`.

`mainTwo_spec` is one client of the table's interface, at any base `B` with a heap and a registry
of values (`FProp I B GF`); `mainTwo_safe` is its closed safety by `Closures.fn_adequacy`, at the
base `FBase` (the locks of the two queues and the flag at rank `0`, the table at the
level `1`, the program at the level `2`). The main program is stepped with `hl_pures_to_closure`,
which stops before the closure expression of `ping`, where `ping_create` applies. -/

@[expose] public noncomputable section

noncomputable section

namespace NoStepIndex
namespace TokenQueueTwo
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State BaseLit Binder)
open ToVal (ofVal)
open HeapLangNotation
open Closures (FProp Cfg FIface fnTok fnIface pwp_fn_create TableFits fn_adequacy)
open TaskQueue (putV initV waitV flagInv wait_spec)
open TokenQueue (isTQ put_spec init_spec)

/-! ## Programs -/

/-- The closure expression `ping` of the main program once the values it captures are known: the
two queues `q1`, `q2` and the flag `x`. -/
abbrev pingE (q1 q2 x : Val) : Exp := hl(rec ping arg :=
  let k := fst(arg);
  let b := snd(arg);
  if k ≤ #0 then v(&x) ← #1
  else if b then v(&putV) v(&q2) (ping, (k - #1, #false))
  else v(&putV) v(&q1) (ping, (k - #1, #true)))

/-- The main program. -/
def mainTwoV : Val := hl_val(λ n,
  let q1 := v(&initV) #();
  let q2 := v(&initV) #();
  let x := ref(#0);
  let ping := (rec ping arg :=
    let k := fst(arg);
    let b := snd(arg);
    if k ≤ #0 then x ← #1
    else if b then v(&putV) q2 (ping, (k - #1, #false))
    else v(&putV) q1 (ping, (k - #1, #true)));
  v(&putV) q1 (ping, (n, #true));
  v(&waitV) x)

variable {I : Type} [Rank I] {B : Type} [UCMRA B] [HeapIn Loc (Option Val) B] [TokenIn Val B]
  {GF : Type → Type} [∀ X, UCMRA (GF X)] {U : Type → Type} [InvIn GF U]

/-! ## The table -/

/-- The precondition of the table: the argument is a pair of an integer and a boolean. -/
abbrev pPre : Val → Val → FProp I B GF := fun _ a =>
  iprop(⌜∃ (k : Int) (b : Bool), a = hl_val((#k, #b))⌝)

/-- The postcondition of the table: `True`. -/
abbrev pPost : Val → Val → Val → FProp I B GF := fun _ _ _ => iprop(True)

/-- The table fits at every rank. -/
instance tableFits_p (r : I) : TableFits r (pPre (I := I) (B := B) (GF := GF)) pPost :=
  ⟨fun _ _ => fits_pure r _, fun _ _ _ => fits_true r⟩

/-! ## The closure -/

section Closure

variable [LabelGS I B GF U] {r : I} {γ : Nat} {N : Name → Prop} {J : FIface I B GF}
  [Iface.Sub (fnIface r γ pPre pPost) J] {X : Cfg I B GF → FProp I B GF} {E : NSet (IName I)}
  {Φ : Val → FProp I B GF}

/-- **Creating `ping`**, a task that bounces between two queues: at `(k, true)` it puts its
successor into `q2`, at `(k, false)` into `q1` (`put_spec`, which acquires the lock of that
queue), with its own token; at `k ≤ 0` it sets the flag. The handles of both queues are those of
the context of the creation. -/
theorem ping_create (hr : Rank.zero < r) {q1 q2 : Val} {x : Loc} :
    iprop(isTQ Rank.zero N γ pPre q1 ∗ isTQ Rank.zero N γ pPre q2 ∗ flagInv N x ∗
        (∀ f, fnTok γ f hl_val(#()) -∗ Φ f)) ⊢
      pwpAt r J X E (pingE q1 q2 hl_val(#x)) Φ := by
  have h0 : NSet.Subset (nspace Rank.zero N) (cut r) := nspace_subset_cut hr
  iintro ⟨#Hq1, #Hq2, #Hx, HΦ⟩
  iapply pwp_fn_create (r := r) (γ := γ) (Pre := pPre) (Post := pPost) (x := hl_val(#()))
  isplitr [HΦ]
  · iintro !> %a #Htok %ha
    obtain ⟨k, b, rfl⟩ := ha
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
      cases b
      · hl_pures
        iapply put_spec h0 h0
        isplitr
        · iexact Hq1
        isplitr
        · iexact Htok
        isplitr
        · ipureintro
          exact ⟨k - 1, true, rfl⟩
        · itrivial
      · hl_pures
        iapply put_spec h0 h0
        isplitr
        · iexact Hq2
        isplitr
        · iexact Htok
        isplitr
        · ipureintro
          exact ⟨k - 1, false, rfl⟩
        · itrivial
  · iexact HΦ

end Closure

/-! ## The main program -/

section Main

variable [LabelGS I B GF U] {r : I} {γ : Nat} {N : Name → Prop}

/-- **The main program, one client of the table**: two queues from `init`, one after the other,
each with its worker; then the flag; then `ping`, which captures both queues; `ping` is put into
`q1`, and `wait` returns the flag once it is `1`. -/
theorem mainTwo_spec (hr : Rank.zero < r) (hN : NSet.Infinite N) (n : Int) :
    ⊢ pwpAt r (fnIface (B := B) (GF := GF) r γ pPre pPost) ⊥ (cut r) hl(v(&mainTwoV) #n)
      (fun v => iprop(⌜v = hl_val(#1)⌝)) := by
  have h0 : NSet.Subset (nspace Rank.zero N) (cut r) := nspace_subset_cut hr
  hl_rec
  hl_bind
  iapply init_spec (r := r) (s := Rank.zero) (N := N) (γ := γ) (Pre := pPre) (Post := pPost)
    (fun _ _ => .rfl) hN h0 (NSet.Subset.refl _)
  iintro %q1 #Hq1
  hl_pures_to_closure
  hl_bind
  iapply init_spec (r := r) (s := Rank.zero) (N := N) (γ := γ) (Pre := pPre) (Post := pPost)
    (fun _ _ => .rfl) hN h0 (NSet.Subset.refl _)
  iintro %q2 #Hq2
  hl_pures_to_closure
  hl_bind
  iapply gwp_alloc
  iintro %x Hx
  imod invP_alloc_level (E := cut r) (P := iprop(∃ v : Val, x ↦ v)) hr hN $$ [Hx] with #Hflag
  · iexists _
    iexact Hx
  hl_pures_to_closure
  hl_bind
  iapply ping_create (γ := γ) (q1 := q1) (q2 := q2) (x := x) hr
  isplitr
  · iexact Hq1
  isplitr
  · iexact Hq2
  isplitr
  · iexact Hflag
  iintro %f #Htok
  hl_pures_to_closure
  iapply pwp_seq
  iapply put_spec h0 h0
  isplitr
  · iexact Hq1
  isplitr
  · iexact Htok
  isplitr
  · ipureintro
    exact ⟨n, true, rfl⟩
  hl_pures_to_closure
  iapply wait_spec h0 $$ Hflag

end Main

/-- **The closed program is safe**: from the empty heap, no thread of any reachable configuration
of `mainTwo n` (the main thread, the two workers, and the tasks they run) is stuck, and a value
returned by the main thread is `1` (`fn_adequacy`, the table at the level `1`). -/
theorem mainTwo_safe (n : Int) (es' : List Exp) (σ' : State)
    (hsteps : ([hl(v(&mainTwoV) #n)], (default : State)) -·->ₜₚ* (es', σ')) :
    (∀ e' ∈ es', NotStuck (e', σ')) ∧ (∀ v, es'.head? = some (ofVal v) → v = hl_val(#1)) :=
  fn_adequacy (r := 1) pPre pPost (φ := fun v => v = hl_val(#1))
    (mainTwo_spec (N := fun _ => True) Nat.zero_lt_one NSet.infinite_univ n) es' σ' hsteps

end TokenQueueTwo
end NoStepIndex

end

end
