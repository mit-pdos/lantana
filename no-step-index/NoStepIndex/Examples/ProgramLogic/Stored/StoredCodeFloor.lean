import NoStepIndex.Examples.ProgramLogic.Library.TaskQueueCode
import NoStepIndex.ProgramLogic.Stored.Judgment

/-! # Stored code as floors: function specifications and one-shot tasks

Two patterns of code stored in the heap, verified at **one ambient level `b`** (`pwpAt b`) against
an arbitrary ambient interface `J`. The specification of the stored code is kept as the
floor at a rank `r` (`Model/Tower/Floor.lean`) of a judgment at the level `b`, as the queue of
`Examples/ProgramLogic/Stored/TaskQueueFloor.lean` keeps its tasks. No hand-written fitting lemma and no
`HasRank` instance is needed: every rank below is found by instance search through the
abbreviations. The setting (`QBase`, `QProp`, `QIface`) is that of
`Examples/ProgramLogic/Library/TaskQueueCode.lean`.

## A. Function specifications as propositions

    isFun r b J f Pre Post  :=  floor r (□ ∀ a, Pre a -∗ pwpAt b J ⊥ (cut b) (f a) (Post a))

is the specification of the function value `f`, Iris's nested triple
`□ ∀ a, {Pre a} f a {Post a}`, for arbitrary `Pre : Val → PROP` and `Post : Val → Val → PROP`:
there is no rank condition on them, since the floor fits at `r` by construction.

**Rules.**
* `isFun` is persistent and has the rank `r` by instance search (`HasRank.floor`): it can be put
  in an invariant of rank `r`, and it stays in the context across `imodintro` for every floor at a
  rank `≥ r`. It is monotone in the rank (`isFun_le`, by `floor_le`).
* Consequence (`isFun_weaken`): contravariant in `Pre` and covariant in `Post`, for closed
  entailments; `isFun_weaken_floor` takes the two entailments as wands stored at `r`.
* Introduction (`isFun_intro`): from a persistent context `Γ` of rank `≤ r` (`FitsBelow r Γ`,
  found by instance search) and a proof of `f a` from `Γ` and `Pre a` at every argument. In proof
  mode the recipe is `imodintro` (which checks that every hypothesis has a rank `≤ r`), then
  `iintro !> %a HPre` and the proof of `f a`, with no rank condition on `f`'s code or on what it
  opens (`twice_spec`, `mkCounter_spec`, `mkCounterInv_spec`).
* Recursive functions (`isFun_intro_coind`): the proof of `f a` is at the coinduction hypothesis
  `funHyp b f Pre Post Γ`, the Lean-level family of the calls of `f` at the mask `cut b` with `Γ`
  and the precondition (`pwp_pcoind`). The hypothesis is usable after a step. A recursive call in
  tail position reaches it by the step before the call (`pwp_pure_reshape_coind`,
  `pwp_rec_reshape_coind`). A recursive call **under an evaluation context** reaches it too: the
  β-step of the call being proved makes it usable at once (`hl_rec_release`, `gwp_rec_reshape`;
  the goal becomes a `gwp` with the hypothesis usable at once), bind is a closure of the judgment
  at all hypotheses, so the hypothesis stays usable inside the context (`hl_bind`, which on a
  `gwp` goal is `gwp_bind_reshape`), and the call is closed by it (`gwp_base`), with the
  postcondition of the specification weakened to the continuation (`gwp_wand`).
* The call (`isFun_call`, `isFun_call_post`): at the mask `cut b` (no invariant of the level is
  open), against every `J`, **at any coinduction hypothesis `X`**: the stored judgment is at `⊥`,
  and `pwp_wand` moves it to `X`.

**Programs** (HeapLang).
* Higher order. `twice := λ f x, f (f x)`: from `isFun f P Q` and a closed entailment
  `Q a v ⊢ P v`, `twice f` returns a closure with `isFun _ P (λ _ w, ∃ v, Q v w)`
  (`twice_spec`). `repeat := λ g, rec loop n := if n ≤ 0 then () else (g (); loop (n - 1))`: from
  `isFun g (λ _, R) (λ _ _, R)`, for any `R`, `repeat g` returns a recursive closure with
  `isFun _ (λ a, ⌜a is an integer⌝ ∗ R) (λ _ _, R)` (`repeat_spec`; the closure by
  `isFun_intro_coind` with `Γ = isFun g …`, `repeatClo_spec`).
* Recursion under an evaluation context. `sumTo := rec f n := if n ≤ 0 then 0 else n + f (n - 1)`
  computes `1 + ⋯ + n`: `isFun _ (λ a, ⌜a = k⌝) (λ a v, ⌜a = k ∧ v = 1 + ⋯ + k⌝)` (`sumTo_spec`,
  by `isFun_intro_coind` with the recursive call closed by the hypothesis under `k + □`).
* Closures that capture. `mkCounter := λ _, let c := ref 0; λ _, c ← !c + 1` returns a closure
  whose pre- and postcondition are the points-to of `c` (`mkCounter_spec`), or, for the same code,
  a closure that captures the handle of the invariant `∃ n, c ↦ n` of rank `0` and needs no
  precondition (`mkCounterInv_spec`): the handle has rank `1 ≤ r` and stays in the proof context
  across `imodintro`.
* A closure stored in a cell. An invariant of rank `r` (found by instance search) with body
  `cellBody l := ∃ f, l ↦ f ∗ isFun r b J f Pre Post`; `set l g` replaces the stored closure
  (`set_spec`, at every mask that contains the names of the cell), `call l a` reads the cell and
  calls its content (`call_spec`). `mainA` creates a counter closure (the version with the
  invariant), puts it in a cell, forks a thread that calls the stored closure, replaces it by a
  second counter closure and calls the cell's content (`mainA_spec`); closed safety from the empty
  heap (`mainA_safe`, at the ranks `Nat`: the counters' invariants at rank `0`, the cell at rank
  `1`, the level `2`).

**The boundary.** The handle of an invariant whose body has rank `r` has the rank
`Rank.succ r`. It does not fit at `r` (`not_fits_invP`, `Model/InvTower/Invariants.lean`), and its
floor at `r` is `False` (`floor_invP`: the truncation below `r` erases the tag of rank `r`); for
the cell, `not_fits_isCell` and `floor_isCell`, and instance search finds no `FitsBelow r` for its
handle.
So the specification of a closure whose body opens the cell, Landin's knot
`l ← (λ a, (!l) a)`, cannot be introduced at the rank `r` of the cell: `imodintro` fails with the
handle in the context, and a handle stored as its floor at `r` is `False`. That recursion goes
through an interface instead (`Examples/ProgramLogic/Tokens/ClosuresClient.lean`: the knot with a first-order
invariant of rank zero over the tokens of a static table; `Examples/ProgramLogic/Stored/TaskQueueFloor.lean`:
reentrant tasks through `put`). A closure that captures the handle is specified at a higher rank:
`mkCaller := λ l, λ a, call l a` returns a closure with `isFun (Rank.succ r) …`
(`mkCaller_spec`), which a cell of rank `Rank.succ r` holds (`storeCaller_spec`), but not the cell
of rank `r` it reads (`isFun_le` goes up only).

## B. A one-shot handoff

    isTask r b J f a Post  :=  floor r (pwpAt b J ⊥ (cut b) (f a) Post)

is a task: the judgment of the call `f a`, stored as its floor at `r`. It has the rank `r` and is
**not persistent**: the judgment may own resources, and the task is run once (`isTask_run`, at
any coinduction hypothesis).

A slot `s` shared by a sender and a receiver is the invariant `isSlot` (rank `r`, found by
instance search) with body `s ↦ injl () ∨ ∃ f a, s ↦ injr (f, a) ∗ isTask r b J f a Post`:

    send := λ s p, s ← injr p                                   send_spec: takes isTask
    recv := rec loop s := match xchg(s, injl ()) with
              | injl _ => loop s | injr p => (fst p) (snd p)    recv_spec: returns with Post

`recv` exchanges the empty value in until a task comes out, and then runs it in tail position; the
loop is proved by `pwp_pcoind` with the Lean-level family `recvHyp`. `send` overwrites: a task
still in the slot is dropped (safety only; the client sends once).

**The client** (`mainB`) allocates `x ↦ 0`, a cell `y` under an invariant `∃ n, y ↦ n` of rank
`0`, and the slot; forks `recv s`; and sends `(task, (x, y))`, where `task p` stores `1` into `x`
and increments `y` (opening `y`'s invariant twice). The task is stored by `imodintro` from the
private points-to `x ↦ 0` (spatial, rank `0`) and the persistent handle of `y`'s invariant (rank
`1 ≤ r`), which stays in the proof context across the introduction; the slot's handle (rank
`Rank.succ r`) is cleared first (with it in the context `imodintro` fails).

What the proof of a stored task needs from the context: hypotheses whose ranks are `≤ r` (found by
instance search; spatial or persistent), and anything pure or Lean-level (the locations, `0 < b`),
which crosses the floor for free. The specifications used inside the task are the ordinary ones at
the level `b` (the heap rules, `invP_acc_level`): the proof of the task is the plain lemma
`task_spec` at the level `b`, applied under the floor, with no restatement at the rank `r`.
`mainB_safe`: closed safety from the empty heap, and the main thread returns `()` (at the ranks
`Nat`: `y`'s invariant at rank `0`, the slot at rank `1`, the level `2`).

## Hypotheses

The stored judgments are at the empty hypothesis `⊥`. Their uses (`isFun_call`,
`isFun_call_post`, `isTask_run`) hold at every coinduction hypothesis, by `pwp_wand`. So do the
specifications `twice_spec`, `repeat_spec`, `mkCounter_spec`, `mkCounterInv_spec`, `set_spec`,
`call_spec`, `mkCaller_spec`, `storeCaller_spec` and `send_spec`; `recv_spec`, `task_spec` and the
main programs are stated at `⊥` (and move to any hypothesis by `pwp_wand`). -/

noncomputable section

namespace NoStepIndex
namespace StoredCodeFloor
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State BaseLit)
open ToVal (ofVal)
open HeapLangNotation
open TaskQueue (QBase QProp Cfg QIface)

variable {I : Type} [Rank I] {GF : Type → Type}
  [∀ X, UCMRA (GF X)] {U : Type → Type} [InvIn GF U]

/-! ## A. Function specifications as propositions -/

section Fun

variable [LabelGS I QBase GF U]

/-- **The specification of the function value `f`** with the precondition `Pre` and the
postcondition `Post`, at the level `b` against the interface `J`, stored as the floor at `r` of
the nested triple: at every argument `a`, from `Pre a`, the call `f a` at the mask `cut b` returns
with `Post a`. -/
abbrev isFun (r b : I) (J : QIface I QBase GF) (f : Val) (Pre : Val → QProp I QBase GF)
    (Post : Val → Val → QProp I QBase GF) : QProp I QBase GF :=
  floor r iprop(□ ∀ a, Pre a -∗ pwpAt b J ⊥ (cut b) hl(v(&f) v(&a)) (Post a))

variable {r r' b : I} {J : QIface I QBase GF} {f : Val} {Pre Pre' : Val → QProp I QBase GF}
  {Post Post' : Val → Val → QProp I QBase GF}

/-- The specification is persistent, by instance search. -/
example : Persistent (isFun r b J f Pre Post) := inferInstance

/-- The specification has the rank `r`, by instance search, for arbitrary `Pre` and `Post`. -/
example : HasRank (isFun r b J f Pre Post) r := inferInstance

/-- The specification is monotone in the rank. -/
theorem isFun_le (h : r ≤ r') : isFun r b J f Pre Post ⊢ isFun r' b J f Pre Post := floor_le h

/-- **The call**, at the mask `cut b`, at any coinduction hypothesis `X`: the specification, the
precondition, and what the postcondition gives. -/
theorem isFun_call {X : Cfg I QBase GF → QProp I QBase GF} {a : Val} {Φ : Val → QProp I QBase GF} :
    isFun r b J f Pre Post ∗ Pre a ∗ (∀ v, Post a v -∗ Φ v) ⊢
      pwpAt b J X (cut b) hl(v(&f) v(&a)) Φ := by
  iintro ⟨#Hf, HP, HΦ⟩
  iapply pwp_wand
  isplitl [HP]
  · iapply Hf
    iexact HP
  · iexact HΦ

/-- The call, with the postcondition of the specification. -/
theorem isFun_call_post {X : Cfg I QBase GF → QProp I QBase GF} {a : Val} :
    isFun r b J f Pre Post ∗ Pre a ⊢ pwpAt b J X (cut b) hl(v(&f) v(&a)) (Post a) := by
  iintro ⟨#Hf, HP⟩
  iapply isFun_call
  isplitr
  · iexact Hf
  isplitl [HP]
  · iexact HP
  · iintro %v H
    iexact H

/-- **The consequence rule**: contravariant in the precondition, covariant in the postcondition.
The specification is introduced again by `imodintro`, with itself (rank `r`) in the context. -/
theorem isFun_weaken (hPre : ∀ a, Pre' a ⊢ Pre a)
    (hPost : ∀ a v, Post a v ⊢ Post' a v) :
    isFun r b J f Pre Post ⊢ isFun r b J f Pre' Post' := by
  iintro #Hf
  imodintro
  iintro !> %a HP
  iapply isFun_call
  isplitr
  · iexact Hf
  isplitl [HP]
  · iapply hPre
    iexact HP
  · iintro %v H
    iapply hPost
    iexact H

/-- The consequence rule with the two entailments given as wands stored at `r`. -/
theorem isFun_weaken_floor :
    isFun r b J f Pre Post ∗ floor r iprop(□ ∀ a, Pre' a -∗ Pre a) ∗
        floor r iprop(□ ∀ a v, Post a v -∗ Post' a v) ⊢
      isFun r b J f Pre' Post' := by
  iintro ⟨#Hf, #HPre, #HPost⟩
  imodintro
  iintro !> %a HP
  iapply isFun_call
  isplitr
  · iexact Hf
  isplitl [HP]
  · iapply HPre
    iexact HP
  · iintro %v H
    iapply HPost
    iexact H

/-- **The introduction rule**: a persistent context `Γ` of rank `≤ r` (found by instance search)
from which every call `f a` satisfies its specification gives the specification. -/
theorem isFun_intro {Γ : QProp I QBase GF} [Persistent Γ] [hΓ : FitsBelow r Γ]
    (h : ∀ a, Γ ∗ Pre a ⊢ pwpAt b J ⊥ (cut b) hl(v(&f) v(&a)) (Post a)) :
    Γ ⊢ isFun r b J f Pre Post := by
  refine floor_intro hΓ.fits ?_
  iintro #HΓ !> %a HP
  iapply h
  isplitr
  · iexact HΓ
  · iexact HP

variable (b f Pre Post) in
/-- The coinduction hypothesis of a recursive function: the calls of `f` at the mask `cut b`, at
any argument, with the context `Γ` and the precondition. A Lean-level family, so it survives the
introduction of the floor. -/
abbrev funHyp (Γ : QProp I QBase GF) : Cfg I QBase GF → QProp I QBase GF := fun c =>
  iprop(∃ a : Val, ⌜c = (cut b, hl(v(&f) v(&a)), Post a)⌝ ∗ Γ ∗ Pre a)

/-- **The introduction rule for recursive functions**, by parameterized coinduction: the proof
of every call `f a` may stop at a call of `f` in the family `funHyp b f Pre Post Γ`, after a step:
a recursive call in tail position (`repeatClo_spec`), or, once the β-step of `f a` has made the
hypothesis usable at once, a recursive call under an evaluation context (`sumTo_spec`). -/
theorem isFun_intro_coind {Γ : QProp I QBase GF} [Persistent Γ] [FitsBelow r Γ]
    (h : ∀ a, Γ ∗ Pre a ⊢
      pwpAt b J (funHyp b f Pre Post Γ) (cut b) hl(v(&f) v(&a)) (Post a)) :
    Γ ⊢ isFun r b J f Pre Post := by
  refine isFun_intro fun a => ?_
  iintro ⟨#HΓ, HP⟩
  iapply pwp_pcoind (X := funHyp b f Pre Post Γ)
  · rintro ⟨E, e, Φ⟩
    iintro ⟨%a', %hc, #HΓ', HP'⟩
    cases hc
    iapply h
    isplitr
    · iexact HΓ'
    · iexact HP'
  iexists a
  isplitr
  · ipureintro; rfl
  isplitr
  · iexact HΓ
  · iexact HP

end Fun

/-! ### Higher-order functions -/

/-- Apply a function twice. -/
def twiceV : Val := hl_val(λ f x, f (f x))

section Twice

variable [LabelGS I QBase GF U] {r b : I} {J : QIface I QBase GF} {f : Val}
  {P : Val → QProp I QBase GF} {Q : Val → Val → QProp I QBase GF}

/-- `twice f` returns a closure whose specification is obtained from that of `f` and a closed
entailment from its postcondition to its precondition; it is introduced by `imodintro`, with the
specification of `f` (rank `r`) in the context and the entailment in the Lean context. -/
theorem twice_spec (hQP : ∀ a v, Q a v ⊢ P v) {X : Cfg I QBase GF → QProp I QBase GF} {E : NSet (IName I)} :
    isFun r b J f P Q ⊢ pwpAt b J X E hl(v(&twiceV) v(&f))
      (fun g => isFun r b J g P (fun _ w => iprop(∃ v, Q v w))) := by
  iintro #Hf
  hl_rec
  hl_pures
  hl_value
  imodintro
  iintro !> %a HP
  hl_pures
  hl_bind
  iapply isFun_call
  isplitr
  · iexact Hf
  isplitl [HP]
  · iexact HP
  iintro %v HQ
  iapply isFun_call
  isplitr
  · iexact Hf
  isplitl [HQ]
  · iapply hQP
    iexact HQ
  iintro %w HQ
  iexists v
  iexact HQ

end Twice

/-- Call `g` `n` times: `repeat g` returns a recursive closure. -/
def repeatV : Val := hl_val(λ g, rec loop n := if n ≤ #0 then #() else (g #(); loop (n - #1)))

/-- The closure that `repeat g` returns (an abbreviation, so that it unifies with the value that
the reduction produces). -/
abbrev repeatClo (g : Val) : Val :=
  hl_val(rec loop n := if n ≤ #0 then #() else (v(&g) #(); loop (n - #1)))

section Repeat

variable [LabelGS I QBase GF U] {r b : I} {J : QIface I QBase GF} {g : Val}
  {R : QProp I QBase GF}

variable (R) in
/-- The precondition of the closure: an integer argument, and the resource `R`. -/
abbrev intPre : Val → QProp I QBase GF := fun a => iprop(⌜∃ k : Int, a = hl_val(#k)⌝ ∗ R)

/-- **A recursive closure**, by `isFun_intro_coind` with the context `Γ = isFun g …` (rank `r`):
the recursive call `loop (n - 1)` is in tail position and reaches the coinduction hypothesis
after the subtraction. `R` is any proposition. -/
theorem repeatClo_spec :
    isFun r b J g (fun _ => R) (fun _ _ => R) ⊢
      isFun r b J (repeatClo g) (intPre R) (fun _ _ => R) := by
  refine isFun_intro_coind fun a => ?_
  iintro ⟨#Hg, ⟨%hk, HR⟩⟩
  obtain ⟨k, rfl⟩ := hk
  hl_rec
  hl_pures
  by_cases hk : k ≤ 0
  · isimp only [decide_eq_true hk]
    hl_pures
    hl_value
    iexact HR
  · isimp only [decide_eq_false hk]
    hl_pures
    hl_bind
    iapply isFun_call
    isplitr
    · iexact Hg
    isplitl [HR]
    · iexact HR
    iintro %v HR
    hl_pure
    hl_pure
    iapply pwp_pure_reshape_coind rfl
    iexists Val.lit (.int (k - 1))
    isplitr
    · ipureintro
      rw [HeapLangSimp.getD_eval_int]
      rfl
    isplitr
    · iexact Hg
    isplitr
    · ipureintro; exact ⟨k - 1, rfl⟩
    · iexact HR

/-- `repeat g` returns the recursive closure with its specification. -/
theorem repeat_spec {X : Cfg I QBase GF → QProp I QBase GF} {E : NSet (IName I)} :
    isFun r b J g (fun _ => R) (fun _ _ => R) ⊢ pwpAt b J X E hl(v(&repeatV) v(&g))
      (fun h => isFun r b J h (intPre R) (fun _ _ => R)) := by
  iintro #Hg
  hl_rec
  hl_pures
  hl_value
  iapply repeatClo_spec
  iexact Hg

end Repeat

/-! ### Recursion under an evaluation context -/

/-- The sum `1 + ⋯ + n` of the first `n` positive integers. -/
def sumNat : Nat → Int
  | 0 => 0
  | n + 1 => ((n + 1 : Nat) : Int) + sumNat n

/-- One step of the sum, at a positive integer. -/
theorem sumNat_toNat {k : Int} (hk : ¬ k ≤ 0) : k + sumNat (k - 1).toNat = sumNat k.toNat := by
  obtain ⟨n, rfl⟩ : ∃ n : Nat, k = (n : Int) + 1 := ⟨(k - 1).toNat, by omega⟩
  have h₁ : ((n : Int) + 1 - 1).toNat = n := by omega
  have h₂ : ((n : Int) + 1).toNat = n + 1 := by omega
  rw [h₁, h₂, sumNat]
  push_cast
  rfl

/-- `sumTo n` is `1 + ⋯ + n` (`0` for `n ≤ 0`), by a recursion whose call is **not in tail
position**: the recursive call `f (n - 1)` runs under the evaluation context `n + □`. -/
def sumToV : Val := hl_val(rec f n := if n ≤ #0 then #0 else n + f (n - #1))

section SumTo

variable [LabelGS I QBase GF U] {r b : I} {J : QIface I QBase GF}

/-- The precondition of `sumTo`: an integer argument. -/
abbrev intArg : Val → QProp I QBase GF := fun a => iprop(⌜∃ k : Int, a = hl_val(#k)⌝)

/-- The postcondition of `sumTo`: at the integer `k`, the sum `1 + ⋯ + k`. -/
abbrev sumPost : Val → Val → QProp I QBase GF := fun a v =>
  iprop(⌜∃ k : Int, a = hl_val(#k) ∧ v = hl_val(#(sumNat k.toNat))⌝)

/-- **A recursive closure whose recursive call is under an evaluation context**, by
`isFun_intro_coind`. After the β-step of the call being proved (`hl_rec_release`) the
coinduction hypothesis is usable at once; `hl_bind` keeps it inside the context `k + □`, and the
recursive call is closed by it (`gwp_base`) with the postcondition of the specification, weakened
to the continuation (`gwp_wand`). -/
theorem sumTo_spec : ⊢ isFun r b J sumToV intArg sumPost := by
  refine isFun_intro_coind (Γ := iprop(emp)) fun a => ?_
  iintro ⟨-, %ha⟩
  obtain ⟨k, rfl⟩ := ha
  hl_rec_release
  hl_pures
  by_cases hk : k ≤ 0
  · isimp only [decide_eq_true hk]
    hl_pures
    hl_value
    ipureintro
    exact ⟨k, rfl, by rw [Int.toNat_of_nonpos hk]; rfl⟩
  · isimp only [decide_eq_false hk]
    hl_pures
    hl_bind
    iapply gwp_wand (Φ := sumPost (Val.lit (.int (k - 1))))
    isplitl []
    · iapply gwp_base
      iexists Val.lit (.int (k - 1))
      isplitr
      · ipureintro; rfl
      isplitr
      · iempintro
      · ipureintro; exact ⟨k - 1, rfl⟩
    · iintro %v %hv
      obtain ⟨j, hj, rfl⟩ := hv
      cases hj
      hl_pures
      hl_value
      ipureintro
      exact ⟨k, rfl, by rw [sumNat_toNat hk]⟩

end SumTo

/-! ### Closures that capture a location -/

/-- Create a counter: a fresh cell `c` holding `0`, and the closure that increments it. -/
def mkCounterV : Val := hl_val(λ _, let c := ref(#0); λ _, c ← !c + #1)

/-- The state of the counter `c`. -/
abbrev counterState (c : Loc) : QProp I QBase GF := iprop(∃ n : Int, c ↦ hl_val(#n))

section Counter

variable [LabelGS I QBase GF U] {r b : I} {J : QIface I QBase GF}

/-- `mkCounter ()` returns a closure whose pre- and postcondition are the state of its cell, and
the cell. The specification is introduced from the empty context (the points-to is split off
first; it has rank zero and could stay as well). -/
theorem mkCounter_spec {X : Cfg I QBase GF → QProp I QBase GF} {E : NSet (IName I)} :
    ⊢ pwpAt b J X E hl(v(&mkCounterV) #())
      (fun g => iprop(∃ c : Loc, c ↦ hl_val(#0) ∗
        isFun r b J g (fun _ => counterState c) (fun _ _ => counterState c))) := by
  hl_rec
  hl_bind
  iapply gwp_alloc
  iintro %c Hc
  hl_pures
  hl_value
  iexists c
  isplitl [Hc]
  · iexact Hc
  imodintro
  iintro !> %a ⟨%n, Hc⟩
  hl_pures
  hl_bind
  iapply gwp_load $$ Hc
  iintro Hc
  hl_pures
  iapply gwp_store $$ Hc
  iintro Hc
  iexists n + 1
  iexact Hc

/-- The same code, with the cell under an invariant of rank zero allocated at the level `b`: the
closure captures the invariant's handle (rank `1 ≤ r`, in the context across `imodintro`) and needs
no precondition; its body opens the invariant twice. -/
theorem mkCounterInv_spec [RankLe (Rank.succ Rank.zero) r] (hzb : Rank.zero < b)
    {N : Name → Prop} (hN : NSet.Infinite N)
    {X : Cfg I QBase GF → QProp I QBase GF} {E : NSet (IName I)} :
    ⊢ pwpAt b J X E hl(v(&mkCounterV) #())
      (fun g => isFun r b J g (fun _ => iprop(True)) (fun _ _ => iprop(True))) := by
  hl_rec
  hl_bind
  iapply gwp_alloc
  iintro %c Hc
  imod invP_alloc_level (E := E) (P := counterState c) (N := N) hzb hN $$ [Hc] with #Hinv
  · iexists 0
    iexact Hc
  hl_pures
  hl_value
  imodintro
  iintro !> %a -
  hl_pures
  hl_bind
  imod invP_acc_level hzb (nspace_subset_cut hzb) $$ Hinv with ⟨⟨%n, Hc⟩, Hclose⟩
  iapply gwp_load $$ Hc
  iintro Hc
  imod Hclose $$ [Hc]
  · iexists n
    iexact Hc
  imodintro
  hl_pures
  imod invP_acc_level hzb (nspace_subset_cut hzb) $$ Hinv with ⟨⟨%m, Hc⟩, Hclose⟩
  iapply gwp_store $$ Hc
  iintro Hc
  imod Hclose $$ [Hc]
  · iexists n + 1
    iexact Hc
  imodintro
  itrivial

end Counter

/-! ### A closure stored in a cell -/

/-- Replace the closure in the cell `l` by `g`. -/
def setV : Val := hl_val(λ l g, l ← g)

/-- Read the cell `l` and call its content at `a`. -/
def callV : Val := hl_val(λ l a, (!l) a)

section Cell

variable [LabelGS I QBase GF U] (r b : I) (J : QIface I QBase GF) (Pre : Val → QProp I QBase GF)
  (Post : Val → Val → QProp I QBase GF)

/-- The body of the cell's invariant: the cell holds a function with the specification
`Pre`/`Post`. -/
abbrev cellBody (l : Loc) : QProp I QBase GF := iprop(∃ f : Val, l ↦ f ∗ isFun r b J f Pre Post)

/-- The body has the rank `r`, by instance search. -/
example (l : Loc) : HasRank (cellBody r b J Pre Post l) r := inferInstance

/-- The handle of the cell: an invariant of rank `r`. -/
abbrev isCell (N : Name → Prop) (l : Loc) : QProp I QBase GF := invP N (cellBody r b J Pre Post l)

/-- The handle has the rank `Rank.succ r`, by instance search. -/
example (N : Name → Prop) (l : Loc) : HasRank (isCell r b J Pre Post N l) (Rank.succ r) :=
  inferInstance

variable {r b J Pre Post} {N : Name → Prop} {l : Loc}

/-- `set l g` puts a closure with the specification of the cell into it, at the level `b`, at any
mask that contains the names of the cell. -/
theorem set_spec (hrb : r < b) {X : Cfg I QBase GF → QProp I QBase GF} {E : NSet (IName I)}
    (hE : NSet.Subset (nspace r N) E) {g : Val} :
    isCell r b J Pre Post N l ∗ isFun r b J g Pre Post ⊢
      pwpAt b J X E hl(v(&setV) #l v(&g)) (fun v => iprop(⌜v = hl_val(#())⌝)) := by
  iintro ⟨#Hinv, #Hg⟩
  hl_rec
  hl_pures
  imod invP_acc_level hrb hE $$ Hinv with ⟨⟨%f, Hl, -⟩, Hclose⟩
  iapply gwp_store $$ Hl
  iintro Hl
  imod Hclose $$ [Hl]
  · iexists g
    isplitl [Hl]
    · iexact Hl
    · iexact Hg
  imodintro
  ipureintro; rfl

/-- `call l a` reads the closure in the cell (opening the invariant around the load, and keeping a
copy of its specification) and calls it, at the mask `cut b`. -/
theorem call_spec (hrb : r < b) {X : Cfg I QBase GF → QProp I QBase GF} {a : Val} :
    isCell r b J Pre Post N l ∗ Pre a ⊢
      pwpAt b J X (cut b) hl(v(&callV) #l v(&a)) (Post a) := by
  iintro ⟨#Hinv, HP⟩
  hl_rec
  hl_pures
  hl_bind
  imod invP_acc_level hrb (nspace_subset_cut hrb) $$ Hinv with ⟨⟨%f, Hl, #Hf⟩, Hclose⟩
  iapply gwp_load $$ Hl
  iintro Hl
  imod Hclose $$ [Hl]
  · iexists f
    isplitl [Hl]
    · iexact Hl
    · iexact Hf
  imodintro
  iapply isFun_call_post
  isplitr
  · iexact Hf
  · iexact HP

end Cell

/-! ### The main program of part A -/

/-- Create a counter closure, put it in a cell, fork a thread that calls the cell's content,
replace it by a second counter closure, and call the cell's content. -/
def mainAV : Val := hl_val(λ _,
  let g1 := v(&mkCounterV) #();
  let l := ref(g1);
  fork(v(&callV) l #());
  let g2 := v(&mkCounterV) #();
  v(&setV) l g2;
  v(&callV) l #())

/-- The constant precondition `True`. -/
abbrev truePre : Val → QProp I QBase GF := fun _ => iprop(True)

/-- The constant postcondition `True`. -/
abbrev truePost : Val → Val → QProp I QBase GF := fun _ _ => iprop(True)

section MainA

variable [LabelGS I QBase GF U] {r b : I} {J : QIface I QBase GF}

/-- **The main program of part A**, at the level `b`, with the cell at a rank `r` with
`1 ≤ r < b` (the counters' invariants have rank `0`, their handles rank `1`). The forked thread
and the main thread race on the cell: whichever closure the call reads, its specification is in
the cell's invariant. -/
theorem mainA_spec [RankLe (Rank.succ Rank.zero) r] (hrb : r < b)
    {N Nc : Name → Prop} (hN : NSet.Infinite N)
    (hNc : NSet.Infinite Nc) :
    ⊢ pwpAt b J ⊥ (cut b) hl(v(&mainAV) #()) (fun _ => iprop(True)) := by
  have hzb : Rank.zero < b := Rank.lt_of_le_of_lt (Rank.zero_le r) hrb
  hl_rec
  hl_bind
  iapply pwp_wand
  isplitl []
  · iapply mkCounterInv_spec (r := r) hzb hNc
  iintro %g1 #Hg1
  hl_pures
  hl_bind
  iapply gwp_alloc
  iintro %l Hl
  hl_pures
  imod invP_alloc_level (E := cut b) (P := cellBody r b J truePre truePost l) (N := N) hrb hN
    $$ [Hl] with #Hcell
  · iexists g1
    isplitl [Hl]
    · iexact Hl
    · iexact Hg1
  hl_bind
  iapply gwp_fork
  · iapply call_spec (Pre := truePre) (Post := truePost) (a := hl_val(#())) hrb
    isplitr
    · iexact Hcell
    · itrivial
  hl_pures
  hl_bind
  iapply pwp_wand
  isplitl []
  · iapply mkCounterInv_spec (r := r) hzb hNc
  iintro %g2 #Hg2
  hl_pures
  iapply pwp_seq
  iapply pwp_wand
  isplitl []
  · iapply set_spec hrb (nspace_subset_cut hrb)
    isplitr
    · iexact Hcell
    · iexact Hg2
  iintro %v %hv
  hl_pures
  iapply call_spec (Pre := truePre) (Post := truePost) (a := hl_val(#())) hrb
  isplitr
  · iexact Hcell
  · itrivial

end MainA

/-- **Closed safety of part A.** From the empty heap, however the main thread and the forked caller
interleave, no thread of `mainA ()` is ever stuck
(`pwpAt_adequacy_noLabels (GF := Over NoLabels RegF)`, at the ranks `Nat` with no names: the
counters' invariants at rank `0`, the cell at rank `1`, the level `2`). -/
theorem mainA_safe (es' : List Exp) (σ' : State)
    (hsteps : ([hl(v(&mainAV) #())], (default : State)) -·->ₜₚ* (es', σ')) :
    ∀ e' ∈ es', NotStuck (e', σ') :=
  (pwpAt_adequacy_noLabels (I := Nat) (b := 2) (φ := fun _ => True) (GF := Over NoLabels RegF)
    (mainA_spec (r := 1) (J := ∅) (N := fun _ => True) (Nc := fun _ => True) Nat.one_lt_two
      NSet.infinite_univ NSet.infinite_univ) es' σ' hsteps).1

/-! ### The boundary -/

/-- Make a closure that calls the content of the cell `l`: `λ a, call l a`. -/
def mkCallerV : Val := hl_val(λ l, λ a, v(&callV) l a)

/-- Make a caller of the cell `l` and put it into a new cell. -/
def storeCallerV : Val := hl_val(λ l, ref(v(&mkCallerV) l))

section CellBoundary

variable [LabelGS I QBase GF U] {r b : I} {J : QIface I QBase GF} {Pre : Val → QProp I QBase GF}
  {Post : Val → Val → QProp I QBase GF} {N N' : Name → Prop} {l : Loc}

/-- The floor of the cell's handle at the rank of the cell is `False`. -/
theorem floor_isCell : floor r (isCell r b J Pre Post N l) ⊢ iprop(False) := floor_invP

/-- **The boundary.** The cell's handle does not fit at the rank `r` of the cell, so the
specification of a closure whose proof opens the cell (Landin's knot through the cell) is not
introduced at `r`: `imodintro` fails with the handle in the context. -/
theorem not_fits_isCell (hN : ∃ i, N i) : ¬Fits r (isCell r b J Pre Post N l) :=
  not_fits_invP hN

/-- Instance search finds the rank `Rank.succ r` for the handle, so `FitsBelow r` fails for it:
this is why `imodintro` fails at `r`. -/
example : True := by
  fail_if_success have : FitsBelow r (isCell r b J Pre Post N l) := inferInstance
  trivial

/-- The handle fits below `Rank.succ r`. -/
example : FitsBelow (Rank.succ r) (isCell r b J Pre Post N l) := inferInstance

/-- **A closure that captures the cell's handle**, specified at the rank `Rank.succ r` of the
handle: it calls the cell's content. At the rank `r` of the cell the introduction fails. -/
theorem mkCaller_spec (hrb : r < b) {X : Cfg I QBase GF → QProp I QBase GF}
    {E : NSet (IName I)} :
    isCell r b J Pre Post N l ⊢ pwpAt b J X E hl(v(&mkCallerV) #l)
      (fun g => isFun (Rank.succ r) b J g Pre Post) := by
  iintro #Hcell
  hl_rec
  hl_pures
  hl_value
  -- at the rank `r` of the cell the introduction fails: the handle has the rank `Rank.succ r`
  fail_if_success (iapply isFun_le (Rank.le_succ r); imodintro)
  imodintro
  iintro !> %a HP
  hl_pures
  iapply call_spec hrb
  isplitr
  · iexact Hcell
  · iexact HP

/-- The caller is stored in a cell of the rank `Rank.succ r` (below the level `b`), whose
content calls the content of the cell of rank `r`. -/
theorem storeCaller_spec (hrb : Rank.succ r < b)
    (hN' : NSet.Infinite N') {X : Cfg I QBase GF → QProp I QBase GF} {E : NSet (IName I)} :
    isCell r b J Pre Post N l ⊢ pwpAt b J X E hl(v(&storeCallerV) #l)
      (fun v => iprop(∃ l' : Loc, ⌜v = hl_val(#l')⌝ ∗
        isCell (Rank.succ r) b J Pre Post N' l')) := by
  have hrb' : r < b := Rank.lt_of_le_of_lt (Rank.le_succ r) hrb
  iintro #Hcell
  hl_rec
  hl_bind
  iapply pwp_wand
  isplitl []
  · iapply mkCaller_spec hrb'
    iexact Hcell
  iintro %g #Hg
  hl_bind
  iapply gwp_alloc
  iintro %l' Hl'
  imod invP_alloc_level (E := E) (P := cellBody (Rank.succ r) b J Pre Post l') (N := N') hrb hN'
    $$ [Hl'] with #Hcell'
  · iexists g
    isplitl [Hl']
    · iexact Hl'
    · iexact Hg
  hl_value
  iexists l'
  isplitr
  · ipureintro; rfl
  · iexact Hcell'

end CellBoundary

/-! ## B. A one-shot handoff -/

/-- Put the task `p = (f, a)` into the slot `s`. -/
def sendV : Val := hl_val(λ s p, s ← injr(p))

/-- Wait until the slot `s` is full, take the task `(f, a)` out and run `f a`. -/
def recvV : Val := hl_val(rec loop s :=
  match xchg(s, injl(#())) with
  | injl(_) => loop s
  | injr(p) => (fst(p)) (snd(p)))

section Slot

variable [LabelGS I QBase GF U] (r b : I) (J : QIface I QBase GF)

/-- **A task**: the judgment of the call `f a` at the level `b`, at the mask `cut b`, with the
postcondition `Post`, stored as its floor at `r`. Not persistent. -/
abbrev isTask (f a : Val) (Post : Val → QProp I QBase GF) : QProp I QBase GF :=
  floor r (pwpAt b J ⊥ (cut b) hl(v(&f) v(&a)) Post)

/-- A task has the rank `r`, by instance search. -/
example (f a : Val) (Post : Val → QProp I QBase GF) : HasRank (isTask r b J f a Post) r := inferInstance

/-- The body of the slot's invariant: the slot is empty, or it holds a task with its stored
judgment. -/
abbrev slotBody (Post : Val → QProp I QBase GF) (s : Loc) : QProp I QBase GF :=
  iprop(s ↦ hl_val(injl(#())) ∨ ∃ f a : Val, s ↦ hl_val(injr((&f, &a))) ∗ isTask r b J f a Post)

/-- The body has the rank `r`, by instance search. -/
example (Post : Val → QProp I QBase GF) (s : Loc) : HasRank (slotBody r b J Post s) r := inferInstance

/-- The handle of the slot: an invariant of rank `r`, of rank `Rank.succ r` itself. -/
abbrev isSlot (N : Name → Prop) (Post : Val → QProp I QBase GF) (s : Loc) : QProp I QBase GF :=
  invP N (slotBody r b J Post s)

variable {r b J} {N : Name → Prop} {Post : Val → QProp I QBase GF} {s : Loc}

/-- **Running a task**, at the mask `cut b`, at any coinduction hypothesis. -/
theorem isTask_run {X : Cfg I QBase GF → QProp I QBase GF} {f a : Val} {Φ : Val → QProp I QBase GF} :
    isTask r b J f a Post ∗ (∀ v, Post v -∗ Φ v) ⊢ pwpAt b J X (cut b) hl(v(&f) v(&a)) Φ := by
  iintro ⟨Ht, HΦ⟩
  iapply pwp_wand
  isplitl [Ht]
  · iexact Ht
  · iexact HΦ

/-- **`send`** puts the task into the slot, at any mask that contains the names of the slot. -/
theorem send_spec (hrb : r < b) {X : Cfg I QBase GF → QProp I QBase GF} {E : NSet (IName I)}
    (hE : NSet.Subset (nspace r N) E) {f a : Val} {Φ : Val → QProp I QBase GF} :
    isSlot r b J N Post s ∗ isTask r b J f a Post ∗ Φ hl_val(#()) ⊢
      pwpAt b J X E hl(v(&sendV) #s v((&f, &a))) Φ := by
  iintro ⟨#Hslot, Ht, HΦ⟩
  hl_rec
  hl_pures
  imod invP_acc_level hrb hE $$ Hslot with ⟨(Hs | ⟨%f', %a', Hs, -⟩), Hclose⟩ <;>
  · iapply gwp_store $$ Hs
    iintro Hs
    imod Hclose $$ [Hs Ht]
    · iright
      iexists f, a
      isplitl [Hs]
      · iexact Hs
      · iexact Ht
    imodintro
    iexact HΦ

variable (r b J N Post s) in
/-- The coinduction hypothesis of `recv`: its call, with the slot's handle. -/
abbrev recvHyp : Cfg I QBase GF → QProp I QBase GF := fun c =>
  iprop(⌜c = (cut b, hl(v(&recvV) #s), Post)⌝ ∗ isSlot r b J N Post s)

/-- One round of `recv`: an empty slot loops back to the hypothesis (after the β-step of the
match's branch); a full slot is emptied and its task run in tail position. -/
theorem recvHyp_pwp (hrb : r < b) (c : Cfg I QBase GF) :
    recvHyp r b J N Post s c ⊢ pwpAt b J (recvHyp r b J N Post s) c.1 c.2.1 c.2.2 := by
  iintro ⟨%hc, #Hslot⟩
  subst hc
  hl_rec
  hl_pures
  hl_bind
  imod invP_acc_level hrb (nspace_subset_cut hrb) $$ Hslot
    with ⟨(Hs | ⟨%f, %a, Hs, Ht⟩), Hclose⟩
  · iapply gwp_xchg $$ Hs
    iintro Hs
    imod Hclose $$ [Hs]
    · ileft
      iexact Hs
    imodintro
    hl_pure
    hl_pure
    iapply pwp_pure_reshape_coind trivial
    isplitr
    · ipureintro; rfl
    · iexact Hslot
  · iapply gwp_xchg $$ Hs
    iintro Hs
    imod Hclose $$ [Hs]
    · ileft
      iexact Hs
    imodintro
    hl_pures
    iapply isTask_run
    isplitl [Ht]
    · iexact Ht
    · iintro %v H
      iexact H

/-- **`recv`** returns with the postcondition of the slot's tasks, at the mask `cut b`. -/
theorem recv_spec (hrb : r < b) :
    isSlot r b J N Post s ⊢ pwpAt b J ⊥ (cut b) hl(v(&recvV) #s) Post := by
  iintro #Hslot
  iapply pwp_pcoind (recvHyp_pwp (r := r) (J := J) (N := N) (Post := Post) (s := s) hrb)
  isplitr
  · ipureintro; rfl
  · iexact Hslot

end Slot

/-! ### The client -/

/-- The task: store `1` into the first cell, and increment the second one. -/
def taskV : Val := hl_val(λ p, fst(p) ← #1; snd(p) ← !snd(p) + #1)

/-- Allocate `x`, `y` and the slot, fork the receiver, and send the task with the argument
`(x, y)`. -/
def mainBV : Val := hl_val(λ _,
  let x := ref(#0);
  let y := ref(#0);
  let s := ref(injl(#()));
  fork(v(&recvV) s);
  v(&sendV) s (v(&taskV), (x, y)))

/-- The argument of the task. -/
abbrev taskArg (x y : Loc) : Val := hl_val((#x, #y))

/-- The postcondition of the task: the first cell holds `1`. -/
abbrev taskPost (x : Loc) : Val → QProp I QBase GF := fun _ => iprop(x ↦ hl_val(#1))

section Client

variable [LabelGS I QBase GF U] {r b : I} {J : QIface I QBase GF}

/-- **The task's specification**, an ordinary judgment at the level `b`: from the points-to of
`x` and the handle of `y`'s invariant (rank zero), opened twice at the level `b`. -/
theorem task_spec (hzb : Rank.zero < b) {Ny : Name → Prop} {x y : Loc} :
    invP Ny (counterState (I := I) (GF := GF) y) ⊢ x ↦ hl_val(#0) -∗
      pwpAt b J ⊥ (cut b) hl(v(&taskV) v(&(taskArg x y))) (taskPost x) := by
  iintro #Hy Hx
  hl_rec
  hl_pures
  hl_bind
  iapply gwp_store $$ Hx
  iintro Hx
  hl_pures
  hl_bind
  imod invP_acc_level hzb (nspace_subset_cut hzb) $$ Hy with ⟨⟨%n, Hn⟩, Hclose⟩
  iapply gwp_load $$ Hn
  iintro Hn
  imod Hclose $$ [Hn]
  · iexists n
    iexact Hn
  imodintro
  hl_pures
  imod invP_acc_level hzb (nspace_subset_cut hzb) $$ Hy with ⟨⟨%m, Hm⟩, Hclose⟩
  iapply gwp_store $$ Hm
  iintro Hm
  imod Hclose $$ [Hm]
  · iexists n + 1
    iexact Hm
  imodintro
  iexact Hx

/-- **The main program of part B returns `()`**, at the level `b`, with the slot at a rank `r` with
`1 ≤ r < b`. The task is stored by `imodintro` from `x ↦ 0` and the handle of `y`'s invariant,
after clearing the slot's handle (with it in the context the introduction fails), and its proof
is `task_spec` as it is. -/
theorem mainB_spec [RankLe (Rank.succ Rank.zero) r] (hrb : r < b)
    {Ny Ns : Name → Prop} (hNy : NSet.Infinite Ny)
    (hNs : NSet.Infinite Ns) :
    ⊢ pwpAt b J ⊥ (cut b) hl(v(&mainBV) #()) (fun v => iprop(⌜v = hl_val(#())⌝)) := by
  have hzb : Rank.zero < b := Rank.lt_of_le_of_lt (Rank.zero_le r) hrb
  hl_rec
  hl_bind
  iapply gwp_alloc
  iintro %x Hx
  hl_pures
  hl_bind
  iapply gwp_alloc
  iintro %y Hy
  hl_pures
  imod invP_alloc_level (E := cut b) (P := counterState y) (N := Ny) hzb hNy $$ [Hy] with #Hy
  · iexists 0
    iexact Hy
  hl_bind
  iapply gwp_alloc
  iintro %s Hs
  hl_pures
  imod invP_alloc_level (E := cut b) (P := slotBody r b J (taskPost x) s) (N := Ns) hrb hNs
    $$ [Hs] with #Hslot
  · ileft
    iexact Hs
  hl_bind
  iapply gwp_fork
  · iapply pwp_wand
    isplitl []
    · iapply recv_spec hrb
      iexact Hslot
    · iintro %v -
      itrivial
  hl_pures
  iapply send_spec hrb (nspace_subset_cut hrb)
  isplitr
  · iexact Hslot
  isplitl [Hx]
  · fail_if_success imodintro
    iclear Hslot
    imodintro
    iapply task_spec hzb
    · iexact Hy
    · iexact Hx
  · ipureintro; rfl

end Client

/-- **Closed safety of part B.** From the empty heap, however the main thread and the receiver
interleave, no thread of `mainB ()` is ever stuck, and if the main thread returns, it returns `()`
(`pwpAt_adequacy_noLabels (GF := Over NoLabels RegF)`, at the ranks `Nat` with no names: `y`'s
invariant at rank `0`, the slot at rank `1`, the level `2`). -/
theorem mainB_safe (es' : List Exp) (σ' : State)
    (hsteps : ([hl(v(&mainBV) #())], (default : State)) -·->ₜₚ* (es', σ')) :
    (∀ e' ∈ es', NotStuck (e', σ')) ∧ (∀ v, es'.head? = some (ofVal v) → v = hl_val(#())) :=
  pwpAt_adequacy_noLabels (I := Nat) (b := 2) (GF := Over NoLabels RegF)
    (mainB_spec (r := 1) (J := ∅) (Ny := fun _ => True) (Ns := fun _ => True) Nat.one_lt_two
      NSet.infinite_univ NSet.infinite_univ) es' σ' hsteps

end StoredCodeFloor
end NoStepIndex

end
