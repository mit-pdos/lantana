/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NoStepIndex.Program.HeapLang
public import NoStepIndex.Tower.Heap
public import NoStepIndex.Tower.Invariants
public import NoStepIndex.Tower.Adequacy
public import NoStepIndex.Fixpoint.Antitone

/-! # The weakest precondition of a continuation, stored in the slot it resumes through

The worked example of `docs/fixed-points-of-relational-tests.md` ("note 3"), §2.7, with the real
partial weakest precondition `wp` of HeapLang in the tower, for a five-constructor family of
continuation closures. (`Examples/Continuation*.lean` treat the note's abstract exchange machine,
where the contract is a safety property of that machine; here it is the logic's own `wp`.)

**Programs.** A slot is a heap cell `s` holding a continuation closure. A packet `p : Pkt` is a
closure `p.code` that takes the slot as its argument, so its code is closed and the slot may be
allocated by the program. Resuming the parked closure is a call in tail position.

| packet | `p.code` | behaviour |
|---|---|---|
| `ret` | `rec f s := (xchg(s, f)) s` | deposits itself, resumes the parked closure, for ever |
| `relay 0` | `λ s, #()` | successful termination |
| `relay (n+1)` | `λ s, (xchg(s, relay n)) s` | deposits `relay n`, resumes the parked closure |
| `spin` | `rec f s := f s` | private steps for ever |
| `parkBad` | `λ s, (xchg(s, bad)) s` | deposits `bad`, resumes the parked closure |
| `bad` | `λ s, #() #()` | stuck at once |

The intended class is `Good = {ret, relay n, spin}` (the note's `W`, the brief's `D`); the tests
are `Tests = {ret}` (the note's `T = {b}`: the returning peer).

**The contextual contract** (antitone). Over a domain `S` and an interpretation `D` of the
application labels of the tower (both arbitrary, and fixed), for the slot `s`:

    Runs S D s p v := ⊢ s ↦ v.code -∗ wp S (dec D) S (p.code #s) (fun _ => True)
    Ctx S D s X    := passes (Runs S D s) X

`Runs p v` is the note's `R(p, v)`: `p` runs with `v` parked and the slot owned. The candidate `X`
occurs only in the quantifier over peers.

**The contract under the invariant** (mixed variance). For a candidate `J`, the slot invariant
stores a native body of rank zero, and the contract is the weakest precondition from its handle:

    slotInv N s J   := invP N (∃ q, s ↦ q.code ∗ ⌜J q⌝)
    Rel S D N s J p := ⊢ slotInv N s J -∗ wp S (dec D) S (p.code #s) (fun _ => True)

It is the contract a thread actually uses: it opens the invariant around each exchange, so it holds
with other threads exchanging through the same slot. The namespace `N` has infinitely many names
(`hN`) and its names of rank zero are in the domain (`hNS`).

| Note 3 | Here |
|---|---|
| `C_R(X)` (§1.2), the contextual WP `C(X)` (§2.7) | `Ctx S D s X`, `antitone_ctx` |
| Theorem 1 with `T = {b}` | `anchored_good : Anchored (Ctx S D s) Tests Good` |
| admissibility `T ⊆ W` | `tests_le_good` |
| composition `W ⊆ C(W)`, by coinduction | `good_le_ctx_good` (`composeHyp_pwp`, `runs_of_good`) |
| testing `C(T) ⊆ W`, the two-step exchange | `ctx_tests_le_good` (`not_runs_parkBad_ret`) |
| `W = C(W) = C({b})`, unique | `good_eq_ctx_good`, `good_eq_ctx_tests`, `eq_good_of_eq_ctx` |
| a peer stepping privately does not expose a fault | `ctx_spin_parkBad`, `not_ctx_spin_le_good` |
| the body `B_s = ∃ k, s ↦ k ∗ Q_k` | `slotBody`, `slotInv` |
| resumption uses `W ⊆ C(W)` (here: under the invariant) | `good_le_rel_good` (`relHyp_pwp`) |
| deposit uses `C(W) ⊆ W` | `rel_le_ctx`, with `ctx_tests_le_good` |
| the sandwich `Anchored.eq_of_le_of_le_apply` | `rel_good_eq_good : Rel S D N s Good = Good` |
| the body states the WP under its own invariant | `slotBody_good_unfold` |
| the switch: deposit and resumption | `wp_switch`, `wp_switch_ctx` |
| a client, closed-world safety | `client_wp`, `client_safe` |

## What is shown

* Theorem 1 for `Ctx` (`anchored_good`). *Composition* is coinduction in the logic (`wp_pcoind`):
  the hypothesis is "a member at its entry, a member parked, the slot owned"; an exchange keeps
  both members (the residual deposited is a member, the closure resumed was parked), and the call
  of the resumed closure is the β-step that reaches the hypothesis. *Testing* is adequacy
  (`notStuck_of_wp_pointsTo`, from `wp_progress`) against an explicit execution to the stuck
  `#() #()`: one step for `bad`; five for `parkBad` with `ret` parked (β, exchange, β of `ret`,
  exchange back, β of `bad`): the two-step exchange of the note. Hence `Good = Ctx Good =
  Ctx Tests`, and `Good` is the only fixed point of `Ctx` containing `ret`.
* The note's remark: `spin` is a member, so admissible as a test, but not sufficient: `parkBad`
  passes it (it parks `bad` and resumes `spin`, which never returns), `ctx_spin_parkBad`.
* Under the invariant, `Good ≤ Rel Good` (coinduction again, now opening and closing the invariant
  around each exchange) and `Rel J ≤ Ctx J` for every `J` (allocate the invariant from the owned
  slot), so `Rel Good = Good` by the sandwich. The body of the invariant then unfolds to the
  weakest precondition of the stored continuation under that very invariant, with no later
  (`slotBody_good_unfold`). The switch is specified from the handle and the caller's opaque
  contract alone (`wp_switch`), and a client of two threads exchanging through one slot is safe
  from the empty heap (`client_safe`).
* `Rel` is neither monotone nor antitone (`not_monotone_rel`, `not_antitone_rel`). A larger
  candidate admits more peers: with every packet admissible, `bad` may be parked and `ret` resumes
  it (`not_runs_ret_bad`). It also makes deposits easier: `relay 1 ∉ Rel {ret}`, as it deposits
  `relay 0`; refuted by reopening the invariant at the state after its exchange
  (`slotInv_adequacy`).
* Uniqueness for `Rel` (`eq_good_of_eq_rel`): `J = Rel J` and `ret ∈ J` give `J = Good`. The
  inclusion `J ⊆ Good` is generic: `J = Rel J ⊆ Ctx J ⊆ Ctx {ret} = Good`. The inclusion
  `Good ⊆ J` uses the family: `spin` and `relay 0` satisfy `Rel J` for every `J` (they deposit
  nothing), and `relay (n+1) ∈ Rel J` needs only `relay n ∈ J` (to close the invariant after its
  deposit) and `J ⊆ Rel J` (to run the closure it resumes), so it goes by induction on `n`. What
  makes this work is that the deposits of the members other than the test are well founded. In
  general it fails (not proved here): with two closures `a` and `b` that deposit each other and
  resume the peer in tail position, the solution of `Ctx` contains both and is a fixed point of
  `Rel` (by the sandwich), but the solution with both removed is another fixed point of `Rel`
  containing `ret`, since neither can close the invariant unless the other is admitted. `Rel` is
  not antitone, so Theorem 1 says nothing about its fixed points; the sandwich only identifies the
  one between `Good` and `Ctx Good`.

## What is not shown

* The family has five constructors; it is not arbitrary HeapLang code. For arbitrary closures the
  composition step fails: a closure may resume its peer in non-tail position.
  `nonTailCode = λ s, (xchg(s, ret)) s; #() #()` deposits a member and resumes its peer exactly
  as `ret` does, but the resumption is a call that may return: with `relay 0` parked, `relay 0`
  terminates, control returns to the pending `#() #()`, and the thread is stuck
  (`not_wp_nonTail_relay_zero`). It still passes the test (`wp_nonTail_ret`: `ret` never
  returns). So in a family containing it, a class described by "deposits a member and resumes the
  peer" is not composable, and any class containing `Ctx {ret}` contains `nonTailCode` and
  `relay 0`, which do not compose: no candidate meets the hypotheses of Theorem 1 with these
  tests. A HeapLang call is not the jump of the note's exchange machine; the description of the
  class has to include the tail position.
* No positive operator (the note's `W = νF`, Corollary 2): the class is given by its members.
* Safety only: the postconditions are `True` and `wp` is partial (`ret` and `spin` run for ever).
* The slot is a fixed location in the contracts (a parameter of every statement); the client
  allocates it and uses the statements at the allocated location. Ranks play no role: the body is
  a points-to and a pure fact, of rank zero.

## What was awkward

* *Coinduction at the entry, not at the call.* `pwp` reaches its hypothesis only after a step,
  and the step from a call `c #s` is its β-step, so the hypotheses are stated at the β-reduct
  (`Pkt.enter`), with `Pkt.code_step` as the step; `hl_rec` does not apply to the call of a
  packet that is a variable.
* *Reducibility.* `Pkt.code` must be an `abbrev`: `wp_xchg` returns the points-to of `retCode`,
  and `iexact` does not identify it with that of `Pkt.ret.code`. `Pkt.enter` (a `def` by pattern
  matching) is unfolded by `dsimp only [Pkt.enter]` after the case split (which also reduces the
  projections `(S, e, Φ).1` of the hypothesis); `iapply` does not see through it.
* *Contracts as validities.* `iapply h` with `h : Rel …` fails ("is not an entailment") until
  `unfold Rel at h`.
* *Rewriting with the fixed-point equation.* `rw [← rel_good_eq_good]` to turn `Ctx Good` into
  `Rel Good` also rewrites the `Good` inside `slotInv N s Good` (and the elaboration then times out
  at `whnf`); a composite equation `Ctx Good = Rel Good` is needed.
* *Concrete executions.* `erasedSteps_tail_baseStep_reshape` (added) applied in term mode against
  an expected type picks a wrong solution for the evaluation context (`ctx := app (ofVal v)`); the
  expression must be given (`e := …`) and the step built with `have`. With two wrappers
  (`erasedSteps_call`, `erasedSteps_xchg`) a five-step execution is one term.
* *Stuckness* had no lemma: `not_notStuck_app_lit` (added).
* *Syntax.* In `hl(…)`, `&t` takes a term of maximal precedence: `v(&relayCode n)` is a parse
  error that truncates the enclosing `match` (the following errors are misleading), it must be
  `v(&(relayCode n))`.
* *Variance.* The candidate in `Rel` occurs in the body of an invariant; since `Rel` is not
  antitone, uniqueness of its fixed points is a separate argument by induction on the family.

Native storage at rank zero, the accessor around an atomic exchange, a weakest precondition kept as
a pure fact and run after closing the invariant, `fork`, and adequacy from the empty heap needed
nothing beyond what `Examples/SameInvariantWP.lean` and `Examples/NodeInvariants.lean` do. -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace SlotContract
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State BaseLit)
open ToVal (ofVal)
open HeapLangNotation
open Lattice (Monotone Antitone Anchored passes)

/-! ## The packets -/

/-- The returning peer: deposits itself, resumes whatever was parked, for ever. -/
def retCode : Val := hl_val(rec f s := (xchg(s, f)) s)

/-- `relayCode n`: `n` more exchanges, each depositing a different residual, then successful
termination. -/
def relayCode : Nat → Val
  | 0 => hl_val(λ s, #())
  | n + 1 => hl_val(λ s, (xchg(s, v(&(relayCode n)))) s)

/-- Private steps for ever. -/
def spinCode : Val := hl_val(rec f s := f s)

/-- Stuck at once. -/
def badCode : Val := hl_val(λ s, #() #())

/-- Parks the faulty residual `badCode` and resumes the peer. -/
def parkBadCode : Val := hl_val(λ s, (xchg(s, v(&badCode))) s)

/-- The packets: a five-constructor family of continuation closures. -/
inductive Pkt where
  /-- The returning peer, `retCode`. -/
  | ret
  /-- The relay with `n` exchanges left, `relayCode n`. -/
  | relay (n : Nat)
  /-- The spinner, `spinCode`. -/
  | spin
  /-- The packet that parks a faulty residual, `parkBadCode`. -/
  | parkBad
  /-- The faulty packet, `badCode`. -/
  | bad

namespace Pkt

/-- The code of a packet. (Reducible, so that the proof mode identifies `retCode` with
`Pkt.ret.code`.) -/
abbrev code : Pkt → Val
  | ret => retCode
  | relay n => relayCode n
  | spin => spinCode
  | parkBad => parkBadCode
  | bad => badCode

/-- The entry of a packet at the slot `l`: the β-reduct of its call `p.code #l`. -/
def enter : Pkt → Loc → Exp
  | ret, l => hl((xchg(#l, v(&retCode))) #l)
  | relay 0, _ => hl(#())
  | relay (n + 1), l => hl((xchg(#l, v(&(relayCode n)))) #l)
  | spin, l => hl(v(&spinCode) #l)
  | parkBad, l => hl((xchg(#l, v(&badCode))) #l)
  | bad, _ => hl(#() #())

/-- The call of a packet at the slot is a base step to its entry. -/
theorem code_baseStep (p : Pkt) (l : Loc) (σ : State) :
    HeapLang.BaseStep hl(v(&p.code) #l) σ [] (p.enter l) σ [] := by
  rcases p with _ | (_ | n) | _ | _ | _ <;> exact .betaS _ _ _ _ _ _ rfl

/-- The call of a packet at the slot is a pure step to its entry. -/
theorem code_step (p : Pkt) (l : Loc) : hl(v(&p.code) #l) -ᵖ-> p.enter l := by
  rcases p with _ | (_ | n) | _ | _ | _ <;>
    exact PureExec.one_step (hp := HeapLang.instPureExecBeta) trivial

end Pkt

/-- The intended class (the note's `W`): the returning peer, the relays, the spinner. -/
def Good : Pkt → Prop
  | .ret | .relay _ | .spin => True
  | .parkBad | .bad => False

/-- The tests (the note's `T = {b}`): the returning peer. -/
def Tests (p : Pkt) : Prop := p = .ret

/-! ## The setting and the two contracts -/

/-- The base algebra: the heap, and no further ghost state. -/
abbrev SlotBase : Type := HeapCam Loc (Option Val) × Unit

/-- The propositions: the tower at the rank type `I` over the heap, with the application labels
`U` (any: the invariants of this file are native). -/
abbrev SProp (I : Type) [Rank I] (U : Type → Type) : Type := IProp I SlotBase U

variable {I : Type} [Rank I] {U : Type → Type}

section Defs

variable (S : NSet (IName I)) (D : (r : I) → U (Carrier SlotBase U r) → SProp I U)
  (N : Name → Prop) (s : Loc)

/-- The contract `R(p, v)`: the packet `p` runs safely with `v` parked and the slot `s` owned. The
weakest precondition is over the domain `S`, at the decoder of `D` and the full mask. -/
def Runs (p v : Pkt) : Prop :=
  ⊢ s ↦ v.code -∗ wp S (dec D) S hl(v(&p.code) #s) (fun _ => iprop(True))

/-- The contextual contract `C(X)`: the packets that run safely with every member of `X` parked.
The candidate occurs only in the quantifier over peers. -/
def Ctx (X : Pkt → Prop) : Pkt → Prop := passes (Runs S D s) X

/-- The body of the slot invariant for the candidate `J`: the slot holds a member of `J`. -/
abbrev slotBody (J : Pkt → Prop) : SProp I U := iprop(∃ q : Pkt, s ↦ q.code ∗ ⌜J q⌝)

/-- The slot invariant for the candidate `J`: native storage of `slotBody s J`, at the rank found
for it (zero), in the namespace `N`. -/
abbrev slotInv (J : Pkt → Prop) : SProp I U := invP N (slotBody s J)

/-- The contract under the invariant: from the handle of the slot invariant for `J` (and nothing
else), the packet `p` runs safely. -/
def Rel (J : Pkt → Prop) (p : Pkt) : Prop :=
  ⊢ slotInv N s J -∗ wp S (dec D) S hl(v(&p.code) #s) (fun _ => iprop(True))

end Defs

variable {S : NSet (IName I)} {D : (r : I) → U (Carrier SlotBase U r) → SProp I U}
  {N : Name → Prop} {s : Loc}

/-- Allocation of the slot invariant from its body. -/
theorem slotInv_alloc (hN : ∀ l : List Name, ∃ i, i ∉ l ∧ N i)
    (hNS : NSet.Subset (nspace Rank.zero N) S) {E : NSet (IName I)} {J : Pkt → Prop} :
    slotBody (I := I) (U := U) s J ⊢ fupd S (dec D) E E (slotInv N s J) :=
  invP_alloc (D := D) hN hNS

/-- The accessor of the slot invariant: opening yields the body, with no later. -/
theorem slotInv_acc {E : NSet (IName I)} {J : Pkt → Prop}
    (hNS : NSet.Subset (nspace Rank.zero N) S) (hNE : NSet.Subset (nspace Rank.zero N) E) :
    slotInv N s J ⊢ fupd S (dec D) E (NSet.diff E (nspace Rank.zero N))
      iprop(slotBody s J ∗
        (slotBody s J -∗ fupd S (dec D) (NSet.diff E (nspace Rank.zero N)) E emp)) :=
  invP_acc (D := D) hNS hNE

/-- The contextual contract is antitone. -/
theorem antitone_ctx : Antitone (Ctx S D s) := Lattice.antitone_passes _

/-! ## Composition: `Good ≤ Ctx Good`, by coinduction -/

variable (S s) in
/-- The coinduction hypothesis of composition: a member at its entry, a member parked, the slot
owned. -/
abbrev composeHyp : NSet (IName I) × Exp × (Val → SProp I U) → SProp I U := fun a =>
  iprop(∃ p v : Pkt, ⌜Good p ∧ Good v⌝ ∗ ⌜a = (S, p.enter s, fun _ => iprop(True))⌝ ∗
    s ↦ v.code)

/-- One exchange of composition: the member `w` is deposited, the member `v` that was parked is
resumed, and its call reaches the hypothesis. -/
theorem composeHyp_xchg {w v : Pkt} (hw : Good w) (hv : Good v) :
    s ↦ v.code ⊢ pwp S (dec D) (composeHyp S s) S hl((xchg(#s, v(&w.code))) #s)
      (fun _ => iprop(True)) := by
  iintro Hs
  hl_bind
  iapply wp_xchg $$ Hs
  iintro Hs
  iapply pwp_pure_step_coind (Pkt.code_step v s)
  iexists v, w
  isplitr
  · ipureintro; exact ⟨hv, hw⟩
  isplitr
  · ipureintro; rfl
  · iexact Hs

/-- The hypothesis of composition is reached again after a step, or the packet terminates. -/
theorem composeHyp_pwp (a : NSet (IName I) × Exp × (Val → SProp I U)) :
    composeHyp S s a ⊢ pwp S (dec D) (composeHyp S s) a.1 a.2.1 a.2.2 := by
  iintro ⟨%p, %v, %hpv, %ha, Hs⟩
  subst ha
  rcases p with _ | (_ | n) | _ | _ | _ <;> dsimp only [Pkt.enter]
  · iapply composeHyp_xchg (w := .ret) trivial hpv.2
    iexact Hs
  · iapply pwp_value
    itrivial
  · iapply composeHyp_xchg (w := .relay n) trivial hpv.2
    iexact Hs
  · iapply pwp_pure_step_coind (Pkt.code_step .spin s)
    iexists .spin, v
    isplitr
    · ipureintro; exact ⟨trivial, hpv.2⟩
    isplitr
    · ipureintro; rfl
    · iexact Hs
  · exact absurd hpv.1 id
  · exact absurd hpv.1 id

/-- Composition for one pair: a member runs safely with a member parked. -/
theorem runs_of_good {p v : Pkt} (hp : Good p) (hv : Good v) : Runs S D s p v := by
  unfold Runs
  iintro Hs
  iapply wp_pure_step (Pkt.code_step p s)
  iapply wp_pcoind (X := composeHyp S s) composeHyp_pwp
  iexists p, v
  isplitr
  · ipureintro; exact ⟨hp, hv⟩
  isplitr
  · ipureintro; rfl
  · iexact Hs

/-- Composition (internal compatibility): every member passes every member. -/
theorem good_le_ctx_good : Good ≤ Ctx S D s Good := fun _ hp _ hv => runs_of_good hp hv

/-! ## Testing: `Ctx Tests ≤ Good`, by adequacy and explicit executions -/

/-- Adequacy from the slot alone: if `e` has a weakest precondition from the slot holding `w`,
then no thread reachable from `e`, in the heap whose one cell `s` holds `w`, is stuck. -/
theorem notStuck_of_wp_pointsTo {e : Exp} {w : Val} {Φ : Val → SProp I U}
    (he : ⊢ s ↦ w -∗ wp S (dec D) S e Φ) {es' : List Exp} {σ' : State}
    (hsteps : ([e], cellState s w) -·->ₜₚ* (es', σ')) : ∀ e' ∈ es', NotStuck (e', σ') := by
  obtain ⟨b, hb, hinit⟩ := exists_heap_init_one (I := I) (G := Unit) (U := U)
    (heapOf_cellState_self s w)
  refine wp_progress (S := S) (d := dec D) (Φ := Φ) hb (hinit.trans ?_) hsteps
  iintro ⟨HSI, Hs⟩
  imodintro
  isplitl [HSI]
  · iexact HSI
  · iapply he
    iexact Hs

/-- An execution extended by the call of a packet at the slot. -/
theorem erasedSteps_call {e₀ : Exp} {σ₀ σ : State} {p : Pkt}
    (h : ([e₀], σ₀) -·->ₜₚ* ([hl(v(&p.code) #s)], σ)) : ([e₀], σ₀) -·->ₜₚ* ([p.enter s], σ) :=
  erasedSteps_tail_baseStep_reshape (e := hl(v(&p.code) #s)) h (Pkt.code_baseStep p s σ)

/-- An execution extended by the exchange at the head of an entry: `w` is deposited, the value
`v` that was in the slot is called. -/
theorem erasedSteps_xchg {e₀ : Exp} {σ₀ σ : State} {w v : Val}
    (h : ([e₀], σ₀) -·->ₜₚ* ([hl((xchg(#s, v(&w))) #s)], σ))
    (hs : heapOf σ s = some (some v)) :
    ([e₀], σ₀) -·->ₜₚ* ([hl(v(&v) #s)], σ.initHeap s 1 (some w)) := by
  have h' := erasedSteps_tail_baseStep_reshape (e := hl((xchg(#s, v(&w))) #s)) h
    (.xchgS s v w σ hs)
  exact h'

/-- `bad` fails every peer: it is stuck after its β-step. -/
theorem not_runs_bad (v : Pkt) : ¬Runs S D s .bad v := fun h =>
  not_notStuck_app_lit (notStuck_of_wp_pointsTo h (erasedSteps_call (p := .bad) .refl) _
    List.mem_cons_self)

/-- `parkBad` fails the returning peer, by the two-step exchange: it deposits `bad` and resumes
`ret`, which deposits itself and resumes `bad`, which is stuck. -/
theorem not_runs_parkBad_ret : ¬Runs S D s .parkBad .ret := fun h =>
  not_notStuck_app_lit (notStuck_of_wp_pointsTo h
    (erasedSteps_call (p := .bad) (erasedSteps_xchg (erasedSteps_call (p := .ret)
      (erasedSteps_xchg (erasedSteps_call (p := .parkBad) .refl)
        (heapOf_cellState_self s retCode))) (heapOf_initHeap_one_self _ _ _))) _
    List.mem_cons_self)

/-- The returning peer fails with `bad` parked: it resumes it. -/
theorem not_runs_ret_bad : ¬Runs S D s .ret .bad := fun h =>
  not_notStuck_app_lit (notStuck_of_wp_pointsTo h
    (erasedSteps_call (p := .bad) (erasedSteps_xchg (erasedSteps_call (p := .ret) .refl)
      (heapOf_cellState_self s badCode))) _ List.mem_cons_self)

/-- Admissibility: the test is a member. -/
theorem tests_le_good : Tests ≤ Good := fun _ h => h ▸ trivial

/-- Sufficiency: whatever passes the test is a member; the two outsiders fail it. -/
theorem ctx_tests_le_good : Ctx S D s Tests ≤ Good
  | .ret, _ | .relay _, _ | .spin, _ => trivial
  | .parkBad, h => not_runs_parkBad_ret (h .ret rfl)
  | .bad, h => not_runs_bad .ret (h .ret rfl)

/-! ## Theorem 1 for the contextual contract -/

/-- The hypotheses of Theorem 1: `Tests ≤ Good ≤ Ctx Good` and `Ctx Tests ≤ Good`. -/
theorem anchored_good : Anchored (Ctx S D s) Tests Good :=
  ⟨tests_le_good, good_le_ctx_good, ctx_tests_le_good⟩

/-- The class is a fixed point of the contextual contract. -/
theorem good_eq_ctx_good : Good = Ctx S D s Good := anchored_good.eq_apply antitone_ctx

/-- The class is what passes the returning peer. -/
theorem good_eq_ctx_tests : Good = Ctx S D s Tests := anchored_good.eq_apply_anchor antitone_ctx

/-- The class is the only fixed point of the contextual contract that contains `ret`. -/
theorem eq_good_of_eq_ctx {X : Pkt → Prop} (hret : X .ret) (hX : X = Ctx S D s X) : X = Good :=
  anchored_good.eq_of_eq_apply antitone_ctx (fun _ h => h ▸ hret) hX

/-! ## The spinner is admissible as a test, but not sufficient -/

/-- The spinner runs for ever, from any resources, at any mask (coinduction). -/
theorem wp_spin {E : NSet (IName I)} {Φ : Val → SProp I U} :
    ⊢ wp S (dec D) E hl(v(&spinCode) #s) Φ := by
  refine Entails.trans (pure_intro (P := iprop(emp))
    (rfl : hl(v(&spinCode) #s) = hl(v(&spinCode) #s)))
    (wp_coind (X := fun a => iprop(⌜a.2.1 = hl(v(&spinCode) #s)⌝)) ?_)
  rintro ⟨E, e, Φ⟩
  iintro %he
  subst he
  iapply wpPre_pure_step (Pkt.code_step .spin s)
  ipureintro
  rfl

/-- The spinner is a member: admissible as a test. -/
theorem spin_le_good : (· = Pkt.spin) ≤ Good := fun _ h => h ▸ trivial

/-- `parkBad` runs safely with the spinner parked: it parks `bad` and resumes the spinner, which
never returns, so the fault is never exposed. -/
theorem runs_parkBad_spin : Runs S D s .parkBad .spin := by
  unfold Runs
  iintro Hs
  iapply wp_pure_step (Pkt.code_step .parkBad s)
  dsimp only [Pkt.enter]
  hl_bind
  iapply wp_xchg $$ Hs
  iintro -
  iapply wp_spin

/-- `parkBad` passes the spinner. -/
theorem ctx_spin_parkBad : Ctx S D s (· = .spin) .parkBad := fun _ hv => hv ▸ runs_parkBad_spin

/-- The spinner is not a sufficient test. -/
theorem not_ctx_spin_le_good : ¬Ctx S D s (· = .spin) ≤ Good := fun h =>
  h .parkBad ctx_spin_parkBad

/-! ## The contract under the invariant: `Good ≤ Rel Good ≤ Ctx Good` -/

variable (S N s) in
/-- The coinduction hypothesis of composition under the invariant: a member at its entry, with the
handle of the slot invariant for `Good`. -/
abbrev relHyp : NSet (IName I) × Exp × (Val → SProp I U) → SProp I U := fun a =>
  iprop(∃ p : Pkt, ⌜Good p⌝ ∗ ⌜a = (S, p.enter s, fun _ => iprop(True))⌝ ∗ slotInv N s Good)

/-- One exchange under the invariant: open it, deposit the member `w`, close it with `w`, and the
call of the member resumed reaches the hypothesis. -/
theorem relHyp_xchg (hNS : NSet.Subset (nspace Rank.zero N) S) {w : Pkt} (hw : Good w) :
    slotInv N s Good ⊢ pwp S (dec D) (relHyp S N s) S hl((xchg(#s, v(&w.code))) #s)
      (fun _ => iprop(True)) := by
  iintro #Hinv
  hl_bind
  imod slotInv_acc (D := D) hNS hNS $$ Hinv with ⟨⟨%q, Hs, %hq⟩, Hclose⟩
  iapply wp_xchg $$ Hs
  iintro Hs
  imod Hclose $$ [Hs]
  · iexists w
    isplitl [Hs]
    · iexact Hs
    · ipureintro; exact hw
  imodintro
  iapply pwp_pure_step_coind (Pkt.code_step q s)
  iexists q
  isplitr
  · ipureintro; exact hq
  isplitr
  · ipureintro; rfl
  · iexact Hinv

/-- The hypothesis under the invariant is reached again after a step, or the packet
terminates. -/
theorem relHyp_pwp (hNS : NSet.Subset (nspace Rank.zero N) S)
    (a : NSet (IName I) × Exp × (Val → SProp I U)) :
    relHyp S N s a ⊢ pwp S (dec D) (relHyp S N s) a.1 a.2.1 a.2.2 := by
  iintro ⟨%p, %hp, %ha, #Hinv⟩
  subst ha
  rcases p with _ | (_ | n) | _ | _ | _ <;> dsimp only [Pkt.enter]
  · iapply relHyp_xchg hNS (w := .ret) trivial
    iexact Hinv
  · iapply pwp_value
    itrivial
  · iapply relHyp_xchg hNS (w := .relay n) trivial
    iexact Hinv
  · iapply pwp_pure_step_coind (Pkt.code_step .spin s)
    iexists .spin
    isplitr
    · ipureintro; trivial
    isplitr
    · ipureintro; rfl
    · iexact Hinv
  · exact absurd hp id
  · exact absurd hp id

/-- A member runs safely from the handle of the slot invariant for `Good`. -/
theorem rel_of_good (hNS : NSet.Subset (nspace Rank.zero N) S) {p : Pkt} (hp : Good p) :
    Rel S D N s Good p := by
  unfold Rel
  iintro #Hinv
  iapply wp_pure_step (Pkt.code_step p s)
  iapply wp_pcoind (X := relHyp S N s) (relHyp_pwp hNS)
  iexists p
  isplitr
  · ipureintro; exact hp
  isplitr
  · ipureintro; rfl
  · iexact Hinv

/-- Composition under the invariant. -/
theorem good_le_rel_good (hNS : NSet.Subset (nspace Rank.zero N) S) :
    Good ≤ Rel S D N s Good := fun _ => rel_of_good hNS

/-- The contract under the invariant is below the contextual one, for every candidate: allocate
the invariant from the owned slot and a parked member of `J`. -/
theorem rel_le_ctx (hN : ∀ l : List Name, ∃ i, i ∉ l ∧ N i)
    (hNS : NSet.Subset (nspace Rank.zero N) S) (J : Pkt → Prop) :
    Rel S D N s J ≤ Ctx S D s J := by
  intro p hp v hv
  unfold Rel at hp
  unfold Runs
  iintro Hs
  imod slotInv_alloc (D := D) (J := J) hN hNS $$ [Hs] with #Hinv
  · iexists v
    isplitl [Hs]
    · iexact Hs
    · ipureintro; exact hv
  iapply hp
  iexact Hinv

/-- The sandwich: membership in the stored class is exactly the weakest precondition under the
invariant itself. -/
theorem rel_good_eq_good (hN : ∀ l : List Name, ∃ i, i ∉ l ∧ N i)
    (hNS : NSet.Subset (nspace Rank.zero N) S) : Rel S D N s Good = Good :=
  anchored_good.eq_of_le_of_le_apply antitone_ctx (good_le_rel_good hNS) (rel_le_ctx hN hNS Good)

/-- The two contracts agree on the class. -/
theorem rel_good_eq_ctx_good (hN : ∀ l : List Name, ∃ i, i ∉ l ∧ N i)
    (hNS : NSet.Subset (nspace Rank.zero N) S) : Rel S D N s Good = Ctx S D s Good :=
  (rel_good_eq_good hN hNS).trans good_eq_ctx_good

/-- The exact unfolding of the body: the invariant states, of the stored continuation, its
weakest precondition under that very invariant, with no later. -/
theorem slotBody_good_unfold (hN : ∀ l : List Name, ∃ i, i ∉ l ∧ N i)
    (hNS : NSet.Subset (nspace Rank.zero N) S) :
    slotBody s Good ⊣⊢ (iprop(∃ q : Pkt, s ↦ q.code ∗ ⌜⊢ slotInv N s Good -∗
      wp S (dec D) S hl(v(&q.code) #s) (fun _ => iprop(True))⌝) : SProp I U) := by
  have h : ∀ q, Good q ↔ Rel S D N s Good q := fun q => by rw [rel_good_eq_good hN hNS]
  exact ⟨exists_mono fun q => sep_mono_right (pure_mono (h q).1),
    exists_mono fun q => sep_mono_right (pure_mono (h q).2)⟩

/-! ## Uniqueness of the fixed point of `Rel` above the test -/

/-- The spinner runs from any handle. -/
theorem rel_spin (J : Pkt → Prop) : Rel S D N s J .spin := by
  unfold Rel
  iintro -
  iapply wp_spin

/-- The terminating relay runs from any handle. -/
theorem rel_relay_zero (J : Pkt → Prop) : Rel S D N s J (.relay 0) := by
  unfold Rel
  iintro -
  iapply wp_pure_step (Pkt.code_step (.relay 0) s)
  dsimp only [Pkt.enter]
  iapply wp_value
  itrivial

/-- A relay runs under the invariant for `J` when its residual is in `J` (to close the invariant
after its deposit) and the members of `J` run under it (to run the closure it resumes). -/
theorem rel_relay_succ (hNS : NSet.Subset (nspace Rank.zero N) S) {J : Pkt → Prop}
    (hJ : J ≤ Rel S D N s J) {n : Nat} (hn : J (.relay n)) : Rel S D N s J (.relay (n + 1)) := by
  unfold Rel
  iintro #Hinv
  iapply wp_pure_step (Pkt.code_step (.relay (n + 1)) s)
  dsimp only [Pkt.enter]
  hl_bind
  imod slotInv_acc (D := D) hNS hNS $$ Hinv with ⟨⟨%q, Hs, %hq⟩, Hclose⟩
  iapply wp_xchg $$ Hs
  iintro Hs
  imod Hclose $$ [Hs]
  · iexists .relay n
    isplitl [Hs]
    · iexact Hs
    · ipureintro; exact hn
  imodintro
  have hq' := hJ q hq
  unfold Rel at hq'
  iapply hq'
  iexact Hinv

/-- Uniqueness, for this family: a fixed point of `Rel` that contains `ret` is `Good`. One
inclusion is `J = Rel J ≤ Ctx J ≤ Ctx Tests = Good`; the other is by induction on the relays. -/
theorem eq_good_of_eq_rel (hN : ∀ l : List Name, ∃ i, i ∉ l ∧ N i)
    (hNS : NSet.Subset (nspace Rank.zero N) S) {J : Pkt → Prop} (hJ : J = Rel S D N s J)
    (hret : J .ret) : J = Good := by
  refine Lattice.le_antisymm ?_ ?_
  · exact Lattice.le_trans (Lattice.le_of_eq hJ) (Lattice.le_trans (rel_le_ctx hN hNS J)
      (Lattice.le_trans (antitone_ctx fun p (h : p = .ret) => h ▸ hret) ctx_tests_le_good))
  · have hrel : ∀ p, Rel S D N s J p → J p := fun p h => (congrFun hJ p).mpr h
    have hrelay : ∀ n, J (.relay n) := fun n => by
      induction n with
      | zero => exact hrel _ (rel_relay_zero J)
      | succ n ih => exact hrel _ (rel_relay_succ hNS (Lattice.le_of_eq hJ) ih)
    intro p hp
    match p, hp with
    | .ret, _ => exact hret
    | .relay n, _ => exact hrelay n
    | .spin, _ => exact hrel _ (rel_spin J)

/-! ## `Rel` is neither monotone nor antitone -/

/-- Adequacy for the slot invariant: if `e` has a weakest precondition from the handle of the slot
invariant for `J`, then in every state reached from the slot holding a member of `J`, the slot
holds the code of a member of `J`. (Allocate the invariant, run, reopen it at the final state and
compare its content with the heap.) -/
theorem slotInv_adequacy (hN : ∀ l : List Name, ∃ i, i ∉ l ∧ N i)
    (hNS : NSet.Subset (nspace Rank.zero N) S) {J : Pkt → Prop} {e : Exp}
    {Φ : Val → SProp I U} {x : Pkt} {w : Val} {es' : List Exp} {σ' : State}
    (he : ⊢ slotInv N s J -∗ wp S (dec D) S e Φ) (hx : J x)
    (hsteps : ([e], cellState s x.code) -·->ₜₚ* (es', σ'))
    (hw : heapOf σ' s = some (some w)) : ∃ q, J q ∧ q.code = w := by
  obtain ⟨b, hb, hinit⟩ := exists_heap_init_one (I := I) (G := Unit) (U := U)
    (heapOf_cellState_self s x.code)
  refine wp_invariance (S := S) (d := dec D) (Φ := Φ) (E := NSet.diff S (nspace Rank.zero N))
    hb (hinit.trans ?_) hsteps
  iintro ⟨HSI, Hs⟩
  imod slotInv_alloc (D := D) (J := J) hN hNS $$ [Hs] with #Hinv
  · iexists x
    isplitl [Hs]
    · iexact Hs
    · ipureintro; exact hx
  imodintro
  isplitl [HSI]
  · iexact HSI
  isplitr
  · iapply he
    iexact Hinv
  iintro HSI
  imod slotInv_acc (D := D) hNS hNS $$ Hinv with ⟨⟨%q, Hs, %hq⟩, -⟩
  ihave %hsq := HeapG.pointsTo_lookup $$ [HSI Hs]
  · isplitl [HSI]
    · iexact HSI
    · iexact Hs
  imodintro
  ipureintro
  rw [hw] at hsq
  exact ⟨q, hq, (Option.some.inj (Option.some.inj hsq)).symm⟩

/-- The codes of `ret` and `relay 0` differ. -/
theorem retCode_ne_relayCode_zero : retCode ≠ relayCode 0 := by
  intro h
  unfold retCode relayCode at h
  injection h with h
  cases h

/-- Under the invariant for `{ret}`, `relay 1` does not run: it deposits `relay 0`. -/
theorem not_rel_tests_relay_one (hN : ∀ l : List Name, ∃ i, i ∉ l ∧ N i)
    (hNS : NSet.Subset (nspace Rank.zero N) S) : ¬Rel S D N s Tests (.relay 1) := fun h => by
  obtain ⟨q, hq, hcode⟩ := slotInv_adequacy (x := .ret) hN hNS h rfl
    (erasedSteps_xchg (erasedSteps_call (p := .relay 1) .refl) (heapOf_cellState_self s retCode))
    (heapOf_initHeap_one_self _ _ _)
  subst hq
  exact retCode_ne_relayCode_zero hcode

/-- `Rel` is not monotone: a larger candidate admits more peers. `ret` runs under the invariant
for `Good`, not under the invariant admitting every packet (`bad` may be parked). -/
theorem not_monotone_rel (hN : ∀ l : List Name, ∃ i, i ∉ l ∧ N i)
    (hNS : NSet.Subset (nspace Rank.zero N) S) : ¬Monotone (Rel S D N s) := fun hmono =>
  not_runs_ret_bad (rel_le_ctx hN hNS (fun _ => True) .ret
    (hmono (x := Good) (y := fun _ => True) (fun _ _ => trivial) .ret (rel_of_good hNS trivial))
    .bad trivial)

/-- `Rel` is not antitone: a larger candidate makes deposits easier. `relay 1` runs under the
invariant for `Good`, not under the invariant for `{ret}`. -/
theorem not_antitone_rel (hN : ∀ l : List Name, ∃ i, i ∉ l ∧ N i)
    (hNS : NSet.Subset (nspace Rank.zero N) S) : ¬Antitone (Rel S D N s) := fun hanti =>
  not_rel_tests_relay_one hN hNS (hanti tests_le_good (.relay 1) (rel_of_good hNS trivial))

/-! ## Deposit and resumption -/

/-- The switch, from the handle of the slot invariant and the caller's opaque contract alone:
exchanging the code of `p` returns the code of some `q` with the same contract. Deposit uses
`Rel Good ≤ Good`, resumption `Good ≤ Rel Good`. -/
theorem wp_switch (hN : ∀ l : List Name, ∃ i, i ∉ l ∧ N i)
    (hNS : NSet.Subset (nspace Rank.zero N) S) {E : NSet (IName I)}
    (hNE : NSet.Subset (nspace Rank.zero N) E) {p : Pkt} {Φ : Val → SProp I U} :
    ⊢ slotInv N s Good -∗ ⌜Rel S D N s Good p⌝ -∗
      (∀ q : Pkt, ⌜Rel S D N s Good q⌝ -∗ Φ q.code) -∗
        wp S (dec D) E hl(xchg(#s, v(&p.code))) Φ := by
  have hRel := rel_good_eq_good (S := S) (D := D) (N := N) (s := s) hN hNS
  iintro #Hinv %hp HΦ
  imod slotInv_acc (D := D) hNS hNE $$ Hinv with ⟨⟨%q, Hs, %hq⟩, Hclose⟩
  iapply wp_xchg $$ Hs
  iintro Hs
  imod Hclose $$ [Hs]
  · iexists p
    isplitl [Hs]
    · iexact Hs
    · ipureintro; exact (congrFun hRel p).mp hp
  imodintro
  iapply HΦ
  ipureintro
  exact (congrFun hRel q).mpr hq

/-- The switch, with the contextual contract as the caller's opaque contract. -/
theorem wp_switch_ctx (hN : ∀ l : List Name, ∃ i, i ∉ l ∧ N i)
    (hNS : NSet.Subset (nspace Rank.zero N) S) {E : NSet (IName I)}
    (hNE : NSet.Subset (nspace Rank.zero N) E) {p : Pkt} {Φ : Val → SProp I U} :
    ⊢ slotInv N s Good -∗ ⌜Ctx S D s Good p⌝ -∗
      (∀ q : Pkt, ⌜Ctx S D s Good q⌝ -∗ Φ q.code) -∗
        wp S (dec D) E hl(xchg(#s, v(&p.code))) Φ := by
  rw [← rel_good_eq_ctx_good hN hNS]
  exact wp_switch hN hNS hNE

/-! ## A client: two threads exchanging through one slot -/

/-- Allocate a slot holding `ret`; fork `relay 3` on it; then switch: deposit `ret` and resume
whatever is parked. -/
def client : Exp :=
  hl(let s := ref(v(&Pkt.ret.code)); fork(v(&(Pkt.relay 3).code) s);
    (xchg(s, v(&Pkt.ret.code))) s)

/-- The client is safe, from the handle and the contracts of the members alone: the forked thread
runs `relay 3` by its contract, the main thread switches (`wp_switch`) and runs what it resumes by
the contract returned. -/
theorem client_wp (hN : ∀ l : List Name, ∃ i, i ∉ l ∧ N i)
    (hNS : NSet.Subset (nspace Rank.zero N) S) :
    ⊢ wp S (dec D) S client (fun _ => iprop(True)) := by
  unfold client
  hl_pures
  hl_bind
  iapply wp_alloc
  iintro %l Hl
  hl_pures
  imod slotInv_alloc (D := D) (s := l) (J := Good) hN hNS $$ [Hl] with #Hinv
  · iexists .ret
    isplitl [Hl]
    · iexact Hl
    · ipureintro; trivial
  hl_bind
  iapply wp_fork
  · have h3 := rel_of_good (S := S) (D := D) (N := N) (s := l) hNS (p := .relay 3) trivial
    unfold Rel at h3
    iapply h3
    iexact Hinv
  · hl_pures
    hl_bind
    iapply wp_switch (p := .ret) hN hNS hNS $$ Hinv
    · ipureintro; exact rel_of_good hNS trivial
    · iintro %q %hq
      unfold Rel at hq
      iapply hq
      iexact Hinv

/-- No application labels (the closed instance uses native invariants only). -/
abbrev NoLabels : Type → Type := fun _ => Empty

/-- The decoder of the closed instance: there is no application label to interpret. -/
def noLabelDec : (r : Nat) → NoLabels (Carrier SlotBase NoLabels r) → SProp Nat NoLabels :=
  fun _ u => nomatch u

/-- The closed-world statement: from the empty heap, however the two threads interleave, no
thread of the client is ever stuck (`wp_adequacy`, at the ranks `Nat`, over the whole domain, in
the namespace of all the local names). -/
theorem client_safe (es' : List Exp) (σ' : State)
    (hsteps : ([client], (default : State)) -·->ₜₚ* (es', σ')) :
    ∀ e' ∈ es', NotStuck (e', σ') := by
  refine (wp_adequacy (S := NSet.univ) (d := dec noLabelDec)
    (b := ((HeapCam.auth (heapOf default), unit) : SlotBase)) (φ := fun _ => True)
    ⟨HeapCam.auth_valid _, unit_valid⟩ ?_ es' σ' hsteps).1
  iintro Hσ
  imodintro
  isplitl [Hσ]
  · rw [stateInterp_eq, heapInterp_eq]
    iexact Hσ
  · iapply client_wp (N := fun _ => True) exists_not_mem nspace_subset_univ

/-! ## Why the family is restricted: a resumption in non-tail position -/

/-- A closure that deposits `ret` and resumes its peer as `ret` does, but in non-tail position:
when the peer returns, the pending `#() #()` is stuck. -/
def nonTailCode : Val := hl_val(λ s, (xchg(s, v(&retCode))) s; #() #())

/-- With `relay 0` parked, the non-tail closure gets stuck: `relay 0` terminates and returns to
the pending frame (five steps: β, exchange, β of `relay 0`, the closure of the frame, β). So a
class described by "deposits a member and resumes the peer" is not composable. -/
theorem not_wp_nonTail_relay_zero :
    ¬(⊢ s ↦ relayCode 0 -∗ wp S (dec D) S hl(v(&nonTailCode) #s) (fun _ => iprop(True))) := by
  intro h
  have h₁ := erasedSteps_tail_baseStep_reshape (e := hl(v(&nonTailCode) #s))
    (σ₀ := cellState s (relayCode 0)) .refl
    (.betaS _ _ _ _ hl((λ _, #() #()) ((xchg(#s, v(&retCode))) #s)) _ rfl)
  have h₂ := erasedSteps_tail_baseStep_reshape
    (e := hl((λ _, #() #()) ((xchg(#s, v(&retCode))) #s))) h₁
    (.xchgS s (relayCode 0) retCode _ (heapOf_cellState_self s _))
  have h₃ := erasedSteps_tail_baseStep_reshape (e := hl((λ _, #() #()) (v(&(relayCode 0)) #s)))
    h₂ (Pkt.code_baseStep (.relay 0) s _)
  have h₄ := erasedSteps_tail_baseStep_reshape (e := hl((λ _, #() #()) #())) h₃ (.recS _ _ _ _)
  have h₅ := erasedSteps_tail_baseStep_reshape (e := hl(v(λ _, #() #()) #())) h₄
    (.betaS _ _ _ _ _ _ rfl)
  exact not_notStuck_app_lit (notStuck_of_wp_pointsTo h h₅ _ List.mem_cons_self)

/-- The returning peer with itself parked runs for ever, for any postcondition and mask
(parameterized coinduction). -/
theorem wp_ret_ret {E : NSet (IName I)} {Φ : Val → SProp I U} :
    s ↦ retCode ⊢ wp S (dec D) E hl(v(&retCode) #s) Φ := by
  have hX : ∀ a, iprop(⌜a = (E, Pkt.ret.enter s, Φ)⌝ ∗ s ↦ retCode) ⊢
      pwp S (dec D) (fun a => iprop(⌜a = (E, Pkt.ret.enter s, Φ)⌝ ∗ s ↦ retCode))
        a.1 a.2.1 a.2.2 := by
    intro a
    iintro ⟨%ha, Hs⟩
    subst ha
    dsimp only [Pkt.enter]
    hl_bind
    iapply wp_xchg $$ Hs
    iintro Hs
    iapply pwp_pure_step_coind (Pkt.code_step .ret s)
    isplitr
    · ipureintro; rfl
    · iexact Hs
  iintro Hs
  iapply wp_pure_step (Pkt.code_step .ret s)
  iapply wp_pcoind hX
  isplitr
  · ipureintro; rfl
  · iexact Hs

/-- The non-tail closure passes the test: with `ret` parked it runs for ever, as `ret` never
returns to the pending frame. The test `{ret}` does not see the difference. -/
theorem wp_nonTail_ret :
    ⊢ s ↦ retCode -∗ wp S (dec D) S hl(v(&nonTailCode) #s) (fun _ => iprop(True)) := by
  iintro Hs
  hl_rec
  hl_bind
  iapply wp_xchg $$ Hs
  iintro Hs
  hl_bind
  iapply wp_ret_ret
  iexact Hs

end SlotContract
end NoStepIndex

end
