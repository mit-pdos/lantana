module

public import NoStepIndex.Examples.Model.Contracts.Continuation
public import NoStepIndex.HeapLang.HeapLang
public import NoStepIndex.Model.Heap.HeapTower
public import NoStepIndex.Model.InvTower.Invariants
public import NoStepIndex.ProgramLogic.Level.Adequacy

/-! # The continuation contract in the invariant it can open

The second half of §2.7 of `docs/fixed-points-of-relational-tests.md` ("note 3"), the paragraph
"Putting the WP in the invariant", on the real logic: the tower with the HeapLang heap in its
base. The point: the registered body is a *lower-level* description (the valid packets `W` of
`NoStepIndex/Examples/Model/Contracts/Continuation.lean`, built from raw instructions by a positive
definition), stored natively at one rank with no later and no step index; by Theorem 1 it is *equal*
to the contextual contract `C(W)` that callers hold and need. A caller deposits its opaque contract,
the resumer gets the same contract back, through an invariant that the resumed code opens
again.

**What this is and is not.** The contract is the safety observation of the exchange machine of
`Continuation.lean` (`ExchangeMachine.Safe`), a pure fact about raw packets, carried next to the
ownership of the packet's private footprint. It is not the logic's own `pwp` of HeapLang code: the
packets' instructions are abstract relations, and HeapLang only moves their encodings through
the slot. As the note says, an arbitrary masked weakest precondition (or the xv6 switch
contract) needs its own composition, testing and lower-level representation proofs; what is
shown here is that once they are done for a packet model, the result can be put in the
invariant it opens, at one rank, and used by HeapLang code.

**The packet model** (`SlotModel PROP K Foot`), generic so that other packet models can reuse
it: saved control states `K` with an injective encoding `enc : K → Val` into HeapLang values;
footprints `Foot` with an ownership proposition `own`; a disjointness `disj` that separate
ownership witnesses (`own_disj : own h ∗ own h' ⊢ ⌜disj h h'⌝`); and an exchange machine on
packets `K × Foot` whose compatibility is `disj` (`compat_iff`). What is used, exactly:

* deposit and resumption use no property of `own` at all;
* `own_disj` is used only to conclude that the machine state a switch leaves is safe
  (`pwp_switch`, `safe_of_own`);
* a rank `a` at which every `own h` fits (`[∀ h, HasRank (P.own h) a]`) is what stores the body
  natively;
* the returning peer `(kb, fb)` must have a footprint owned by nothing (`⊢ own fb`) for the
  invariant to be allocated from the initial slot (the closed world);
* injectivity of `enc` is used only by `switch_decode`, for a resumer that decodes the value it
  receives.

**What is shown.**

* `parked P k` (the note's `Q_k`) is `∃ h₀, ⌜(k, h₀) ∈ W⌝ ∗ own h₀`, and `slotBody P s` (`B_s`)
  is `∃ k, s ↦ enc k ∗ parked P k`. The note's `h₀ ⪯ h` (a frame) is the affinity of the logic.
* `parked_iff_cwp`: `parked P k ⊣⊢ ∃ h₀, ⌜(k, h₀) ∈ C(W)⌝ ∗ own h₀`, the footprint chosen
  before quantifying over peers; its directions are `parked_deposit` (`C(W) ⊆ W`) and
  `parked_resume` (`W ⊆ C(W)`); `slotBody_iff_cwp` for the whole body.
* `hasRank_slotBody`, `fits_slotBody`: the body fits at the rank `a` of the footprints (found by
  instance search), so it is stored natively, `slotInv P N s = invP N (slotBody P s)` at rank
  `a`, and the handle has rank `Rank.succ a` (`hasRank_slotInv`).
* `pwp_switch`: the atomic switch is the HeapLang exchange `xchg(#s, enc k_out)`. From the handle,
  `own h_out` and the caller's opaque `⌜(k_out, h_out) ∈ C(W)⌝`, at any mask containing the
  invariant's names, it returns `enc k_in` with `own h_in` and `⌜(k_in, h_in) ∈ C(W)⌝`, and the
  machine state `((k_in, h_in), (k_out, h_out))` it leaves is safe; the mask is restored.
  `pwp_switch_full` is the direct form at the full mask, returning the handle as well (it is
  persistent).
* `relay_spec`: a relay loop exchanges through the slot for ever, each time depositing the
  packet it holds and resuming the one it receives, so it reopens the same invariant at every
  round. By parameterized coinduction (`pwp_pcoind`): no measure, no Löb induction, no later.
  `relayPar_spec`: two relay loops on one slot (`fork`).
* The closed world, from the heap holding the slot with the returning peer in it, where the
  invariant is allocated (`slotInv_init`), two relay loops started with valid packets whose
  footprints are owned by nothing: no thread is ever stuck (`relayPar_safe`, by `pwp_adequacy`),
  and in every reachable state the slot holds the encoding of a valid packet
  (`relayPar_slot_valid`, by `pwp_invariance`, reopening the invariant at the final state).
* What a holder of the contract can do besides depositing it: take a private step of a
  non-terminal packet (`cwp_priv_pure`, by `W = F(W)`), run with a valid compatible peer
  (`safe_of_cwp_pure`), or with a valid peer whose footprint is owned separately
  (`safe_of_cwp_own`: separate ownership gives compatibility, hence safety).
* The heap instance (`heapSlotModel`): footprints are finite heap fragments, lists of
  location–value pairs owned by a big separating conjunction of points-to assertions
  (`fragOwn`), disjoint when their locations differ (`FragDisj`, `fragOwn_disj`); they have rank
  `Rank.zero`. A list was the least painful choice: big separating conjunctions over lists and
  their rank instances exist, and disjointness is proved by induction from the exclusivity of
  points-to (`HeapG.pointsTo_ne`, added to `Model/Heap/Heap.lean`). `toyHeap` is the five-packet
  machine of `Continuation.lean` on packets with heap fragments
  (`ExchangeMachine.withFootprint`: the instructions keep the footprint, and validity descends
  to the control state, `toyHeap_valid_iff`). `toy_relayPar_safe` and `toy_relayPar_slot_valid`
  are the closed-world statements for it, at `I := Nat` in the world of invariants with no names
  (`Over NoLabels RegF`), with relay loops started with `spin` and `done` around a slot holding
  `ret`: no thread gets stuck, and the slot only ever holds the code of `ret`, `spin` or `done`.

| Note 3, §2.7, "Putting the WP in the invariant" | Here |
|---|---|
| packet `(k, h₀)`, exact private footprint | `SlotModel`, packets `K × Foot` |
| `Q_k(h) ≡ ∃ h₀ ⪯ h. (k, h₀) ∈ W` | `SlotModel.parked` |
| `B_s ≡ ∃ k. s ↦ k * Q_k` | `SlotModel.slotBody` |
| register `B_s` at rank `a`, handle at `a + 1` | `hasRank_slotBody`, `slotInv`, `hasRank_slotInv` |
| `Q_k` uses only lower-level data | `fits_slotBody` (rank `a` of the footprints) |
| `Q_k(h)` is exactly `∃ h₀ ⪯ h. (k, h₀) ∈ C(W)` | `parked_iff_cwp`, `slotBody_iff_cwp` |
| deposit uses `C(W) ⊆ W`, resumption `W ⊆ C(W)` | `parked_deposit`, `parked_resume` |
| the atomic switch, the mask restored | `pwp_switch`, `pwp_switch_full` |
| the resumed code opens the same invariant again | `relay_spec`, `relayPar_spec` |
| the empty-footprint packet `b` in the slot | `slotInv_init` |
| closed world | `relayPar_safe`, `relayPar_slot_valid`, `toy_relayPar_safe` |

## What was awkward

* *The body's rank under two binders.* `slotBody` quantifies over the control state and the
  footprint; with `own` a field of a structure, instance search needs the rank of `own h` for
  every `h` as an instance argument (`[∀ h, HasRank (P.own h) a]`). With it, the rank `a` of the
  body is found with no annotation (the `RankEq` simplifications drop the rank-zero points-to
  assertions and pure facts). A closed-world theorem whose statement does not mention the
  invariant needs `include hown` for that instance argument, and `include hinv` for the component
  of invariants of the world (`[InvIn GF U]`), which its statement does not mention either.
* *A packet model given by a `def` hides `own` from instance search.* With `def heapSlotModel`,
  `HasRank ((heapSlotModel …).own h) _` is not found, not even by an instance stated for exactly
  that projection (although `apply` of the same instance succeeds); with `abbrev` the projection
  reduces to `fragOwn h` and the big separating conjunction is ranked.
* *A pure fact from two spatial hypotheses* (`own_disj`) is obtained with
  `ihave %hd := P.own_disj h h' $$ [H H']`, which keeps the two hypotheses.
* *The coinduction hypothesis spells out the substituted loop body*, as in
  `NodeInvariants.traverse_spec`: `relayHyp` mentions
  `((relayBody s).subst "f" (relayV s)).subst "x" (enc k)`, normalised by `hl_norm` at the start
  of the step proof.
* *The closed world* needs the domain, the decoder and the postcondition written out at
  `pwp_adequacy` and `pwp_invariance`, and a decoder for the names, unused here
  (`fun _ _ => True` works for any signature, which is then given: `(U := U)`). At the concrete
  instance, the footprints of the two initial packets had to be given (`(f₁ := [])`): unifying
  `toySlotModel.own ?f` with `fragOwn []` fails while `?f` is unknown. The rank of the
  footprints is given there as a function (`(hown := fun _ => inferInstance)`): instance search
  for the instance argument `∀ h, HasRank (P.own h) a` does not find the algebra of the ghost
  state of invariants (`∀ X, UCMRA (Over NoLabels RegF X)`) under the binder of `h`, and finds
  the rank of each `P.own h`.

Opening the invariant around the exchange, closing it with the deposited packet, and keeping the
resumed packet's contract as a pure fact after closing needed nothing beyond
`Examples/ProgramLogic/Basics/HeapLangBasic.lean` and `Examples/ProgramLogic/Labels/SameInvariantWP.lean`. -/

@[expose] public noncomputable section

noncomputable section

namespace NoStepIndex
namespace ContinuationInvariant
open Iris Iris.BI Iris.ProofMode ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State BaseLit Binder)
open ToVal (ofVal)
open HeapLangNotation
open Continuation ExchangeMachine

/-! ## Packet models -/

/-- A packet model for a slot of HeapLang: saved control states `K` with an injective encoding
into values, footprints `Foot` owned by `own`, whose separate ownership witnesses their
disjointness `disj`, and an exchange machine on packets `K × Foot` whose compatibility is the
disjointness of the footprints. -/
structure SlotModel (PROP : Type _) [BI PROP] (K Foot : Type _) where
  /-- The encoding of a saved control state as a HeapLang value. -/
  enc : K → Val
  /-- The encoding is injective. -/
  enc_injective {k k' : K} : enc k = enc k' → k = k'
  /-- Ownership of a footprint. -/
  own : Foot → PROP
  /-- Disjointness of two footprints. -/
  disj : Foot → Foot → Prop
  /-- Separately owned footprints are disjoint. -/
  own_disj (h h' : Foot) : own h ∗ own h' ⊢ ⌜disj h h'⌝
  /-- The exchange machine on packets. -/
  machine : ExchangeMachine (K × Foot)
  /-- Compatibility of packets is the disjointness of their footprints. -/
  compat_iff (u v : K × Foot) : machine.compat u v ↔ disj u.2 v.2

namespace SlotModel

variable {PROP : Type _} [BI PROP] {K Foot : Type _} (P : SlotModel PROP K Foot)

/-- The note's `Q_k`: a valid packet with control state `k`, with the ownership of its
footprint. -/
abbrev parked (k : K) : PROP := iprop(∃ h₀, ⌜P.machine.valid (k, h₀)⌝ ∗ P.own h₀)

section Slot
variable [BIUpdate PROP] [HeapG PROP Loc (Option Val)]

/-- The note's `B_s`: the slot `s` holds the encoding of a control state `k` whose packet is
valid. -/
abbrev slotBody (s : Loc) : PROP := iprop(∃ k, s ↦ P.enc k ∗ P.parked k)

end Slot

variable {P} {kb : K} {fb : Foot}

/-- Deposit: a caller's opaque contextual contract, with its footprint, is a parked packet
(`C(W) ⊆ W`). -/
theorem parked_deposit (hb : P.machine.ReturningPeer (kb, fb)) {k : K} :
    (∃ h₀, ⌜P.machine.cwp P.machine.valid (k, h₀)⌝ ∗ P.own h₀) ⊢ P.parked k :=
  exists_mono fun _ => sep_mono_left (pure_mono (cwp_valid_le_valid hb _))

/-- Resumption: a parked packet carries the contextual contract (`W ⊆ C(W)`). -/
theorem parked_resume {k : K} :
    P.parked k ⊢ ∃ h₀, ⌜P.machine.cwp P.machine.valid (k, h₀)⌝ ∗ P.own h₀ :=
  exists_mono fun _ => sep_mono_left (pure_mono (valid_le_cwp_valid P.machine _))

/-- The body is exactly the contextual contract, with the footprint chosen before quantifying
over the peers. -/
theorem parked_iff_cwp (hb : P.machine.ReturningPeer (kb, fb)) {k : K} :
    P.parked k ⊣⊢ ∃ h₀, ⌜P.machine.cwp P.machine.valid (k, h₀)⌝ ∗ P.own h₀ :=
  ⟨parked_resume, parked_deposit hb⟩

/-- The slot body, with the contextual contract in place of the valid packets. -/
theorem slotBody_iff_cwp [BIUpdate PROP] [HeapG PROP Loc (Option Val)]
    (hb : P.machine.ReturningPeer (kb, fb)) {s : Loc} :
    P.slotBody s ⊣⊢
      ∃ k, s ↦ P.enc k ∗ ∃ h₀, ⌜P.machine.cwp P.machine.valid (k, h₀)⌝ ∗ P.own h₀ :=
  ⟨exists_mono fun _ => sep_mono_right parked_resume,
    exists_mono fun _ => sep_mono_right (parked_deposit hb)⟩

/-- Separately owned packets that are valid are safe together (composition). -/
theorem safe_of_own {u v : K × Foot} (hu : P.machine.valid u)
    (hv : P.machine.valid v) : P.own u.2 ∗ P.own v.2 ⊢ ⌜P.machine.Safe (u, v)⌝ :=
  (P.own_disj u.2 v.2).trans <| pure_mono fun hd =>
    safe_of_valid hu hv ((P.compat_iff u v).2 hd)

/-- A holder of the contextual contract may take a private step of a non-terminal packet. -/
theorem cwp_priv_pure (hb : P.machine.ReturningPeer (kb, fb)) {u u' : K × Foot}
    (ht : ¬P.machine.term u) (h : P.machine.priv u u') :
    (⌜P.machine.cwp P.machine.valid u⌝ : PROP) ⊢ ⌜P.machine.cwp P.machine.valid u'⌝ :=
  pure_mono fun hu => cwp_valid_priv hb hu ht h

/-- A holder of the contextual contract of `u`, with a valid compatible `v`: the two are safe
together (the definition of `C(W)`). -/
theorem safe_of_cwp_pure {u v : K × Foot} :
    (⌜P.machine.cwp P.machine.valid u⌝ ∗ ⌜P.machine.valid v⌝ ∗ ⌜P.machine.compat u v⌝ : PROP) ⊢
      ⌜P.machine.Safe (u, v)⌝ :=
  (sep_mono_right pure_sep.1).trans <| pure_sep.1.trans <| pure_mono fun ⟨hu, hv, hc⟩ =>
    hu v hv hc

/-- A holder of the contextual contract of `u` and a valid `v` whose footprint is owned
separately: the two are safe together. -/
theorem safe_of_cwp_own [BIAffine PROP] (hb : P.machine.ReturningPeer (kb, fb))
    {u v : K × Foot} :
    (⌜P.machine.cwp P.machine.valid u⌝ ∗ ⌜P.machine.valid v⌝ ∗ P.own u.2 ∗ P.own v.2 : PROP) ⊢
      ⌜P.machine.Safe (u, v)⌝ := by
  iintro ⟨%hu, %hv, Hu, Hv⟩
  iapply safe_of_own (cwp_valid_le_valid hb _ hu) hv
  isplitl [Hu]
  · iexact Hu
  · iexact Hv

end SlotModel

/-! ## The slot invariant in the tower -/

/-- The base algebra: the heap of HeapLang, next to further ghost state `G`. -/
abbrev SBase (G : Type) : Type := HeapCam Loc (Option Val) × G

/-- The propositions: the tower at the rank type `I` over the heap, with the ghost state `GF`. -/
abbrev SProp (I G : Type) [Rank I] [UCMRA G] (GF : Type → Type)
    [∀ X, UCMRA (GF X)] : Type := IProp I (SBase G) GF

section Tower

open SlotModel

variable {I : Type} [Rank I] {G : Type} [UCMRA G] {GF : Type → Type}
  [∀ X, UCMRA (GF X)] {U : Type → Type} [InvIn GF U]
  {D : (r : I) → U (Carrier (SBase G) GF r) → SProp I G GF}
variable {K Foot : Type} (P : SlotModel (SProp I G GF) K Foot) {a : I}
  [hown : ∀ h, HasRank (P.own h) a]

/-- The slot body has the rank `a` of the footprints, found by instance search: the points-to
assertion of the slot and the pure facts have rank zero. So it is stored natively at `a`. -/
instance hasRank_slotBody (s : Loc) : HasRank (P.slotBody s) a := inferInstance

/-- The slot body fits at the rank `a`: it only observes the world below `a`. -/
theorem fits_slotBody (s : Loc) : Fits a (P.slotBody s) := HasRank.fits

variable (N : Name → Prop) in
/-- The slot invariant: the body `B_s`, stored natively at the rank `a`, in the namespace `N`. -/
abbrev slotInv (s : Loc) : SProp I G GF := invP N (P.slotBody s) (r := a)

/-- The handle of the slot invariant has rank `Rank.succ a` (found by instance search). -/
theorem hasRank_slotInv (N : Name → Prop) (s : Loc) : HasRank (slotInv P N s) (Rank.succ a) :=
  inferInstance

variable {P} {N : Name → Prop} {S E : NSet (IName I)} {kb : K} {fb : Foot}

/-- Allocation of the slot invariant from its body. -/
theorem slotInv_alloc (hN : NSet.Infinite N)
    (hS : NSet.Subset (nspace a N) S) {s : Loc} :
    P.slotBody s ⊢ fupd S (dec D) E E (slotInv P N s) :=
  invP_alloc (D := D) hN hS

/-- **The atomic switch.** From the handle, the ownership of the outgoing footprint and the
caller's opaque contract `(k, h) ∈ C(W)`, the exchange `xchg(#s, enc k)` returns `enc k'` for a
resumed packet `(k', h')` with its footprint and its contract `(k', h') ∈ C(W)`, and the machine
state it leaves, `((k', h'), (k, h))`, is safe. Open the invariant, deposit (`C(W) ⊆ W`),
exchange, close, resume (`W ⊆ C(W)`). The mask `E` is restored. -/
theorem pwp_switch (hb : P.machine.ReturningPeer (kb, fb)) (hS : NSet.Subset (nspace a N) S)
    (hE : NSet.Subset (nspace a N) E) {s : Loc} {k : K} {h : Foot}
    {Φ : Val → SProp I G GF} :
    ⊢ slotInv P N s -∗ P.own h -∗ ⌜P.machine.cwp P.machine.valid (k, h)⌝ -∗
      (∀ k' h', ⌜P.machine.cwp P.machine.valid (k', h')⌝ -∗
        ⌜P.machine.Safe ((k', h'), (k, h))⌝ -∗ P.own h' -∗ Φ (P.enc k')) -∗
      pwp S (dec D) ∅ ⊥ E hl(xchg(#s, v(&(P.enc k)))) Φ := by
  iintro #Hinv Hown %hc HΦ
  imod invP_acc (D := D) hS hE $$ Hinv with ⟨⟨%k', Hs, %h', %hv, Hown'⟩, Hclose⟩
  ihave %hd := P.own_disj h' h $$ [Hown' Hown]
  · isplitl [Hown']
    · iexact Hown'
    · iexact Hown
  iapply gwp_xchg $$ Hs
  iintro Hs
  imod Hclose $$ [Hs Hown]
  · iexists k
    isplitl [Hs]
    · iexact Hs
    · iexists h
      isplitr
      · ipureintro; exact cwp_valid_le_valid hb _ hc
      · iexact Hown
  imodintro
  iapply HΦ $$ %k' %h' %(valid_le_cwp_valid P.machine _ hv)
    %(safe_of_valid hv (cwp_valid_le_valid hb _ hc) ((P.compat_iff _ _).2 hd)) Hown'

/-- The atomic switch at the full mask, in the direct form: the value returned encodes the
resumed control state, whose footprint and contract are returned with the slot handle. -/
theorem pwp_switch_full (hb : P.machine.ReturningPeer (kb, fb))
    (hS : NSet.Subset (nspace a N) S) {s : Loc} {k : K} {h : Foot} :
    slotInv P N s ∗ P.own h ∗ ⌜P.machine.cwp P.machine.valid (k, h)⌝ ⊢
      pwp S (dec D) ∅ ⊥ S hl(xchg(#s, v(&(P.enc k)))) (fun v => iprop(∃ k' h', ⌜v = P.enc k'⌝ ∗
        P.own h' ∗ ⌜P.machine.cwp P.machine.valid (k', h')⌝ ∗ slotInv P N s)) := by
  iintro ⟨#Hinv, Hown, %hc⟩
  iapply pwp_switch hb hS hS $$ Hinv Hown %hc
  iintro %k' %h' %hc' %- Hown'
  iexists k', h'
  isplitr
  · ipureintro; rfl
  isplitl [Hown']
  · iexact Hown'
  isplitr
  · ipureintro; exact hc'
  · iexact Hinv

/-- The switch, for a resumer that decodes the value it receives: every control state encoded
by it carries the contract (`enc` is injective). -/
theorem switch_decode {v : Val} {k' : K} {h' : Foot}
    (hc : P.machine.cwp P.machine.valid (k', h')) (hv : v = P.enc k') :
    ∀ k'', v = P.enc k'' → P.machine.cwp P.machine.valid (k'', h') :=
  fun _ h => P.enc_injective (hv.symm.trans h) ▸ hc

/-! ## Reopening: the relay loop -/

section
-- The body of the relay loop mentions the variables `f` and `x` bound by `relayV`.
set_option linter.heapLang.freeVars false

/-- The body of the relay loop on the slot `s`: exchange `x` through the slot, and loop on the
value received. -/
def relayBody (s : Loc) : Exp := hl(f (xchg(#s, x)))

end

/-- The relay loop on the slot `s`: exchange the value held through the slot, for ever. -/
def relayV (s : Loc) : Val := hl_val(rec f x := &(relayBody s))

variable (P N E) in
/-- The coinduction hypothesis of the relay loop: the body of the loop holding the encoding of
a control state `k`, with the handle, the ownership of a footprint `h` and the contract of
`(k, h)`. -/
abbrev relayHyp (s : Loc) : NSet (IName I) × Exp × (Val → SProp I G GF) → SProp I G GF := fun c =>
  iprop(∃ k h, ⌜c = (E, ((relayBody s).subst (.named "f") (relayV s)).subst (.named "x")
    (P.enc k), fun _ => iprop(True))⌝ ∗ slotInv P N s ∗ P.own h ∗
    ⌜P.machine.cwp P.machine.valid (k, h)⌝)

/-- One round of the relay loop: the switch deposits the packet held and resumes the one
received, and the recursive call is the coinduction hypothesis again. -/
theorem relayHyp_pwp (hb : P.machine.ReturningPeer (kb, fb)) (hS : NSet.Subset (nspace a N) S)
    (hE : NSet.Subset (nspace a N) E) {s : Loc} (c : NSet (IName I) × Exp × (Val → SProp I G GF)) :
    relayHyp P N E s c ⊢ pwp S (dec D) ∅ (relayHyp P N E s) c.1 c.2.1 c.2.2 := by
  iintro ⟨%k, %h, %hc, #Hinv, Hown, %hk⟩
  subst hc
  dsimp only [relayBody]
  hl_norm
  hl_bind
  iapply pwp_switch hb hS hE $$ Hinv Hown %hk
  iintro %k' %h' %hk' %- Hown'
  iapply pwp_rec_reshape_coind (by rfl)
  iexists k', h'
  isplitr
  · ipureintro; rfl
  isplitr
  · iexact Hinv
  isplitl [Hown']
  · iexact Hown'
  · ipureintro; exact hk'

/-- The relay loop is safe from the handle and a packet held with its contract: it exchanges
through the slot for ever, reopening the invariant at every round. By parameterized coinduction
(`pwp_pcoind`). -/
theorem relay_spec (hb : P.machine.ReturningPeer (kb, fb)) (hS : NSet.Subset (nspace a N) S)
    (hE : NSet.Subset (nspace a N) E) {s : Loc} {k : K} {h : Foot} :
    slotInv P N s ∗ P.own h ∗ ⌜P.machine.cwp P.machine.valid (k, h)⌝ ⊢
      pwp S (dec D) ∅ ⊥ E hl(v(&(relayV s)) v(&(P.enc k))) (fun _ => iprop(True)) := by
  iintro ⟨#Hinv, Hown, %hk⟩
  iapply pwp_rec_reshape (by rfl)
  iapply pwp_pcoind (relayHyp_pwp hb hS hE)
  iexists k, h
  isplitr
  · ipureintro; rfl
  isplitr
  · iexact Hinv
  isplitl [Hown]
  · iexact Hown
  · ipureintro; exact hk

/-- Two relay loops on one slot: fork one, run the other. -/
def relayPar (s : Loc) (v₁ v₂ : Val) : Exp :=
  hl(fork(v(&(relayV s)) v(&v₁)); v(&(relayV s)) v(&v₂))

/-- Two relay loops on one slot are safe, each from a packet held with its contract. The forked
loop runs at the mask `S`. -/
theorem relayPar_spec (hb : P.machine.ReturningPeer (kb, fb)) (hS : NSet.Subset (nspace a N) S)
    (hE : NSet.Subset (nspace a N) E) {s : Loc} {k₁ k₂ : K} {h₁ h₂ : Foot} :
    slotInv P N s ∗ P.own h₁ ∗ ⌜P.machine.cwp P.machine.valid (k₁, h₁)⌝ ∗
      P.own h₂ ∗ ⌜P.machine.cwp P.machine.valid (k₂, h₂)⌝ ⊢
      pwp S (dec D) ∅ ⊥ E (relayPar s (P.enc k₁) (P.enc k₂)) (fun _ => iprop(True)) := by
  iintro ⟨#Hinv, H₁, %hk₁, H₂, %hk₂⟩
  unfold relayPar
  hl_bind
  iapply gwp_fork $$ [H₁]
  · iapply relay_spec hb hS hS
    isplitr
    · iexact Hinv
    isplitl [H₁]
    · iexact H₁
    · ipureintro; exact hk₁
  · hl_pures
    iapply relay_spec hb hS hE
    isplitr
    · iexact Hinv
    isplitl [H₂]
    · iexact H₂
    · ipureintro; exact hk₂

end Tower

/-! ## The closed world -/

section Closed

open SlotModel

variable {I : Type} [Rank I] {G : Type} [UCMRA G] {GF : Type → Type}
  [∀ X, UCMRA (GF X)] {U : Type → Type} [hinv : InvIn GF U]
variable {K Foot : Type} (P : SlotModel (SProp I G GF) K Foot) {a : I}
  [hown : ∀ h, HasRank (P.own h) a] {kb k₁ k₂ : K} {fb f₁ f₂ : Foot}

/-- The initial resources of the closed world: from the slot holding the returning peer,
allocate the slot invariant over the whole domain. -/
theorem slotInv_init (hb : P.machine.ReturningPeer (kb, fb)) (hfb : ⊢ P.own fb) (s : Loc)
    {D : (r : I) → U (Carrier (SBase G) GF r) → SProp I G GF} :
    s ↦ P.enc kb ⊢ fupd NSet.univ (dec D) NSet.univ NSet.univ
      (slotInv P (fun _ => True) s) := by
  iintro Hs
  iapply slotInv_alloc (D := D) (N := fun _ => True) NSet.infinite_univ nspace_subset_univ
  iexists kb
  isplitl [Hs]
  · iexact Hs
  · iexists fb
    isplitr
    · ipureintro; exact hb.valid
    · iapply hfb

/-- The two relay loops from the slot invariant, each started with a valid packet whose
footprint is owned by nothing (e.g. empty). -/
theorem relayPar_init (hb : P.machine.ReturningPeer (kb, fb))
    (h₁ : P.machine.valid (k₁, f₁)) (hf₁ : ⊢ P.own f₁) (h₂ : P.machine.valid (k₂, f₂))
    (hf₂ : ⊢ P.own f₂) (s : Loc) {D : (r : I) → U (Carrier (SBase G) GF r) → SProp I G GF} :
    slotInv P (fun _ => True) s ⊢
      pwp NSet.univ (dec D) ∅ ⊥ NSet.univ (relayPar s (P.enc k₁) (P.enc k₂))
        (fun _ => iprop(True)) := by
  iintro #Hinv
  iapply relayPar_spec hb nspace_subset_univ nspace_subset_univ
  isplitr
  · iexact Hinv
  isplitr
  · iapply hf₁
  isplitr
  · ipureintro; exact valid_le_cwp_valid P.machine _ h₁
  isplitr
  · iapply hf₂
  · ipureintro; exact valid_le_cwp_valid P.machine _ h₂

include hown hinv in
/-- **The closed world.** From the heap holding the slot `s` with the returning peer in it, two
relay loops started with valid packets whose footprints are owned by nothing never get stuck,
however the threads are interleaved (`pwp_adequacy`). The invariant is allocated from the
initial slot. -/
theorem relayPar_safe (hb : P.machine.ReturningPeer (kb, fb)) (hfb : ⊢ P.own fb)
    (h₁ : P.machine.valid (k₁, f₁)) (hf₁ : ⊢ P.own f₁) (h₂ : P.machine.valid (k₂, f₂))
    (hf₂ : ⊢ P.own f₂) (s : Loc) {es' : List Exp} {σ' : State}
    (hsteps : ([relayPar s (P.enc k₁) (P.enc k₂)], cellState s (P.enc kb)) -·->ₜₚ* (es', σ')) :
    ∀ e' ∈ es', NotStuck (e', σ') := by
  obtain ⟨b₀, hb₀, hinit⟩ := exists_heap_init_one (I := I) (G := G) (GF := GF)
    (heapOf_cellState_self s (P.enc kb))
  refine (pwp_adequacy (S := NSet.univ)
    (d := dec (B := SBase G) (GF := GF) (U := U) fun _ _ => iprop(True)) (b := b₀)
    (φ := fun _ => True)
    hb₀ (hinit.trans ?_) es' σ' hsteps).1
  iintro ⟨HSI, Hs⟩
  imod slotInv_init P hb hfb s $$ Hs with #Hinv
  imodintro
  isplitl [HSI]
  · iexact HSI
  · iapply relayPar_init P hb h₁ hf₁ h₂ hf₂ s $$ Hinv

include hown hinv in
/-- **The closed world, read in the model.** In every state reached by the two relay loops, the
slot holds the encoding of a control state `k` with a valid packet `(k, h₀)`: the invariant is
reopened at the final state and its body compared with the heap (`pwp_invariance`). -/
theorem relayPar_slot_valid (hb : P.machine.ReturningPeer (kb, fb)) (hfb : ⊢ P.own fb)
    (h₁ : P.machine.valid (k₁, f₁)) (hf₁ : ⊢ P.own f₁) (h₂ : P.machine.valid (k₂, f₂))
    (hf₂ : ⊢ P.own f₂) (s : Loc) {es' : List Exp} {σ' : State}
    (hsteps : ([relayPar s (P.enc k₁) (P.enc k₂)], cellState s (P.enc kb)) -·->ₜₚ* (es', σ')) :
    ∃ k, heapOf σ' s = some (some (P.enc k)) ∧ ∃ h₀, P.machine.valid (k, h₀) := by
  obtain ⟨b₀, hb₀, hinit⟩ := exists_heap_init_one (I := I) (G := G) (GF := GF)
    (heapOf_cellState_self s (P.enc kb))
  refine pwp_invariance (S := NSet.univ)
    (d := dec (B := SBase G) (GF := GF) (U := U) fun _ _ => iprop(True))
    (Φ := fun _ => iprop(True))
    (E := NSet.diff NSet.univ (nspace a fun _ => True)) hb₀ (hinit.trans ?_) hsteps
  iintro ⟨HSI, Hs⟩
  imod slotInv_init P hb hfb s $$ Hs with #Hinv
  imodintro
  isplitl [HSI]
  · iexact HSI
  isplitr
  · iapply relayPar_init P hb h₁ hf₁ h₂ hf₂ s $$ Hinv
  iintro HSI
  imod invP_acc (D := fun _ _ => iprop(True)) nspace_subset_univ nspace_subset_univ $$ Hinv
    with ⟨⟨%k, Hs, %h₀, %hv, -⟩, -⟩
  ihave %hl := HeapG.pointsTo_lookup $$ [HSI Hs]
  · isplitl [HSI]
    · iexact HSI
    · iexact Hs
  imodintro
  ipureintro
  exact ⟨k, hl, h₀, hv⟩

end Closed

/-! ## The heap instance: footprints are finite heap fragments -/

/-- A finite heap fragment: a list of location–value pairs. -/
abbrev Fragment : Type := List (Loc × Val)

/-- Two heap fragments are disjoint when their locations differ. -/
def FragDisj (h h' : Fragment) : Prop := ∀ p ∈ h, ∀ q ∈ h', p.1 ≠ q.1

/-- Disjointness of fragments is symmetric. -/
theorem FragDisj.symm {h h' : Fragment} (hd : FragDisj h h') : FragDisj h' h :=
  fun q hq p hp e => hd p hp q hq e.symm

/-- Every fragment is disjoint from the empty fragment. -/
theorem fragDisj_nil (h : Fragment) : FragDisj h [] := fun _ _ _ hq => nomatch hq

section HeapInstance

variable {PROP : Type _} [BI PROP] [BIAffine PROP] [BIUpdate PROP]
  [HeapG PROP Loc (Option Val)]

/-- Ownership of a heap fragment: the points-to assertions of its pairs. -/
abbrev fragOwn (h : Fragment) : PROP := [∗list] p ∈ h, p.1 ↦ p.2

omit [BIAffine PROP] in
/-- The empty fragment is owned by nothing. -/
theorem fragOwn_nil : ⊢ (fragOwn [] : PROP) := BigSepL.bigSepL_nil.2

/-- A points-to assertion held next to a fragment is at none of the fragment's locations. -/
theorem pointsTo_fragOwn_ne {l : Loc} {v : Val} {h : Fragment} :
    (l ↦ v ∗ fragOwn h : PROP) ⊢ ⌜∀ q ∈ h, l ≠ q.1⌝ := by
  induction h with
  | nil => exact pure_intro fun _ hq => nomatch hq
  | cons q h ih =>
    iintro ⟨Hl, Hq, Hh⟩
    ihave %hq := HeapG.pointsTo_ne $$ [Hl Hq]
    · isplitl [Hl]
      · iexact Hl
      · iexact Hq
    ihave %hh := ih $$ [Hl Hh]
    · isplitl [Hl]
      · iexact Hl
      · iexact Hh
    ipureintro
    intro q' hq'
    rcases List.mem_cons.1 hq' with rfl | hq'
    · exact hq
    · exact hh q' hq'

/-- Separately owned fragments are disjoint. -/
theorem fragOwn_disj {h h' : Fragment} : (fragOwn h ∗ fragOwn h' : PROP) ⊢ ⌜FragDisj h h'⌝ := by
  induction h with
  | nil => exact pure_intro fun _ hp => nomatch hp
  | cons p h ih =>
    iintro ⟨⟨Hp, Hh⟩, Hh'⟩
    ihave %hp := pointsTo_fragOwn_ne $$ [Hp Hh']
    · isplitl [Hp]
      · iexact Hp
      · iexact Hh'
    ihave %hh := ih $$ [Hh Hh']
    · isplitl [Hh]
      · iexact Hh
      · iexact Hh'
    ipureintro
    intro q hq q' hq'
    rcases List.mem_cons.1 hq with rfl | hq
    · exact hp q' hq'
    · exact hh q hq q' hq'

/-- The heap instance of the packet model: footprints are heap fragments, owned by their
points-to assertions, and compatibility is the disjointness of their locations. -/
abbrev heapSlotModel {K : Type _} (enc : K → Val) (henc : ∀ {k k' : K}, enc k = enc k' → k = k')
    (M : ExchangeMachine (K × Fragment)) (hM : ∀ u v, M.compat u v ↔ FragDisj u.2 v.2) :
    SlotModel PROP K Fragment where
  enc := enc
  enc_injective := henc
  own := fragOwn
  disj := FragDisj
  own_disj _ _ := fragOwn_disj
  machine := M
  compat_iff := hM

end HeapInstance

/-- The footprints of the heap instance have rank zero, found by instance search through the
reducible `heapSlotModel` and `fragOwn` (a big separating conjunction of points-to
assertions). -/
example {I : Type} [Rank I] {G : Type} [UCMRA G] {GF : Type → Type}
  [∀ X, UCMRA (GF X)] {U : Type → Type} [InvIn GF U] {K : Type} {enc : K → Val}
    {henc : ∀ {k k' : K}, enc k = enc k' → k = k'} {M : ExchangeMachine (K × Fragment)}
    {hM : ∀ u v, M.compat u v ↔ FragDisj u.2 v.2} (h : Fragment) :
    HasRank ((heapSlotModel (PROP := SProp I G GF) enc henc M hM).own h) Rank.zero :=
  inferInstance

/-! ## A concrete instance: the five-packet machine with heap fragments -/

/-- The encoding of the control states of the five-packet machine as integers. -/
def toyEnc : Toy → Val
  | .ret => hl_val(#0)
  | .spin => hl_val(#1)
  | .park => hl_val(#2)
  | .bomb => hl_val(#3)
  | .done => hl_val(#4)

/-- The encoding is injective. -/
theorem toyEnc_injective {k k' : Toy} (h : toyEnc k = toyEnc k') : k = k' := by
  cases k <;> cases k' <;> first | rfl | exact absurd h (by decide)

/-- The five-packet machine on packets with heap fragments, which the instructions keep. -/
abbrev toyHeap : ExchangeMachine (Toy × Fragment) := toy.withFootprint FragDisj FragDisj.symm

/-- `(ret, [])` is a returning peer of the machine with heap fragments. -/
theorem toyHeap_returning : toyHeap.ReturningPeer (.ret, []) :=
  toy_returning.withFootprint _ fragDisj_nil

/-- A packet of the machine with heap fragments is valid iff its control state is `ret`, `spin`
or `done`. -/
theorem toyHeap_valid_iff {k : Toy} {f : Fragment} :
    toyHeap.valid (k, f) ↔ k = .ret ∨ k = .spin ∨ k = .done :=
  (valid_withFootprint_iff _ _ _).trans toy_valid_iff

/-- The packet model of the five-packet machine with heap fragments. -/
abbrev toySlotModel {PROP : Type _} [BI PROP] [BIAffine PROP] [BIUpdate PROP]
    [HeapG PROP Loc (Option Val)] : SlotModel PROP Toy Fragment :=
  heapSlotModel toyEnc toyEnc_injective toyHeap fun _ _ => .rfl

/-- The propositions of the concrete instance: ranks `Nat`, no further ghost state in the base,
and the ghost state of invariants with no names. -/
abbrev ToyProp : Type := SProp Nat Unit (Over NoLabels RegF)

/-- The closed world of the concrete instance: from the slot `s` holding `ret`, a relay loop
started with `spin` and one started with `done` never get stuck. -/
theorem toy_relayPar_safe (s : Loc) {es' : List Exp} {σ' : State}
    (hsteps : ([relayPar s (toyEnc .spin) (toyEnc .done)], cellState s (toyEnc .ret)) -·->ₜₚ*
      (es', σ')) :
    ∀ e' ∈ es', NotStuck (e', σ') :=
  relayPar_safe (toySlotModel (PROP := ToyProp)) (hown := fun _ => inferInstance)
    (f₁ := []) (f₂ := []) toyHeap_returning fragOwn_nil (toyHeap_valid_iff.2 (.inr (.inl rfl)))
    fragOwn_nil (toyHeap_valid_iff.2 (.inr (.inr rfl))) fragOwn_nil s hsteps

/-- The closed world of the concrete instance, read in the model: in every reachable state the
slot holds the code of `ret`, `spin` or `done`, never that of `park` or `bomb`. -/
theorem toy_relayPar_slot_valid (s : Loc) {es' : List Exp} {σ' : State}
    (hsteps : ([relayPar s (toyEnc .spin) (toyEnc .done)], cellState s (toyEnc .ret)) -·->ₜₚ*
      (es', σ')) :
    ∃ k, heapOf σ' s = some (some (toyEnc k)) ∧ (k = .ret ∨ k = .spin ∨ k = .done) := by
  obtain ⟨k, hk, _, hv⟩ := relayPar_slot_valid (toySlotModel (PROP := ToyProp))
    (hown := fun _ => inferInstance) (f₁ := []) (f₂ := []) toyHeap_returning fragOwn_nil
    (toyHeap_valid_iff.2 (.inr (.inl rfl))) fragOwn_nil (toyHeap_valid_iff.2 (.inr (.inr rfl)))
    fragOwn_nil s hsteps
  exact ⟨k, hk, toyHeap_valid_iff.1 hv⟩

end ContinuationInvariant
end NoStepIndex

end

end
