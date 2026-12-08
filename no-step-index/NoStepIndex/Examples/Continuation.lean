/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NoStepIndex.Fixpoint.Antitone

/-! # A continuation contract that is its own contextual weakest precondition

The first half of §2.7 of `docs/fixed-points-of-relational-tests.md` ("note 3"): the exchange
machine of two coroutines sharing one slot, its contextual weakest precondition `C`, a positive
generator `F` built from raw instructions only, and Theorem 1 instantiated through Corollary 2
with the returning peer `b` as the only test. `NoStepIndex/Examples/ContinuationInvariant.lean`
puts the result into an invariant of the logic.

**The machine** (`ExchangeMachine U`), for an arbitrary type `U` of raw packets: a compatibility
`compat` (the note's `#`, symmetric), successful terminals `term`, immediate faults `fault`,
private steps `priv u u'` and exchanges `exch u u'`, each with its outgoing residual `u'`.
Instructions are local: they are relations on packets and do not mention the peer, so every local
choice is available with every peer; the laws say that each residual stays compatible with the
peer of the packet it came from (`compat_priv`, `compat_exch`). A machine state `(u, v)` has `u`
active and `v` parked. A non-terminal active packet steps (`Step`): a private step goes to
`(u', v)`, an exchange to `(v, u')`; a terminal does not step (successful termination ends the
experiment). A state is bad (`Bad`) when its active packet is non-terminal and can immediately
fault or has no enabled instruction. `Safe s`: no finite execution from `s` (`Reach`, of any
length) reaches a bad state; infinite executions are allowed.

**The theorem** (`anchored_valid`): for a returning peer `b` (`ReturningPeer`: compatible with
every packet, non-terminal, no fault, no private step, its only exchange parks `b` itself),
`Anchored (cwp M) (· = b) (valid M)`, by the three steps of the note:

1. admissibility (`peer_le_valid`): `{b} ⊆ F {b}`, then coinduction;
2. composition (`valid_le_cwp_valid`, for every machine): induction over the finite prefixes of
   an execution, with the invariant "active and parked are compatible members of `W`";
3. testing (`cwp_peer_le_gen`): `C {b} ⊆ F (C {b})`, the exchange case by the two-step run
   `(u, b) → (b, u') → (u', b)`.

Hence `W = C W` (`valid_eq_cwp`), `W = C {b}` (`valid_eq_cwp_peer`, and `valid_iff_safe_peer`:
a packet is valid iff it is safe against the returning peer), and `W` is the only fixed point
of `C` that contains `b` (`eq_valid_of_eq_cwp`). The two directions used by the invariant are
deposit (`cwp_valid_le_valid`, needs `b`) and resumption (`valid_le_cwp_valid`, holds for every
machine).

**The remark** (§2.7, end of "Instantiating Theorem 1"), on the five-packet machine `toy`: the
spinner, which takes private steps for ever, is valid (`toy_valid_spin`), but it is not a
sufficient test: `park` parks a residual that faults on resumption, is safe against the spinner
(`toy_safe_park_spin`) and is not valid (`toy_not_valid_park`), so
`C {spin} ≠ W` (`toy_cwp_spin_ne_valid`, `toy_not_anchored_spin`); against the returning peer
`park` is unsafe (`toy_not_safe_park_ret`). The main theorem applies to `toy` with the peer
`ret` (`toy_returning`, `toy_valid_eq_cwp`, `toy_valid_eq_cwp_ret`), and `W` is computed exactly
(`toy_valid_iff`: `ret`, `spin` and `done`).

**Packets with a footprint** (`withFootprint`): a machine on control states, run on packets
`(k, f)` whose footprint the instructions keep, with compatibility a symmetric disjointness of
footprints. Its generator commutes with the inverse image along `Prod.fst`, so validity descends
to the control states (`valid_withFootprint`, by `gfp_preimage` of note 3, §2.6), and a returning
peer with a footprint disjoint from all lifts (`ReturningPeer.withFootprint`). This is how the
five-packet machine is given heap fragments in `ContinuationInvariant.lean`.

| Note 3, §2.7 | Here |
|---|---|
| raw packets, `#`, instructions, the two laws | `ExchangeMachine` |
| machine state `(u, v)`, the table of steps | `ExchangeMachine.Step` |
| fault or stuck non-terminal | `ExchangeMachine.Bad` |
| `Safe(u, v)` | `ExchangeMachine.Safe` (with `Reach`) |
| `R(u, v) = (u # v ⇒ Safe(u, v))` | `ExchangeMachine.SafeWith` |
| `C(X)` | `ExchangeMachine.cwp` (`= passes SafeWith`), `antitone_cwp` |
| `F(X)`, monotone | `ExchangeMachine.gen`, `monotone_gen` |
| `W = νF` | `ExchangeMachine.valid`, `valid_eq_gen` |
| the returning peer `b` | `ExchangeMachine.ReturningPeer` |
| 1. admissibility | `peer_le_valid` |
| 2. composition | `valid_le_cwp_valid` (`safe_of_valid`) |
| 3. testing | `cwp_peer_le_gen` |
| the three hypotheses of Theorem 1 | `anchored_valid` |
| `W = C(W) = C({b})` | `valid_eq_cwp`, `valid_eq_cwp_peer`, `valid_iff_safe_peer` |
| `W` is the unique solution containing `b` | `eq_valid_of_eq_cwp`, `le_valid_of_le_cwp` |
| deposit `C(W) ⊆ W`, resumption `W ⊆ C(W)` | `cwp_valid_le_valid`, `valid_le_cwp_valid` |
| a peer that takes private steps for ever | `toy`, `toy_valid_spin`, `toy_cwp_spin_ne_valid` |
| (§2.6) descent of `W` along `Prod.fst` | `withFootprint`, `valid_withFootprint` |

**Classical logic** is used in one place: the testing step `cwp_peer_le_gen`, which decides
whether a packet is terminal (`Classical.em`) and turns "not stuck" (a consequence of safety,
which is a negative statement) into an enabled instruction (`Classical.byContradiction`). The
generator could be stated with `¬¬∃` instead, but then it would no longer describe raw
instructions positively. Admissibility, composition and the order theory of Theorem 1 are
constructive; the equalities of sets use `propext` and `funext`.

**What the note leaves implicit.** (a) The note says that a bad state is "a fault or a stuck
non-terminal", and that terminals are admitted by `F` unconditionally. For the composition step
these must agree: a terminal active packet must not count as a fault. Here `Bad` requires the
active packet to be non-terminal (the experiment has ended), which is the reading under which
`W ⊆ C(W)` holds. (b) The returning peer must be compatible with every packet (used in the
testing step, so that `u ∈ C({b})` gives `Safe(u, b)`), and its only exchange must park `b`
itself (used both in admissibility and in the second step of the two-step run). (c) The closure
of `W` under residuals (`valid_priv`, `valid_exch`) holds for non-terminal packets only, as a
terminal does not step. -/

@[expose] public section

namespace NoStepIndex
namespace Continuation
open Lattice

/-! ## The machine -/

/-- An exchange machine on raw packets `U` (note 3, §2.7): compatibility, successful terminals,
immediate faults, private steps and exchanges with their outgoing residuals, and the two laws of
the note. Instructions are relations on packets: they do not depend on the peer. -/
structure ExchangeMachine (U : Type _) where
  /-- Compatibility of two packets (the note's `#`), e.g. disjointness of private heaps. -/
  compat : U → U → Prop
  /-- Successful terminals. -/
  term : U → Prop
  /-- The packets that can immediately fault. -/
  fault : U → Prop
  /-- Private steps `priv u u'`: the residual `u'` keeps running. -/
  priv : U → U → Prop
  /-- Exchanges `exch u u'`: the residual `u'` is parked in the slot. -/
  exch : U → U → Prop
  /-- Compatibility is symmetric. -/
  compat_symm {u v : U} : compat u v → compat v u
  /-- The residual of a private step stays compatible with the same peer. -/
  compat_priv {u u' v : U} : priv u u' → compat u v → compat u' v
  /-- The residual of an exchange stays compatible with the same peer. -/
  compat_exch {u u' v : U} : exch u u' → compat u v → compat u' v

namespace ExchangeMachine

variable {U : Type _} (M : ExchangeMachine U)

/-- The packet `u` has an enabled instruction. -/
def Enabled (u : U) : Prop := ∃ u', M.priv u u' ∨ M.exch u u'

/-- One step of the machine on states `(active, parked)`, taken by a non-terminal active packet:
a private step keeps the parked packet, an exchange resumes it and parks the residual. -/
inductive Step : U × U → U × U → Prop
  /-- A private step: `(u, v) → (u', v)`. -/
  | priv {u u' v : U} : ¬M.term u → M.priv u u' → Step (u, v) (u', v)
  /-- An exchange: `(u, v) → (v, u')`. -/
  | exch {u u' v : U} : ¬M.term u → M.exch u u' → Step (u, v) (v, u')

/-- Finite executions: the reflexive–transitive closure of `Step`. -/
inductive Reach : U × U → U × U → Prop
  /-- The empty execution. -/
  | refl (s : U × U) : Reach s s
  /-- An execution followed by one more step. -/
  | tail {s t w : U × U} : Reach s t → M.Step t w → Reach s w

/-- A bad state: the active packet is non-terminal and can immediately fault or is stuck. -/
def Bad (s : U × U) : Prop := ¬M.term s.1 ∧ (M.fault s.1 ∨ ¬M.Enabled s.1)

/-- Safety: no finite execution reaches a bad state (infinite executions are allowed). -/
def Safe (s : U × U) : Prop := ∀ t, M.Reach s t → ¬M.Bad t

/-- The relation of the note, `R(u, v) = (u # v ⇒ Safe(u, v))`: `u` passes the test `v`. -/
def SafeWith (u v : U) : Prop := M.compat u v → M.Safe (u, v)

/-- The contextual weakest precondition `C(X)`: the packets that are safe with every compatible
peer in `X` (the operator `C_R` of note 3, §1.2, at `R = SafeWith`). -/
def cwp (X : U → Prop) : U → Prop := passes M.SafeWith X

/-- The positive generator `F(X)`: the successful terminals, and the packets that have an
enabled instruction, cannot immediately fault, and have every private-step and exchange residual
in `X`. -/
def gen (X : U → Prop) : U → Prop := fun u =>
  M.term u ∨
    (M.Enabled u ∧ ¬M.fault u ∧ (∀ u', M.priv u u' → X u') ∧ (∀ u', M.exch u u' → X u'))

/-- The valid packets `W = νF`. -/
def valid : U → Prop := gfp M.gen

/-- A returning peer: compatible with every packet, non-terminal, with no fault and no private
step, whose only exchange parks the peer itself. It hands control straight back. -/
structure ReturningPeer (b : U) : Prop where
  /-- Every packet is compatible with the peer. -/
  compat (u : U) : M.compat u b
  /-- The peer is not terminal. -/
  not_term : ¬M.term b
  /-- The peer cannot fault. -/
  not_fault : ¬M.fault b
  /-- The peer has no private step. -/
  not_priv (u : U) : ¬M.priv b u
  /-- The peer exchanges, parking itself. -/
  exch_self : M.exch b b
  /-- The only residual of an exchange of the peer is the peer. -/
  eq_of_exch {u : U} : M.exch b u → u = b

/-! ## Executions -/

variable {M}

/-- One step is an execution. -/
theorem Reach.single {s t : U × U} (h : M.Step s t) : M.Reach s t := .tail (.refl s) h

/-- Executions compose. -/
theorem Reach.trans {s t w : U × U} (h₁ : M.Reach s t) (h₂ : M.Reach t w) : M.Reach s w := by
  induction h₂ with
  | refl => exact h₁
  | tail _ h ih => exact .tail ih h

/-- A state reached from a safe state is safe. -/
theorem Safe.reach {s t : U × U} (hs : M.Safe s) (h : M.Reach s t) : M.Safe t :=
  fun w hw => hs w (h.trans hw)

/-- A safe state is not bad. -/
theorem Safe.not_bad {s : U × U} (hs : M.Safe s) : ¬M.Bad s := hs s (.refl s)

/-! ## The two operators -/

variable (M)

/-- `C` is antitone: enlarging `X` gives the caller more possible peers. -/
theorem antitone_cwp : Antitone M.cwp := antitone_passes _

/-- `C(X)`, unfolded. -/
theorem cwp_iff {X : U → Prop} {u : U} :
    M.cwp X u ↔ ∀ v, X v → M.compat u v → M.Safe (u, v) := .rfl

/-- `F` is monotone. -/
theorem monotone_gen : Monotone M.gen := fun _ _ h _ hu =>
  hu.imp_right fun ⟨he, hf, hp, hx⟩ =>
    ⟨he, hf, fun u' h' => h u' (hp u' h'), fun u' h' => h u' (hx u' h')⟩

/-- `W = F(W)`. -/
theorem valid_eq_gen : M.valid = M.gen M.valid := gfp_unfold M.monotone_gen

variable {M}

/-- A valid packet unfolds once. -/
theorem gen_of_valid {u : U} (hu : M.valid u) : M.gen M.valid u :=
  gfp_unfold_le M.monotone_gen u hu

/-- A valid non-terminal packet has an enabled instruction, cannot fault, and its residuals are
valid. -/
theorem valid_nonterm {u : U} (hu : M.valid u) (ht : ¬M.term u) :
    M.Enabled u ∧ ¬M.fault u ∧ (∀ u', M.priv u u' → M.valid u') ∧
      (∀ u', M.exch u u' → M.valid u') :=
  (gen_of_valid hu).resolve_left ht

/-- `W` is closed under the private-step residuals of its non-terminal members. -/
theorem valid_priv {u u' : U} (hu : M.valid u) (ht : ¬M.term u) (h : M.priv u u') :
    M.valid u' :=
  (valid_nonterm hu ht).2.2.1 u' h

/-- `W` is closed under the exchange residuals of its non-terminal members. -/
theorem valid_exch {u u' : U} (hu : M.valid u) (ht : ¬M.term u) (h : M.exch u u') :
    M.valid u' :=
  (valid_nonterm hu ht).2.2.2 u' h

/-- A non-terminal packet that can fault is not valid. -/
theorem not_valid_of_fault {u : U} (hf : M.fault u) (ht : ¬M.term u) : ¬M.valid u :=
  fun hu => (valid_nonterm hu ht).2.1 hf

/-- A state whose active packet is valid is not bad. -/
theorem not_bad_of_valid {u v : U} (hu : M.valid u) : ¬M.Bad (u, v) := fun ⟨ht, hb⟩ =>
  have h := valid_nonterm hu ht
  hb.elim h.2.1 (· h.1)

/-! ## The three steps of Theorem 1 -/

/-- The invariant of the composition step: active and parked are compatible valid packets. -/
private theorem valid_step {s t : U × U} (h : M.Step s t)
    (hs : M.valid s.1 ∧ M.valid s.2 ∧ M.compat s.1 s.2) :
    M.valid t.1 ∧ M.valid t.2 ∧ M.compat t.1 t.2 := by
  obtain ⟨h₁, h₂, hc⟩ := hs
  cases h with
  | priv ht hp => exact ⟨valid_priv h₁ ht hp, h₂, M.compat_priv hp hc⟩
  | exch ht hx => exact ⟨h₂, valid_exch h₁ ht hx, M.compat_symm (M.compat_exch hx hc)⟩

/-- Composition, the corollary used by the logic: compatible valid packets are safe together. By
induction over the finite prefixes of an execution. -/
theorem safe_of_valid {u v : U} (hu : M.valid u) (hv : M.valid v) (hc : M.compat u v) :
    M.Safe (u, v) := by
  intro t ht
  have key : ∀ s t, M.Reach s t → M.valid s.1 ∧ M.valid s.2 ∧ M.compat s.1 s.2 →
      M.valid t.1 ∧ M.valid t.2 ∧ M.compat t.1 t.2 := by
    intro s t h
    induction h with
    | refl => exact id
    | tail _ hst ih => exact fun hs => valid_step hst (ih hs)
  have hinv := key _ _ ht ⟨hu, hv, hc⟩
  exact not_bad_of_valid (v := t.2) hinv.1

variable (M)

/-- 2. Composition, `W ⊆ C(W)` (resumption), for every machine. -/
theorem valid_le_cwp_valid : M.valid ≤ M.cwp M.valid :=
  fun _ hu _ hv hc => safe_of_valid hu hv hc

variable {M} {b : U}

/-- 1. Admissibility, `{b} ⊆ W`: the only residual of `b` is `b`, so `{b} ⊆ F({b})`. -/
theorem peer_le_valid (hb : M.ReturningPeer b) : (· = b) ≤ M.valid :=
  gfp_coind fun u (hu : u = b) => by
    subst hu
    exact .inr ⟨⟨u, .inr hb.exch_self⟩, hb.not_fault, fun u' h => (hb.not_priv u' h).elim,
      fun _ h => hb.eq_of_exch h⟩

/-- The returning peer is valid. -/
theorem ReturningPeer.valid (hb : M.ReturningPeer b) : M.valid b := peer_le_valid hb b rfl

/-- 3. Testing, `C({b}) ⊆ F(C({b}))`. A private step of `u` runs against `b`; an exchange takes
two steps, `(u, b) → (b, u') → (u', b)`, so even the parked residual is safe against `b`.
Classical: whether `u` is terminal, and "not stuck" to "enabled". -/
theorem cwp_peer_le_gen (hb : M.ReturningPeer b) :
    M.cwp (· = b) ≤ M.gen (M.cwp (· = b)) := by
  intro u hu
  have hs : M.Safe (u, b) := hu b rfl (hb.compat u)
  rcases Classical.em (M.term u) with ht | ht
  · exact .inl ht
  · refine .inr ⟨?_, fun hf => hs.not_bad ⟨ht, .inl hf⟩, ?_, ?_⟩
    · exact Classical.byContradiction fun hne => hs.not_bad ⟨ht, .inr hne⟩
    · rintro u' hp _ rfl -
      exact hs.reach (.single (.priv ht hp))
    · rintro u' hx _ rfl -
      exact hs.reach (.tail (.single (.exch ht hx)) (.exch hb.not_term hb.exch_self))

/-- **Theorem 1 for the continuation contract** (note 3, §2.7): with the returning peer as the
only test, the valid packets satisfy the three hypotheses of Theorem 1 (Corollary 2). -/
theorem anchored_valid (hb : M.ReturningPeer b) : Anchored M.cwp (· = b) M.valid :=
  anchored_gfp (peer_le_valid hb) (valid_le_cwp_valid M) (cwp_peer_le_gen hb)

/-- `W = C(W)`: the valid packets are exactly the packets safe with every compatible valid
peer. -/
theorem valid_eq_cwp (hb : M.ReturningPeer b) : M.valid = M.cwp M.valid :=
  (anchored_valid hb).eq_apply M.antitone_cwp

/-- `W = C({b})`: the returning peer is a sufficient test. -/
theorem valid_eq_cwp_peer (hb : M.ReturningPeer b) : M.valid = M.cwp (· = b) :=
  (anchored_valid hb).eq_apply_anchor M.antitone_cwp

/-- A packet is valid iff it is safe against the returning peer. -/
theorem valid_iff_safe_peer (hb : M.ReturningPeer b) {u : U} : M.valid u ↔ M.Safe (u, b) := by
  rw [valid_eq_cwp_peer hb]
  exact ⟨fun h => h b rfl (hb.compat u), fun h _ hv _ => hv ▸ h⟩

/-- `W` is the only fixed point of `C` that contains the returning peer. -/
theorem eq_valid_of_eq_cwp (hb : M.ReturningPeer b) {X : U → Prop} (hX : (· = b) ≤ X)
    (h : X = M.cwp X) : X = M.valid :=
  (anchored_valid hb).eq_of_eq_apply M.antitone_cwp hX h

/-- `W` is the greatest `X` containing `b` whose members are safe with each other. -/
theorem le_valid_of_le_cwp (hb : M.ReturningPeer b) {X : U → Prop} (hX : (· = b) ≤ X)
    (h : X ≤ M.cwp X) : X ≤ M.valid :=
  (anchored_valid hb).le_of_le_apply M.antitone_cwp hX h

/-- Deposit, `C(W) ⊆ W`: a caller's opaque contextual contract is a valid packet. -/
theorem cwp_valid_le_valid (hb : M.ReturningPeer b) : M.cwp M.valid ≤ M.valid :=
  ge_of_eq (valid_eq_cwp hb)

/-- A holder of the contextual contract may take a private step: the residual of a non-terminal
packet of `C(W)` is in `C(W)` (by `W = F(W)`). -/
theorem cwp_valid_priv (hb : M.ReturningPeer b) {u u' : U} (hu : M.cwp M.valid u)
    (ht : ¬M.term u) (h : M.priv u u') : M.cwp M.valid u' :=
  valid_le_cwp_valid M _ (valid_priv (cwp_valid_le_valid hb _ hu) ht h)

/-- The exchange residual of a non-terminal packet of `C(W)` is in `C(W)`. -/
theorem cwp_valid_exch (hb : M.ReturningPeer b) {u u' : U} (hu : M.cwp M.valid u)
    (ht : ¬M.term u) (h : M.exch u u') : M.cwp M.valid u' :=
  valid_le_cwp_valid M _ (valid_exch (cwp_valid_le_valid hb _ hu) ht h)

/-! ## Packets with a footprint that the instructions keep

A machine on control states becomes a machine on packets `(k, f)` with a footprint `f`, whose
compatibility is a symmetric disjointness of footprints and whose instructions act on the control
state and keep the footprint. Its generator commutes with the inverse image along the projection
`Prod.fst`, so its valid packets descend to the control states (note 3, §2.6, `gfp_preimage`):
`(k, f)` is valid iff `k` is. -/

section Footprint

variable {K Foot : Type _} (M : ExchangeMachine K) (disj : Foot → Foot → Prop)
  (hdisj : ∀ {f g : Foot}, disj f g → disj g f)

/-- The machine `M` on packets with a footprint: the instructions are those of `M` on the control
state and keep the footprint; compatibility is the disjointness of the footprints (the
compatibility of `M` is not used). -/
def withFootprint : ExchangeMachine (K × Foot) where
  compat u v := disj u.2 v.2
  term u := M.term u.1
  fault u := M.fault u.1
  priv u u' := M.priv u.1 u'.1 ∧ u'.2 = u.2
  exch u u' := M.exch u.1 u'.1 ∧ u'.2 = u.2
  compat_symm := hdisj
  compat_priv := fun ⟨_, e⟩ hc => by rw [e]; exact hc
  compat_exch := fun ⟨_, e⟩ hc => by rw [e]; exact hc

/-- The generator of the machine with footprints commutes with the inverse image along
`Prod.fst`. -/
theorem gen_withFootprint_preimage (X : K → Prop) :
    (M.withFootprint disj hdisj).gen (preimage Prod.fst X) = preimage Prod.fst (M.gen X) := by
  funext ⟨k, f⟩
  refine propext (or_congr_right ⟨?_, ?_⟩)
  · rintro ⟨⟨u', hu'⟩, hf, hp, hx⟩
    exact ⟨⟨u'.1, hu'.imp And.left And.left⟩, hf, fun k' h => hp (k', f) ⟨h, rfl⟩,
      fun k' h => hx (k', f) ⟨h, rfl⟩⟩
  · rintro ⟨⟨k', hk'⟩, hf, hp, hx⟩
    exact ⟨⟨(k', f), hk'.imp (⟨·, rfl⟩) (⟨·, rfl⟩)⟩, hf, fun u' h => hp u'.1 h.1,
      fun u' h => hx u'.1 h.1⟩

/-- The valid packets with a footprint are the inverse image of the valid control states. -/
theorem valid_withFootprint :
    (M.withFootprint disj hdisj).valid = preimage Prod.fst M.valid :=
  gfp_preimage (monotone_gen _) M.monotone_gen (gen_withFootprint_preimage M disj hdisj)

/-- A packet with a footprint is valid iff its control state is. -/
theorem valid_withFootprint_iff {k : K} {f : Foot} :
    (M.withFootprint disj hdisj).valid (k, f) ↔ M.valid k := by
  rw [valid_withFootprint]
  exact .rfl

variable {M disj} in
/-- A returning peer with a footprint disjoint from every footprint (e.g. an empty one) is a
returning peer of the machine with footprints. -/
theorem ReturningPeer.withFootprint {kb : K} {fb : Foot} (hb : M.ReturningPeer kb)
    (hfb : ∀ f, disj f fb) : (M.withFootprint disj hdisj).ReturningPeer (kb, fb) where
  compat u := hfb u.2
  not_term := hb.not_term
  not_fault := hb.not_fault
  not_priv u := fun ⟨h, _⟩ => hb.not_priv u.1 h
  exch_self := ⟨hb.exch_self, rfl⟩
  eq_of_exch := fun ⟨h, e⟩ => Prod.ext (hb.eq_of_exch h) e

end Footprint

end ExchangeMachine

/-! ## The remark: a peer that spins is not a sufficient test -/

/-- The packets of a five-packet machine. -/
inductive Toy where
  /-- The returning peer: its only instruction exchanges and parks itself. -/
  | ret
  /-- The spinner: its only instruction is a private step to itself. -/
  | spin
  /-- Exchanges, parking `bomb`. -/
  | park
  /-- Faults immediately. -/
  | bomb
  /-- Terminated. -/
  | done

/-- The five-packet machine: every two packets are compatible, `done` is the terminal, `bomb`
faults, `spin` spins, `ret` returns, and `park` parks `bomb`. -/
def toy : ExchangeMachine Toy where
  compat _ _ := True
  term u := u = .done
  fault u := u = .bomb
  priv u u' := u = .spin ∧ u' = .spin
  exch u u' := (u = .ret ∧ u' = .ret) ∨ (u = .park ∧ u' = .bomb)
  compat_symm _ := trivial
  compat_priv _ _ := trivial
  compat_exch _ _ := trivial

open ExchangeMachine

/-- `ret` is a returning peer of the five-packet machine: the hypotheses of the main theorem are
satisfiable. -/
theorem toy_returning : toy.ReturningPeer .ret where
  compat _ := trivial
  not_term := nofun
  not_fault := nofun
  not_priv _ := fun ⟨h, _⟩ => nomatch h
  exch_self := .inl ⟨rfl, rfl⟩
  eq_of_exch := fun
    | .inl ⟨_, h⟩ => h
    | .inr ⟨h, _⟩ => nomatch h

/-- The main theorem on the five-packet machine: `W = C(W)`. -/
theorem toy_valid_eq_cwp : toy.valid = toy.cwp toy.valid := valid_eq_cwp toy_returning

/-- The main theorem on the five-packet machine: `W = C({ret})`. -/
theorem toy_valid_eq_cwp_ret : toy.valid = toy.cwp (· = .ret) := valid_eq_cwp_peer toy_returning

/-- The spinner is valid: it takes private steps for ever, to itself. -/
theorem toy_valid_spin : toy.valid .spin := by
  refine gfp_coind (x := (· = Toy.spin)) ?_ _ rfl
  rintro _ rfl
  exact .inr ⟨⟨.spin, .inl ⟨rfl, rfl⟩⟩, nofun, fun _ h => h.2,
    fun _ h => h.elim (fun ⟨h, _⟩ => nomatch h) (fun ⟨h, _⟩ => nomatch h)⟩

/-- The terminal is valid. -/
theorem toy_valid_done : toy.valid .done :=
  gfp_coind (x := (· = Toy.done)) (fun _ hu => .inl hu) _ rfl

/-- `bomb` is not valid: it faults. -/
theorem toy_not_valid_bomb : ¬toy.valid .bomb := not_valid_of_fault rfl nofun

/-- `park` is not valid: it parks `bomb`. -/
theorem toy_not_valid_park : ¬toy.valid .park :=
  fun h => toy_not_valid_bomb (valid_exch h nofun (.inr ⟨rfl, rfl⟩))

/-- The valid packets of the five-packet machine are `ret`, `spin` and `done`. -/
theorem toy_valid_iff {u : Toy} : toy.valid u ↔ u = .ret ∨ u = .spin ∨ u = .done := by
  constructor
  · intro h
    cases u with
    | ret => exact .inl rfl
    | spin => exact .inr (.inl rfl)
    | park => exact (toy_not_valid_park h).elim
    | bomb => exact (toy_not_valid_bomb h).elim
    | done => exact .inr (.inr rfl)
  · rintro (rfl | rfl | rfl)
    · exact toy_returning.valid
    · exact toy_valid_spin
    · exact toy_valid_done

/-- Against the spinner, `park` is safe: after its exchange the spinner runs for ever and the
parked `bomb` is never resumed. The reachable states are `(park, spin)` and `(spin, bomb)`. -/
theorem toy_safe_park_spin : toy.Safe (.park, .spin) := by
  intro t ht
  have hreach : t = (.park, .spin) ∨ t = (.spin, .bomb) := by
    induction ht with
    | refl => exact .inl rfl
    | tail _ hst ih =>
      rcases ih with rfl | rfl
      · cases hst with
        | priv _ hp => exact nomatch hp.1
        | exch _ hx =>
          rcases hx with ⟨h, _⟩ | ⟨_, rfl⟩
          · exact nomatch h
          · exact .inr rfl
      · cases hst with
        | priv _ hp => obtain ⟨-, rfl⟩ := hp; exact .inr rfl
        | exch _ hx => rcases hx with ⟨h, _⟩ | ⟨h, _⟩ <;> exact nomatch h
  rcases hreach with rfl | rfl
  · exact fun ⟨_, hb⟩ => hb.elim nofun (· ⟨.bomb, .inr (.inr ⟨rfl, rfl⟩)⟩)
  · exact fun ⟨_, hb⟩ => hb.elim nofun (· ⟨.spin, .inl ⟨rfl, rfl⟩⟩)

/-- Against the returning peer, `park` is unsafe: `(park, ret) → (ret, bomb) → (bomb, ret)`, and
`bomb` faults. -/
theorem toy_not_safe_park_ret : ¬toy.Safe (.park, .ret) := fun h =>
  h (.bomb, .ret) (.tail (.single (.exch nofun (.inr ⟨rfl, rfl⟩))) (.exch nofun (.inl ⟨rfl, rfl⟩)))
    ⟨nofun, .inl rfl⟩

/-- `park` passes the spinner as a test. -/
theorem toy_cwp_spin_park : toy.cwp (· = .spin) .park := fun _ hv _ => hv ▸ toy_safe_park_spin

/-- The remark of the note: the spinner is valid, but it is not a sufficient test. `park` passes
it and is not valid. -/
theorem toy_spin_insufficient :
    toy.valid .spin ∧ toy.cwp (· = .spin) .park ∧ ¬toy.valid .park ∧ ¬toy.Safe (.park, .ret) :=
  ⟨toy_valid_spin, toy_cwp_spin_park, toy_not_valid_park, toy_not_safe_park_ret⟩

/-- `C({spin}) ≠ W`, although `spin ∈ W`. -/
theorem toy_cwp_spin_ne_valid : toy.cwp (· = .spin) ≠ toy.valid := fun h =>
  toy_not_valid_park (h ▸ toy_cwp_spin_park)

/-- With the spinner as the only test, the sufficiency hypothesis of Theorem 1 fails. -/
theorem toy_not_anchored_spin : ¬Anchored toy.cwp (· = .spin) toy.valid := fun h =>
  toy_not_valid_park (h.sufficient _ toy_cwp_spin_park)

end Continuation
end NoStepIndex
