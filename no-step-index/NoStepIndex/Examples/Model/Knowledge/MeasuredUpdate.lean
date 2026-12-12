import NoStepIndex.Model.Tower.Invariants
import NoStepIndex.Model.Knowledge.Tower
import NoStepIndex.Model.Regimes.Measure

/-! # A stored view shift with a measure

A test of the model alone: no program is mentioned, and no module imported here mentions one.
It shows the closing that the model has, a *measure*: a claim of what is known whose proof
*runs* a stored claim of the same knowledge that it finds in an invariant of the rank where the
claims are stored, because that claim is below it in a well-founded order
(`docs/consistent-knowledge.md`, §1.7 and §2.1; the measured validity is `Lattice.measured`,
`NoStepIndex/Model/Regimes/Measure.lean`). The companion example with no measure, where such a
claim can be stored and taken out but not run by a proof of a claim, is
`NoStepIndex/Examples/Model/Knowledge/StoredUpdate.lean`.

**Setting.** Ranks `I`, a rank `r` and `b = Rank.succ r`.

* *Ghost state.* The base algebra `Tokens` has a token at every index `k`: `pending`, exclusive,
  or `finished`, duplicable. Finishing a pending token is a frame-preserving update
  (`pend_finish`). `done n` owns the finished tokens up to `n`; it is persistent.
* *Labels.* The application labels are the slots `⟨n⟩ : SlotLabel`, at every rank. The slot `n`
  of rank `r` is the invariant `slotInv r n`, in a namespace of its own (`slotNames n`).
* *Claims.* The indices `n : Nat`, ordered by `<`.
* *The decoder at a knowledge `G`* (`slotDec G`): the slot `n` holds either the claim `n` of `G`,
  floored at the successor of the rank of the label so that the decoder is stratified at every
  knowledge, or its result `done n`. A slot is a one-shot memo: a stored update, or what running
  it gave.
* *The judgment* (`update r G n`): the masked update over the cut at `b`, at the decoder of `G`, with
  the mask of the slots below `n` (`slotMask r n`), that yields `done n`. It opens invariants of
  rank `r`, and world satisfaction at the decoder of `G` is both given to it and given back, so it
  is of mixed variance in `G` (`NoStepIndex/Examples/Model/Labels/WorldUpdate.lean`).
* *The validity* (`valid r`) is the measured validity of the judgment: the claim `n` is valid at
  `G` if its update holds whenever the claims of `G` below `n` entail their updates. The
  *stored updates* (`stored r`) are what is known for it (`known`).
* *The resources of the claim `n`* (`pre r n`): its pending token and, from `1` on, the slot
  `n - 1`. The tokens below `n` are reached only through the claim stored in that slot.

| Statement | Here |
|---|---|
| open the slot `n`, run what it holds, at a knowledge whose claim `n` runs | `run_slot_of` |
| the update of the claim `n`, at a knowledge whose claims below `n` run | `pre_update` |
| **1.** the claims are known for the measured validity | `pre_stored` |
| the closing in the logic: a known claim entails its judgment | `known_measured_le` |
| **2.** a stored update runs | `stored_run` |
| a client opens a slot and runs the stored update that it holds | `run_slot` |
| the client, from the pending tokens up to `n` | `client` |
| the client, closed, at `I = Nat` and `r = 0` | `client_nat` |
| no stored update entails `False` | `not_stored_entails_false` |
| the measured validity preserves fitting | `fits_measured` |
| **3.** the stored updates fit at `b` | `fits_stored` |
| the slot `n`, of rank `r`, holds the stored update `n` itself | `slotDec_stored`, `alloc_slot` |

1. *A claim whose proof runs a stored claim below it* (`pre_stored`). By `known_intro` the update
   of the claim `n` is proved at every global knowledge `G`, and the measured validity adds the
   hypothesis that the claims of `G` below `n` entail their updates (`measured_intro`). The proof
   of the claim `n + 1` opens the slot `n` and finds there the claim `n` of `G`, the knowledge
   that it is proved against (or the result of an earlier run). It runs it by the hypothesis,
   closes the slot with the result, and finishes its own token (`pre_update`, `run_slot_of`). The
   recursion is real: the claim `n` runs the claim `n - 1` stored in the slot `n - 1`, which runs
   the claim `n - 2`, down to `0`, and the tokens below `n` are finished by those runs.
2. *The closing* (`stored_run`). Along a well-founded order a knowledge that is consistent for
   the measured validity entails the judgment (`Lattice.le_of_le_measured`), and what is known is
   consistent (`known_elim`); so a stored update entails its update at the stored updates
   themselves (`known_measured_le`). A client outside the proofs of claims, in the world whose
   decoder is the one of the stored updates, opens a slot and runs the stored update that it
   holds (`run_slot`: `run_slot_of` with the closing in place of the hypothesis). `client`
   allocates the slots in turn, each holding the stored update proved from the slot below it,
   opens the last one and runs it: from the pending tokens up to `n` it ends with the finished
   tokens up to `n`. `client_nat` is the closed statement. Its resources are valid, so by the
   adequacy of masked updates no stored update entails `False` (`not_stored_entails_false`).
3. *Storage at the rank it speaks of* (`fits_stored`). The judgment fits at `b` at every
   knowledge (`fits_fupd`: an update over the cut at `b`, at a stratified decoder, with masks
   below `b`), the measured validity preserves fitting (`fits_measured`), and so the stored
   updates fit at `b` (`fits_known`). The floor of the decoder is then the identity at rank `r`:
   the slot `n`, an invariant of rank `r`, holds the stored update `n` itself (`slotDec_stored`),
   an update that opens the invariants of rank `r`.

**What the measure buys.** With the judgment itself as the validity, the same proof of the claim
`n + 1` is not available. In the model a proof of a claim is parametric in the global knowledge
`G`, and a claim of `G` unfolds only where `G` is what is known (`known_elim`), which is not the
knowledge that the proof is at. Finding `G n` in the slot, the proof could keep it and put it
back; it could not run it. The measured validity supplies the hypothesis that the claims below
run, and induction on the order discharges it at what is known (`known_measured_le`). This is
order theory, and it belongs to the model.

**What is not shown, and what the model does not give without a step.** A stored update whose
proof runs a stored update of the same rank and of no smaller measure, and first of all the
update that runs itself. The measured hypothesis covers only the claims strictly below, and an
update has no step of a program to guard the use of a claim of the knowledge being proved: such
a proof is circular, with nothing between the assumption and its use, as the paradoxes of
invariants opened without a later are. The program logic admits it after a step of the program
(`NoStepIndex/ProgramLogic/Knowledge/Claims.lean`). The measure constrains which claims a claim runs, not
which invariants it opens: the masks are nested (`slotMask_subset_diff`) only because the claim
`n + 1` runs the claim `n` while the slot `n` is open.

## Notes

* *One namespace per slot.* The claim `n + 1` runs the claim `n` with the slot `n` open, so the
  namespaces of the slots are pairwise disjoint, and each is infinite for allocation. The local
  names of the slot `n` are those whose binary expansion ends in a zero followed by `n` ones
  (`slotNames`): the dependencies have no pairing function on `Nat`.
* *The decoder is an `abbrev`* on a structure of labels, so that the proof mode sees the
  disjunction of the body of a slot. As in `NoStepIndex/Examples/ProgramLogic/Knowledge/StoredTask.lean`, the
  floor in the decoder makes it stratified at every knowledge, and running the content of a slot
  takes the claim out of the floor (`floor_elim`): a proof of a claim needs nothing of the
  knowledge but the hypothesis of the measure.
* *The candidates for the library* are in the first section: the measured validity in the logic
  (`measured_intro`, `known_measured_le`) and its fitting (`fits_measured`). -/

noncomputable section

namespace NoStepIndex

/-! ## Candidates for the library: the measured validity in the logic

These belong to a logic form of `NoStepIndex/Model/Regimes/Measure.lean`, beside
`NoStepIndex/Model/Regimes/BIMonotone.lean` (`measured_intro`, `known_measured_le`), and to
`NoStepIndex/Model/Knowledge/Tower.lean` (`fits_measured`). -/

section Measured
open Iris Iris.BI

variable {PROP : Type _} [BI PROP] {C : Type _} {lt : C → C → Prop}
  {T : (C → PROP) → C → PROP} {G : C → PROP} {c : C}

/-- **Introduction of the measured validity.** A proposition entails the measured validity of a
claim if it entails its judgment whenever the claims of the knowledge below it entail theirs. -/
theorem measured_intro {P : PROP} (h : (∀ c', lt c' c → G c' ⊢ T G c') → P ⊢ T G c) :
    P ⊢ Lattice.measured lt T G c :=
  Lattice.le_guard (M := PROP) h

/-- **The closing of the measured validity, in the logic.** Along a well-founded order, a claim
that is known for the measured validity entails its judgment at what is known
(`Lattice.le_of_le_measured` at the consistency of what is known, `known_elim`; equivalently
`Lattice.knownAt_measured_le` at the cut `⊤`). -/
theorem known_measured_le (hwf : WellFounded lt) (c : C) :
    known (Lattice.measured lt T) c ⊢ T (known (Lattice.measured lt T)) c :=
  Lattice.le_of_le_measured (M := PROP) hwf (T := T) (y := known (Lattice.measured lt T))
    (fun c => known_elim c) c

end Measured

section MeasuredFits
open Iris Iris.BI

universe u v
variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {U : Type (max u v) → Type (max u v)}
  {C : Type _} {lt : C → C → Prop} {b : I}

/-- **The measured validity preserves fitting** where the judgment does: the hypothesis on the
claims below is a fact of the meta-logic (`fits_guard`). -/
theorem fits_measured {T : (C → IProp I B U) → C → IProp I B U}
    (hT : ∀ G, FitsAll b G → FitsAll b (T G)) (G : C → IProp I B U) (hG : FitsAll b G) :
    FitsAll b (Lattice.measured lt T G) := fun c =>
  fits_guard fun _ => hT G hG c

end MeasuredFits

namespace MeasuredUpdate
open Iris Iris.BI Iris.ProofMode ORA Pred

/-! ## The ghost state: pending and finished tokens -/

/-- One token: the unit `empty`, an exclusive `pending` token, a duplicable `finished` token,
and an explicit invalid element absorbing every other product. -/
inductive Token where
  /-- The unit: no token. -/
  | empty
  /-- The exclusive pending token. -/
  | pending
  /-- The duplicable finished token. -/
  | finished
  /-- The invalid element. -/
  | invalid
  deriving DecidableEq

namespace Token

/-- Composition: `empty` is the unit, `finished • finished = finished`, and every other product
is invalid. -/
def op : Token → Token → Token
  | empty, x => x
  | x, empty => x
  | finished, finished => finished
  | _, _ => invalid

/-- Validity: everything but `invalid`. -/
def Valid (x : Token) : Prop := x ≠ invalid

/-- The (total) core: `finished` and `invalid` are their own cores; the core of the other
elements is the unit. -/
def core : Token → Token
  | finished => finished
  | invalid => invalid
  | _ => empty

end Token

/-- `Token` is a discrete OFE. -/
instance : COFE Token := COFE.ofDiscrete _

/-- `Token` is discrete. -/
instance : OFE.Discrete Token := ⟨fun h => h⟩

/-- `Token` is a discrete resource algebra. -/
instance Token.instCMRA : CMRA Token :=
  CMRA.ofDiscreteTotal Token.core Token.op Token.Valid
    (by intro x y z; cases x <;> cases y <;> cases z <;> rfl)
    (by intro x y; cases x <;> cases y <;> rfl)
    (by intro x; cases x <;> rfl)
    (by intro x; cases x <;> rfl)
    (by intro x y h; cases x <;> cases y <;> first | exact h | exact absurd rfl h | nofun)
    (by
      intro x y
      cases x
      · exact ⟨Token.core y, by cases y <;> rfl⟩
      · exact ⟨Token.core (Token.op .pending y), rfl⟩
      · cases y
        · exact ⟨.empty, rfl⟩
        · exact ⟨.invalid, rfl⟩
        · exact ⟨.empty, rfl⟩
        · exact ⟨.invalid, rfl⟩
      · exact ⟨.invalid, by cases y <;> rfl⟩)

/-- `Token` is a unital resource algebra, with unit `empty`. -/
instance Token.instUCMRA : UCMRA Token := UORA.ofUCMRAData {
  unit := .empty
  unit_valid := nofun
  unit_left_id := rfl
  pcore_unit := rfl }

/-- The base algebra: a token at every index (a discrete unital resource algebra by the
instances of the discrete-function algebra). -/
abbrev Tokens : Type := Nat → Token

/-- The token `t` at the index `k`, and no token elsewhere. -/
def single (k : Nat) (t : Token) : Tokens := fun j => if j = k then t else .empty

/-- The finished tokens at the indices up to `n`. -/
def finUpto (n : Nat) : Tokens := fun j => if j ≤ n then .finished else .empty

/-- The pending tokens at the indices up to `n`. -/
def pendUpto (n : Nat) : Tokens := fun j => if j ≤ n then .pending else .empty

/-- Composition of tokens is pointwise. -/
theorem op_apply (f g : Tokens) (j : Nat) : (f • g) j = Token.op (f j) (g j) := rfl

/-- The finished tokens up to `0` are the finished token `0`. -/
theorem finUpto_zero : finUpto 0 = single 0 .finished := funext fun j => by
  by_cases h : j = 0 <;> simp [finUpto, single, h]

/-- The pending tokens up to `0` are the pending token `0`. -/
theorem pendUpto_zero : pendUpto 0 = single 0 .pending := funext fun j => by
  by_cases h : j = 0 <;> simp [pendUpto, single, h]

/-- The finished tokens up to `n + 1` split off the finished token `n + 1`. -/
theorem finUpto_succ (n : Nat) : finUpto (n + 1) = finUpto n • single (n + 1) .finished :=
  funext fun j => by
    rw [op_apply]
    simp only [finUpto, single]
    rcases Nat.lt_trichotomy j (n + 1) with h | h | h
    · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_right (by omega)]; rfl
    · rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left h]; rfl
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; rfl

/-- The pending tokens up to `n + 1` split off the pending token `n + 1`. -/
theorem pendUpto_succ (n : Nat) : pendUpto (n + 1) = pendUpto n • single (n + 1) .pending :=
  funext fun j => by
    rw [op_apply]
    simp only [pendUpto, single]
    rcases Nat.lt_trichotomy j (n + 1) with h | h | h
    · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_right (by omega)]; rfl
    · rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left h]; rfl
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; rfl

/-- The pending tokens up to `n` are valid: the resources of the client exist. -/
theorem pendUpto_valid (n : Nat) : ✓ pendUpto n := fun j => by
  by_cases h : j ≤ n <;> simp [pendUpto, h] <;> nofun

/-- **Finishing a pending token** is a frame-preserving update: the only frame compatible with a
pending token is empty at its index. -/
theorem single_update (k : Nat) : single k .pending ~~> single k .finished := by
  refine Update.total.mpr fun n z hz j => ?_
  have hzj : Token.Valid (Token.op (single k .pending j) (z j)) := hz j
  show Token.Valid (Token.op (single k .finished j) (z j))
  by_cases h : j = k
  · subst h
    simp only [single, ite_true] at hzj ⊢
    cases e : z j <;> simp [e, Token.op, Token.Valid] at hzj ⊢
  · simp only [single, h, ite_false] at hzj ⊢
    exact hzj

/-- The finished tokens are their own core. -/
theorem core_finUpto (n : Nat) : core (finUpto n) = finUpto n := funext fun j => by
  simp only [core, pcore, Option.getD_some]
  by_cases h : j ≤ n <;> simp [finUpto, h] <;> rfl

/-- The finished tokens are persistent. -/
instance finUpto_coreId (n : Nat) : CoreId (finUpto n) :=
  ⟨by rw [ORA.pcore_eq_core, core_finUpto]⟩

/-! ## Names: one infinite namespace for each slot -/

/-- The local names of the slot `n`: the names whose binary expansion ends in a zero followed by
`n` ones. -/
def slotNames : Nat → Nat → Prop
  | 0, i => i % 2 = 0
  | n + 1, i => i % 2 = 1 ∧ slotNames n (i / 2)

/-- The namespaces of two slots are disjoint. -/
theorem slotNames_inj : ∀ {n m i : Nat}, slotNames n i → slotNames m i → n = m
  | 0, 0, _, _, _ => rfl
  | 0, _ + 1, i, h, h' => absurd h'.1 (by have : i % 2 = 0 := h; omega)
  | _ + 1, 0, i, h, h' => absurd h.1 (by have : i % 2 = 0 := h'; omega)
  | _ + 1, _ + 1, _, h, h' => congrArg (· + 1) (slotNames_inj h.2 h'.2)

/-- The `m`-th local name of the slot `n`. -/
def slotName : Nat → Nat → Nat
  | 0, m => 2 * m
  | n + 1, m => 2 * slotName n m + 1

/-- The `m`-th local name of the slot `n` is a local name of the slot `n`. -/
theorem slotNames_slotName : ∀ n m, slotNames n (slotName n m)
  | 0, m => show 2 * m % 2 = 0 by omega
  | n + 1, m => ⟨show (2 * slotName n m + 1) % 2 = 1 by omega,
      show slotNames n ((2 * slotName n m + 1) / 2) by
        rw [show (2 * slotName n m + 1) / 2 = slotName n m by omega]
        exact slotNames_slotName n m⟩

/-- The `m`-th local name of a slot is at least `m`. -/
theorem le_slotName : ∀ n m, m ≤ slotName n m
  | 0, m => show m ≤ 2 * m by omega
  | n + 1, m => show m ≤ 2 * slotName n m + 1 by have := le_slotName n m; omega

/-- Every finite list of local names is bounded. -/
theorem exists_bound (l : List Nat) : ∃ M, ∀ i ∈ l, i < M := by
  induction l with
  | nil => exact ⟨0, fun _ h => nomatch h⟩
  | cons i l ih =>
    obtain ⟨M, hM⟩ := ih
    refine ⟨max (i + 1) M, fun i' hi' => ?_⟩
    rcases List.mem_cons.mp hi' with rfl | hi'
    · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_left _ _)
    · exact Nat.lt_of_lt_of_le (hM i' hi') (Nat.le_max_right _ _)

/-- The namespace of each slot is infinite: allocation finds a fresh name in it. -/
theorem slotNames_infinite (n : Nat) : NSet.Infinite (slotNames n) := fun l => by
  obtain ⟨M, hM⟩ := exists_bound l
  exact ⟨slotName n M,
    fun hm => Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (le_slotName n M) (hM _ hm)),
    slotNames_slotName n M⟩

section Masks
variable {I : Type}

/-- The mask of the claim `n`: the names of rank `r` of the slots below `n`. -/
def slotMask (r : I) (n : Nat) : NSet (IName I) := nspace r fun i => ∃ j, j < n ∧ slotNames j i

/-- The slot `n` is in the mask of the claim `n + 1`. -/
theorem nspace_subset_slotMask (r : I) (n : Nat) :
    NSet.Subset (nspace r (slotNames n)) (slotMask r (n + 1)) :=
  fun _ hk => ⟨hk.1, n, Nat.lt_succ_self n, hk.2⟩

/-- The mask of the claim `n` is in the mask of the claim `n + 1` with the slot `n` removed. -/
theorem slotMask_subset_diff (r : I) (n : Nat) :
    NSet.Subset (slotMask r n) (NSet.diff (slotMask r (n + 1)) (nspace r (slotNames n))) :=
  fun _ ⟨hr, j, hj, hi⟩ => ⟨⟨hr, j, Nat.lt_succ_of_lt hj, hi⟩,
    fun hk => Nat.lt_irrefl n (slotNames_inj hi hk.2 ▸ hj)⟩

/-- The masks are below the successor of `r`. -/
theorem slotMask_subset_cut [Rank I] (r : I) (n : Nat) :
    NSet.Subset (slotMask r n) (cut (Rank.succ r)) :=
  nspace_subset_cut (Rank.lt_succ r)

end Masks

/-! ## The setting: slots holding claims of a knowledge -/

/-- The application labels: the slot `n`. -/
structure SlotLabel where
  /-- The index of the slot. -/
  idx : Nat

/-- The application labels of every rank: the slots, whatever the native carrier. -/
abbrev SlotU : Type → Type := fun _ => SlotLabel

/-- The propositions of the example: the tower at the rank type `I`, over the tokens, with the
labels `SlotLabel` at every rank. -/
abbrev MProp (I : Type) [Rank I] : Type := IProp I Tokens SlotU

section Setting
variable {I : Type} [Rank I]

/-- The pending token `k`. -/
def pend (k : Nat) : MProp I := ownM (World.base (single k .pending))

/-- The finished token `k`. -/
def fin (k : Nat) : MProp I := ownM (World.base (single k .finished))

/-- The result of the claim `n`: the finished tokens up to `n`. -/
def done (n : Nat) : MProp I := ownM (World.base (finUpto n))

/-- The pending tokens up to `n`: the resources of the client. -/
def pendAll (n : Nat) : MProp I := ownM (World.base (pendUpto n))

/-- The result of a claim is persistent: finished tokens are duplicable. -/
instance done_persistent (n : Nat) : Persistent (done (I := I) n) := ownM_persistent _

/-- A pending token is finished by a basic update. -/
theorem pend_finish (k : Nat) : pend (I := I) k ⊢ |==> fin k :=
  bupd_ownM_update (World.base_update (single_update k))

/-- The finished token `0` is the result of the claim `0`. -/
theorem done_zero : fin (I := I) 0 ⊢ done 0 := by
  unfold done fin; rw [finUpto_zero]

/-- The result of the claim `n` and the finished token `n + 1` are the result of the claim
`n + 1`. -/
theorem done_succ (n : Nat) : done (I := I) n ∗ fin (n + 1) ⊢ done (n + 1) := by
  unfold done fin; rw [finUpto_succ, ← World.base_op]; exact (ownM_op _ _).2

/-- The pending tokens up to `0` are the pending token `0`. -/
theorem pendAll_zero : pendAll (I := I) 0 ⊢ pend 0 := by
  unfold pendAll pend; rw [pendUpto_zero]

/-- The pending tokens up to `n + 1` split off the pending token `n + 1`. -/
theorem pendAll_succ (n : Nat) : pendAll (I := I) (n + 1) ⊢ pendAll n ∗ pend (n + 1) := by
  unfold pendAll pend; rw [pendUpto_succ, ← World.base_op]; exact (ownM_op _ _).1

/-- The result of a claim fits at every rank: it owns only base resources. -/
theorem fits_done (s : I) (n : Nat) : Fits s (done (I := I) n) :=
  fits_ownM (livesBelow_base _ _)

/-- The decoder at the knowledge `G`: the slot `n` holds either the claim `n` of `G`, floored at
the successor of the rank of the label (so the decoder is stratified at every knowledge; at the
stored updates and rank `r` the floor is the identity, `slotDec_stored`), or its result. (An
`abbrev`, so that the proof mode sees the disjunction.) -/
abbrev slotDec (G : Nat → MProp I) : (r : I) → SlotU (Carrier Tokens SlotU r) → MProp I :=
  fun r u => iprop(floor (Rank.succ r) (G u.idx) ∨ done u.idx)

/-- The decoder is stratified at every knowledge. -/
instance slotDec_stratified (G : Nat → MProp I) : Stratified (slotDec G) :=
  ⟨fun _ _ => fits_floor.or (fits_done _ _)⟩

/-- The slot `n`: the invariant of the application label `⟨n⟩` of rank `r`, in the namespace of
the slot `n`. -/
abbrev slotInv (r : I) (n : Nat) : MProp I :=
  invU (B := Tokens) (U := SlotU) (slotNames n) r (⟨n⟩ : SlotLabel)

/-- **The judgment** of the claim `n` at the knowledge `G`: a masked update over the cut at the
successor of `r`, at the decoder of `G`, with the mask of the slots below `n`, that yields the
finished tokens up to `n`. -/
def update (r : I) (G : Nat → MProp I) (n : Nat) : MProp I :=
  fupd (cut (Rank.succ r)) (dec (slotDec G)) (slotMask r n) (slotMask r n) (done n)

/-- **The validity**: the measured validity of the judgment, along `<` on the indices
(`Lattice.measured`). -/
abbrev valid (r : I) : (Nat → MProp I) → Nat → MProp I := Lattice.measured (· < ·) (update r)

/-- **The stored updates**: what is known for the measured validity. -/
def stored (r : I) : Nat → MProp I := known (valid r)

/-! ## 1. A claim whose proof runs a stored claim below it -/

/-- **Open the slot `n` and run what it holds**, at a knowledge `G` whose claim `n` runs. If the
slot holds the claim, the claim is run and the slot is closed with its result; if it holds the
result, the result is kept. The mask of the claim `n + 1` contains the slot `n`, and with that
slot removed it contains the mask of the claim `n`. -/
theorem run_slot_of {r : I} {G : Nat → MProp I} {n : Nat} (hrun : G n ⊢ update r G n) :
    slotInv r n ⊢ fupd (cut (Rank.succ r)) (dec (slotDec G)) (slotMask r (n + 1))
      (slotMask r (n + 1)) (done n) := by
  iintro #Hs
  imod invU_acc (U := SlotU) (D := slotDec G) (⟨n⟩ : SlotLabel)
    (nspace_subset_cut (Rank.lt_succ r)) (nspace_subset_slotMask r n) $$ Hs with ⟨Hb, Hclose⟩
  icases Hb with (HG | #Hd)
  · ihave HT := (floor_elim.trans hrun) $$ HG
    unfold update
    imod (fupd_mask_mono (slotMask_subset_diff r n)) $$ HT with #Hd
    imod Hclose $$ [] with _
    · iright
      iexact Hd
    iexact Hd
  · imod Hclose $$ [] with _
    · iright
      iexact Hd
    iexact Hd

/-- The resources of the claim `n`: its pending token and, from `1` on, the slot below it. -/
def pre (r : I) : Nat → MProp I
  | 0 => pend 0
  | n + 1 => iprop(pend (n + 1) ∗ slotInv r n)

/-- **The update of the claim `n`, at any knowledge whose claims below `n` run.** The claim `0`
finishes its token. The claim `n + 1` opens the slot `n`, finds there the claim `n` of the
knowledge, runs it (`run_slot_of`, with the hypothesis on the claims below), and finishes its
own token. -/
theorem pre_update {r : I} {G : Nat → MProp I} (n : Nat)
    (hbelow : ∀ m, m < n → G m ⊢ update r G m) : pre r n ⊢ update r G n := by
  cases n with
  | zero =>
    unfold pre update
    iintro Hp
    imod pend_finish 0 $$ Hp with Hf
    imodintro
    iapply done_zero
    iexact Hf
  | succ n =>
    unfold pre
    iintro ⟨Hp, #Hs⟩
    ihave Hrun := run_slot_of (hbelow n (Nat.lt_succ_self n)) $$ Hs
    unfold update
    imod Hrun with #Hd
    imod pend_finish (n + 1) $$ Hp with Hf
    imodintro
    iapply done_succ
    isplitl []
    · iexact Hd
    · iexact Hf

/-- **The claims are known for the measured validity.** The proof is parametric in the global
knowledge `G` (`known_intro`), and the measured validity gives it the hypothesis that the claims
of `G` below `n` run (`measured_intro`): the claim `n + 1` runs the claim `n` of `G` that it
finds in the slot `n`. -/
theorem pre_stored (r : I) (n : Nat) : pre r n ⊢ stored r n :=
  known_intro fun _ _ => measured_intro fun hbelow => pre_update n hbelow

/-! ## 3. The stored updates are stored at the rank they speak of -/

/-- The judgment fits at the successor of `r`, at every knowledge: an update over the cut there,
at a stratified decoder, with masks below it and a result that fits (`fits_fupd`). -/
theorem fits_update (r : I) (G : Nat → MProp I) : FitsAll (Rank.succ r) (update r G) := fun n =>
  fits_fupd (slotMask_subset_cut r n) (slotMask_subset_cut r n) (fits_done _ n)

/-- **The stored updates fit at the successor of `r`** (`fits_known`, `fits_measured`). -/
theorem fits_stored (r : I) : FitsAll (Rank.succ r) (stored r) :=
  fits_known (fits_measured fun G _ => fits_update r G)

/-- **A stored update is the meaning of an application label of rank `r`.** At the stored
updates the floor of the decoder is the identity at rank `r`: the slot `n` of rank `r` holds the
stored update `n` itself, or its result. -/
theorem slotDec_stored (r : I) (n : Nat) :
    slotDec (stored r) r (⟨n⟩ : SlotLabel) = iprop(stored r n ∨ done n) := by
  show iprop(floor (Rank.succ r) (stored r n) ∨ done n) = _
  rw [floor_of_fits (fits_stored r n)]

/-! ## 2. The closing: outside the proofs of claims, a stored update runs -/

/-- **The closing.** A stored update entails its judgment at the stored updates themselves:
induction on the indices (`known_measured_le`). -/
theorem stored_run (r : I) (n : Nat) : stored r n ⊢ update r (stored r) n :=
  known_measured_le (lt := (· < ·)) Nat.lt_wfRel.wf n

/-- **A client opens the slot `n` and runs what it holds**, in the world whose decoder is the one
of the stored updates. -/
theorem run_slot (r : I) (n : Nat) :
    slotInv r n ⊢ fupd (cut (Rank.succ r)) (dec (slotDec (stored r))) (slotMask r (n + 1))
      (slotMask r (n + 1)) (done n) :=
  run_slot_of (stored_run r n)

/-- **Store a stored update in a slot**: the allocation of the slot `n` of rank `r` from the
stored update `n` (`slotDec_stored`), at any mask. -/
theorem alloc_slot (r : I) (n : Nat) {E : NSet (IName I)} :
    stored r n ⊢ fupd (cut (Rank.succ r)) (dec (slotDec (stored r))) E E (slotInv r n) := by
  refine Entails.trans ?_ (invU_alloc (U := SlotU) (D := slotDec (stored r)) (E := E)
    (⟨n⟩ : SlotLabel) (slotNames_infinite n) (nspace_subset_cut (Rank.lt_succ r)))
  rw [slotDec_stored]
  exact or_intro_l

/-- From the pending tokens up to `n`, the stored update `n`: the slots below `n` are allocated
in turn, each holding the stored update proved from the slot below it (`pre_stored`). -/
theorem pendAll_stored (r : I) (n : Nat) {E : NSet (IName I)} :
    pendAll n ⊢ fupd (cut (Rank.succ r)) (dec (slotDec (stored r))) E E (stored r n) := by
  induction n with
  | zero => exact (pendAll_zero.trans (pre_stored r 0)).trans fupd_intro
  | succ n ih =>
    have hpre : iprop(pend (n + 1) ∗ slotInv r n) ⊢ stored r (n + 1) := pre_stored r (n + 1)
    iintro H
    icases pendAll_succ n $$ H with ⟨H, Hp⟩
    imod ih $$ H with Hk
    imod alloc_slot r n $$ Hk with #Hs
    imodintro
    iapply hpre
    isplitl [Hp]
    · iexact Hp
    · iexact Hs

/-- **The client**, at any rank `r`: from the pending tokens up to `n`, allocate the slots up to
`n`, each holding the stored update of its index, then open the slot `n` and run the stored
update that it holds. The result is the finished tokens up to `n`. -/
theorem client (r : I) (n : Nat) :
    pendAll n ⊢ fupd (cut (Rank.succ r)) (dec (slotDec (stored r))) (cut (Rank.succ r))
      (cut (Rank.succ r)) (done n) := by
  iintro H
  imod pendAll_stored r n $$ H with Hk
  imod alloc_slot r n $$ Hk with #Hs
  iapply fupd_mask_mono (slotMask_subset_cut r (n + 1))
  iapply run_slot r n
  iexact Hs

end Setting

/-! ## The closed instance -/

/-- **The client, closed**: at the ranks `Nat` and `r = 0`, from the pending tokens up to `n`,
over the cut at `1` and at the decoder of the stored updates of rank `0`, the finished tokens up
to `n`. -/
theorem client_nat (n : Nat) :
    pendAll n ⊢ fupd (cut 1) (dec (slotDec (stored (0 : Nat)))) (cut 1) (cut 1) (done n) :=
  client 0 n

/-- **The stored updates are not vacuous**: no stored update entails `False`. From a valid
resource, the pending tokens, a masked update gives the stored update `n` (`pendAll_stored`);
so if it entailed `False`, the adequacy of masked updates (`fupd_soundness`) would prove
`False`. -/
theorem not_stored_entails_false (n : Nat) : ¬(stored (0 : Nat) n ⊢ False) := fun h =>
  fupd_soundness (S := cut 1) (d := dec (slotDec (stored (0 : Nat)))) (pendUpto_valid n)
    ((pendAll_stored 0 n).trans (fupd_mono h))

end MeasuredUpdate
end NoStepIndex

end
