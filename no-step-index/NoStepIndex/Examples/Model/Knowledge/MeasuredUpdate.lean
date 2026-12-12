import NoStepIndex.Core.Tower.Invariants
import NoStepIndex.Lib.Knowledge.Tower
import NoStepIndex.Lib.Regimes.Measure

/-! # A stored view shift with a measure

DOCSTRING TODO -/

noncomputable section

namespace NoStepIndex

/-! ## Candidates for the library: the measured validity in the logic -/

section Measured
open Iris Iris.BI

variable {PROP : Type _} [BI PROP] {C : Type _} {lt : C → C → Prop}
  {T : (C → PROP) → C → PROP} {G : C → PROP} {c : C}

/-- **Introduction of the measured validity.** A proposition entails the measured validity of a
claim if it entails its judgment whenever the claims of the knowledge below it entail theirs. -/
theorem measured_intro {P : PROP} (h : (∀ c', lt c' c → G c' ⊢ T G c') → P ⊢ T G c) :
    P ⊢ Lattice.measured lt T G c :=
  Lattice.le_guard (M := PROP) h

/-- **Elimination of the measured validity**, where the claims below entail their judgments. -/
theorem measured_elim (h : ∀ c', lt c' c → G c' ⊢ T G c') :
    Lattice.measured lt T G c ⊢ T G c :=
  Lattice.guard_le (M := PROP) h _

/-- **The closing of the measured validity, in the logic.** Along a well-founded order, what is
known for the measured validity entails the judgment itself, at the knowledge itself
(`Lattice.le_of_le_measured` at the consistency of what is known, `known_elim`). -/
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

instance : COFE Token := COFE.ofDiscrete _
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

/-- The base algebra: one token at every index. -/
abbrev Tokens : Type := Nat → Token

example : UCMRA Tokens := inferInstance

/-- The token `t` at the index `k`, and no token elsewhere. -/
def single (k : Nat) (t : Token) : Tokens := fun j => if j = k then t else .empty

/-- The finished tokens at the indices up to `n`. -/
def finUpto (n : Nat) : Tokens := fun j => if j ≤ n then .finished else .empty

/-- The pending tokens at the indices up to `n`. -/
def pendUpto (n : Nat) : Tokens := fun j => if j ≤ n then .pending else .empty

theorem op_apply (f g : Tokens) (j : Nat) : (f • g) j = Token.op (f j) (g j) := rfl

theorem finUpto_zero : finUpto 0 = single 0 .finished := funext fun j => by
  by_cases h : j = 0 <;> simp [finUpto, single, h]

theorem pendUpto_zero : pendUpto 0 = single 0 .pending := funext fun j => by
  by_cases h : j = 0 <;> simp [pendUpto, single, h]

theorem finUpto_succ (n : Nat) : finUpto (n + 1) = finUpto n • single (n + 1) .finished :=
  funext fun j => by
    rw [op_apply]
    simp only [finUpto, single]
    rcases Nat.lt_trichotomy j (n + 1) with h | h | h
    · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_right (by omega)]; rfl
    · rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left h]; rfl
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; rfl

theorem pendUpto_succ (n : Nat) : pendUpto (n + 1) = pendUpto n • single (n + 1) .pending :=
  funext fun j => by
    rw [op_apply]
    simp only [pendUpto, single]
    rcases Nat.lt_trichotomy j (n + 1) with h | h | h
    · rw [ite_eq_left (by omega), ite_eq_left (by omega), ite_eq_right (by omega)]; rfl
    · rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left h]; rfl
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]; rfl

theorem finUpto_op_self (n : Nat) : finUpto n • finUpto n = finUpto n := funext fun j => by
  rw [op_apply]
  by_cases h : j ≤ n <;> simp [finUpto, h, Token.op]

theorem pendUpto_valid (n : Nat) : ✓ pendUpto n := fun j => by
  by_cases h : j ≤ n <;> simp [pendUpto, h] <;> nofun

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

theorem core_finUpto (n : Nat) : core (finUpto n) = finUpto n := funext fun j => by
  simp only [core, pcore, Option.getD_some]
  by_cases h : j ≤ n <;> simp [finUpto, h] <;> rfl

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

theorem slotNames_slotName : ∀ n m, slotNames n (slotName n m)
  | 0, m => show 2 * m % 2 = 0 by omega
  | n + 1, m => ⟨show (2 * slotName n m + 1) % 2 = 1 by omega,
      show slotNames n ((2 * slotName n m + 1) / 2) by
        rw [show (2 * slotName n m + 1) / 2 = slotName n m by omega]
        exact slotNames_slotName n m⟩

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
  exact ⟨slotName n M, fun hm => Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (le_slotName n M) (hM _ hm)),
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

theorem done_zero : fin (I := I) 0 ⊢ done 0 := by
  unfold done fin; rw [finUpto_zero]

theorem done_succ (n : Nat) : done (I := I) n ∗ fin (n + 1) ⊢ done (n + 1) := by
  unfold done fin; rw [finUpto_succ, ← World.base_op]; exact (ownM_op _ _).2

theorem pendAll_zero : pendAll (I := I) 0 ⊢ pend 0 := by
  unfold pendAll pend; rw [pendUpto_zero]

theorem pendAll_succ (n : Nat) : pendAll (I := I) (n + 1) ⊢ pendAll n ∗ pend (n + 1) := by
  unfold pendAll pend; rw [pendUpto_succ, ← World.base_op]; exact (ownM_op _ _).1

/-- The result of a claim fits at every rank: it owns only base resources. -/
theorem fits_done (s : I) (n : Nat) : Fits s (done (I := I) n) :=
  fits_ownM (livesBelow_base _ _)

/-- The decoder at the knowledge `G`: the slot `n` holds either the claim `n` of `G`, floored at
the successor of the rank of the label (so the decoder is stratified at every knowledge; at a
knowledge that fits there the floor is the identity, `slotDec_stored`), or its result. (An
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
def upd (r : I) (G : Nat → MProp I) (n : Nat) : MProp I :=
  fupd (cut (Rank.succ r)) (dec (slotDec G)) (slotMask r n) (slotMask r n) (done n)

/-- **The validity**: the measured validity of the judgment, along `<` on the indices
(`Lattice.measured`). -/
abbrev valid (r : I) : (Nat → MProp I) → Nat → MProp I := Lattice.measured (· < ·) (upd r)

/-- **The stored updates**: what is known for the measured validity. -/
def stored (r : I) : Nat → MProp I := known (valid r)

/-! ## 1. A claim whose proof runs a stored claim below it -/

/-- **Open the slot `n` and run what it holds**, at a knowledge `G` whose claim `n` runs. If the
slot holds the claim, it is run, and the slot is closed with its result; if it holds the result,
the result is kept. The mask of the claim `n + 1` contains the slot `n`, and with that slot
removed it contains the mask of the claim `n`. -/
theorem run_slot_of {r : I} {G : Nat → MProp I} {n : Nat} (hrun : G n ⊢ upd r G n) :
    slotInv r n ⊢ fupd (cut (Rank.succ r)) (dec (slotDec G)) (slotMask r (n + 1))
      (slotMask r (n + 1)) (done n) := by
  iintro #Hs
  imod invU_acc (U := SlotU) (D := slotDec G) (⟨n⟩ : SlotLabel)
    (nspace_subset_cut (Rank.lt_succ r)) (nspace_subset_slotMask r n) $$ Hs with ⟨Hb, Hclose⟩
  icases Hb with (HG | #Hd)
  · ihave HT := (floor_elim.trans hrun) $$ HG
    unfold upd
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

/-- **The judgment of the claim `n`, at any knowledge whose claims below `n` run.** The claim `0`
finishes its token. The claim `n + 1` opens the slot `n`, finds the claim `n` of the knowledge
there, runs it (`run_slot_of`, with the hypothesis on the claims below), and finishes its own
token. -/
theorem pre_upd {r : I} {G : Nat → MProp I} (n : Nat)
    (hbelow : ∀ m, m < n → G m ⊢ upd r G m) : pre r n ⊢ upd r G n := by
  cases n with
  | zero =>
    unfold pre upd
    iintro Hp
    imod pend_finish 0 $$ Hp with Hf
    imodintro
    iapply done_zero
    iexact Hf
  | succ n =>
    unfold pre
    iintro ⟨Hp, #Hs⟩
    ihave Hrun := run_slot_of (hbelow n (Nat.lt_succ_self n)) $$ Hs
    unfold upd
    imod Hrun with #Hd
    imod pend_finish (n + 1) $$ Hp with Hf
    imodintro
    iapply done_succ
    isplitl []
    · iexact Hd
    · iexact Hf

/-- **The claims are known for the measured validity.** The proof is parametric in the global
knowledge `G` (`known_intro`), and the measured validity gives it the hypothesis that the claims
of `G` below `n` run (`measured_intro`): the claim `n + 1` runs the claim `n` that it finds in
the slot `n`. -/
theorem pre_stored (r : I) (n : Nat) : pre r n ⊢ stored r n :=
  known_intro fun _ _ => measured_intro fun hbelow => pre_upd n hbelow

/-! ## 3. The stored updates can be stored at their own rank -/

/-- The judgment fits at the successor of `r`, at every knowledge: an update over the cut there,
at a stratified decoder, with masks below it and a result that fits (`fits_fupd`). -/
theorem fits_upd (r : I) (G : Nat → MProp I) : FitsAll (Rank.succ r) (upd r G) := fun n =>
  fits_fupd (slotMask_subset_cut r n) (slotMask_subset_cut r n) (fits_done _ n)

/-- **The stored updates fit at the successor of `r`** (`fits_known`, `fits_measured`). -/
theorem fits_stored (r : I) : FitsAll (Rank.succ r) (stored r) :=
  fits_known (fits_measured fun G _ => fits_upd r G)

/-- **A stored update is the meaning of an application label of rank `r`.** At the stored
updates, the floor of the decoder is the identity at rank `r`: the slot `n` of rank `r` holds
the stored update `n` itself, or its result. -/
theorem slotDec_stored (r : I) (n : Nat) :
    slotDec (stored r) r (⟨n⟩ : SlotLabel) = iprop(stored r n ∨ done n) := by
  show iprop(floor (Rank.succ r) (stored r n) ∨ done n) = _
  rw [floor_of_fits (fits_stored r n)]

/-! ## 2. The closing: outside the proofs of claims, a stored update runs -/

/-- **The closing.** A stored update entails its judgment at the stored updates themselves:
induction on the indices (`known_measured_le`). -/
theorem stored_run (r : I) (n : Nat) : stored r n ⊢ upd r (stored r) n :=
  known_measured_le (lt := (· < ·)) Nat.lt_wfRel.wf n

/-- **A client opens the slot `n` and runs what it holds**, in the world whose decoder is the one
of the stored updates. -/
theorem run_slot (r : I) (n : Nat) :
    slotInv r n ⊢ fupd (cut (Rank.succ r)) (dec (slotDec (stored r))) (slotMask r (n + 1))
      (slotMask r (n + 1)) (done n) :=
  run_slot_of (stored_run r n)

/-- **Store a stored update in a slot**: allocation of the slot `n` from the stored update `n`
(`slotDec_stored`), with no condition on the mask. -/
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

/-- **The client**, over any rank `r`: from the pending tokens up to `n`, allocate the slots up to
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
resource, the pending tokens, a masked update gives the stored update `n`
(`pendAll_stored`); so if it entailed `False`, adequacy (`fupd_soundness`) would prove
`False`. -/
theorem not_stored_entails_false (n : Nat) : ¬(stored (0 : Nat) n ⊢ False) := fun h =>
  fupd_soundness (S := cut 1) (d := dec (slotDec (stored (0 : Nat)))) (pendUpto_valid n)
    ((pendAll_stored 0 n).trans (fupd_mono h))

end MeasuredUpdate
end NoStepIndex

end
