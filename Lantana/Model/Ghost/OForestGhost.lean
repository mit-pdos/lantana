/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Model.Ghost.Cells

/-! # The ghost state of the obligation forest

The ghost state of the forest, in the cells of the model (`Lantana/Model/Ghost/Cells.lean`): the
map of the children of every parent (`ModelIn.kids`), of the status of every thread
(`ModelIn.status`) and of the bill of every thread (`ModelIn.bill`). Their predicates are the
children of a parent, the running and the terminated status of a thread and the bill of a
thread, with their authoritative forms and their updates. They have the rank zero. See
`docs/model.md`, §2.

## Main statements
`OForest.kidsAuth_lookup`, `OForest.kidsAuth_insert`, `OForest.kidsAuth_update`,
`OForest.statusAuth_insert`, `OForest.exec_to_done`, `OForest.billAuth_update` -/

@[expose] public noncomputable section

namespace Lantana.Model

open Iris Iris.BI Iris.ProofMode Iris.Std LawfulPartialMap NoStepIndex

/-! ## Ghost predicates -/

namespace OForest

variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)] {Idx : Type}
  [ModelIn Idx B]

/-- The children of `p` are `K` (exclusive). -/
def kids (p : Parent) (K : OblIds) : iProp B GF :=
  ghostMapElemAt ModelIn.kids (.own 1) p K

instance kids_hasRank (p : Parent) (K : OblIds) : HasRank (kids p K : iProp B GF) Rank.zero := by
  unfold kids; infer_instance

/-- The authoritative map of children. -/
def kidsAuth (M : ParentMap OblIds) : iProp B GF :=
  ghostMapAuthAt ModelIn.kids (.own 1) M

instance kidsAuth_hasRank (M : ParentMap OblIds) :
    HasRank (kidsAuth M : iProp B GF) Rank.zero := by
  unfold kidsAuth; infer_instance

/-- A fraction `q` of the running status of thread `i`. -/
def exec (i : ThreadId) (q : Qp) : iProp B GF :=
  ghostMapElemAt ModelIn.status (.own q) i ThreadStatus.running

instance exec_hasRank (i : ThreadId) (q : Qp) : HasRank (exec i q : iProp B GF) Rank.zero := by
  unfold exec; infer_instance

/-- Thread `i` has terminated (persistent). -/
def done (i : ThreadId) : iProp B GF :=
  ghostMapElemAt ModelIn.status .discard i ThreadStatus.done

instance done_hasRank (i : ThreadId) : HasRank (done i : iProp B GF) Rank.zero := by
  unfold done; infer_instance

/-- The authoritative map of statuses. -/
def statusAuth (T : ThreadMap ThreadStatus) : iProp B GF :=
  ghostMapAuthAt ModelIn.status (.own 1) T

instance statusAuth_hasRank (T : ThreadMap ThreadStatus) :
    HasRank (statusAuth T : iProp B GF) Rank.zero := by
  unfold statusAuth; infer_instance

/-- The bill of thread `i` is `D`, an upper bound of its children (exclusive). -/
def bill (i : ThreadId) (D : OblIds) : iProp B GF :=
  ghostMapElemAt ModelIn.bill (.own 1) i D

instance bill_hasRank (i : ThreadId) (D : OblIds) : HasRank (bill i D : iProp B GF) Rank.zero := by
  unfold bill; infer_instance

/-- The authoritative map of bills. -/
def billAuth (C : ThreadMap OblIds) : iProp B GF :=
  ghostMapAuthAt ModelIn.bill (.own 1) C

instance billAuth_hasRank (C : ThreadMap OblIds) :
    HasRank (billAuth C : iProp B GF) Rank.zero := by
  unfold billAuth; infer_instance

/-- The bill of a parent: the bill of a thread, nothing for an obligation. -/
@[reducible] def parBill : Parent → OblIds → iProp B GF
  | .thread i, D => bill i D
  | .obl _, _ => iprop(emp)

instance parBill_hasRank (p : Parent) (D : OblIds) :
    HasRank (parBill p D : iProp B GF) Rank.zero := by
  cases p <;> unfold parBill <;> infer_instance

/-! ### Instances -/

instance exec_fractional (i : ThreadId) : Fractional (exec i : Qp → iProp B GF) where
  fractional p q := by
    unfold exec
    exact (ghostMapElemAt_fractional _ i ThreadStatus.running).fractional p q

instance exec_asFractional (i : ThreadId) (q : Qp) {ioΦ ioq : InOut} :
    AsFractional (exec i q : iProp B GF) ioΦ (exec i) ioq q where
  as_fractional := .rfl
  as_fractional_fractional := exec_fractional i

instance done_persistent (i : ThreadId) : Persistent (done i : iProp B GF) := by
  unfold done; infer_instance

/-! ### Children -/

/-- The children of a parent are exclusive. -/
theorem kids_excl (p : Parent) (K₁ K₂ : OblIds) :
    kids p K₁ ∗ kids p K₂ ⊢@{iProp B GF} False := by
  unfold kids
  iintro H
  icases ghostMapElemAt_ne $$ H with %h
  exact (h rfl).elim

/-- The authoritative map of children holds the children of `p`. -/
theorem kidsAuth_lookup (M : ParentMap OblIds) (p : Parent) (K : OblIds) :
    kidsAuth M ∗ kids p K ⊢@{iProp B GF} ⌜get? M p = some K⌝ := by
  unfold kidsAuth kids
  exact ghostMapAt_lookup

/-- A parent with no entry gets one. -/
theorem kidsAuth_insert {M : ParentMap OblIds} {p : Parent} (hp : get? M p = none) (K : OblIds) :
    kidsAuth M ⊢@{iProp B GF} |==> (kidsAuth (insert M p K) ∗ kids p K) := by
  unfold kidsAuth kids
  exact ghostMapAt_insert p K hp

/-- The children of `p` change. -/
theorem kidsAuth_update (M : ParentMap OblIds) (p : Parent) (K K' : OblIds) :
    kidsAuth M ∗ kids p K ⊢@{iProp B GF} |==> (kidsAuth (insert M p K') ∗ kids p K') := by
  unfold kidsAuth kids
  exact ghostMapAt_update K'

/-- The entry of `p` leaves the map of children. -/
theorem kidsAuth_delete (M : ParentMap OblIds) (p : Parent) (K : OblIds) :
    kidsAuth M ∗ kids p K ⊢@{iProp B GF} |==> kidsAuth (delete M p) := by
  unfold kidsAuth kids
  exact ghostMapAt_delete

/-! ### Thread statuses -/

/-- A fraction of the running status is at most the whole. -/
theorem exec_frac_valid (i : ThreadId) (q : Qp) : exec i q ⊢@{iProp B GF} ⌜q ≤ 1⌝ := by
  unfold exec
  iintro H
  icases ghostMapElemAt_valid $$ H with %h
  ipureintro
  exact DFrac.valid_own.mp h

/-- The running status is two halves. -/
theorem exec_half (i : ThreadId) :
    exec i 1 ⊣⊢@{iProp B GF} exec i (Qp.half 1) ∗ exec i (Qp.half 1) := by
  have h := (exec_fractional (B := B) (GF := GF) i).fractional (Qp.half 1) (Qp.half 1)
  rw [Qp.half_add_half] at h
  exact h

/-- A thread does not both run and have terminated. -/
theorem exec_done_false (i : ThreadId) (q : Qp) :
    exec i q ∗ done i ⊢@{iProp B GF} False := by
  unfold exec done
  iintro H
  icases ghostMapElemAt_agree $$ H with %h
  cases h

/-- The authoritative map of statuses has a running thread running. -/
theorem statusAuth_lookup_exec (T : ThreadMap ThreadStatus) (i : ThreadId) (q : Qp) :
    statusAuth T ∗ exec i q ⊢@{iProp B GF} ⌜get? T i = some .running⌝ := by
  unfold statusAuth exec
  exact ghostMapAt_lookup

/-- The authoritative map of statuses has a terminated thread terminated. -/
theorem statusAuth_lookup_done (T : ThreadMap ThreadStatus) (i : ThreadId) :
    statusAuth T ∗ done i ⊢@{iProp B GF} ⌜get? T i = some .done⌝ := by
  unfold statusAuth done
  exact ghostMapAt_lookup

/-- A new thread runs. -/
theorem statusAuth_insert {T : ThreadMap ThreadStatus} {i : ThreadId} (hi : get? T i = none) :
    statusAuth T ⊢@{iProp B GF} |==> (statusAuth (insert T i .running) ∗ exec i 1) := by
  unfold statusAuth exec
  exact ghostMapAt_insert i ThreadStatus.running hi

/-- A running thread terminates, with the whole of its running status. -/
theorem exec_to_done (T : ThreadMap ThreadStatus) (i : ThreadId) :
    statusAuth T ∗ exec i 1 ⊢@{iProp B GF} |==> (statusAuth (insert T i .done) ∗ done i) := by
  unfold statusAuth exec done
  iintro H
  imod ghostMapAt_update ThreadStatus.done $$ H with ⟨Ha, H⟩
  imod ghostMapElemAt_persist $$ H with H
  imodintro
  iframe

/-! ### Bills -/

/-- The bill of a thread is exclusive. -/
theorem bill_excl (i : ThreadId) (D₁ D₂ : OblIds) :
    bill i D₁ ∗ bill i D₂ ⊢@{iProp B GF} False := by
  unfold bill
  iintro H
  icases ghostMapElemAt_ne $$ H with %h
  exact (h rfl).elim

/-- The authoritative map of bills holds the bill of `i`. -/
theorem billAuth_lookup (C : ThreadMap OblIds) (i : ThreadId) (D : OblIds) :
    billAuth C ∗ bill i D ⊢@{iProp B GF} ⌜get? C i = some D⌝ := by
  unfold billAuth bill
  exact ghostMapAt_lookup

/-- A thread with no bill gets one. -/
theorem billAuth_insert {C : ThreadMap OblIds} {i : ThreadId} (hi : get? C i = none) (D : OblIds) :
    billAuth C ⊢@{iProp B GF} |==> (billAuth (insert C i D) ∗ bill i D) := by
  unfold billAuth bill
  exact ghostMapAt_insert i D hi

/-- The bill of `i` changes. -/
theorem billAuth_update (C : ThreadMap OblIds) (i : ThreadId) (D D' : OblIds) :
    billAuth C ∗ bill i D ⊢@{iProp B GF} |==> (billAuth (insert C i D') ∗ bill i D') := by
  unfold billAuth bill
  exact ghostMapAt_update D'

end OForest

end Lantana.Model
