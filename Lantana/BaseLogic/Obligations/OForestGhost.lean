/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.BaseLogic.Obligations.Forest
public import Lantana.BaseLogic.Obligations.OSat

/-! # The ghost state of the obligation forest

The ghost state of the forest (`OForestGS_gen`): three ghost maps, of the children of every
parent, of the status of every thread and of the bill of every thread. Their predicates are the
children of a parent, the running and the terminated status of a thread and the bill of a
thread, with their authoritative forms and their updates. See `docs/model.md`, §2. -/

@[expose] public noncomputable section

namespace Lantana.Model

open Iris Iris.BI Iris.ProofMode Iris.Std LawfulPartialMap NoStepIndex
open Ordinals Ordinal

/-! ## Ghost state -/

/-- The status of a thread in the status ghost map. -/
inductive ThreadStatus where
  /-- The thread runs. -/
  | running
  /-- The thread has terminated. -/
  | done
  deriving DecidableEq

/-- Finite maps from parents (the children ghost map). -/
abbrev ParentMap (V : Type _) := Std.ExtTreeMap Parent V compare

/-- The ghost state of the forest that a world provides: the children, status and bill maps. -/
class OForestGpreS_gen (G : GSig) where
  /-- The camera of the children map. -/
  [kidsG : GhostMapG_gen G Parent OblIds ParentMap]
  /-- The camera of the status map. -/
  [statusG : GhostMapG_gen G ThreadId ThreadStatus ThreadMap]
  /-- The camera of the bill map. -/
  [billG : GhostMapG_gen G ThreadId OblIds ThreadMap]

attribute [reducible, instance] OForestGpreS_gen.kidsG OForestGpreS_gen.statusG
  OForestGpreS_gen.billG

/-- The ghost state of the forest: the names of its three ghost maps. -/
class OForestGS_gen (G : GSig) extends toOForestGpreS : OForestGpreS_gen G where
  /-- The ghost name of the children map. -/
  kidsName : GName
  /-- The ghost name of the status map. -/
  statusName : GName
  /-- The ghost name of the bill map. -/
  billName : GName

/-! ## Ghost predicates -/

namespace OForest

variable {PROP : Type _} {G : GSig} [GhostG PROP G] [OForestGS_gen G]

/-- The children of `p` are `K` (exclusive). -/
def kids (p : Parent) (K : OblIds) : PROP :=
  OForestGS_gen.kidsName (G := G) ↪◯MAP[p] K

/-- The authoritative children map. -/
def kidsAuth (M : ParentMap OblIds) : PROP :=
  OForestGS_gen.kidsName (G := G) ↪●MAP M

/-- A fraction `q` of the running status of thread `i`. -/
def exec (i : ThreadId) (q : Qp) : PROP :=
  OForestGS_gen.statusName (G := G) ↪◯MAP[i]{DFrac.own q} ThreadStatus.running

/-- Thread `i` has terminated (persistent). -/
def done (i : ThreadId) : PROP :=
  OForestGS_gen.statusName (G := G) ↪◯MAP[i]{DFrac.discard} ThreadStatus.done

/-- The authoritative status map. -/
def statusAuth (T : ThreadMap ThreadStatus) : PROP :=
  OForestGS_gen.statusName (G := G) ↪●MAP T

/-- The bill of thread `i` is `B`, an upper bound of its children (exclusive). -/
def bill (i : ThreadId) (B : OblIds) : PROP :=
  OForestGS_gen.billName (G := G) ↪◯MAP[i] B

/-- The authoritative bill map. -/
def billAuth (C : ThreadMap OblIds) : PROP :=
  OForestGS_gen.billName (G := G) ↪●MAP C

/-- The bill of a parent: the bill of a thread, nothing for an obligation. -/
@[reducible] def parBill : Parent → OblIds → PROP
  | .thread i, B => bill i B
  | .obl _, _ => iprop(emp)

/-! ### Instances -/




instance exec_fractional (i : ThreadId) : Fractional (exec (PROP := PROP) i) where
  fractional p q := by
    unfold exec
    exact (ghost_map_elem_fractional _ i ThreadStatus.running).fractional p q

instance exec_asFractional (i : ThreadId) (q : Qp) {ioΦ ioq : InOut} :
    AsFractional (exec (PROP := PROP) i q) ioΦ (exec i) ioq q where
  as_fractional := .rfl
  as_fractional_fractional := exec_fractional i

instance done_persistent (i : ThreadId) : Persistent (done (PROP := PROP) i) := by
  unfold done; infer_instance






/-! ### Children -/

theorem kids_excl (p : Parent) (K₁ K₂ : OblIds) :
    kids p K₁ ∗ kids p K₂ ⊢@{PROP} False := by
  unfold kids
  iintro ⟨H₁, H₂⟩
  icases ghost_map_elem_ne _ p p _ K₁ K₂ $$ H₁ H₂ with %h
  exact (h rfl).elim

theorem kidsAuth_lookup (M : ParentMap OblIds) (p : Parent) (K : OblIds) :
    kidsAuth M ∗ kids p K ⊢@{PROP} ⌜get? M p = some K⌝ := by
  unfold kidsAuth kids
  iintro ⟨Ha, H⟩
  iapply ghost_map_lookup $$ Ha H

theorem kidsAuth_insert {M : ParentMap OblIds} {p : Parent} (hp : get? M p = none) (K : OblIds) :
    kidsAuth M ⊢@{PROP} |==> (kidsAuth (insert M p K) ∗ kids p K) := by
  unfold kidsAuth kids
  iintro Ha
  iapply ghost_map_insert p K hp $$ Ha

theorem kidsAuth_update (M : ParentMap OblIds) (p : Parent) (K K' : OblIds) :
    kidsAuth M ∗ kids p K ⊢@{PROP} |==> (kidsAuth (insert M p K') ∗ kids p K') := by
  unfold kidsAuth kids
  iintro ⟨Ha, H⟩
  iapply ghost_map_update K' $$ Ha H

theorem kidsAuth_delete (M : ParentMap OblIds) (p : Parent) (K : OblIds) :
    kidsAuth M ∗ kids p K ⊢@{PROP} |==> kidsAuth (delete M p) := by
  unfold kidsAuth kids
  iintro ⟨Ha, H⟩
  iapply ghost_map_delete p K $$ Ha H

/-! ### Thread statuses -/

theorem exec_frac_valid (i : ThreadId) (q : Qp) : exec i q ⊢@{PROP} ⌜q ≤ 1⌝ := by
  unfold exec
  iintro H
  icases ghost_map_elem_valid _ _ _ _ $$ H with %h
  ipureintro
  exact DFrac.valid_own.mp h

theorem exec_half (i : ThreadId) :
    exec i 1 ⊣⊢@{PROP} exec i (Qp.half 1) ∗ exec i (Qp.half 1) := by
  have h := (exec_fractional (PROP := PROP) i).fractional (Qp.half 1) (Qp.half 1)
  rw [Qp.half_add_half] at h
  exact h

theorem exec_done_false (i : ThreadId) (q : Qp) :
    exec i q ∗ done i ⊢@{PROP} False := by
  unfold exec done
  iintro ⟨H₁, H₂⟩
  icases ghost_map_elem_agree _ _ _ _ _ _ $$ [$H₁ $H₂] with %h
  cases h

theorem statusAuth_lookup_exec (T : ThreadMap ThreadStatus) (i : ThreadId) (q : Qp) :
    statusAuth T ∗ exec i q ⊢@{PROP} ⌜get? T i = some .running⌝ := by
  unfold statusAuth exec
  iintro ⟨Ha, H⟩
  iapply ghost_map_lookup $$ Ha H

theorem statusAuth_lookup_done (T : ThreadMap ThreadStatus) (i : ThreadId) :
    statusAuth T ∗ done i ⊢@{PROP} ⌜get? T i = some .done⌝ := by
  unfold statusAuth done
  iintro ⟨Ha, H⟩
  iapply ghost_map_lookup $$ Ha H

theorem statusAuth_insert {T : ThreadMap ThreadStatus} {i : ThreadId} (hi : get? T i = none) :
    statusAuth T ⊢@{PROP} |==> (statusAuth (insert T i .running) ∗ exec i 1) := by
  unfold statusAuth exec
  iintro Ha
  iapply ghost_map_insert i ThreadStatus.running hi $$ Ha

theorem exec_to_done (T : ThreadMap ThreadStatus) (i : ThreadId) :
    statusAuth T ∗ exec i 1 ⊢@{PROP} |==> (statusAuth (insert T i .done) ∗ done i) := by
  unfold statusAuth exec done
  iintro ⟨Ha, H⟩
  imod ghost_map_update ThreadStatus.done $$ Ha H with ⟨Ha, H⟩
  imod ghost_map_elem_persist $$ H with H
  imodintro
  iframe

/-! ### Bills -/

theorem bill_excl (i : ThreadId) (B₁ B₂ : OblIds) :
    bill i B₁ ∗ bill i B₂ ⊢@{PROP} False := by
  unfold bill
  iintro ⟨H₁, H₂⟩
  icases ghost_map_elem_ne _ i i _ B₁ B₂ $$ H₁ H₂ with %h
  exact (h rfl).elim

theorem billAuth_lookup (C : ThreadMap OblIds) (i : ThreadId) (B : OblIds) :
    billAuth C ∗ bill i B ⊢@{PROP} ⌜get? C i = some B⌝ := by
  unfold billAuth bill
  iintro ⟨Ha, H⟩
  iapply ghost_map_lookup $$ Ha H

theorem billAuth_insert {C : ThreadMap OblIds} {i : ThreadId} (hi : get? C i = none) (B : OblIds) :
    billAuth C ⊢@{PROP} |==> (billAuth (insert C i B) ∗ bill i B) := by
  unfold billAuth bill
  iintro Ha
  iapply ghost_map_insert i B hi $$ Ha

theorem billAuth_update (C : ThreadMap OblIds) (i : ThreadId) (B B' : OblIds) :
    billAuth C ∗ bill i B ⊢@{PROP} |==> (billAuth (insert C i B') ∗ bill i B') := by
  unfold billAuth bill
  iintro ⟨Ha, H⟩
  iapply ghost_map_update B' $$ Ha H

end OForest

end Lantana.Model
