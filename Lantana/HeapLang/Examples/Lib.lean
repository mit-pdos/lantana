/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.ProofMode
public import Lantana.HeapLang.TemporalLaws
public import Lantana.HeapLang.Ranks
public import Lantana.Trace
public import Lantana.HeapLang.Examples.Cameras

/-! # Lemmas shared by the examples

* `bigSepS_pair`: a big separating conjunction over two obligations.
* `pointsTo_halves`: a points-to is two halves.
* `ghostMapElem_halves`: a ghost map element is two halves.
* `threadExpr_terminate_finally`: a thread that has returned the value `v` discharges a
  `finallyI` on its own obligation with its final expression `exits v @ i`, and terminates with
  its running handle.

The cameras of the examples, the allocation of HeapLang's ghost state (`heapState_init`) and the
pieces of the initial threads (`init_threads`) are in `Lantana/HeapLang/Examples/Cameras.lean`.
-/

@[expose] public noncomputable section

namespace Lantana.HeapLang.Examples

open Iris Iris.BI Iris.ProofMode NoStepIndex Lantana Lantana.HeapLang Lantana.Language

/-! ## Sets of two obligations -/

/-- A big separating conjunction over a set of two obligations. -/
theorem bigSepS_pair {PROP : Type _} [BI PROP] {Φ : OblId → PROP} {a b : OblId} (h : a ≠ b) :
    ([∗set] y ∈ ({a, b} : OblIds), Φ y) ⊣⊢ Φ a ∗ Φ b := by
  rw [show ({a, b} : OblIds) = ({b} : OblIds).insert a from rfl,
    Iris.Std.insert_eq_singleton_union_extTreeSet]
  refine (BigSepS.bigSepS_union fun x ⟨ha, hb⟩ => h ?_).trans
    (sep_congr BigSepS.bigSepS_singleton BigSepS.bigSepS_singleton)
  rw [Iris.Std.LawfulSet.mem_singleton] at ha hb
  exact ha.symm.trans hb

/-! ## Halves of a points-to -/

section PointsTo
variable {GF : WorldSig} [HeapStateGS GF.G]

/-- A points-to is two halves. -/
theorem pointsTo_halves (l : Loc) (v : Option Val) :
    l ↦ v ⊣⊢@{IProp GF} l ↦{.own (1 : Qp).half} v ∗ l ↦{.own (1 : Qp).half} v := by
  have h := (inferInstance : Fractional (PROP := IProp GF) (l ↦{.own ·} v)).fractional
    (1 : Qp).half (1 : Qp).half
  rw [Qp.half_add_half] at h
  exact h

end PointsTo

/-! ## Halves of a ghost map element -/

section GhostMap
variable {GF : WorldSig} {K V : Type _} {H : Type _ → Type _}
  [Iris.Std.LawfulFiniteMap H K] [GhostMapG GF.G K V H]

/-- A ghost map element is two halves. -/
theorem ghostMapElem_halves (γ : GName) (k : K) (v : V) :
    (γ ↪◯MAP[k] v) ⊣⊢@{IProp GF} (γ ↪◯MAP[k]{.own (1 : Qp).half} v) ∗
      (γ ↪◯MAP[k]{.own (1 : Qp).half} v) := by
  have h := (inferInstance : Fractional (PROP := IProp GF) (γ ↪◯MAP[k]{.own ·} v)).fractional
    (1 : Qp).half (1 : Qp).half
  rw [Qp.half_add_half] at h
  exact h

end GhostMap

/-! ## Terminating on a `finallyI` -/

section Terminate
variable {GF : WorldSig} {Idx : Type} [InvGS GF] [ModelGS Idx GF.G] [HeapGS GF.I GF.G]
  [FairChoices Idx]

/-- Discharging a `finallyI` on the thread's final value: the thread then has no children and
terminates with its running handle. -/
theorem threadExpr_terminate_finally (i : ThreadId) (E : CoPset) (v : Val) (k : OblId)
    (N : Namespace) (hN : ↑N ⊆ E) :
    threadExpr (PROP := IProp GF) i [] (.val v) ⊢ thActive i -∗ thKids i {k} -∗ oblKids k ∅ -∗
      finallyI (Expr := Exp) (State := State) N k 1 (threadExpr i [] (.val v)) -∗
      |={E}=>m threadExpr i [] (.val v) ∗ Th.done i := by
  iintro HT Ha HG Hk HF
  imod finallyI_discharge (.thread i) {k} hN (Iris.Std.LawfulSet.mem_singleton.mpr rfl)
    $$ HG Hk HF HT with ⟨HT, HG, -⟩
  imod Th.terminate E i $$ Ha [HG] with #Hd
  · iapply Par.kids_congr _ $$ HG
    intro z
    simp only [Std.ExtTreeSet.mem_erase, Iris.Std.LawfulSet.mem_singleton,
      Std.ExtTreeSet.not_mem_empty]
    grind
  imodintro
  iframe HT
  iexact Hd

end Terminate

end Lantana.HeapLang.Examples
