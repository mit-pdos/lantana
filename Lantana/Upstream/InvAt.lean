/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Init
public import NoStepIndex.Model.Inv.Invariants

/-! # Invariants at a label, at any decoder

The package states the rules of `invAt` (`NoStepIndex/Model/Inv/Invariants.lean`) at the decoder
`dec D` of an interpretation `D` of the labels of each rank. Every decoder is one (`dec_eta`), so
that the rules hold at any decoder `d`, with what `d` reads at the label as the content: the
opening, and the two allocations. Under the package's binders and names and in its namespace.

## Main statements
`dec_eta`, `invAt_acc_label`, `invAt_alloc_label`, `invAt_alloc_self_label` -/

@[expose] public noncomputable section

namespace NoStepIndex
open Iris Iris.BI

universe u v

variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)] {U : Type (max u v) → Type (max u v)}

/-- A decoder is the decoder of its reading of the labels of each rank. -/
theorem dec_eta (d : Label I B GF U → IProp I B GF) : dec (fun r x => d ⟨r, x⟩) = d :=
  funext fun _ => rfl

variable [InvIn GF U] {d : Label I B GF U → IProp I B GF} {β : Bound I} {E : NSet Name}

/-- `invAt_acc` at any decoder: the invariant at the label `c`, opened from a mask that contains
`N`, gives what the decoder reads at `c`. -/
theorem invAt_acc_label {N : NSet Name} (c : Label I B GF U) [RankIn c.1 β] (hNE : N ⊆ E) :
    invAt N c.1 c.2 ⊢ fupd β d E (E \ N) iprop(d c ∗ (d c -∗ fupd β d (E \ N) E emp)) := by
  have h := invAt_acc (D := fun r x => d ⟨r, x⟩) (β := β) c.2 hNE
  rwa [dec_eta] at h

/-- `invAt_alloc_self` at any decoder. -/
theorem invAt_alloc_self_label (c : Label I B GF U) [RankIn c.1 β] (N : NSet Name)
    [InfiniteNames N] : (invAt N c.1 c.2 -∗ d c) ⊢ fupd β d E E (invAt N c.1 c.2) := by
  have h := invAt_alloc_self (D := fun r x => d ⟨r, x⟩) (β := β) (E := E) c.2 N
  rwa [dec_eta] at h

/-- `invAt_alloc` at any decoder. -/
theorem invAt_alloc_label (c : Label I B GF U) [RankIn c.1 β] (N : NSet Name) [InfiniteNames N] :
    d c ⊢ fupd β d E E (invAt N c.1 c.2) := by
  have h := invAt_alloc (D := fun r x => d ⟨r, x⟩) (β := β) (E := E) c.2 N
  rwa [dec_eta] at h

end NoStepIndex
