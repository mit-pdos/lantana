/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NoStepIndex.Model.Order.Lattice
public import Lantana.IProp
public import Lantana.Model.Ghost.ModelHistory
public import Lantana.Model.Ghost.OSat
public import Lantana.Model.Ghost.OWit
public import Lantana.Model.Ghost.OForest
public import Lantana.Model.Ghost.OFair

/-! # The model interpretation and the model update

The interpretation `modelInterp` of the model, and the model update `mupdBase β d n P` under the
bound `β` at the decoder `d`: the least fixed point of rounds against the model, each of which may
change the obligations and the witnesses and add fairness witnesses, the witnesses being the
environment's choice. Every masked update of a round is `fupd β d ∅ ∅`. The two rounds of a
physical step are the progress round `mprog`, which moves the fairness witnesses, and the
physical round `mphys`, which ends with a change of the crash map `mcrash`. See `docs/model.md`,
§5.

## Main statements
`modelInterp`, `mupdBase`, `mprog`, `mphys` -/

@[expose] public noncomputable section

namespace Lantana.Model

open Iris Iris.BI Iris.ProofMode Iris.Std LawfulPartialMap NoStepIndex
open Ordinals (Ordinal)
open Fairness.FairnessAssumption (CounterMove)

variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)] {Idx : Type}
  [ModelIn Idx B]

/-! ## The model interpretation -/

/-- The model interpretation: the history of `m + 1` events ending at `(n, Ω)`, the obligations
`Ω`, the forest at the view `tc`, `crashed`, the witnesses `W` with their invariant, and the
fairness witnesses `FW`. -/
def modelInterp (h : List MEvent) (m : Nat) (Ω : Obligations) (W : Witnesses)
    (FW : FairWitMap (Idx × FairWitness)) (n tc : Nat) (crashed : ThreadId → Prop) : iProp B GF :=
  iprop(modelHistoryInterp h m n Ω ∗ osat Ω ∗ oforest Ω tc crashed ∗ owit ModelIn.wit W ∗
    ofair FW ∗ ⌜OWitInvFair Ω W⌝)

instance modelInterp_hasRank (h : List MEvent) (m : Nat) (Ω : Obligations) (W : Witnesses)
    (FW : FairWitMap (Idx × FairWitness)) (n tc : Nat) (crashed : ThreadId → Prop) :
    HasRank (modelInterp h m Ω W FW n tc crashed : iProp B GF) Rank.zero := by
  unfold modelInterp; infer_instance

/-! ## The model update -/

variable {U : Type 3 → Type 3} [InvIn GF U]

/-- The body of the model update at position `n`: `P` now, or one round and then `M P`; a round
may add the fairness witnesses `new`, at fresh ids. -/
def mupdPre (β : Bound Ordinal.{2}) (d : Label Ordinal.{2} B GF U → iProp B GF) (n : Nat)
    (M : iProp B GF → iProp B GF) (P : iProp B GF) : iProp B GF :=
  iprop(fupd β d ∅ ∅ P ∨
    ∀ (h : List MEvent) (m : Nat) (Ω₁ : Obligations) (W₁ : Witnesses)
      (FW₁ : FairWitMap (Idx × FairWitness)) (tc : Nat) (crashed : ThreadId → Prop),
      modelInterp h m Ω₁ W₁ FW₁ n tc crashed -∗ fupd β d ∅ ∅ iprop(
        ∃ (Ω₂ : Obligations) (new : FairWitMap Idx),
        ⌜Obligations.StayOrStep Ω₁ Ω₂ ∧ ∀ k, (get? new k).isSome → get? FW₁ k = none⌝ ∗
        ∀ (W₂ : Witnesses) (FW₂ : FairWitMap (Idx × FairWitness)),
          ⌜W₁.StayOrStep W₂ ∧ OWitInvFair Ω₂ W₂ ∧ FairWitnesses.Extends new FW₁ FW₂⌝ -∗
          fupd β d ∅ ∅ iprop(modelInterp (h ++ [(n, Ω₂)]) (m + 1) Ω₂ W₂ FW₂ n tc crashed ∗
            M P)))

/-- The model update at position `n` under the bound `β` at the decoder `d`: finitely many
rounds against the model, then `P`. -/
def mupdBase (β : Bound Ordinal.{2}) (d : Label Ordinal.{2} B GF U → iProp B GF) (n : Nat)
    (P : iProp B GF) : iProp B GF :=
  Lattice.lfp (mupdPre β d n) P

/-! ## The rounds of a physical step -/

/-- The progress round of the scheduled thread `i`, at the moves `mv` of the assumptions: every
obligation of `i` and every assigned witness progress strictly, and every fairness witness
moves by `mv`, the witnesses being the environment's choice. -/
def mprog (β : Bound Ordinal.{2}) (d : Label Ordinal.{2} B GF U → iProp B GF) (n tc : Nat)
    (crashed : ThreadId → Prop) (mv : Idx → CounterMove) (i : ThreadId) (P : iProp B GF) :
    iProp B GF :=
  iprop(∀ (h : List MEvent) (m : Nat) (Ω₁ : Obligations) (W₁ : Witnesses)
    (FW₁ : FairWitMap (Idx × FairWitness)),
    modelInterp h m Ω₁ W₁ FW₁ n tc crashed -∗ fupd β d ∅ ∅ iprop(
      ∃ Ω₂, ⌜Obligations.CondProgress (Obligation.CondOwner i) Ω₁ Ω₂⌝ ∗
      ∀ W₂ FW₂, ⌜Witnesses.CondProgress Witness.CondAssigned W₁ W₂ ∧
        OWitInvFair Ω₂ W₂ ∧ FairWitnesses.Move mv FW₁ FW₂⌝ -∗
        fupd β d ∅ ∅ iprop(modelInterp (h ++ [(n, Ω₂)]) (m + 1) Ω₂ W₂ FW₂ n tc crashed ∗ P)))

/-- The last stage of the physical round: the crash map changes from `crashed₁` to `crashed₂`,
the rest of the model does not. -/
def mcrash (β : Bound Ordinal.{2}) (d : Label Ordinal.{2} B GF U → iProp B GF) (n tc : Nat)
    (crashed₁ crashed₂ : ThreadId → Prop) (P : iProp B GF) : iProp B GF :=
  iprop(∀ (h : List MEvent) (m : Nat) (Ω : Obligations) (W : Witnesses)
    (FW : FairWitMap (Idx × FairWitness)),
    modelInterp h m Ω W FW n tc crashed₁ -∗
      fupd β d ∅ ∅ iprop(modelInterp h m Ω W FW n tc crashed₂ ∗ P))

/-- The physical round, in three stages: the position and the thread count change; a model
update at `n₂`; the crash map changes (`mcrash`). -/
def mphys (β : Bound Ordinal.{2}) (d : Label Ordinal.{2} B GF U → iProp B GF)
    (n₁ n₂ tc₁ tc₂ : Nat) (crashed₁ crashed₂ : ThreadId → Prop) (P : iProp B GF) : iProp B GF :=
  iprop(∀ (h : List MEvent) (m : Nat) (Ω : Obligations) (W : Witnesses)
    (FW : FairWitMap (Idx × FairWitness)),
    modelInterp h m Ω W FW n₁ tc₁ crashed₁ -∗ fupd β d ∅ ∅ iprop(
      modelInterp (h ++ [(n₂, Ω)]) (m + 1) Ω W FW n₂ tc₂ crashed₁ ∗
      mupdBase β d n₂ (mcrash β d n₂ tc₂ crashed₁ crashed₂ P)))

end Lantana.Model
