/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ProgramLogic.TemporalRegistry
public import Lantana.ProgramLogic.Ranks.HistoryInterp

/-! # The ranks of the registry

In the tower, the authoritative registry `regAuth`, its snapshots `regLb` and `regIdx` and its
base `regBase` have the least rank. -/

@[expose] public noncomputable section

namespace Lantana

open Iris NoStepIndex

variable {Expr State Event : Type} {GF : WorldSig} [RegGS_gen Expr State Event GF.I GF.G]

instance regAuth_hasRank (l : List (Nat × RegEntry GF.I (EventCfg Expr State Event))) :
    HasRank (regAuth (PROP := IProp GF) l) Rank.zero := by
  unfold regAuth; infer_instance

instance regLb_hasRank (l : List (Nat × RegEntry GF.I (EventCfg Expr State Event))) :
    HasRank (regLb (PROP := IProp GF) l) Rank.zero := by
  unfold regLb; infer_instance

instance regIdx_hasRank (j p : Nat) (e : RegEntry GF.I (EventCfg Expr State Event)) :
    HasRank (regIdx (PROP := IProp GF) j p e) Rank.zero := by
  unfold regIdx; infer_instance

instance regBase_hasRank (q : Qp) (m : Nat) :
    HasRank (regBase (PROP := IProp GF) (Expr := Expr) (State := State) (Event := Event) q m)
      Rank.zero := by
  unfold regBase; infer_instance

end Lantana
