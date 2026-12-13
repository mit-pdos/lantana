/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ToyMach.Resources
public import Lantana.ProgramLogic.Ranks
public import Lantana.Trace.Ranks.Guarantee

/-! # The ranks of ToyMach's ghost state

In the tower, the mirrors of the state, the records of the bills and of the halted harts, the
hart's fuel (`hartFair`), the ledger and the certificate of an era own ghost state in the base:
they have the least rank.  `guar_hartHalted` is the guarantee of a record of a halted hart at
that rank. -/

@[expose] public noncomputable section

namespace Lantana.ToyMach

open Iris Iris.BI Iris.ProofMode NoStepIndex

open scoped Lantana.Measure

open Iris.ProgramLogic (toVal Language PrimStep)

open Iris.ProgramLogic.PrimStep (primStep)

section Mirrors

variable {GF : WorldSig} [ToyGS_gen GF.G]

instance outSnap_hasRank (γs : EraNames) (bs : List Nat) :
    HasRank (outSnap (PROP := IProp GF) γs bs) Rank.zero := by
  unfold outSnap
  infer_instance

instance outShare_hasRank (γs : EraNames) (q : Qp) (bs : List Nat) :
    HasRank (outShare (PROP := IProp GF) γs q bs) Rank.zero := by
  unfold outShare
  infer_instance

instance outVar_hasRank (γs : EraNames) (bs : List Nat) :
    HasRank (outVar (PROP := IProp GF) γs bs) Rank.zero := by
  unfold outVar
  infer_instance

instance eraOver_hasRank (g : Nat) : HasRank (eraOver (PROP := IProp GF) g) Rank.zero := by
  unfold eraOver
  infer_instance

instance powerVar_hasRank (g : Nat) (p : Bool) :
    HasRank (powerVar (PROP := IProp GF) g p) Rank.zero := by
  unfold powerVar
  infer_instance

instance genAuth_hasRank (g : Nat) : HasRank (genAuth (PROP := IProp GF) g) Rank.zero := by
  unfold genAuth
  infer_instance

instance eventsVar_hasRank (es : List Event) :
    HasRank (eventsVar (PROP := IProp GF) es) Rank.zero := by
  unfold eventsVar
  infer_instance

instance erasAuth_hasRank (l : List EraNames) :
    HasRank (erasAuth (PROP := IProp GF) l) Rank.zero := by
  unfold erasAuth
  infer_instance

instance eraName_hasRank (g : Nat) (γs : EraNames) :
    HasRank (eraName (PROP := IProp GF) g γs) Rank.zero := by
  unfold eraName
  infer_instance

instance storesSnap_hasRank (γs : EraNames) (l : List Nat) :
    HasRank (storesSnap (PROP := IProp GF) γs l) Rank.zero := by
  unfold storesSnap
  infer_instance

instance resvVar_hasRank (γs : EraNames) (r : Option HartId) :
    HasRank (resvVar (PROP := IProp GF) γs r) Rank.zero := by
  unfold resvVar
  infer_instance

instance queueVar_hasRank (γs : EraNames) (q : List Nat) :
    HasRank (queueVar (PROP := IProp GF) γs q) Rank.zero := by
  unfold queueVar
  infer_instance

instance eraMirror_hasRank (γs : EraNames) (μ : MState) :
    HasRank (eraMirror (PROP := IProp GF) γs μ) Rank.zero := by
  unfold eraMirror storesHalf
  infer_instance

instance curMirror_hasRank (l : List EraNames) (σ : State) (es : List Event) :
    HasRank (curMirror (PROP := IProp GF) l σ es) Rank.zero := by
  unfold curMirror
  split <;> infer_instance

instance stateMirrors_hasRank (σ : State) (es : List Event) :
    HasRank (stateMirrors (PROP := IProp GF) σ es) Rank.zero := by
  unfold stateMirrors
  infer_instance

instance storesHalf_hasRank (γs : EraNames) (l : List Nat) :
    HasRank (storesHalf (PROP := IProp GF) γs l) Rank.zero := by
  unfold storesHalf
  infer_instance

end Mirrors

section Bills

variable {GF : WorldSig} [ToyGS_gen GF.G]

instance billIs_hasRank (j : ThreadId) (B : OblIds) :
    HasRank (billIs (PROP := IProp GF) j B) Rank.zero := by
  unfold billIs
  infer_instance

instance billsAuth_hasRank (M : ThreadMap BillRecord) :
    HasRank (billsAuth (PROP := IProp GF) M) Rank.zero := by
  unfold billsAuth
  infer_instance

end Bills

section Halted

variable {GF : WorldSig} [ToyGS_gen GF.G]

instance hartHalted_hasRank (j : ThreadId) (g : Nat) (h : HartId) :
    HasRank (hartHalted (PROP := IProp GF) j g h) Rank.zero := by
  unfold hartHalted
  infer_instance

instance haltedMirror_hasRank (tp : ThreadPool Expr) :
    HasRank (haltedMirror (PROP := IProp GF) tp) Rank.zero := by
  unfold haltedMirror haltedAuth
  infer_instance

end Halted

section HartFair

variable {GF : WorldSig} [ModelGS_gen Idx GF.G]

instance hartWit_hasRank (j : ThreadId) (e : Nat) (B : OblIds) :
    HasRank (hartWit (PROP := IProp GF) j e B) Rank.zero := by
  unfold hartWit
  infer_instance

instance hartFair_hasRank (j : ThreadId) (B : OblIds) :
    HasRank (hartFair (PROP := IProp GF) j B) Rank.zero := by
  unfold hartFair
  infer_instance

end HartFair

section LedgerEntry

variable {GF : WorldSig} [ModelGS_gen Idx GF.G] [ToyGS_gen GF.G]

instance ledgerEntry_hasRank (j : ThreadId) (e : Expr) (B : OblIds) :
    HasRank (ledgerEntry (PROP := IProp GF) j e B) Rank.zero := by
  cases e <;> (unfold ledgerEntry; infer_instance)

end LedgerEntry

section Ledger

variable {GF : WorldSig} [ModelGS_gen Idx GF.G] [ToyGS_gen GF.G]

instance ledger_hasRank (tp : ThreadPool Expr) :
    HasRank (ledger (PROP := IProp GF) tp) Rank.zero := by
  unfold ledger
  infer_instance

end Ledger

section Interp

variable {GF : WorldSig} [ModelGS_gen Idx GF.G] [ToyGS_gen GF.G]

instance isEra_hasRank (g : Nat) (γs : EraNames) :
    HasRank (isEra (PROP := IProp GF) g γs) Rank.zero := by
  unfold isEra
  infer_instance

open scoped Lantana.TrProp in
/-- A record of a halted hart guarantees that the pool runs it at `halt`. -/
theorem guar_hartHalted [InvGS GF] [TemporalGS_gen Expr State Event GF.I GF.G] {j : ThreadId}
    {g : Nat} {h : HartId} :
    ⊢@{IProp GF} hartHalted j g h ⊨ₜ
      TrProp.state fun _ tp => tp[j]? = some (Expr.hart g h .halt) :=
  guarAt_hartHalted

end Interp

end Lantana.ToyMach
