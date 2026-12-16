/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ToyMach.Resources
public import Lantana.Trace.Ranks.AtWorld
public import Lantana.ProgramLogic.Ranks
public import Lantana.Trace.Ranks.Guarantee

/-! # ToyMach in the tower

The toy's cameras and ghost state at a world, `ToyGpreS GF` and `ToyGS GF`, the forms at a world
of `ToyGpreS_gen` and `ToyGS_gen`; the toy's cameras are found at a closed world.  Then the ranks
of the toy's ghost state: the mirrors of the state, the records of the bills and of the halted
harts, the hart's fuel (`hartFair`) and the ledger own ghost state in the base, so they have the
least rank, and a record of a halted hart is a guarantee at that rank.
The verified system at one world is in `Lantana.ToyMach.System`. -/

@[expose] public noncomputable section

namespace Lantana.WorldSig.withLabels

universe u

instance toyGpreS {G : Ghost.GSig.{u + 1}} {U : Type (u + 1) → Type (u + 1)}
    [NoStepIndex.NativeLabel U] [h : ToyMach.ToyGpreS_gen G] :
    ToyMach.ToyGpreS_gen (withLabels G U).G := h

end Lantana.WorldSig.withLabels

namespace Lantana.ToyMach

open Iris Iris.BI Iris.ProofMode NoStepIndex

open scoped Lantana.Measure

open Iris.ProgramLogic (toVal Language PrimStep)

open Iris.ProgramLogic.PrimStep (primStep)

universe u

/-- The toy's cameras, before allocation, at a world. -/
abbrev ToyGpreS (GF : WorldSig.{u}) := ToyGpreS_gen GF.G

/-- The toy's ghost state, at a world. -/
abbrev ToyGS (GF : WorldSig.{u}) := ToyGS_gen GF.G

section Mirrors

variable {GF : WorldSig} [ToyGS GF]

instance outSnap_hasRank (γs : EraNames) (bs : List Nat) :
    HasRank (outSnap γs bs : IProp GF) Rank.zero := by
  unfold outSnap
  infer_instance

instance outShare_hasRank (γs : EraNames) (q : Qp) (bs : List Nat) :
    HasRank (outShare γs q bs : IProp GF) Rank.zero := by
  unfold outShare
  infer_instance

instance outVar_hasRank (γs : EraNames) (bs : List Nat) :
    HasRank (outVar γs bs : IProp GF) Rank.zero := by
  unfold outVar
  infer_instance

instance eraOver_hasRank (g : Nat) : HasRank (eraOver g : IProp GF) Rank.zero := by
  unfold eraOver
  infer_instance

instance powerVar_hasRank (g : Nat) (p : Bool) :
    HasRank (powerVar g p : IProp GF) Rank.zero := by
  unfold powerVar
  infer_instance

instance genAuth_hasRank (g : Nat) : HasRank (genAuth g : IProp GF) Rank.zero := by
  unfold genAuth
  infer_instance

instance eventsVar_hasRank (es : List Event) :
    HasRank (eventsVar es : IProp GF) Rank.zero := by
  unfold eventsVar
  infer_instance

instance erasAuth_hasRank (l : List EraNames) :
    HasRank (erasAuth l : IProp GF) Rank.zero := by
  unfold erasAuth
  infer_instance

instance eraName_hasRank (g : Nat) (γs : EraNames) :
    HasRank (eraName g γs : IProp GF) Rank.zero := by
  unfold eraName
  infer_instance

instance storesSnap_hasRank (γs : EraNames) (l : List Nat) :
    HasRank (storesSnap γs l : IProp GF) Rank.zero := by
  unfold storesSnap
  infer_instance

instance resvVar_hasRank (γs : EraNames) (r : Option HartId) :
    HasRank (resvVar γs r : IProp GF) Rank.zero := by
  unfold resvVar
  infer_instance

instance queueVar_hasRank (γs : EraNames) (q : List Nat) :
    HasRank (queueVar γs q : IProp GF) Rank.zero := by
  unfold queueVar
  infer_instance

instance storesHalf_hasRank (γs : EraNames) (l : List Nat) :
    HasRank (storesHalf γs l : IProp GF) Rank.zero := by
  unfold storesHalf
  infer_instance

instance eraMirror_hasRank (γs : EraNames) (μ : MState) :
    HasRank (eraMirror γs μ : IProp GF) Rank.zero := by
  unfold eraMirror
  infer_instance

instance curMirror_hasRank (l : List EraNames) (σ : State) (es : List Event) :
    HasRank (curMirror l σ es : IProp GF) Rank.zero := by
  unfold curMirror
  split <;> infer_instance

instance stateMirrors_hasRank (σ : State) (es : List Event) :
    HasRank (stateMirrors σ es : IProp GF) Rank.zero := by
  unfold stateMirrors
  infer_instance

end Mirrors

section Bills

variable {GF : WorldSig} [ToyGS GF]

instance billIs_hasRank (j : ThreadId) (B : OblIds) :
    HasRank (billIs j B : IProp GF) Rank.zero := by
  unfold billIs
  infer_instance

instance billsAuth_hasRank (M : ThreadMap BillRecord) :
    HasRank (billsAuth M : IProp GF) Rank.zero := by
  unfold billsAuth
  infer_instance

end Bills

section Halted

variable {GF : WorldSig} [ToyGS GF]

instance hartHalted_hasRank (j : ThreadId) (g : Nat) (h : HartId) :
    HasRank (hartHalted j g h : IProp GF) Rank.zero := by
  unfold hartHalted
  infer_instance

instance haltedMirror_hasRank (tp : ThreadPool Expr) :
    HasRank (haltedMirror tp : IProp GF) Rank.zero := by
  unfold haltedMirror haltedAuth
  infer_instance

end Halted

section HartFair

variable {GF : WorldSig} [ModelGS Idx GF]

instance hartWit_hasRank (j : ThreadId) (e : Nat) (B : OblIds) :
    HasRank (hartWit j e B : IProp GF) Rank.zero := by
  unfold hartWit
  infer_instance

instance hartFair_hasRank (j : ThreadId) (B : OblIds) :
    HasRank (hartFair j B : IProp GF) Rank.zero := by
  unfold hartFair
  infer_instance

end HartFair

section LedgerEntry

variable {GF : WorldSig} [ModelGS Idx GF] [ToyGS GF]

instance ledgerEntry_hasRank (j : ThreadId) (e : Expr) (B : OblIds) :
    HasRank (ledgerEntry j e B : IProp GF) Rank.zero := by
  cases e <;> (unfold ledgerEntry; infer_instance)

end LedgerEntry

section Ledger

variable {GF : WorldSig} [ModelGS Idx GF] [ToyGS GF]

instance ledger_hasRank (tp : ThreadPool Expr) :
    HasRank (ledger tp : IProp GF) Rank.zero := by
  unfold ledger
  infer_instance

end Ledger

section Interp

variable {GF : WorldSig} [ModelGS Idx GF] [ToyGS GF]

open scoped Lantana.TrProp in
/-- A record of a halted hart guarantees that the pool runs it at `halt`. -/
theorem guar_hartHalted [InvGS GF] [TemporalGS Expr State Event GF] {j : ThreadId}
    {g : Nat} {h : HartId} :
    ⊢@{IProp GF} hartHalted j g h ⊨ₜ
      TrProp.state fun _ tp => tp[j]? = some (Expr.hart g h .halt) :=
  guarAt_hartHalted

end Interp

end Lantana.ToyMach
