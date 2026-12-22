/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ToyMach.Rules
public import Lantana.ToyMach.System.Wait

/-! # Tests of the rules at exact counts

The counts after a load; a load with a witness of the oldest store, which is always granted; the
primary's store, which retries at the same counts while blocked, by coinduction; the device's
loop head, which reaches the pop arm by induction on a witness's budget; and, at a signature `S`
and a knowledge `G`, the secondary's program from the fork, which waits on a witness allocated at
its count.
See `docs/toymach.md`, §5. -/

@[expose] public noncomputable section

namespace LantanaTest.ToyMach.Fair

open Iris Iris.BI Iris.ProofMode NoStepIndex Lantana Lantana.ToyMach
open Ordinals (Ordinal)

/-! ## The counts after a load -/

/-- A load that reads store `0` grants `visible i 0` and refuses `visible i 1`. -/
example (i : ThreadId) :
    loadCounts i 0 (fun _ => 0) (.visible i 0) = 1 ∧
      loadCounts i 0 (fun _ => 0) (.visible i 1) = 0 :=
  ⟨loadCounts_visible_of_le (Nat.le_refl 0), loadCounts_visible_of_lt Nat.zero_lt_one⟩

variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)] [Model.ModelIn Idx B]
  [ToyIn B] [TraceIn Expr State Event B] {U : Type 3 → Type 3} [InvIn GF U]
  {β : Bound Ordinal.{2}} {d : NoStepIndex.Label Ordinal.{2} B GF U → iProp B GF}
  {J : LCallSpec B GF Expr Val}

variable {γs : EraNames} {g : Nat} {h : HartId} {i : ThreadId}

/-! ## The rules -/

/-- A load with a witness of the oldest store, which every load grants: the stale branch is
empty. -/
example {c : Idx → Nat} {kw : FairWitId} :
    storesSnap γs [0] ⊢@{iProp B GF} Fair.wit kw (.visible i 0) (c (.visible i 0)) -∗
      wpHartAt β d J γs g h i c ∅ (.load fun _ => .halt) := by
  iintro #Hsn #Hw
  iapply wpHartAt_load_wit_acc rfl (by decide : 0 < [0].length) $$ Hsn Hw
  iapply NoStepIndex.fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  iintro %l %t' %v %_ - Hout
  icases Hout with (%_ | ⟨%ht, -⟩)
  · imod Hclose
    imodintro
    iapply wpThreadAt_of_wpThread
    iapply wpHart_halt
  · exact absurd ht (Nat.not_lt_zero t')

/-- The primary's store with half of the stores: a blocked store stays at the store at the same
counts and retries, by coinduction. -/
example {c : Idx → Nat} {l : List Nat} :
    storesHalf γs l ⊢@{iProp B GF} wpHartAt β d J γs g .primary i c ∅ (.store 1 .halt) := by
  iintro Hl
  iapply (wpHartAt_coind (c := fun _ : Unit => c) (D := fun _ => ∅)
    (m := fun _ => Prog.store 1 .halt) (I := fun _ => storesHalf γs l)) $$ [] %() Hl
  iintro !> %gh' %hg #IH %_ Hl
  iapply wpHartAt_store_acc
  iapply NoStepIndex.fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  iexists l
  iframe Hl
  isplit
  · iintro -
    imod Hclose
    imodintro
    iapply wpThreadAt_of_wpThread
    iapply wpHart_halt
  · iintro Hl
    imod Hclose
    imodintro
    iapply IH $$ %() Hl

/-- The device's loop head with a witness of its arm: an idle step spends the witness's credit on
its package, and the device reaches its pop arm, by induction on the budget. -/
example {kw : FairWitId} {e : Nat} (α : Fuel) :
    ∀ c : Idx → Nat, c (.arm i) = e →
      wpDev β d J γs g .pop ⊢@{iProp B GF} Fair.wit kw (.arm i) e -∗ Fair.fuels kw α ∅ -∗
        wpDevAt β d J γs g i c ∅ .top := by
  induction α using Ordinal.lt_wf.induction with
  | h α IH =>
    intro c he
    iintro Hd #Hw Hfu
    iapply wpDevAt_top_wit_acc he $$ Hw []
    · iapply Obl.fuels_empty
    iapply NoStepIndex.fupd_mask_intro Std.LawfulSet.empty_subset
    iintro Hclose
    isplit
    · iintro -
      imod Hclose
      imodintro
      iapply wpThreadAt_of_wpThread $$ Hd
    · iintro Hcr
      imod Hclose
      imod Fair.fuels_decr kw α ∅ $$ Hfu Hcr with ⟨%α₀, %hlt, Hfu, -⟩
      imodintro
      iapply IH α₀ hlt c he $$ Hd Hw Hfu

/-! ## The wait on a fairness witness -/

section Wait

open NoStepIndex.Formula

variable {S : Sig} {G : S.Know}

/-- The secondary's program from the fork, at the counts zero, with the stores of its era frozen
at `[0, 1]`: it jumps into its loop and waits for the flag on a witness allocated at its count. -/
example (N : Namespace) :
    (code(storesHalf γs [0, 1]) : S.Code).handle ↑N ⊢ resvAlways g γs -∗
      S.wpHartAt G γs g .secondary i (fun _ => 0) ∅ secondaryProg := by
  iintro #Hst #Hres
  unfold secondaryProg
  iapply wpHartAt_jump $$ []
  · iapply Obl.fuels_empty
  iapply spin_wait_alloc N $$ Hst Hres

end Wait

end LantanaTest.ToyMach.Fair
