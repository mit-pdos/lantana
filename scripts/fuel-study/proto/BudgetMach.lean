import Budget
import Lantana.ToyMach.RulesAt

/-! The toy machine against `Budget`.  Its ledger already pays the instructions that move on from
the rank of the program.  A jump asks a large unit of each obligation of the bill; here a loop's
clock pays it, when the loop's variant goes down. -/

noncomputable section
namespace Proto

open Iris Iris.BI Iris.ProofMode Lantana Lantana.ToyMach
open scoped Lantana.Measure

variable {GF : BundledGFunctors} [ModelGS Idx GF] [TemporalGS Expr State Event GF] [ToyGS GF]
  [TemporalInterp Expr State Event GF]

variable {γs : EraNames} {g : Nat} {h : HartId} {i : ThreadId} {cnt : Idx → Nat} {B : OblIds}
  {κ : Layer}

/-- A jump back in a loop with a variant: the clock pays the large unit and moves to the lower
rank. -/
theorem wpHartAt_jump_clock (cl : Class κ) {A : Type} {r : A → A → Prop} (hwf : WellFounded r)
    {a' a : A} (hr : r a' a) {l : Label} :
    Clock B cl ℵ hwf a ⊢@{IProp GF}
      ▷ (£ 1 -∗ Clock B cl ℵ hwf a' -∗ wpHartAt γs g h i cnt B (code l)) -∗
      wpHartAt γs g h i cnt B (.jump l) := by
  iintro HC K
  iapply wpHartAt_fupd
  imod Clock.tick B cl ℵ hwf hr $$ HC with ⟨HC, HF⟩
  imodintro
  iapply wpHartAt_jump $$ [HF]
  · iapply Fund.steps B cl _ $$ HF
  inext
  iintro Hcr
  iapply K $$ Hcr HC

/-- A hart that enters a loop with one unit of its class: the unit starts the clock at the rank
of the variant. -/
theorem wpHartAt_loop_enter (cl : Class κ) {A : Type} {r : A → A → Prop} (hwf : WellFounded r)
    (a : A) {m : Prog} :
    Budget B cl ⊢@{IProp GF} (Clock B cl ℵ hwf a -∗ wpHartAt γs g h i cnt B m) -∗
      wpHartAt γs g h i cnt B m := by
  iintro HB K
  iapply wpHartAt_fupd
  imod Budget.clock B cl ℵ hwf a $$ HB with HC
  imodintro
  iapply K $$ HC

end Proto
