import Budget
import Lantana.ToyMach.RulesAt

/-! The toy machine against `Budget`.  Its ledger already pays the instructions that move on from
the rank of the program.  A jump asks `ℵ` of each obligation of the bill.  Here one rule pays
every jump: the jump takes the unit of a depth and leaves the unit of a lower depth to its
target.  The target is a callee, the head of a loop whose variant is in the depth, or the head
of a loop that waits. -/

noncomputable section
namespace Proto

open Iris Iris.BI Iris.ProofMode Lantana Lantana.ToyMach
open scoped Lantana.Measure

variable {GF : BundledGFunctors} [ModelGS Idx GF] [TemporalGS Expr State Event GF] [ToyGS GF]
  [TemporalInterp Expr State Event GF]

variable {γs : EraNames} {g : Nat} {h : HartId} {i : ThreadId} {cnt : Idx → Nat} {B : OblIds}

/-- A jump takes one unit: the unit pays the jump and leaves the unit of a lower depth to the
target, whatever the target is. -/
theorem wpHartAt_jump_unit (w : Layer) {d' d : Measure} (hd : d' < d) {l : Label} :
    Budget B w d ⊢@{IProp GF}
      ▷ (£ 1 -∗ Budget B w d' -∗ wpHartAt γs g h i cnt B (code l)) -∗
      wpHartAt γs g h i cnt B (.jump l) := by
  iintro HB K
  iapply wpHartAt_fupd
  imod Budget.jump B w hd $$ HB with ⟨HF, HB⟩
  imodintro
  iapply wpHartAt_jump $$ [HF]
  · iapply Fund.steps B w _ $$ HF
  inext
  iintro Hcr
  iapply K $$ Hcr HB

/-- A jump back in a loop: the variant is in the depth, and the jump is a jump to a lower
depth. -/
theorem wpHartAt_jump_variant (w : Layer) (d₀ : Measure) {A : Type} {r : A → A → Prop}
    (hwf : WellFounded r) {a' a : A} (hr : r a' a) {l : Label} :
    Budget B w (d₀ + ⟪hwf, a⟫) ⊢@{IProp GF}
      ▷ (£ 1 -∗ Budget B w (d₀ + ⟪hwf, a'⟫) -∗ wpHartAt γs g h i cnt B (code l)) -∗
      wpHartAt γs g h i cnt B (.jump l) :=
  wpHartAt_jump_unit w (Depth.add_lt_add_left (Depth.embed_lt hwf hr) d₀)

/-- A loop that waits for the obligation `k`: its head `m` holds with the unit of a depth, if it
holds with the unit of a lower depth for one pass and the right to start again for a credit of
`k`.  The unit of the next pass comes from the wait and not from the jump back. -/
theorem wpHartAt_wait (w : Layer) (k : OblId) {ℓ : Layer} (hℓ : ℓ < Wait.layer w)
    {d' d : Measure} (hd : d' < d) {m : Prog} :
    □ (Budget B w d' -∗ (Wit.cred k 1 ==∗ wpHartAt γs g h i cnt B m) -∗
        wpHartAt γs g h i cnt B m) ∗
      Wit.layer k ℓ ∗ Budget B w d ⊢@{IProp GF} wpHartAt γs g h i cnt B m := by
  iintro ⟨#H, #Wl, HB⟩
  iapply wpHartAt_fupd
  imod Budget.waitUnit B w hd $$ HB with HF
  imod Fund.wait B w k hℓ (unit d') iprop(wpHartAt γs g h i cnt B m) $$ [HF] with HP
  · isplitl []
    · imodintro
      iintro IH
      imodintro
      iintro HF
      unfold Budget
      iapply H $$ HF IH
    · isplitl []
      · iexact Wl
      · iexact HF
  imodintro
  iexact HP

/-- A jump back in a loop with a variant, paid by a clock of the jump's fuel: the depth does not
grow with the loop. -/
theorem wpHartAt_jump_clock (w : Layer) {A : Type} {r : A → A → Prop} (hwf : WellFounded r)
    {a' a : A} (hr : r a' a) {l : Label} :
    Clock B w ℵ hwf a ⊢@{IProp GF}
      ▷ (£ 1 -∗ Clock B w ℵ hwf a' -∗ wpHartAt γs g h i cnt B (code l)) -∗
      wpHartAt γs g h i cnt B (.jump l) := by
  iintro HC K
  iapply wpHartAt_fupd
  imod Clock.tick B w ℵ hwf hr $$ HC with ⟨HC, HF⟩
  imodintro
  iapply wpHartAt_jump $$ [HF]
  · iapply Fund.steps B w _ $$ HF
  inext
  iintro Hcr
  iapply K $$ Hcr HC

/-- A hart that enters a loop with one unit: the unit starts the clock at the rank of the
variant. -/
theorem wpHartAt_loop_enter (w : Layer) (d : Measure) {A : Type} {r : A → A → Prop}
    (hwf : WellFounded r) (a : A) {m : Prog} :
    Budget B w d ⊢@{IProp GF} (Clock B w ℵ hwf a -∗ wpHartAt γs g h i cnt B m) -∗
      wpHartAt γs g h i cnt B m := by
  iintro HB K
  iapply wpHartAt_fupd
  imod Budget.jumpClock B w d hwf a $$ HB with HC
  imodintro
  iapply K $$ HC

end Proto
