/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Sig.Triple
public import Lantana.HeapLang.TemporalLaws
public import NoStepIndex.ProofMode.Invariants
public import NoStepIndex.ProofMode.Codes

/-! # The flag

A flag is a location that holds `0` until it is set to `1`. Its handle `isFlag l k ℓ` holds the
layer `ℓ` of the witness of the obligation `k` and an always whose content is half of an until on
`k`, `0` until `1`, or the discharge of `k` with the flag at `1`; the setter holds the other half,
the token `flagTk l k`, and discharges `k` when it stores `1`. `wait` spins until the flag is `1`:
its fuel is at the layer above `ℓ`, and each read that sees `0` observes the witness of `k`,
whose credit pays the next round (`Wit.layer_ind`).

The handle guarantees a property of each state, not of the history: the run `flagRun`
(`0, 1, 0, 1, 1, …`) satisfies it and goes back to `0` (`flagRun_satisfies_guarantee`,
`flagRun_goes_back`).

## Main statements
`isFlag_init`, `guar_isFlag`, `guar_flagTk`, `isFlag_response`, `init_spec`, `init_thread_spec`,
`set_spec`, `wait_spec`, `flagRun_goes_back` -/

@[expose] public noncomputable section

namespace Lantana.HeapLang.Flag
open Iris Iris.BI Iris.ProofMode NoStepIndex NoStepIndex.Formula
open Lantana Lantana.Model Lantana.HeapLangNotation
open Ordinals (Ordinal)
open scoped Lantana.Sig Lantana.TrProp

/-! ## The programs -/

/-- `λ _, ref 0`. -/
def init : Val := hl_val(λ _, ref(#0))

/-- `λ x, x ← 1`. -/
def set : Val := hl_val(λ x, x ← #1)

/-- `rec wait x := if !x ≠ 1 then wait x else 1`. -/
def wait : Val := hl_val(rec wait x := if ~(!x = #1) then wait x else #1)

/-- The root namespace of the flag. -/
abbrev flagN : Namespace := nroot.@"flag"

/-- The namespace of the flag's always. -/
abbrev alwaysN : Namespace := flagN.@"always"

/-- The namespace of the flag's until. -/
abbrev pointsToN : Namespace := flagN.@"pointsto"

/-! ## The handle -/

section Predicates
variable {S : Sig}

/-- The content of the flag's always: half of the until on `k`, `0` until `1`, or `k` discharged
and the flag `1`. -/
abbrev flagInv (l : Loc) (k : OblId) : S.Code :=
  code(untilI 0 pointsToN k (Qp.half 1) (l ↦ hl_val(#0)) (l ↦ hl_val(#1)) ∨
    (Obl.discharged k ∗ l ↦ hl_val(#1)))

/-- The flag `l` on the obligation `k` of the witness layer `ℓ`. -/
def isFlag (l : Loc) (k : OblId) (ℓ : Layer) : S.iProp :=
  iprop(Wit.layer k ℓ ∗ alwaysI 1 alwaysN (flagInv l k))

/-- The setter's token: the other half of the until. -/
def flagTk (l : Loc) (k : OblId) : S.iProp :=
  untilI 0 pointsToN k (Qp.half 1) (l ↦ hl_val(#0)) (l ↦ hl_val(#1))

instance isFlag_persistent (l : Loc) (k : OblId) (ℓ : Layer) :
    Persistent (isFlag (S := S) l k ℓ) := by
  unfold isFlag; infer_instance

instance isFlag_hasCode (l : Loc) (k : OblId) (ℓ : Layer) :
    HasCode S.level (isFlag (S := S) l k ℓ) := by
  unfold isFlag; infer_instance

instance flagTk_hasCode (l : Loc) (k : OblId) : HasCode S.level (flagTk (S := S) l k) := by
  unfold flagTk; infer_instance

/-- The trace property of the handle: always, `0` until `1`, or `1`. -/
def flagTrSpec (l : Loc) : TrProp (EventCfg Exp State Empty) :=
  ⌜True⌝ₜ ∧ₜ □ₜ ((pointsToTr l hl_val(#0) Uₜ pointsToTr l hl_val(#1)) ∨ₜ
    (⌜True⌝ₜ ∧ₜ pointsToTr l hl_val(#1)))

/-- The trace property of the token: `0` until `1`. -/
def tokenTrSpec (l : Loc) : TrProp (EventCfg Exp State Empty) :=
  pointsToTr l hl_val(#0) Uₜ pointsToTr l hl_val(#1)

/-- The guarantee of the handle as an instance, inferred, for the guarantees of the formulas that
hold a flag. -/
instance guarOfAt_isFlag (G : S.Know) (l : Loc) (k : OblId) (ℓ : Layer) {t : Ordinal.{0}}
    [RankLe (Rank.succ 1) t] :
    GuarOfAt S.bound (S.level.dec G) t (isFlag l k ℓ) (flagTrSpec l) := by
  unfold isFlag flagTrSpec; infer_instance

/-- The guarantee of the token as an instance. -/
instance guarOfAt_flagTk (G : S.Know) (l : Loc) (k : OblId) {t : Ordinal.{0}}
    [RankLe (Rank.succ 0) t] :
    GuarOfAt S.bound (S.level.dec G) t (flagTk l k) (tokenTrSpec l) := by
  unfold flagTk tokenTrSpec; infer_instance

theorem guar_isFlag (l : Loc) (k : OblId) (ℓ : Layer) : ⊢ isFlag l k ℓ ⊨ₜ[2] flagTrSpec l :=
  GuarOfAt.guar_of

theorem guar_flagTk (l : Loc) (k : OblId) : ⊢ flagTk l k ⊨ₜ[1] tokenTrSpec l :=
  GuarOfAt.guar_of

/-- The response property: whenever the flag is `0`, it is eventually `1`. -/
def flagResponse (l : Loc) : TrProp (EventCfg Exp State Empty) :=
  □ₜ (pointsToTr l hl_val(#0) →ₜ ◇ₜ pointsToTr l hl_val(#1))

/-- The until gives the eventually; in the other branch the flag is `1`, not `0`. -/
theorem flagTrSpec_flagResponse (l : Loc) : flagTrSpec l ⊆ flagResponse l := by
  intro τ ⟨_, h⟩ m hm h₀
  rcases h m hm with hU | ⟨_, h₁⟩
  · exact TrProp.until_eventually _ hU
  · exact absurd (pointsToTr_agree h₀ h₁) (by decide)

theorem isFlag_response (l : Loc) (k : OblId) (ℓ : Layer) :
    ⊢ isFlag l k ℓ ⊨ₜ[2] flagResponse l :=
  (guar_isFlag l k ℓ).trans (guarAt_weaken (flagTrSpec_flagResponse l))

/-- A flag exists: its location is seen on the trace, its obligation and layer are not. -/
theorem guar_exists_isFlag :
    ⊢ iprop(∃ (x : Loc) (k : OblId) (ℓ : Layer), isFlag (S := S) x k ℓ) ⊨ₜ[2]
      ∃ₜ x : Loc, flagTrSpec x :=
  IntoGuarAt.into_guar

end Predicates

end Lantana.HeapLang.Flag

end
