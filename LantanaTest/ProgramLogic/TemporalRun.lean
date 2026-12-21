/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ProgramLogic.TemporalRun
public import LantanaTest.ProgramLogic.TemporalRules

/-! # Tests of the run and of the guarantees of the tokens

At the base and the decoder of `LantanaTest/ProgramLogic/TemporalRules.lean`: the one-step
property of the running system under the bound `⊤`, where every system fits, and under `.rank b`
at a decoder that fits below `b`, where the system fits when the rest does; the guarantees of an
always, of an until and of a done until, at a level above their own.
See `Lantana/ProgramLogic/TemporalRun.lean`. -/

@[expose] public noncomputable section

namespace LantanaTest.ProgramLogic.TemporalRun

open Iris Iris.BI Iris.ProofMode NoStepIndex Lantana Lantana.Model Lantana.HeapLang
open Ordinals (Ordinal)
open LantanaTest.ProgramLogic.TraceCells (Base)
open LantanaTest.ProgramLogic.TemporalRules (nlabel dec_nlabel)
open scoped Lantana.TrProp

variable {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)] {U : Type 3 → Type 3} [InvIn GF U]
  [LProgramG Base GF Exp State Empty Val] [Fairness.Assumptions Nat Exp State]

/-! ## The one-step property of the running system -/

/-- Under `⊤` every system fits: the physical step of the running system gives its one-step
property at every level. -/
example (d : Label Ordinal.{2} Base GF U → iProp Base GF) (Rest : SysT Base GF Exp State)
    (hstep : ⊢ physStep ⊤ d (sysOf ⊤ d Rest)) (s : Ordinal.{0}) :
    ⊢ sysStep ⊤ d s (sysOf ⊤ d Rest) :=
  sysStep_sysOf (fun _ _ _ _ h => by cases h) hstep s

/-- Under `.rank b`, at a decoder that fits below `b`, the running system fits when the rest
does. -/
example {b : Ordinal.{2}} (d : Label Ordinal.{2} Base GF U → iProp Base GF) [DecBelow d b]
    (hb : Rank.zero < b) (hP : LProgramRank Base GF Exp State Empty Val b)
    (Rest : SysT Base GF Exp State) (hRest : ∀ n σ tp, Fits b (Rest n σ tp))
    (hstep : ⊢ physStep (.rank b) d (sysOf (.rank b) d Rest)) (s : Ordinal.{0}) :
    ⊢ sysStep (.rank b) d s (sysOf (.rank b) d Rest) :=
  sysStep_sysOf (fitsUnder_sysOf hb hP hRest) hstep s

/-! ## The guarantees of the tokens -/

section Guarantees

variable [NativeLabel U] {D : (r : Ordinal.{2}) → LabelAt Base GF U r → iProp Base GF}
  [ReadsNative D] {β : Bound Ordinal.{2}} [RankIn Rank.zero β] (s : Ordinal.{0}) (N : Namespace)

/-- An always guarantees the always of its property at the next level. -/
example (c : Label Ordinal.{2} Base GF U) (G : TrProp (EventCfg Exp State Empty)) :
    ⊢ guarAt β (dec D) (Rank.succ s) (alwaysIGuarAt s N c G) (□ₜ G) :=
  guarAt_alwaysIGuarAt (Rank.lt_succ s)

/-- An until, whose label the decoder reads as the content over its obligation, guarantees the
until of its properties at the next level. -/
example (k : OblId) (q : Qp) (P : iProp Base GF) [HasRank P Rank.zero]
    (G₁ G₂ : TrProp (EventCfg Exp State Empty)) :
    ⊢ guarAt β (dec D) (Rank.succ s)
      (untilIGuar s N k q (nlabel U Rank.zero (Obl.content k P (untilDischarged s k G₂))) G₁ G₂)
      (G₁ Uₜ G₂) :=
  guarAt_untilIGuar dec_nlabel (Rank.lt_succ s)

/-- A done until guarantees a finally, from the guarantee of its right formula. -/
example (k : OblId) (Q : iProp Base GF) (G₂ : TrProp (EventCfg Exp State Empty)) :
    guarAt β (dec D) s Q G₂ ⊢
      guarAt β (dec D) s (untilIDoneGuar k Q) (⌜True⌝ₜ Uₜ G₂) :=
  guarAt_untilIDoneGuar (Std.le_refl s) ⌜True⌝ₜ

/-- An always and an until together guarantee the conjunction of their properties. -/
example (c : Label Ordinal.{2} Base GF U) (k : OblId) (q : Qp) (P : iProp Base GF)
    [HasRank P Rank.zero] (G G₁ G₂ : TrProp (EventCfg Exp State Empty)) :
    ⊢ guarAt β (dec D) (Rank.succ s) iprop(alwaysIGuarAt s N c G ∗
      untilIGuar s N k q (nlabel U Rank.zero (Obl.content k P (untilDischarged s k G₂))) G₁ G₂)
      ((□ₜ G) ∧ₜ (G₁ Uₜ G₂)) := by
  iapply guarAt_sep $$ [] []
  · iapply guarAt_alwaysIGuarAt (Rank.lt_succ s)
  · iapply guarAt_untilIGuar dec_nlabel (Rank.lt_succ s)

end Guarantees

end LantanaTest.ProgramLogic.TemporalRun
