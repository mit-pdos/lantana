/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Instances
public import Lantana.ProgramLogic.TemporalRules
public import LantanaTest.ProgramLogic.TraceCells

/-! # Tests of the rules of the temporal tokens

At the base of `LantanaTest/ProgramLogic/TraceCells.lean` for HeapLang, under any bound that holds
the ranks zero and one, at the decoder of an interpretation that reads native labels as their
propositions: the life of a flag, an always that holds half of an until or its discharge, with
the labels of the contents and the equations of the decoder at them; an always opened and closed;
an until opened and closed, and taken apart into its share and its persistent part.
See `Lantana/ProgramLogic/TemporalRules.lean`. -/

@[expose] public noncomputable section

namespace LantanaTest.ProgramLogic.TemporalRules

open Iris Iris.BI Iris.ProofMode NoStepIndex Lantana Lantana.Model Lantana.HeapLang
open Ordinals (Ordinal)
open LantanaTest.ProgramLogic.TraceCells (Base)
open scoped Lantana.TrProp

variable {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)] {U : Type 3 → Type 3} [NativeLabel U]
  {D : (r : Ordinal.{2}) → LabelAt Base GF U r → iProp Base GF}

/-- The native label of `P` at the rank `r`. -/
abbrev nlabel (U : Type 3 → Type 3) [NativeLabel U] (r : Ordinal.{2}) (P : iProp Base GF) :
    Label Ordinal.{2} Base GF U :=
  ⟨r, NativeLabel.native (repr r P)⟩

/-- The decoder reads the native label of what fits at its rank as that proposition. -/
theorem dec_nlabel [ReadsNative D] {r r' : Ordinal.{2}} {P : iProp Base GF} [HasRank P r']
    [h : RankLe r' r] : dec D (nlabel U r P) = P :=
  ReadsNative.read_repr (HasRank.fits_of_le h.le)

variable [InvIn GF U] [ReadsNative D] [LProgramG Base GF Exp State Empty Val]
  [Fairness.Assumptions Nat Exp State]
  {β : Bound Ordinal.{2}} [RankIn Rank.zero β] [RankIn (Rank.succ Rank.zero) β]

/-! ## The life of a flag -/

section Flag

/-- The label of the content of the until on `k`, with the left formula `A`. -/
abbrev untilLabel (s : Ordinal.{0}) (A : iProp Base GF) (G₂ : TrProp (EventCfg Exp State Empty))
    (k : OblId) : Label Ordinal.{2} Base GF U :=
  nlabel U Rank.zero (Obl.content k A (untilDischarged s k G₂))

/-- The body of the flag's always: half of the until on `k`, or its discharge with `R`. -/
abbrev flagBody (s : Ordinal.{0}) (N' : Namespace) (A R : iProp Base GF)
    (G₂ : TrProp (EventCfg Exp State Empty)) (k : OblId) : iProp Base GF :=
  iprop(untilIGuar s N' k (1 : Qp).half (untilLabel (U := U) s A G₂ k) ⌜True⌝ₜ G₂ ∨
    (Obl.discharged k ∗ R))

variable (s : Ordinal.{0}) (N N' : Namespace) (A R : iProp Base GF) [HasRank A Rank.zero]
  [HasRank R Rank.zero] (G₂ : TrProp (EventCfg Exp State Empty))

/-- The body has the rank one, the rank of the until above its label. -/
example (k : OblId) : HasRank (flagBody (U := U) s N' A R G₂ k) (Rank.succ Rank.zero) :=
  inferInstance

/-- The life of the flag: the obligation and the until are allocated and the always holds one
half; then the always is opened, the halves are joined, and the obligation is discharged with
`R`, which guarantees the right reading. -/
example (E : NSet Name) (p : Parent) (K C : OblIds) (ℓ : Layer) (μ : Measure) (hN : ↑N ⊆ E)
    (hN' : ↑N' ⊆ E \ ↑N) :
    (Par.le p ℓ : iProp Base GF) ⊢ Par.kids p K -∗ Par.bill p C -∗ A -∗ R -∗
      guarAt β (dec D) s R G₂ -∗
      mupd β (dec D) E E iprop(∃ k, Par.kids p ((K.insert k).erase k) ∗ Obl.discharged k ∗
        alwaysIGuarAt s N (nlabel U (Rank.succ Rank.zero) (flagBody (U := U) s N' A R G₂ k))
          ⌜True⌝ₜ) := by
  iintro #Hle Kp HC HA HR #HG₂
  imod untilIGuar_alloc (E := E) p K C ℓ μ $$ Hle Kp HC
    with ⟨%k, %hk, Kp, HC, Kk, -, -, H⟩
  imod H $$ %E %N' %s %A %⌜True⌝ₜ %G₂ %(untilLabel s A G₂ k) %(nlabel U Rank.zero A)
    %inferInstance %inferInstance %dec_nlabel %dec_nlabel [] HA with U
  · iapply guarAt_true
  icases untilIGuar_frac_split (q₁ := (1 : Qp).half) (q₂ := (1 : Qp).half)
    (Qp.half_add_half 1).symm $$ U with ⟨U₁, U₂⟩
  imod alwaysIGuarAt_alloc (s := s) (N := N) (G := ⌜True⌝ₜ)
    (c := nlabel U (Rank.succ Rank.zero) (flagBody s N' A R G₂ k)) dec_nlabel $$ [] [U₁] with #HI
  · iapply guarAt_true
  · ileft
    iexact U₁
  imod alwaysIGuarAt_acc dec_nlabel hN $$ HI with ⟨Hb, Hclose⟩
  icases Hb with (U₁ | ⟨#Hd, -⟩)
  rotate_left
  · iexfalso
    iapply untilIGuar_discharged_false $$ U₂ Hd
  ihave U := untilIGuar_frac_add (q := 1) (Qp.half_add_half 1).symm $$ U₁ U₂
  imod untilIGuar_discharge dec_nlabel hN' $$ U HG₂ with ⟨HA, Hdis⟩
  imod Hdis $$ %p %(K.insert k) %Std.ExtTreeSet.mem_insert_self Kp Kk HR %_ with H
  imod H with ⟨HR, Kp, #Hd⟩
  imod Hclose $$ [HR] with -
  · iright
    iframe Hd HR
  imodintro
  iexists k
  iframe Kp Hd
  iexact HI

end Flag

/-! ## Openings -/

section Open

variable (s : Ordinal.{0}) (N : Namespace) (A : iProp Base GF) [HasRank A Rank.zero]

/-- An always is opened like an invariant: its content is taken out and put back. -/
example (E : NSet Name) (G : TrProp (EventCfg Exp State Empty)) (Q : iProp Base GF)
    (hN : ↑N ⊆ E) :
    alwaysIGuarAt s N (nlabel U Rank.zero A) G ⊢ (A -∗ A ∗ Q) -∗
      fupd β (dec D) E E Q := by
  iintro #HI H
  imod alwaysIGuarAt_acc dec_nlabel hN $$ HI with ⟨HA, Hclose⟩
  icases H $$ HA with ⟨HA, HQ⟩
  imod Hclose $$ HA with -
  imodintro
  iexact HQ

/-- An until is opened with its share: the left formula is taken out and put back, and the until
is given back. -/
example (E : NSet Name) (k : OblId) (q : Qp) (G₁ G₂ : TrProp (EventCfg Exp State Empty))
    (hN : ↑N ⊆ E) :
    untilIGuar s N k q (nlabel U Rank.zero (Obl.content k A (untilDischarged s k G₂))) G₁ G₂ ⊢
      fupd β (dec D) E E
        (untilIGuar s N k q (nlabel U Rank.zero (Obl.content k A (untilDischarged s k G₂)))
          G₁ G₂) := by
  iintro U
  imod untilIGuar_acc dec_nlabel hN $$ U with ⟨HA, Hclose⟩
  iapply Hclose $$ HA

/-- An until is its share and its persistent part; the persistent part and a share open the
invariant, and the share is given back. -/
example (E : NSet Name) (k : OblId) (q : Qp) (G₁ G₂ : TrProp (EventCfg Exp State Empty))
    (hN : ↑N ⊆ E) :
    untilIGuar s N k q (nlabel U Rank.zero (Obl.content k A (untilDischarged s k G₂))) G₁ G₂ ⊢
      fupd β (dec D) E E
        (untilIGuar s N k q (nlabel U Rank.zero (Obl.content k A (untilDischarged s k G₂)))
          G₁ G₂) := by
  iintro U
  icases untilIGuar_split $$ U with ⟨Oa, #UP⟩
  imod untilIGuarPers_acc dec_nlabel hN $$ UP Oa with ⟨Oa, HA, Hclose⟩
  imod Hclose $$ HA with -
  imodintro
  iapply untilIGuar_join $$ Oa UP

end Open

end LantanaTest.ProgramLogic.TemporalRules
