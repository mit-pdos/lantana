/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ProgramLogic.Formula.Temporal
public import Lantana.ProgramLogic.TemporalRulesSet
public import Lantana.ProgramLogic.TemporalRun

/-! # The rules of the temporal formulas over codes, at a level

The rules of the formulas of `Lantana/ProgramLogic/Formula/Temporal.lean` at a level `L` and a
knowledge `G`, in the style of the package's `Code.handle_alloc` and `Code.handle_acc`: a code's
content is read through its meaning (`[p.Means P]`, `P G` at the knowledge), and the rules of the
tokens (`Lantana/ProgramLogic/TemporalRules.lean`, `TemporalRulesSet.lean`, `TemporalRun.lean`)
are applied with the equation of the decoder at the label of the code (`Code.dec_means`,
`Level.untilContent_dec`) and with the guarantee of the canonical property of the code
(`Level.guarAt_canon`), so that a rule asks for no equation of the decoder, and for no guarantee
but that of the chosen property of an always registered with it (`Level.alwaysIAs`). A rule that
opens an invariant takes `↑N ⊆ E`, by `solve_ndisj` by default.

The rules: the opening, registration and allocation of an always, registered with a chosen
property or with the canonical one; the fractions of an until, its share and persistent part, its
opening, allocation and discharge, with the sets and forests of untils; the allocation, opening
and discharge of an until registered with chosen properties (`Level.untilIPersAs`), whose
discharge takes a resource that guarantees the second; the same for a finally where the until's
rule does not apply as it stands; the allocation and opening of the invariant of
an obligation; and the guarantees of the formulas, through their registered properties.

## Main statements
`Level.alwaysIAs_alloc`, `Level.alwaysIAs_register`, `Level.alwaysIAs_acc`, `Level.alwaysI_alloc`,
`Level.alwaysI_acc`, `Level.untilI_init`, `Level.untilI_alloc`, `Level.untilI_acc_assigned`,
`Level.untilI_discharge`, `Level.untilIPersAs_init`, `Level.untilIPersAs_acc`,
`Level.untilIPersAs_discharge`, `Level.finallyI_init`, `Level.finallyI_discharge`,
`Level.oblInv_alloc`, `Level.oblInv_acc`, `Level.guar_alwaysIAs`, `Level.guar_alwaysI`,
`Level.guar_untilIAs`, `Level.guar_untilI`, `Level.guar_finallyI`, `Level.guar_untilIDone` -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Formula

open Iris Iris.BI Iris.ProofMode Lantana
open Iris.ProgramLogic (Language)
open Iris.Std.LawfulSet BigSepS
open Lantana.Model
open Ordinals (Ordinal)
open scoped Lantana.TrProp

variable {S A : Signature.{3}} {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3}
  [∀ X, UCMRA (GF X)] [InvIn GF (Form S A)] {r : Ordinal.{2}} {L : Level S A B GF r}
  {Idx : Type} [ModelIn Idx B] {Expr State Event Val : Type} [TraceIn Expr State Event B]
  [LProgramG B GF Expr State Event Val] [Language Expr State Event Val]
  [Crash Expr State Event Val] [Fairness.Assumptions Idx Expr State]
  {G : L.Know} {E : NSet Name} {s : Ordinal.{0}} {N : Namespace} {k : OblId} {q : Qp}
  {p p' : Code L} {P Q : L.PredK}

/-! ## Always -/

section Always
variable {T : TrProp (EventCfg Expr State Event)}

/-- Opening an always registered with a trace property: the meaning of its code, with the update
that closes it. -/
theorem Level.alwaysIAs_acc [p.Means P] (hNE : ↑N ⊆ E := by solve_ndisj) :
    L.alwaysIAs s N p T ⊢
      L.fupdAt G E (E \ ↑N) iprop(P G ∗ (P G -∗ L.fupdAt G (E \ ↑N) E emp)) := by
  rw [Level.alwaysIAs_eq]
  exact alwaysIGuarAt_acc (p.dec_means G) hNE

/-- Opening an always: the meaning of its code, with the update that closes it. -/
theorem Level.alwaysI_acc [p.Means P] (hNE : ↑N ⊆ E := by solve_ndisj) :
    L.alwaysI s N p ⊢ L.fupdAt G E (E \ ↑N) iprop(P G ∗ (P G -∗ L.fupdAt G (E \ ↑N) E emp)) := by
  rw [Level.alwaysI_eq]; exact Level.alwaysIAs_acc hNE

/-- Allocating an always registered with `T` from the meaning of its code and the guarantee of
`T` by that meaning: its invariant, and the record of `T` at the current position. -/
theorem Level.alwaysIAs_alloc (s : Ordinal.{0}) (N : Namespace) (p : Code L) [p.Means P] :
    L.guarAt G s (P G) T ⊢ P G -∗ L.mupdAt G E E (L.alwaysIAs s N p T) := by
  rw [Level.alwaysIAs_eq]
  exact alwaysIGuarAt_alloc (p.dec_means G)

/-- Allocating an always from the meaning of its code: its invariant, and the record of the
canonical property of its code at the current position. -/
theorem Level.alwaysI_alloc (s : Ordinal.{0}) (N : Namespace) (p : Code L) [p.Means P] :
    P G ⊢ L.mupdAt G E E (L.alwaysI s N p) := by
  rw [Level.alwaysI_eq]
  exact wand_entails ((L.guarAt_canon s p G).trans (Level.alwaysIAs_alloc s N p))

/-- Allocating an always registered with `T` whose content may hold the handle of its own code.
The invariant is opened to register the record, so that `N` is in the mask. -/
theorem Level.alwaysIAs_alloc_self (s : Ordinal.{0}) (N : Namespace) (p : Code L) [p.Means P]
    (hNE : ↑N ⊆ E := by solve_ndisj) :
    L.guarAt G s (P G) T ⊢ (p.handle ↑N -∗ P G) -∗ L.mupdAt G E E (L.alwaysIAs s N p T) := by
  rw [Level.alwaysIAs_eq, ← Code.invAt_form]
  exact alwaysIGuarAt_alloc_self (p.dec_means G) hNE

/-- Allocating an always whose content may hold the handle of its own code. -/
theorem Level.alwaysI_alloc_self (s : Ordinal.{0}) (N : Namespace) (p : Code L) [p.Means P]
    (hNE : ↑N ⊆ E := by solve_ndisj) :
    (p.handle ↑N -∗ P G) ⊢ L.mupdAt G E E (L.alwaysI s N p) := by
  rw [Level.alwaysI_eq]
  exact wand_entails ((L.guarAt_canon s p G).trans (Level.alwaysIAs_alloc_self s N p hNE))

/-- Registering the handle of a code as an always registered with `T`, from the guarantee of `T`
by the meaning of the code. -/
theorem Level.alwaysIAs_register [p.Means P] (hNE : ↑N ⊆ E := by solve_ndisj) :
    p.handle ↑N ⊢ L.guarAt G s (P G) T -∗ L.mupdAt G E E (L.alwaysIAs s N p T) := by
  rw [Level.alwaysIAs_eq, ← Code.invAt_form]
  exact alwaysIGuarAt_register (p.dec_means G) hNE

/-- Registering the handle of a code as an always. -/
theorem Level.alwaysI_register [p.Means P] (hNE : ↑N ⊆ E := by solve_ndisj) :
    p.handle ↑N ⊢ L.mupdAt G E E (L.alwaysI s N p) := by
  rw [Level.alwaysI_eq]
  iintro #H
  iapply Level.alwaysIAs_register hNE $$ H
  iapply L.guarAt_canon s p G

end Always

/-! ## Until -/

section Until
variable {TyCode : Type 3} {El : Type 3 → TyCode → Type 3} [Connectives L El]

/-! ### Fractions, the share and the persistent part -/

/-- An until splits along a sum of its share. -/
theorem Level.untilI_frac_split {q₁ q₂ : Qp} (h : q = q₁ + q₂) :
    L.untilI s N k q p p' ⊢ L.untilI s N k q₁ p p' ∗ L.untilI s N k q₂ p p' := by
  simp only [Level.untilI_eq, Level.untilIAs_eq]
  exact untilIGuar_frac_split h

/-- Two shares of untils on the same obligation join, whatever the rest of the second. -/
theorem Level.untilI_frac_add {s' : Ordinal.{0}} {p₂ p₂' : Code L} {q₁ q₂ : Qp}
    (h : q = q₁ + q₂) :
    L.untilI s N k q₁ p p' ⊢ L.untilI s' N k q₂ p₂ p₂' -∗ L.untilI s N k q p p' := by
  simp only [Level.untilI_eq, Level.untilIAs_eq]
  exact untilIGuar_frac_add h

/-- An until is its share of the assignment and its persistent part. -/
theorem Level.untilI_split :
    L.untilI s N k q p p' ⊢ Obl.assigned k q.half ∗ L.untilIPers s N k p p' := by
  rw [Level.untilI_unfold]

/-- A share and the persistent part give the until. -/
theorem Level.untilI_join :
    Obl.assigned k q.half ⊢ L.untilIPers s N k p p' -∗ L.untilI s N k q p p' := by
  rw [Level.untilI_unfold]
  iintro Oa U
  iframe Oa U

/-- An until excludes the discharge of its obligation. -/
theorem Level.untilI_discharged_false : L.untilI s N k q p p' ⊢ Obl.discharged k -∗ False := by
  rw [Level.untilI_eq, Level.untilIAs_eq]
  exact untilIGuar_discharged_false

/-! ### Opening -/

/-- Opening an until held in full: the whole assignment and the meaning of its left code; after
the closing, the half of the assignment kept rebuilds the until. -/
theorem Level.untilI_acc_assigned [p.Means P] (hNE : ↑N ⊆ E := by solve_ndisj) :
    L.untilI s N k 1 p p' ⊢ L.fupdAt G E (E \ ↑N) iprop((Obl.assigned k 1 ∗ P G) ∗
      (Obl.variant k (P G) (untilDischarged s k (L.canon s p')) -∗ L.fupdAt G (E \ ↑N) E
        iprop(Obl.assigned k (Qp.half 1) -∗ L.untilI s N k 1 p p'))) := by
  rw [Level.untilI_eq, Level.untilIAs_eq]
  exact untilIGuar_acc_assigned (L.untilContent_dec s k p p' G) hNE

/-- Opening an until: the meaning of its left code, with the update that closes it and gives
the until back. -/
theorem Level.untilI_acc [p.Means P] (hNE : ↑N ⊆ E := by solve_ndisj) :
    L.untilI s N k q p p' ⊢
      L.fupdAt G E (E \ ↑N)
        iprop(P G ∗ (P G -∗ L.fupdAt G (E \ ↑N) E (L.untilI s N k q p p'))) := by
  rw [Level.untilI_eq, Level.untilIAs_eq]
  exact untilIGuar_acc (L.untilContent_dec s k p p' G) hNE

/-- Opening an until from its persistent part and a share of the assignment, which is given
back: the invariant is pending, with its half of the assignment and the left meaning. -/
theorem Level.untilIPers_acc_assigned [p.Means P] (hNE : ↑N ⊆ E := by solve_ndisj) :
    L.untilIPers s N k p p' ⊢ Obl.assigned k q -∗ L.fupdAt G E (E \ ↑N)
      iprop((Obl.assigned k (Qp.half 1) ∗ P G) ∗ Obl.assigned k q ∗
        (Obl.variant k (P G) (untilDischarged s k (L.canon s p')) -∗
          L.fupdAt G (E \ ↑N) E emp)) := by
  rw [Level.untilIPers_eq, Level.untilIPersAs_eq]
  exact untilIGuarPers_acc_assigned (L.untilContent_dec s k p p' G) hNE

/-- Reading the left meaning of an until from its persistent part and a share, which is given
back at once, with the closing. -/
theorem Level.untilIPers_acc [p.Means P] (hNE : ↑N ⊆ E := by solve_ndisj) :
    L.untilIPers s N k p p' ⊢ Obl.assigned k q -∗
      L.fupdAt G E (E \ ↑N)
        iprop(Obl.assigned k q ∗ (P G ∗ (P G -∗ L.fupdAt G (E \ ↑N) E emp))) := by
  rw [Level.untilIPers_eq, Level.untilIPersAs_eq]
  exact untilIGuarPers_acc (L.untilContent_dec s k p p' G) hNE

/-! ### Allocation -/

/-- An until on the obligation `k`, held in full, from the whole assignment of `k` and the
meaning of its left code, registered at the level `s`. -/
theorem Level.untilI_init (s : Ordinal.{0}) (N : Namespace) (p p' : Code L) [p.Means P] :
    Obl.assigned k 1 ⊢ P G -∗ L.mupdAt G E E (L.untilI s N k 1 p p') := by
  rw [Level.untilI_eq, Level.untilIAs_eq]
  iintro Oa HP
  iapply untilIGuar_init (p.dec_means G) (L.untilContent_dec s k p p' G) $$ Oa [] HP
  iapply L.guarAt_canon s p G

/-- The obligation and the until at once: `k` is a new child of `par`, added to the bill of
`par`, and the codes, their level and the namespace are chosen once `k` is known. -/
theorem Level.untilI_alloc (par : Parent) (K D : OblIds) (ℓ : Layer) (μ : Measure) :
    Par.le par ℓ ⊢@{iProp B GF} Par.kids par K -∗ Par.bill par D -∗
      L.mupdAt G E E iprop(∃ k : OblId, ⌜k ∉ K⌝ ∗ Par.kids par (K.insert k) ∗
        Par.bill par (D.insert k) ∗ oblKids k ∅ ∗ Obl.fuel k ℓ μ ∗ Wit.layer k ℓ ∗
        ∀ (E' : NSet Name) (s : Ordinal.{0}) (N : Namespace) (p p' : Code L),
          p.pred G -∗ L.mupdAt G E' E' (L.untilI s N k 1 p p')) := by
  iintro Hl Kp HD
  imod Obl.new E par K D ℓ μ $$ Hl Kp HD with ⟨%k, %hk, Kp, HD, Kk, Oa, F, #W⟩
  imodintro
  iexists k
  isplitr
  · ipureintro
    exact hk
  iframe Kp HD Kk F
  isplitr
  · iexact W
  iintro %E' %s %N' %p %p' HP
  iapply Level.untilI_init (P := p.pred) s N' p p' $$ Oa HP

/-! ### Discharge -/

/-- The record of the right code of a discharged obligation at the current position, registered
from its meaning, which is given back. -/
theorem Level.untilI_record_discharged [p'.Means Q] (E : NSet Name) :
    Obl.discharged k ⊢ Q G -∗ L.mupdAt G E E iprop(Q G ∗ untilDischarged s k (L.canon s p')) := by
  iintro #D HQ
  iapply untilIGuar_record_discharged E $$ [] D HQ
  iapply L.guarAt_canon s p' G

/-- The discharge of an until whose invariant is open, at any mask, with the meaning of its right
code, which is given back with the content that closes the invariant. -/
theorem Level.untilI_discharge_opened [p'.Means Q] {P₁ : iProp B GF} (E : NSet Name)
    (par : Parent) (K : OblIds) (hk : k ∈ K) :
    Obl.assigned k 1 ⊢ Par.kids par K -∗ oblKids k ∅ -∗ Q G -∗
      L.mupdAt G E E iprop(Q G ∗ Par.kids par (K.erase k) ∗ Obl.discharged k ∗
        Obl.variant k P₁ (untilDischarged s k (L.canon s p'))) := by
  iintro Oa Kp Kk HQ
  iapply untilIGuar_discharge_opened E par K hk $$ [] Oa Kp Kk HQ
  iapply L.guarAt_canon s p' G

/-- Discharge: the left meaning is taken out, and once the right meaning holds the until becomes
a done until. -/
theorem Level.untilI_discharge_done [p.Means P] [p'.Means Q] (hNE : ↑N ⊆ E := by solve_ndisj) :
    L.untilI s N k 1 p p' ⊢ L.fupdAt G E (E \ ↑N) iprop(P G ∗
      ∀ (par : Parent) (K : OblIds), ⌜k ∈ K⌝ → Par.kids par K -∗ oblKids k ∅ -∗ Q G -∗
        ∀ E' : NSet Name, L.mupdAt G E' E' (L.fupdAt G (E \ ↑N) E
          iprop(untilIDone k (Q G) ∗ Par.kids par (K.erase k)))) := by
  rw [Level.untilI_eq, Level.untilIAs_eq]
  iintro U
  iapply untilIGuar_discharge_done (L.untilContent_dec s k p p' G) hNE $$ U
  iapply L.guarAt_canon s p' G

/-- Discharge: the left meaning is taken out, and once the right meaning holds `k` is discharged
and the right meaning is given back. -/
theorem Level.untilI_discharge [p.Means P] [p'.Means Q] (hNE : ↑N ⊆ E := by solve_ndisj) :
    L.untilI s N k 1 p p' ⊢ L.fupdAt G E (E \ ↑N) iprop(P G ∗
      ∀ (par : Parent) (K : OblIds), ⌜k ∈ K⌝ → Par.kids par K -∗ oblKids k ∅ -∗ Q G -∗
        ∀ E' : NSet Name, L.mupdAt G E' E' (L.fupdAt G (E \ ↑N) E
          iprop(Q G ∗ Par.kids par (K.erase k) ∗ Obl.discharged k))) := by
  rw [Level.untilI_eq, Level.untilIAs_eq]
  iintro U
  iapply untilIGuar_discharge (L.untilContent_dec s k p p' G) hNE $$ U
  iapply L.guarAt_canon s p' G

/-- Discharge with the right meaning at hand, in one model update; the left meaning, which the
until held, is given back with the right one. -/
theorem Level.untilI_discharge_mupd [p.Means P] [p'.Means Q] (par : Parent) (K : OblIds)
    (hk : k ∈ K) (hNE : ↑N ⊆ E := by solve_ndisj) :
    Par.kids par K ⊢ oblKids k ∅ -∗ L.untilI s N k 1 p p' -∗ Q G -∗
      L.mupdAt G E E iprop(P G ∗ Q G ∗ Par.kids par (K.erase k) ∗ Obl.discharged k) := by
  rw [Level.untilI_eq, Level.untilIAs_eq]
  iintro Kp Kk U HQ
  iapply untilIGuar_discharge_mupd (L.untilContent_dec s k p p' G) par K hNE hk $$ Kp Kk U [] HQ
  iapply L.guarAt_canon s p' G

/-- The discharge of an until from its persistent part, the user's half and the children, at
once, with the right meaning, which is given back; the left meaning is dropped. -/
theorem Level.untilIPers_discharge_drop [p'.Means Q] (par : Parent) (K : OblIds) (hk : k ∈ K)
    (hNE : ↑N ⊆ E := by solve_ndisj) :
    L.untilIPers s N k p p' ⊢ Obl.assigned k (Qp.half 1) -∗ Par.kids par K -∗ oblKids k ∅ -∗
      Q G -∗ L.mupdAt G E E iprop(Q G ∗ Par.kids par (K.erase k) ∗ Obl.discharged k) := by
  rw [Level.untilIPers_eq, Level.untilIPersAs_eq]
  iintro #U Oa Kp Kk HQ
  iapply untilIGuarPers_discharge_drop (L.untilContent_dec s k p p' G (P := p.pred)) par K hNE
    hk $$ U Oa Kp Kk [] HQ
  iapply L.guarAt_canon s p' G

/-- The discharge of an until from its persistent part and the user's half, in the shape of a
step: the left meaning is returned, then the obligation is discharged with the right meaning,
which is given back. -/
theorem Level.untilIPers_discharge [p.Means P] [p'.Means Q] (hNE : ↑N ⊆ E := by solve_ndisj) :
    L.untilIPers s N k p p' ⊢ Obl.assigned k (Qp.half 1) -∗
      L.fupdAt G E (E \ ↑N) iprop(P G ∗ ∀ (par : Parent) (K : OblIds), ⌜k ∈ K⌝ →
        Par.kids par K -∗ oblKids k ∅ -∗ Q G -∗ ∀ E' : NSet Name, L.mupdAt G E' E'
          (L.fupdAt G (E \ ↑N) E iprop(Q G ∗ Par.kids par (K.erase k) ∗ Obl.discharged k))) := by
  rw [Level.untilIPers_eq, Level.untilIPersAs_eq]
  iintro #U Oa
  iapply untilIGuarPers_discharge (L.untilContent_dec s k p p' G) hNE $$ U Oa
  iapply L.guarAt_canon s p' G

/-! ### Finally

The rules of an until apply to a finally as they stand; these are the ones whose left meaning,
`True`, is dropped. -/

/-- A finally on the obligation `k`, held in full, from the whole assignment of `k`. -/
theorem Level.finallyI_init (s : Ordinal.{0}) (N : Namespace) (p' : Code L) :
    Obl.assigned k 1 ⊢ L.mupdAt G E E (L.finallyI s N k 1 p') := by
  iintro Oa
  iapply Level.untilI_init s N (Code.pure True) p' $$ Oa
  ipureintro
  trivial

/-- `Level.untilI_alloc` with the right to turn the new obligation into a finally. -/
theorem Level.finallyI_alloc (par : Parent) (K D : OblIds) (ℓ : Layer) (μ : Measure) :
    Par.le par ℓ ⊢@{iProp B GF} Par.kids par K -∗ Par.bill par D -∗
      L.mupdAt G E E iprop(∃ k : OblId, ⌜k ∉ K⌝ ∗ Par.kids par (K.insert k) ∗
        Par.bill par (D.insert k) ∗ oblKids k ∅ ∗ Obl.fuel k ℓ μ ∗ Wit.layer k ℓ ∗
        ∀ (E' : NSet Name) (s : Ordinal.{0}) (N : Namespace) (p' : Code L),
          L.mupdAt G E' E' (L.finallyI s N k 1 p')) := by
  iintro Hl Kp HD
  imod Level.untilI_alloc (E := E) par K D ℓ μ $$ Hl Kp HD with ⟨%k, %hk, Kp, HD, Kk, F, #W, U⟩
  imodintro
  iexists k
  iframe Kp HD Kk F W
  isplitr
  · ipureintro
    exact hk
  iintro %E' %s %N' %p'
  iapply U $$ %E' %s %N' %(Code.pure True) %p'
  ipureintro
  trivial

/-- Opening a finally held in full: the whole assignment, with the closing. -/
theorem Level.finallyI_acc_assigned (hNE : ↑N ⊆ E := by solve_ndisj) :
    L.finallyI s N k 1 p' ⊢ L.fupdAt G E (E \ ↑N) iprop(Obl.assigned k 1 ∗
      (Obl.variant k iprop(True) (untilDischarged s k (L.canon s p')) -∗
        L.fupdAt G (E \ ↑N) E iprop(Obl.assigned k (Qp.half 1) -∗ L.finallyI s N k 1 p'))) := by
  iintro U
  imod Level.untilI_acc_assigned (P := fun _ => iprop(True)) hNE $$ U with ⟨⟨Oa, -⟩, ACC⟩
  imodintro
  iframe Oa ACC

/-- Discharge of a finally: open it, then discharge the leaf obligation `k` with the right
meaning. -/
theorem Level.finallyI_discharge [p'.Means Q] (hNE : ↑N ⊆ E := by solve_ndisj) :
    L.finallyI s N k 1 p' ⊢ L.fupdAt G E (E \ ↑N) iprop(∀ (par : Parent) (K : OblIds),
      ⌜k ∈ K⌝ → Par.kids par K -∗ oblKids k ∅ -∗ Q G -∗ ∀ E' : NSet Name, L.mupdAt G E' E'
        (L.fupdAt G (E \ ↑N) E iprop(Q G ∗ Par.kids par (K.erase k) ∗ Obl.discharged k))) := by
  iintro U
  imod Level.untilI_discharge (P := fun _ => iprop(True)) hNE $$ U with ⟨-, H⟩
  imodintro
  iexact H

/-- Discharge of a finally with the right meaning at hand, in one model update. -/
theorem Level.finallyI_discharge_mupd [p'.Means Q] (par : Parent) (K : OblIds) (hk : k ∈ K)
    (hNE : ↑N ⊆ E := by solve_ndisj) :
    Par.kids par K ⊢ oblKids k ∅ -∗ L.finallyI s N k 1 p' -∗ Q G -∗
      L.mupdAt G E E iprop(Q G ∗ Par.kids par (K.erase k) ∗ Obl.discharged k) := by
  iintro Kp Kk U HQ
  imod Level.untilI_discharge_mupd (P := fun _ => iprop(True)) par K hk hNE $$ Kp Kk U HQ
    with ⟨-, H⟩
  imodintro
  iexact H

/-! ### Sets and forests of untils -/

section Sets
variable {Ks : OblIds} {E' : NSet Name} {Ns : OblId → Namespace} {ps ps' : OblId → Code L}
  {Ps Qs : OblId → L.PredK}

/-- Opening the invariants of a finite set of untils held in full, whose namespaces are pairwise
disjoint and outside `E'`, with one closing for all. -/
theorem Level.untilI_acc_assigned_set [∀ k, (ps k).Means (Ps k)] (hE' : E' ⊆ E)
    (hN : ∀ k, k ∈ Ks → ↑(Ns k) ⊆ E \ E')
    (hdisj : ∀ k k', k ∈ Ks → k' ∈ Ks → k ≠ k' → (↑(Ns k) : NSet Name) ## ↑(Ns k')) :
    ([∗set] k ∈ Ks, L.untilI s (Ns k) k 1 (ps k) (ps' k)) ⊢ L.fupdAt G E E'
      iprop(([∗set] k ∈ Ks, Obl.assigned k 1 ∗ Ps k G) ∗
        (([∗set] k ∈ Ks, Obl.variant k (Ps k G) (untilDischarged s k (L.canon s (ps' k)))) -∗
          L.fupdAt G E' E iprop([∗set] k ∈ Ks, Obl.assigned k (Qp.half 1) -∗
            L.untilI s (Ns k) k 1 (ps k) (ps' k)))) := by
  simp only [Level.untilI_eq, Level.untilIAs_eq]
  exact untilIGuar_acc_assigned_set (fun k => L.untilContent_dec s k (ps k) (ps' k) G) hE' hN
    hdisj

/-- The opening of a set of untils whose namespaces `N₀.@k` lie below `N₀`. -/
theorem Level.untilI_acc_assigned_set_ndot [∀ k, (ps k).Means (Ps k)] {N₀ : Namespace}
    (hN : ↑N₀ ⊆ E) :
    ([∗set] k ∈ Ks, L.untilI s (N₀.@k) k 1 (ps k) (ps' k)) ⊢ L.fupdAt G E (E \ ↑N₀)
      iprop(([∗set] k ∈ Ks, Obl.assigned k 1 ∗ Ps k G) ∗
        (([∗set] k ∈ Ks, Obl.variant k (Ps k G) (untilDischarged s k (L.canon s (ps' k)))) -∗
          L.fupdAt G (E \ ↑N₀) E iprop([∗set] k ∈ Ks, Obl.assigned k (Qp.half 1) -∗
            L.untilI s (N₀.@k) k 1 (ps k) (ps' k)))) :=
  have ⟨hE', hNk, hdisj⟩ := ndot_masks hN
  Level.untilI_acc_assigned_set hE' (fun k _ => hNk k) fun k k' _ _ => hdisj k k'

/-- Opening the invariants of a finite set of untils whose namespaces `N₀.@k` lie below `N₀`,
from their persistent parts and the users' halves: the whole assignments, the left meanings
dropped, and one closing for all. -/
theorem Level.untilIPers_acc_assigned_set_ndot [∀ k, (ps k).Means (Ps k)] {N₀ : Namespace}
    (hN : ↑N₀ ⊆ E) :
    ([∗set] k ∈ Ks, Obl.assigned k (Qp.half 1) ∗ L.untilIPers s (N₀.@k) k (ps k) (ps' k)) ⊢
      L.fupdAt G E (E \ ↑N₀) iprop(([∗set] k ∈ Ks, Obl.assigned k 1) ∗
        (([∗set] k ∈ Ks, Obl.variant k (Ps k G) (untilDischarged s k (L.canon s (ps' k)))) -∗
          L.fupdAt G (E \ ↑N₀) E emp)) := by
  simp only [Level.untilIPers_eq, Level.untilIPersAs_eq]
  exact untilIGuarPers_acc_assigned_set_ndot (fun k => L.untilContent_dec s k (ps k) (ps' k) G)
    hN

/-- The guarantees of the canonical properties of a set of right codes, beside `Φ`. -/
private theorem bigSepS_guarAt_canon [∀ k, (ps' k).Means (Qs k)] (Φ : OblId → iProp B GF) :
    ([∗set] k ∈ Ks, Φ k) ⊢ [∗set] k ∈ Ks, L.guarAt G s (Qs k G) (L.canon s (ps' k)) ∗ Φ k :=
  bigSepS_mono_of_forall fun k => emp_sep.2.trans (sep_mono_left (L.guarAt_canon s (ps' k) G))

/-- The records of the right codes of a set of discharged obligations, from one resource `X`,
given back, that implies the meaning of each of them by its own wand. -/
theorem Level.untilI_record_discharged_set [∀ k, (ps' k).Means (Qs k)] {Ps₁ : OblId → iProp B GF}
    (E : NSet Name) {X : iProp B GF} :
    ([∗set] k ∈ Ks, Obl.discharged k ∗ (X -∗ Qs k G)) ⊢ X -∗ L.mupdAt G E E iprop(X ∗
      [∗set] k ∈ Ks, Obl.variant k (Ps₁ k) (untilDischarged s k (L.canon s (ps' k)))) :=
  (bigSepS_guarAt_canon _).trans (untilIGuar_record_discharged_set E)

/-- The discharge of a forest of untils whose invariants are open, in one model update at any
mask, with one resource `X`, given back, that implies each right meaning by its own wand. -/
theorem Level.untilI_discharge_opened_forest [∀ k, (ps' k).Means (Qs k)]
    {Ps₁ : OblId → iProp B GF} (E : NSet Name) (pars : List Parent) (K : Parent → OblIds)
    (kids : OblId → OblIds) (hclosed : ∀ k, k ∈ Ks → kids k ⊆ Ks)
    (hcovered : ∀ x, x ∈ Ks → (∃ par, par ∈ pars ∧ x ∈ K par) ∨ ∃ k, k ∈ Ks ∧ x ∈ kids k)
    {X : iProp B GF} :
    ([∗list] par ∈ pars, Par.kids par (K par)) ⊢
      ([∗set] k ∈ Ks, Obl.assigned k 1 ∗ oblKids k (kids k) ∗ (X -∗ Qs k G)) -∗ X -∗
        L.mupdAt G E E iprop(X ∗ ([∗list] par ∈ pars, Par.kids par (K par \ Ks)) ∗
          [∗set] k ∈ Ks, Obl.discharged k ∗
            Obl.variant k (Ps₁ k) (untilDischarged s k (L.canon s (ps' k)))) := by
  iintro Hps HS
  iapply untilIGuar_discharge_opened_forest E pars K kids hclosed hcovered $$ Hps
  iapply bigSepS_guarAt_canon $$ HS

/-- The discharge of a forest of untils whose invariants are open, where the parents `pars` end
without children. -/
theorem Level.untilI_discharge_opened_forest_all [∀ k, (ps' k).Means (Qs k)]
    {Ps₁ : OblId → iProp B GF} (E : NSet Name) (pars : List Parent) (K : Parent → OblIds)
    (kids : OblId → OblIds) (hK : ∀ par, par ∈ pars → K par ⊆ Ks)
    (hclosed : ∀ k, k ∈ Ks → kids k ⊆ Ks)
    (hcovered : ∀ x, x ∈ Ks → (∃ par, par ∈ pars ∧ x ∈ K par) ∨ ∃ k, k ∈ Ks ∧ x ∈ kids k)
    {X : iProp B GF} :
    ([∗list] par ∈ pars, Par.kids par (K par)) ⊢
      ([∗set] k ∈ Ks, Obl.assigned k 1 ∗ oblKids k (kids k) ∗ (X -∗ Qs k G)) -∗ X -∗
        L.mupdAt G E E iprop(X ∗ ([∗list] par ∈ pars, Par.kids par ∅) ∗
          [∗set] k ∈ Ks, Obl.discharged k ∗
            Obl.variant k (Ps₁ k) (untilDischarged s k (L.canon s (ps' k)))) := by
  iintro Hps HS
  iapply untilIGuar_discharge_opened_forest_all E pars K kids hK hclosed hcovered $$ Hps
  iapply bigSepS_guarAt_canon $$ HS

/-- The discharge of a forest of untils whose invariants are open, below the threads `js`, which
end without children. -/
theorem Level.untilI_discharge_opened_forest_threads [∀ k, (ps' k).Means (Qs k)]
    {Ps₁ : OblId → iProp B GF} (E : NSet Name) (js : List ThreadId) (K : ThreadId → OblIds)
    (kids : OblId → OblIds) (hK : ∀ j, j ∈ js → K j ⊆ Ks) (hclosed : ∀ k, k ∈ Ks → kids k ⊆ Ks)
    (hcovered : ∀ x, x ∈ Ks → (∃ j, j ∈ js ∧ x ∈ K j) ∨ ∃ k, k ∈ Ks ∧ x ∈ kids k)
    {X : iProp B GF} :
    ([∗list] j ∈ js, thKids j (K j)) ⊢
      ([∗set] k ∈ Ks, Obl.assigned k 1 ∗ oblKids k (kids k) ∗ (X -∗ Qs k G)) -∗ X -∗
        L.mupdAt G E E iprop(X ∗ ([∗list] j ∈ js, thKids j ∅) ∗
          [∗set] k ∈ Ks, Obl.discharged k ∗
            Obl.variant k (Ps₁ k) (untilDischarged s k (L.canon s (ps' k)))) := by
  iintro Hjs HS
  iapply untilIGuar_discharge_opened_forest_threads E js K kids hK hclosed hcovered $$ Hjs
  iapply bigSepS_guarAt_canon $$ HS

/-- The discharge of a forest of untils below the threads `js` from their persistent parts and
the users' halves, in one model update, with one resource `X`, given back, that entails each
right meaning; the threads end without children. -/
theorem Level.untilIPers_discharge_forest_threads [∀ k, (ps' k).Means (Qs k)] {N₀ : Namespace}
    (hN : ↑N₀ ⊆ E) (js : List ThreadId) (Kj : ThreadId → OblIds) (kids : OblId → OblIds)
    (hK : ∀ j, j ∈ js → Kj j ⊆ Ks) (hclosed : ∀ k, k ∈ Ks → kids k ⊆ Ks)
    (hcovered : ∀ x, x ∈ Ks → (∃ j, j ∈ js ∧ x ∈ Kj j) ∨ ∃ k, k ∈ Ks ∧ x ∈ kids k)
    {X : iProp B GF} (hX : ∀ k, X ⊢ Qs k G) :
    ([∗list] j ∈ js, thKids j (Kj j)) ⊢
      ([∗set] k ∈ Ks, Obl.assigned k (Qp.half 1) ∗ oblKids k (kids k) ∗
        L.untilIPers s (N₀.@k) k (ps k) (ps' k)) -∗ X -∗
      L.mupdAt G E E iprop(X ∗ ([∗list] j ∈ js, thKids j ∅) ∗ [∗set] k ∈ Ks, Obl.discharged k) := by
  simp only [Level.untilIPers_eq, Level.untilIPersAs_eq]
  iintro Hjs HS HX
  iapply untilIGuarPers_discharge_forest_threads (G₁ := fun k => L.canon s (ps k))
    (fun k => L.untilContent_dec s k (ps k) (ps' k) G (P := (ps k).pred)) hN js Kj kids hK
    hclosed hcovered $$ Hjs [HS] HX
  iapply bigSepS_mono_of_forall ?_ $$ HS
  intro k
  iintro H
  iframe H
  iapply guarAt_of_entails (hX k)
  iapply L.guarAt_canon s (ps' k) G

end Sets

/-! ### An until registered with chosen trace properties -/

section UntilAs
variable {R : iProp B GF} {T₁ T₂ : TrProp (EventCfg Expr State Event)}

/-- The persistent part of an until registered with `T₁` and `T₂` on the obligation `k`, with the
user's half of `k`, from the whole assignment of `k`, the meaning of its left code and the
guarantee of `T₁` by that meaning, registered at the level `s`. -/
theorem Level.untilIPersAs_init (s : Ordinal.{0}) (N : Namespace) (p : Code L) [p.Means P]
    (T₁ T₂ : TrProp (EventCfg Expr State Event)) :
    Obl.assigned k 1 ⊢ L.guarAt G s (P G) T₁ -∗ P G -∗
      L.mupdAt G E E iprop(Obl.assigned k (Qp.half 1) ∗ L.untilIPersAs s N k p T₁ T₂) := by
  rw [Level.untilIPersAs_eq]
  exact untilIGuarPers_init (p.dec_means G) (L.untilContentAs_dec s k p T₂ G)

omit [Fairness.Assumptions Idx Expr State] in
/-- Reading the left meaning of an until registered with chosen properties from its persistent
part and a share, which is given back at once, with the closing. -/
theorem Level.untilIPersAs_acc {q : Qp} [p.Means P] (hNE : ↑N ⊆ E := by solve_ndisj) :
    L.untilIPersAs s N k p T₁ T₂ ⊢ Obl.assigned k q -∗
      L.fupdAt G E (E \ ↑N)
        iprop(Obl.assigned k q ∗ (P G ∗ (P G -∗ L.fupdAt G (E \ ↑N) E emp))) := by
  rw [Level.untilIPersAs_eq]
  exact untilIGuarPers_acc (L.untilContentAs_dec s k p T₂ G) hNE

/-- The discharge of an until registered with chosen properties from its persistent part, the
user's half and the children, at once, with a resource `R` that guarantees `T₂`, which is given
back; the left meaning is dropped. -/
theorem Level.untilIPersAs_discharge_drop (par : Parent) (K : OblIds) (hk : k ∈ K)
    (hNE : ↑N ⊆ E := by solve_ndisj) :
    L.untilIPersAs s N k p T₁ T₂ ⊢ Obl.assigned k (Qp.half 1) -∗ Par.kids par K -∗
      oblKids k ∅ -∗ L.guarAt G s R T₂ -∗ R -∗
      L.mupdAt G E E iprop(R ∗ Par.kids par (K.erase k) ∗ Obl.discharged k) := by
  rw [Level.untilIPersAs_eq]
  exact untilIGuarPers_discharge_drop (L.untilContentAs_dec s k p T₂ G (P := p.pred)) par K hNE hk

/-- The discharge of an until registered with chosen properties from its persistent part and the
user's half, in the shape of a step: the left meaning is returned, then the obligation is
discharged with a resource `R` that guarantees `T₂`, which is given back. -/
theorem Level.untilIPersAs_discharge [p.Means P] (hNE : ↑N ⊆ E := by solve_ndisj) :
    L.untilIPersAs s N k p T₁ T₂ ⊢ Obl.assigned k (Qp.half 1) -∗ L.guarAt G s R T₂ -∗
      L.fupdAt G E (E \ ↑N) iprop(P G ∗ ∀ (par : Parent) (K : OblIds), ⌜k ∈ K⌝ →
        Par.kids par K -∗ oblKids k ∅ -∗ R -∗ ∀ E' : NSet Name, L.mupdAt G E' E'
          (L.fupdAt G (E \ ↑N) E iprop(R ∗ Par.kids par (K.erase k) ∗ Obl.discharged k))) := by
  rw [Level.untilIPersAs_eq]
  exact untilIGuarPers_discharge (L.untilContentAs_dec s k p T₂ G) hNE

end UntilAs

end Until

/-! ## The invariant of an obligation -/

section OblInv
variable {TyCode : Type 3} {El : Type 3 → TyCode → Type 3} [Connectives L El]

/-- Allocating the invariant of an obligation from the variant of the meanings of its codes. -/
theorem Level.oblInv_alloc (N : Namespace) (k : OblId) (p p' : Code L) [hp : p.Means P]
    [hp' : p'.Means Q] :
    Obl.variant k (P G) (Q G) ⊢ L.fupdAt G E E (L.oblInv N k p p') := by
  obtain rfl := hp.pred_eq
  obtain rfl := hp'.pred_eq
  rw [Level.oblInv_eq]
  iintro V
  icases (Obl.variant_iff_content k _ _).1 $$ V with ⟨#He, HC⟩
  imod (Obl.contentCode k p p').handle_alloc G ↑N $$ HC with #H
  imodintro
  iframe He H

/-- Half of the assignment of `k` and the meaning of the left code allocate the invariant in its
assigned branch. -/
theorem Level.oblInv_alloc_assigned (N : Namespace) (k : OblId) (p p' : Code L) [p.Means P] :
    Obl.assigned k (Qp.half 1) ⊢ P G -∗ L.fupdAt G E E (L.oblInv N k p p') := by
  iintro Oa HP
  iapply Level.oblInv_alloc N k p p' (Q := p'.pred)
  iapply (Obl.variant_unfold k _ _).2
  ileft
  iframe Oa HP

/-- The discharge of `k` and the meaning of the right code allocate the invariant in its
discharged branch. -/
theorem Level.oblInv_alloc_discharged (N : Namespace) (k : OblId) (p p' : Code L) [p'.Means Q] :
    Obl.discharged k ⊢ Q G -∗ L.fupdAt G E E (L.oblInv N k p p') := by
  iintro #D HQ
  iapply Level.oblInv_alloc N k p p' (P := p.pred)
  iapply (Obl.variant_unfold k _ _).2
  iright
  iframe D HQ

/-- Opening the invariant of an obligation: the variant of the meanings of its codes, with the
update that closes it. -/
theorem Level.oblInv_acc [hp : p.Means P] [hp' : p'.Means Q] (hNE : ↑N ⊆ E := by solve_ndisj) :
    L.oblInv N k p p' ⊢ L.fupdAt G E (E \ ↑N)
      iprop(Obl.variant k (P G) (Q G) ∗ (Obl.variant k (P G) (Q G) -∗
        L.fupdAt G (E \ ↑N) E emp)) := by
  obtain rfl := hp.pred_eq
  obtain rfl := hp'.pred_eq
  rw [Level.oblInv_eq]
  iintro ⟨#He, #H⟩
  imod (Obl.contentCode k p p').handle_acc G hNE $$ H with ⟨HC, Hclose⟩
  imodintro
  isplitl [HC]
  · iapply (Obl.variant_iff_content k _ _).2
    iframe He HC
  · iintro V
    iapply Hclose
    icases (Obl.variant_iff_content k _ _).1 $$ V with ⟨-, HC⟩
    iexact HC

/-- Opening the invariant with a share of the assignment pins the assigned branch. -/
theorem Level.oblInv_acc_assigned [p.Means P] [p'.Means Q] (hNE : ↑N ⊆ E := by solve_ndisj) :
    L.oblInv N k p p' ⊢ L.fupdAt G E (E \ ↑N) iprop(∀ q, Obl.assigned k q -∗
      (Obl.assigned k q ∗ Obl.assigned k (Qp.half 1) ∗ P G) ∗
      (Obl.variant k (P G) (Q G) -∗ L.fupdAt G (E \ ↑N) E emp)) := by
  iintro I
  imod Level.oblInv_acc hNE $$ I with ⟨V, Hclose⟩
  imodintro
  iintro %q Oa
  iframe Hclose
  icases (Obl.variant_unfold k _ _).1 $$ V with (⟨Oa₂, HP⟩ | ⟨#D, -⟩)
  · iframe Oa Oa₂ HP
  · iexfalso
    iapply Obl.assigned_discharged_false k q $$ Oa D

/-- Opening the invariant with the discharge of `k` yields the meaning of the right code. -/
theorem Level.oblInv_acc_discharged [p.Means P] [p'.Means Q] (hNE : ↑N ⊆ E := by solve_ndisj) :
    L.oblInv N k p p' ⊢ L.fupdAt G E (E \ ↑N) iprop(Obl.discharged k -∗
      Q G ∗ (Obl.variant k (P G) (Q G) -∗ L.fupdAt G (E \ ↑N) E emp)) := by
  iintro I
  imod Level.oblInv_acc hNE $$ I with ⟨V, Hclose⟩
  imodintro
  iintro #D
  iframe Hclose
  icases (Obl.variant_unfold k _ _).1 $$ V with (⟨Oa, -⟩ | ⟨-, HQ⟩)
  · iexfalso
    iapply Obl.assigned_discharged_false k _ $$ Oa D
  · iexact HQ

end OblInv

/-! ## The guarantees -/

section Guarantees
variable {t : Ordinal.{0}} {T T₁ T₂ : TrProp (EventCfg Expr State Event)}

/-- An always registered with `T` at the level `s` guarantees, at a higher level, `T` at every
position. -/
theorem Level.guar_alwaysIAs (hst : s < t) :
    ⊢ L.guarAt G t (L.alwaysIAs s N p T) (□ₜ T) := by
  rw [Level.alwaysIAs_eq]
  exact guarAt_alwaysIGuarAt hst

/-- An always at the level `s` guarantees, at a higher level, the canonical property of its code
at every position. -/
theorem Level.guar_alwaysI (hst : s < t) :
    ⊢ L.guarAt G t (L.alwaysI s N p) (□ₜ L.canon s p) := by
  rw [Level.alwaysI_eq]; exact Level.guar_alwaysIAs hst

/-- An always guarantees at every position what the meaning of its code guarantees at every
knowledge. -/
theorem Level.guar_alwaysI_valid [p.Means P] (hst : s < t) (hT : ∀ G, ⊢ L.guarAt G s (P G) T) :
    ⊢ L.guarAt G t (L.alwaysI s N p) (□ₜ T) :=
  (Level.guar_alwaysI hst).trans (guarAt_weaken (TrProp.always_mono (Level.canon_le hT)))

variable {TyCode : Type 3} {El : Type 3 → TyCode → Type 3} [Connectives L El]

/-- An until registered with `T₁` and `T₂` at the level `s` guarantees `T₁ Uₜ T₂` at every
level above. -/
theorem Level.guar_untilIAs {t : Ordinal.{0}} {q : Qp} (hst : s < t) :
    ⊢ L.guarAt G t (L.untilIAs s N k q p T₁ T₂) (T₁ Uₜ T₂) := by
  rw [Level.untilIAs_eq]
  exact guarAt_untilIGuar (L.untilContentAs_dec s k p T₂ G (P := p.pred)) hst

/-- An until at the level `s` guarantees, at a higher level, the canonical property of its left
code until that of its right code. -/
theorem Level.guar_untilI (hst : s < t) :
    ⊢ L.guarAt G t (L.untilI s N k q p p') (L.canon s p Uₜ L.canon s p') := by
  rw [Level.untilI_eq]; exact Level.guar_untilIAs hst

/-- An until guarantees what the meanings of its codes guarantee at every knowledge. -/
theorem Level.guar_untilI_valid [p.Means P] [p'.Means Q] (hst : s < t)
    (hT₁ : ∀ G, ⊢ L.guarAt G s (P G) T₁) (hT₂ : ∀ G, ⊢ L.guarAt G s (Q G) T₂) :
    ⊢ L.guarAt G t (L.untilI s N k q p p') (T₁ Uₜ T₂) :=
  (Level.guar_untilI hst).trans
    (guarAt_weaken (TrProp.until_mono (Level.canon_le hT₁) (Level.canon_le hT₂)))

/-- A finally at the level `s` guarantees, at a higher level, that the canonical property of its
code eventually holds. -/
theorem Level.guar_finallyI (hst : s < t) :
    ⊢ L.guarAt G t (L.finallyI s N k q p') (◇ₜ L.canon s p') :=
  (Level.guar_untilI hst).trans
    (guarAt_weaken (TrProp.until_mono (fun _ _ => trivial) fun _ h => h))

/-- A finally guarantees that what the meaning of its code guarantees at every knowledge
eventually holds. -/
theorem Level.guar_finallyI_valid [p'.Means Q] (hst : s < t)
    (hT : ∀ G, ⊢ L.guarAt G s (Q G) T) :
    ⊢ L.guarAt G t (L.finallyI s N k q p') (◇ₜ T) :=
  (Level.guar_finallyI hst).trans
    (guarAt_weaken (TrProp.until_mono (fun _ h => h) (Level.canon_le hT)))

/-- A done until guarantees, at a level not below `s`, any left property until the canonical
property of its right code at `s`. -/
theorem Level.guar_untilIDone [p'.Means Q] (hst : s ≤ t) (T₁ : TrProp (EventCfg Expr State Event)) :
    ⊢ L.guarAt G t (untilIDone k (Q G)) (T₁ Uₜ L.canon s p') :=
  (L.guarAt_canon s p' G).trans (guarAt_untilIDone hst T₁)

/-- A done until guarantees that the canonical property of its right code eventually holds. -/
theorem Level.guar_untilIDone_finally [p'.Means Q] (hst : s ≤ t) :
    ⊢ L.guarAt G t (untilIDone k (Q G)) (◇ₜ L.canon s p') :=
  Level.guar_untilIDone (p' := p') hst ⌜True⌝ₜ

end Guarantees

end Formula
end NoStepIndex
