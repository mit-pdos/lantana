module

public import NoStepIndex.Model.Inv.Invariants
public import NoStepIndex.Model.Inv.Namespaces

/-! # The proof mode of invariants and of wands under the masked update

Instances of Iris-Lean's classes of accessors (`Iris/ProofMode/Classes.lean`) by which its own
`iinv` opens the invariants of this package, as it opens Iris's: `iinv H with pat` opens the
invariant `H` and destructs its body with `pat`, and `iinv H with pat Hclose` also gives the
closing update `Hclose`; `iinv N with …` finds the invariant of the namespace `N : Namespace`
among the hypotheses (`intoInv_invAt`).

An invariant is an accessor (`IntoAcc`): from the mask `E`, a masked update to `E \ N` that gives
the body, with a closing update back to `E` (`intoAcc_invAt`, `intoAcc_invP`: the rules
`invAt_acc` and `invP_acc`). The bound `β` and the interpretation `D` of the decoder `dec D` are
those of the goal; the side condition is the inclusion `N ⊆ E` with what the rule takes by
instance search, `RankIn r β` (and `ReadsNative D` for `invP`), which Iris-Lean's side-condition
solver proves by instance search once the goal has fixed `β` and `D`. A masked-update goal
eliminates an accessor (`elimAcc_fupd`, Iris's `elim_acc_fupd`); a weakest-precondition goal at an
atomic expression does too (`ProgramLogic/WeakestPre/`). With a closing pattern, `iinv` takes the
accessor's update as a modality, by the `ElimModal` instances of the goal (`elimModal_fupd_fupd`).

The side conditions of the proof mode try `solve_ndisj`, as Iris's do (the extension of `trivial`
below): `↑N ⊆ E` is closed when `solve_ndisj` closes it, and left as a goal otherwise.

A wand is one between masked updates (`intoWand_fupd_args`, Iris's `into_wand_fupd_args`), so
that `iapply HΦ` proves the masked update of the postcondition that the last step of a program
leaves, and `iframe` frames in the body of a masked update (`frame_fupd`).

## Main statements
`intoInv_invAt`, `intoAcc_invAt`, `intoAcc_invP`, `elimAcc_fupd`, `intoWand_fupd_args`,
`frame_fupd` -/

@[expose] public section

namespace NoStepIndex
open Iris Iris.BI Iris.ProofMode Iris.Std.LawfulSet

/-- The side conditions of the proof mode (Iris-Lean's `iSolveSidecondition`, which tries
`trivial`) try `solve_ndisj`, as Iris's `iSolveSidecondition` does: the masks and namespaces of
`iinv` and of the rules of invariants. -/
macro_rules | `(tactic| trivial) => `(tactic| solve_ndisj)

universe u v

variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)] {U : Type (max u v) → Type (max u v)} [InvIn GF U]

/-! ## Invariants are accessors -/

section Invariants

variable {N E : NSet Name} {r : I} {β : Bound I} {D : (r : I) → LabelAt B GF U r → IProp I B GF}

/-- `iinv N with …` opens the invariant of the namespace `↑N`, Iris-Lean's `Namespace`. -/
instance intoInv_invAt (N : Namespace) (x : LabelAt B GF U r) :
    IntoInv (invAt (↑N : NSet Name) r x) N := {}

-- The mask `E`, the bound `β` and the interpretation `D` occur only in the outputs, the updates
-- of the accessor; the elimination of the accessor in the goal (`ElimAcc`, by which
-- `elimInv_acc_with_close` and `elimInv_acc_without_close` open it) fixes them, which the check of
-- the order of synthesis does not see, as for Iris-Lean's `intoAcc_inv`.
set_option synthInstance.checkSynthOrder false in
/-- The invariant at the label `x` is an accessor from the mask `E` to `E \ N` whose body is
`D r x`, under the bound `β` at the decoder `dec D` of the goal (`invAt_acc`). -/
instance intoAcc_invAt (x : LabelAt B GF U r) :
    IntoAcc (X := Unit) (invAt N r x) (N ⊆ E ∧ RankIn r β) iprop(True)
      (fupd β (dec D) E (E \ N)) (fupd β (dec D) (E \ N) E)
      (fun _ => D r x) (fun _ => D r x) (fun _ => none) where
  into_acc := by
    dsimp only [accessor, Option.getD]
    iintro %⟨hNE, hr⟩ #Hinv -
    imod invAt_acc (D := D) (β := β) x hNE $$ Hinv with ⟨Hx, Hclose⟩
    imodintro
    iexists ()
    iframe Hx
    iexact Hclose

-- The mask, the bound and the interpretation are fixed by the elimination of the accessor in the
-- goal, as for `intoAcc_invAt`.
set_option synthInstance.checkSynthOrder false in
/-- The invariant with body `P` is an accessor from the mask `E` to `E \ N` whose body is `P`
itself, under an interpretation that reads the native labels (`invP_acc`). Before
`intoAcc_invAt`, of which it is a case. -/
instance (priority := high) intoAcc_invP [NativeLabel U] (P : IProp I B GF) [HasRank P r] :
    IntoAcc (X := Unit) (invP N P) (N ⊆ E ∧ RankIn r β ∧ ReadsNative D) iprop(True)
      (fupd β (dec D) E (E \ N)) (fupd β (dec D) (E \ N) E)
      (fun _ => P) (fun _ => P) (fun _ => none) where
  into_acc := by
    dsimp only [accessor, Option.getD]
    iintro %⟨hNE, hr, hD⟩ #Hinv -
    imod invP_acc (D := D) (β := β) hNE $$ Hinv with ⟨HP, Hclose⟩
    imodintro
    iexists ()
    iframe HP
    iexact Hclose

end Invariants

/-! ## Masked updates eliminate accessors -/

variable {β : Bound I} {d : Label I B GF U → IProp I B GF}

/-- An accessor from `E₁` to `E₂` in a masked-update goal from `E₁`: the goal becomes a masked
update at `E₂` that gives back the accessor's `β' x` (and its `mγ x`), as Iris's
`elim_acc_fupd`. -/
instance elimAcc_fupd {X : Type} {E₁ E₂ E : NSet Name} (α β' : X → IProp I B GF)
    (mγ : X → Option (IProp I B GF)) (Q : IProp I B GF) :
    ElimAcc True (fupd β d E₁ E₂) (fupd β d E₂ E₁) α β' mγ (fupd β d E₁ E Q)
      (fun x => fupd β d E₂ E₂ iprop(β' x ∗ (mγ x -∗? fupd β d E₁ E Q))) where
  elim_acc := by
    simp only [accessor, BIBase.wandM]
    iintro %_ Hinner >⟨%x, Hα, Hclose⟩
    ispecialize Hinner $$ %x Hα
    cases (mγ x) with simp_all
    | none =>
      imod Hinner with ⟨Hβ, Hfin⟩
      ispecialize Hclose $$ Hβ
      imod Hclose
      iexact Hfin
    | some p =>
      imod Hinner with ⟨Hβ, Hfin⟩
      ispecialize Hclose $$ Hβ
      imod Hclose
      iapply Hfin $$ Hclose

/-! ## Wands under a masked update -/

variable {E₁ E₂ : NSet Name}

-- The bound, the decoder and the masks are fixed by the slot of the mode `s`, which instance
-- search reads as an input; the check of the order of synthesis does not see it, as for
-- Iris-Lean's `intoWand_fupd_args`.
set_option synthInstance.checkSynthOrder false in
/-- A wand from `P` to `Q` is one from the masked update of `P` to that of `Q`, as Iris's
`into_wand_fupd_args`: `iapply HΦ` with `HΦ : P -∗ Φ v` in the goal `fupd β d E E (Φ v)`, which
the last step of a program leaves, leaves the masked update of `P`. -/
instance (priority := low) intoWand_fupd_args (p q : Bool) (s : WandMode.Side)
    (R P Q : IProp I B GF) [h : IntoWand p false R (.matching s) P Q] :
    IntoWand p q R (.matching s) (fupd β d E₁ E₂ P) (fupd β d E₁ E₂ Q) where
  into_wand := wand_intro_left <|
    (sep_mono intuitionisticallyIf_elim h.into_wand).trans <|
      fupd_frame_right.trans (fupd_mono wand_elim_right)

/-- `iframe` frames a hypothesis in the body of a masked-update goal, as Iris's `frame_fupd`. -/
@[ipm_backtrack]
instance frame_fupd (p : Bool) (R P Q : IProp I B GF) [h : Frame p R P Q] :
    Frame p R (fupd β d E₁ E₂ P) (fupd β d E₁ E₂ Q) where
  frame := fupd_frame_left.trans (fupd_mono h.frame)

end NoStepIndex

end
