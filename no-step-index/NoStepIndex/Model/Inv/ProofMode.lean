module

public import NoStepIndex.Model.Inv.Invariants
public import NoStepIndex.Model.Inv.Namespaces

/-! # The proof mode of invariants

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
eliminates an accessor (`elimAcc_fupd`, in `Model/Inv/FUpd.lean` with the other instances of the
masked update); a weakest-precondition goal does too (`ProgramLogic/WeakestPre/`). With a closing
pattern, `iinv` takes the accessor's update as a modality, by the `ElimModal` instances of the goal
(`elimModal_fupd_fupd`).

The side conditions of the proof mode try `solve_ndisj` in the namespace `NoStepIndex` (by the
extension of `trivial` beside it, in `Model/Inv/Namespaces.lean`): `↑N ⊆ E` is closed when
`solve_ndisj` closes it, and left as a goal otherwise.

## Main statements
`intoInv_invAt`, `intoAcc_invAt`, `intoAcc_invP` -/

@[expose] public section

namespace NoStepIndex
open Iris Iris.BI Iris.ProofMode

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
`intoAcc_invAt`, of which it is a case; at a decoder that does not read native labels the side
condition `ReadsNative D` is left, and `intoAcc_invAt` is not tried. -/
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

end NoStepIndex

end
