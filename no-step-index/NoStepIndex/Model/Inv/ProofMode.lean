module

public import NoStepIndex.Model.Inv.Invariants
public import NoStepIndex.Model.Inv.Namespaces

/-! # The proof mode of invariants

Instances by which Iris-Lean's `iinv` opens the invariants of this package, as it opens Iris's:
- `iinv H with pat` opens the invariant `H` and destructs its body with `pat`;
- `iinv H with pat Hclose` also gives the closing update `Hclose`;
- `iinv N with …` finds the invariant of the namespace `N : Namespace` among the hypotheses.
The bound and the interpretation are those of the goal; the side condition `↑N ⊆ E` is closed by
`solve_ndisj`, or left as a goal, and `RankIn r β` by instance search.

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

-- The mask, the bound and the interpretation occur only in the outputs; the elimination of the
-- accessor in the goal fixes them, which the check of the order of synthesis does not see.
set_option synthInstance.checkSynthOrder false in
/-- The invariant at `x` is an accessor from the mask `E` to `E \ N` whose body is `D r x`. -/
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

-- As for `intoAcc_invAt`.
set_option synthInstance.checkSynthOrder false in
/-- The invariant with body `P` is an accessor whose body is `P` itself. Before `intoAcc_invAt`,
of which it is a case: at a decoder that does not read native labels the side condition
`ReadsNative D` is left, and `intoAcc_invAt` is not tried. -/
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
