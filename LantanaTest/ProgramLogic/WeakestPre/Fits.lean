/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ProgramLogic.WeakestPre.Fits
public import LantanaTest.ProgramLogic.WeakestPre.Lang

/-! # Tests of the fitting of the weakest precondition

At the language of workers and its closed base (`LantanaTest/ProgramLogic/WeakestPre/Lang.lean`),
whose ledger has the rank zero: under a decoder that fits below `b`, the weakest precondition
under `.rank b` fits at `b` and above, against the empty specification, a union with a
specification by triples, and a family; at a stratified decoder under `.rank 1` it fits at `1`
with no hypothesis left, rank inference gives it the rank `1`, and an invariant under `.rank 2`
stores it. See `Lantana/ProgramLogic/WeakestPre/Fits.lean`. -/

@[expose] public noncomputable section

namespace LantanaTest.ProgramLogic.WeakestPre.Fits

open Iris Iris.BI NoStepIndex Lantana Lantana.Model
open LantanaTest.ProgramLogic.WeakestPre.Lang
open Ordinals (Ordinal)

variable {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)] {U : Type 3 → Type 3} [InvIn GF U]
  {i : ThreadId} {E : NSet Name} {e : Exp}

/-! ## The ledger has the rank zero -/

/-- The parameters of a program of workers have the rank zero: the ledger holds bills and fuel,
cells of the model, and forked threads have the postcondition `True`. -/
instance ledgerRank : LProgramRank Base GF Exp St Unit Unit Rank.zero where
  fits_stateInterp _ _ _ :=
    Fits.bigSepL fun _ _ => Fits.exists fun _ => HasRank.fits_of_le (Std.le_refl _)
  fits_forkPost _ _ := fits_true _

/-! ## Under a decoder that fits below the bound -/

section Below

variable {d : Label Ordinal.{2} Base GF U → iProp Base GF} {b m : Ordinal.{2}} [DecBelow d b]
  {Φ : Unit → iProp Base GF}

/-- A closed program under `.rank b` fits at `b` where its postcondition does. -/
example (hb : Rank.zero < b) (hΦ : ∀ v, Fits b (Φ v)) :
    Fits b (plwp (.rank b) d ∅ ⊥ i E e Φ) :=
  fits_plwp hb (ledgerRank.mono (Rank.zero_le b)) (LCallSpec.PreservesFits.empty b) hΦ

/-- At every rank from `b` up. -/
example (hbm : b ≤ m) (hm : Rank.zero < m) (hΦ : ∀ v, Fits m (Φ v)) :
    Fits m (plwp (.rank b) d ∅ ⊥ i E e Φ) :=
  fits_plwp_of_le hbm hm (ledgerRank.mono (Rank.zero_le m)) (LCallSpec.PreservesFits.empty m) hΦ

/-- The call specification of one triple: a call of the worker `work 0` by a thread `j`, from
`True`, returns with `j` terminated. -/
abbrev finishSpec : LCallSpec Base GF Exp Unit :=
  LCallSpec.triples (α := Unit) (fun _ _ => iprop(True)) (fun _ => .work 0) (fun _ => ∅)
    (fun _ j _ => Th.done j)

/-- The triple preserves fitting at every rank: its pre- and postconditions have the rank
zero. -/
instance finishSpec_preservesFits (b : Ordinal.{2}) :
    (finishSpec (GF := GF)).PreservesFits b :=
  LCallSpec.PreservesFits.triples (fun _ _ => fits_true b)
    (fun _ _ _ => HasRank.fits_of_le (Rank.zero_le b))

/-- Against a union with the triple, found by instance search. -/
example (hb : Rank.zero < b) (hΦ : ∀ v, Fits b (Φ v)) :
    Fits b (plwp (.rank b) d (∅ ∪ finishSpec) ⊥ i E e Φ) :=
  fits_plwp hb (ledgerRank.mono (Rank.zero_le b)) inferInstance hΦ

/-- Against a family of triples whose tokens fit. -/
example (hb : Rank.zero < b) (tok : Nat → iProp Base GF) (htok : ∀ k, Fits b (tok k))
    (hΦ : ∀ v, Fits b (Φ v)) :
    Fits b (plwp (.rank b) d (LCallSpec.family tok fun _ => finishSpec) ⊥ i E e Φ) :=
  fits_plwp hb (ledgerRank.mono (Rank.zero_le b))
    (LCallSpec.PreservesFits.family htok fun _ => inferInstance) hΦ

end Below

/-! ## At a stratified decoder -/

section Stratified

variable {D : (r : Ordinal.{2}) → LabelAt Base GF U r → iProp Base GF} [Stratified D]

/-- At a stratified decoder, a worker under `.rank 1` fits at `1`, with no hypothesis left. -/
example (n : Nat) :
    Fits (Rank.succ Rank.zero)
      (plwp (.rank (Rank.succ Rank.zero)) (dec D) ∅ ⊥ i E (.work n) fun _ => iprop(True)) :=
  fits_plwp (Rank.lt_succ _) (ledgerRank.mono (Rank.zero_le _))
    (LCallSpec.PreservesFits.empty _) fun _ => fits_true _

/-- Rank inference gives a worker under `.rank 1` with a postcondition of rank zero the rank
`1`. -/
example (n : Nat) :
    HasRank (plwp (.rank (Rank.succ Rank.zero)) (dec D) ∅ ⊥ i E (.work n) fun _ => Th.done i)
      (Rank.succ Rank.zero) :=
  inferInstance

/-- Against the union with the triple too. -/
example (n : Nat) :
    HasRank (plwp (.rank (Rank.succ Rank.zero)) (dec D) (∅ ∪ finishSpec) ⊥ i E
      (.work n) fun _ => iprop(True)) (Rank.succ Rank.zero) :=
  inferInstance

/-- So an invariant under `.rank 2` stores a worker under `.rank 1`: a stored program is
allocated from the program itself. -/
example [NativeLabel U] [ReadsNative D] (N : NSet Name) [InfiniteNames N] (n : Nat) :
    plwp (.rank (Rank.succ Rank.zero)) (dec D) ∅ ⊥ i E (.work n) (fun _ => iprop(True)) ⊢
      fupd (.rank (Rank.succ (Rank.succ Rank.zero))) (dec D) E E
        (invP N (plwp (.rank (Rank.succ Rank.zero)) (dec D) ∅ ⊥ i E (.work n)
          fun _ => iprop(True))) :=
  invP_alloc N

end Stratified

end LantanaTest.ProgramLogic.WeakestPre.Fits
