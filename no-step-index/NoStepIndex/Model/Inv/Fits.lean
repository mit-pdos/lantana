module

public import NoStepIndex.Model.Inv.FUpd

/-! # What fits under a bound

Under the bound `.rank b`, over the cells of rank below `b`, the invariant machinery observes only
the world below `b` (`docs/two-foundations.md` §2): the atoms of those cells (`fits_tagAt`,
`fits_ownD`, `fits_pend`), the enabled tokens of every mask at every rank above zero, as they are
kept at the rank zero (`fits_ownE`), world satisfaction at a decoder that fits below `b`
(`DecBelow`, `fits_wsat`), and so masked updates at every mask (`fits_fupd`). A masked update
under `.rank b` can thus be stored in an invariant at `b` or above, and used under every larger
bound (`fupd_mono_bound`). Rank inference extends to masked updates under `.rank b`
(`HasRank.fupd`). Under the top nothing of the kind holds: a masked update over every cell fits
at no rank (`not_fits_fupd_top`, `Model/Inv/Limits.lean`). -/

@[expose] public section

namespace NoStepIndex
open Iris Iris.BI ORA Iris.Std.LawfulSet

universe u v

variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)] {U : Type (max u v) → Type (max u v)} [InvIn GF U]

/-! ## The atoms -/

section Atoms

variable {b r : I} {i : Name} {k : IName I} {E : NSet Name} {S A : NSet (IName I)}

theorem fits_tagAt (h : r < b) (x : LabelAt B GF U r) : Fits b (tagAt r i x : IProp I B GF) :=
  fits_ownIn h _

/-- The enabled tokens of a mask fit at every rank above zero, whatever the mask. -/
theorem fits_ownE (hb : Rank.zero < b) : Fits b (ownE E : IProp I B GF) :=
  fits_ownIn hb _

theorem fits_ownD (hk : k.1 < b) : Fits b (ownD k : IProp I B GF) :=
  fits_ownIn hk _

theorem fits_pend (h : S ⊆ below (.rank b)) : Fits b (pend S A : IProp I B GF) :=
  fits_ownGhostIn fun s hs =>
    funext fun i => ite_eq_right fun hS => hs (mem_below_rank.1 (h (s, i) hS.1))

end Atoms

/-! ## World satisfaction and masked updates -/

section WSat

variable {d : Label I B GF U → IProp I B GF} {b m : I} {k : IName I}
  {E₁ E₂ : NSet Name} {P : IProp I B GF}

/-- The entry of a cell of rank below `b` fits at `b`: its label is of the rank of the cell. -/
private theorem fits_wsatEntry [DecBelow d b] (hk : k.1 < b) : Fits b (wsatEntry d k) :=
  Fits.exists fun x => (fits_tagAt hk x).sep (((DecBelow.fits ⟨k.1, x⟩ hk).sep (fits_ownD hk)).or
    (fits_ownE (Std.lt_of_le_of_lt (Rank.zero_le _) hk)))

/-- World satisfaction over the cells under `.rank b`, at a decoder that fits below `b`, fits at
`b`. -/
theorem fits_wsat [DecBelow d b] : Fits b (wsat (below (.rank b)) d) := by
  unfold wsat
  exact Fits.exists fun l => fits_pure_sep fun hl => (fits_pend subset_refl).sep
    (Fits.bigSepL_mem fun _ k hk => fits_wsatEntry (mem_below_rank.1 (hl.2 k hk)))

/-- A masked update under `.rank b`, at a decoder that fits below `b`, fits at every rank `m` from
`b` up and above zero at which its postcondition fits, at every mask: world satisfaction fits at
`b`, and the enabled tokens at every rank above zero. -/
theorem fits_fupd_of_le [DecBelow d b] (hbm : b ≤ m) (hm : Rank.zero < m) (hP : Fits m P) :
    Fits m (fupd (.rank b) d E₁ E₂ P) :=
  have hw : Fits m (wsat (below (.rank b)) d) := fits_wsat.mono hbm
  (hw.sep (fits_ownE hm)).wand (hw.sep ((fits_ownE hm).sep hP)).bupd

/-- A masked update under `.rank b`, with a postcondition that fits at `b`, fits at `b`. -/
theorem fits_fupd [DecBelow d b] (hb : Rank.zero < b) (hP : Fits b P) :
    Fits b (fupd (.rank b) d E₁ E₂ P) :=
  fits_fupd_of_le (Std.le_refl b) hb hP

end WSat

/-! ## Rank inference for masked updates -/

namespace HasRank

variable {d : Label I B GF U → IProp I B GF} {b r t : I} {E₁ E₂ : NSet Name} {P : IProp I B GF}

instance fupd [DecBelow d b] [HasRank P r] [h : RankLe (Rank.succ Rank.zero) b]
    [e : RankEq (max b r) t] : HasRank (NoStepIndex.fupd (.rank b) d E₁ E₂ P) t :=
  ⟨e.eq ▸ fits_fupd_of_le Std.left_le_max
    (Std.lt_of_lt_of_le (Rank.succ_le_iff.1 h.le) Std.left_le_max) (fits_of_le Std.right_le_max)⟩

end HasRank

end NoStepIndex

end
