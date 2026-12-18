module

public import NoStepIndex.Model.InvTower.Registry

/-! # What fits under a bound

Under the bound `.rank b`, over the cells of rank below `b`, the invariant machinery observes only
the world below `b` (`docs/two-foundations.md` §2): the atoms of those cells, world satisfaction
at a decoder that fits below `b` (`DecBelow`, `fits_wsat`), and masked updates at every mask
(`fits_fupd`), as the enabled tokens are kept at the rank zero. So a masked update under
`.rank b` can be stored in an invariant at `b` or above, and used under every larger bound
(`fupd_mono_bound`; `imod` takes it by `elimModal_fupd_bound`). Rank inference extends to masked
updates under `.rank b` (`HasRank.fupd`). Under the top nothing of the kind holds: a masked update
over all cells fits at no rank (`not_fits_fupd_top`), so what is stored is stated under a rank. -/

@[expose] public section

namespace NoStepIndex
open Iris Iris.BI Iris.ProofMode ORA Registry Iris.Std.LawfulSet

universe u v

variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)] {U : Type (max u v) → Type (max u v)} [InvIn GF U]

/-! ## Reuse under a larger bound -/

section MonoBound

variable {d : Label I B GF U → IProp I B GF} {β β' : Bound I} {E₁ E₂ E₃ : NSet Name}
  {P : IProp I B GF}

/-- A masked update under a bound is one under every larger bound, with both masks kept. -/
theorem fupd_mono_bound [h : BoundLe β β'] :
    fupd (below β) d E₁ E₂ P ⊢ fupd (below β') d E₁ E₂ P :=
  fupd_mono_domain h.subset

/-- `imod` on a masked update stated under a smaller bound, in a masked-update goal under a larger
one: the comparison of the bounds is the side condition, found by instance search. The instance
of one domain (`elimModal_fupd_fupd`) takes the case of equal bounds. -/
instance elimModal_fupd_bound (p : Bool) (io : InOut) (P Q : IProp I B GF) :
    ElimModal (BoundLe β β') p io false (fupd (below β) d E₁ E₂ P) P
      (fupd (below β') d E₁ E₃ Q) (fupd (below β') d E₂ E₃ Q) where
  elim_modal h := (sep_mono_left (intuitionisticallyIf_elim.trans
    (haveI := h; fupd_mono_bound))).trans <|
      fupd_frame_right.trans <| (fupd_mono wand_elim_right).trans fupd_trans

end MonoBound

/-! ## The atoms of the registry -/

section Atoms

variable {b : I} {k : IName I} {c : Label I B GF U} {N : NSet Name}

theorem rank_eq_of_tag_holds {w : World I B GF}
    (h : (Registry.tag (PROP := IProp I B GF) k c).holds w) : c.1 = k.1 :=
  (Pred.and_holds.mp h).1.1

theorem fits_tag (hk : k.1 < b) : Fits b (Registry.tag (PROP := IProp I B GF) k c) :=
  fits_pure_and fun (e : c.1 = k.1) => fits_tagAt (e ▸ hk) c.2

theorem fits_ownD (hk : k.1 < b) : Fits b (Registry.ownD (PROP := IProp I B GF) k) :=
  fits_ownIn (F := Over U RegF) hk _

/-- An invariant at a label of a rank below `b` fits at `b`, whatever its namespace. -/
theorem fits_inv (hc : c.1 < b) : Fits b (inv (PROP := IProp I B GF) N c) :=
  Fits.exists fun _ => fits_pure_sep fun _ => fits_pure_and fun _ => fits_tagAt hc c.2

end Atoms

/-! ## World satisfaction and masked updates -/

section WSat

variable {d : Label I B GF U → IProp I B GF} {b : I} {k : IName I} {S : NSet (IName I)}
  {E₁ E₂ : NSet Name} {P : IProp I B GF}

theorem fits_wsatEntry [DecBelow d b] (hk : k.1 < b) : Fits b (wsatEntry d k) := by
  refine Fits.exists fun c => ?_
  by_cases e : c.1 = k.1
  · exact (fits_tag hk).sep (((DecBelow.fits c (e ▸ hk)).sep (fits_ownD hk)).or
      (fits_ownE (Std.lt_of_le_of_lt (Rank.zero_le _) hk)))
  · exact fits_of_forall_not_holds
      (sep_not_holds_of_left fun _ hw => e (rank_eq_of_tag_holds hw)) b

theorem fits_wsat_of_subset [DecBelow d b] (hS : S ⊆ below (.rank b)) : Fits b (wsat S d) := by
  unfold wsat
  exact Fits.exists fun l => fits_pure_sep fun hl => (fits_pend hS).sep
    (Fits.bigSepL_mem fun _ k hk => fits_wsatEntry (mem_below_rank.1 (hS k (hl.2 k hk))))

theorem fits_wsat [DecBelow d b] : Fits b (wsat (below (.rank b)) d) :=
  fits_wsat_of_subset subset_refl

/-- A masked update over a domain whose world satisfaction fits at `b`, with a postcondition that
fits at `b`, fits at `b`, at every mask: the enabled tokens fit at every rank above zero. -/
theorem fits_fupd_of_fits_wsat (hw : Fits b (wsat S d)) (hb : Rank.zero < b) (hP : Fits b P) :
    Fits b (fupd S d E₁ E₂ P) :=
  (hw.sep (fits_ownE hb)).wand (hw.sep ((fits_ownE hb).sep hP)).bupd

/-- A masked update under `.rank b`, with a postcondition that fits at `b`, fits at `b`. -/
theorem fits_fupd [DecBelow d b] (hb : Rank.zero < b) (hP : Fits b P) :
    Fits b (fupd (below (.rank b)) d E₁ E₂ P) :=
  fits_fupd_of_fits_wsat fits_wsat hb hP

end WSat

/-! ## Rank inference for masked updates -/

namespace HasRank

variable {d : Label I B GF U → IProp I B GF} {b r t : I} {E₁ E₂ : NSet Name} {P : IProp I B GF}

instance fupd [DecBelow d b] [HasRank P r] [h : RankLe (Rank.succ Rank.zero) b]
    [e : RankEq (max b r) t] : HasRank (NoStepIndex.fupd (below (.rank b)) d E₁ E₂ P) t :=
  ⟨e.eq ▸ fits_fupd_of_fits_wsat (fits_wsat.mono Std.left_le_max)
    (Std.lt_of_lt_of_le (Rank.succ_le_iff.1 h.le) Std.left_le_max) (fits_of_le Std.right_le_max)⟩

end HasRank

/-! ## The limit: a masked update over all cells fits at no rank -/

section Limit

variable {d : Label I B GF U → IProp I B GF} {E₁ E₂ : NSet Name}

/-- The unregistered cell `(r, i)`, owned alone, refutes world satisfaction over a domain that has
that cell: the cell is unregistered there too, or registered, with a tag. -/
private theorem fresh_wsat {S : NSet (IName I)} {r : I} {i : Name} (hk : (r, i) ∈ S) :
    ownIn (F := Over U RegF) r (Cells.single i (Cell.fresh : Cell (LabelAt B GF U r))) ∗
      wsat S d ⊢ (False : IProp I B GF) := by
  unfold wsat
  iintro ⟨Hf, %l, %hl, Hp, Hl⟩
  by_cases hkl : (r, i) ∈ l
  · icases BigSepL.bigSepL_mem_acc (Φ := wsatEntry d) hkl $$ Hl with ⟨⟨%c, #Ht, -⟩, -⟩
    obtain ⟨s, x⟩ := c
    ihave %hs := tag_admits $$ Ht
    change s = r at hs
    subst s
    ihave Ht := tag_mk.1 $$ Ht
    ihave %hv := (ownOf_op.2.trans ownOf_valid :
      ownIn (F := Over U RegF) r (Cells.single i Cell.fresh) ∗
        ownIn (F := Over U RegF) r (Cells.single i (Cell.tag x)) ⊢ _) $$ [$Hf Ht]
    · unfold tagAt; iexact Ht
    rw [discreteFunSingleton_op_eq, discreteFunSingleton_valid_iff] at hv
    exact (Cell.not_valid_fresh_op_tag x hv).elim
  · ihave %hv := ownGhostIn_ownIn_valid (F := Over U RegF) (r := r) $$ [$Hp $Hf]
    have hv' := hv i
    rw [DiscreteFun.op_apply, pendAt_apply_fresh hk (fun h => hkl (mem_ofList.2 h))] at hv'
    simp only [discreteFunSingleton_self] at hv'
    exact (Cell.not_valid_fresh_op_fresh hv').elim

/-- A masked update to `False` over a domain with a cell of rank `r ≥ b` does not fit at `b`: it
holds vacuously at the point world of that cell unregistered, and not at the unit world
(`fupd_soundness_mask`). -/
theorem not_fits_fupd_of_mem {S : NSet (IName I)} {b r : I} {i : Name} (hk : (r, i) ∈ S)
    (hb : b ≤ r) : ¬Fits b (fupd S d E₁ E₂ iprop(⌜False⌝)) := by
  refine fun h => not_fits_of_point
    (a := Component.inj (Cells.single i (Cell.fresh : Cell (LabelAt B GF U r)))) ?_ (fun hu => ?_)
    (h.mono hb)
  · refine (?_ : ownIn (F := Over U RegF) r (Cells.single i Cell.fresh) ⊢ _) _
      (ownOf_holds_inj
        ((discreteFunSingleton_valid_iff _).2 (valid_op_left Cell.fresh_op_en_valid)))
    unfold fupd
    iintro Hf ⟨Hw, -⟩
    iexfalso
    iapply fresh_wsat hk $$ [$Hf $Hw]
  · have h₀ : ⊢ fupd S d E₁ E₂ (iprop(⌜False⌝) : IProp I B GF) := Pred.emp_entails_iff.2 hu
    have h₁ : ⊢ fupd S d NSet.univ E₂ (iprop(⌜False⌝) : IProp I B GF) :=
      (fupd_ownE_diff (NSet.subset_univ E₁)).trans <| fupd_elim <|
        (Affine.affine (P := iprop(ownE (NSet.univ \ E₁)))).trans h₀
    exact fupd_soundness_mask (b := (unit : B)) unit_valid
      ((Affine.affine (P := ownBase (unit : B))).trans h₁)

/-- **The limit.** A masked update under the top, to `False`, from any mask to any mask, at any
decoder, fits at no rank: what is stored is stated under a rank. -/
theorem not_fits_fupd_top (b : I) : ¬Fits b (fupd (below ⊤) d E₁ E₂ iprop(⌜False⌝)) :=
  not_fits_fupd_of_mem (i := 0) (below_top (I := I) ▸ NSet.mem_univ (b, 0)) (Std.le_refl b)

end Limit

end NoStepIndex

end
