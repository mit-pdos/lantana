module

public import NoStepIndex.ProgramLogic.Formula.Invariants
public import NoStepIndex.ProgramLogic.Knowledge.Positions

/-! # Importing a lower world: a level above a level

The world of what is known at a level `L` of the rank `r`, against an ambient call specification
`J`, is imported as it is by a level `L'` of a higher rank over the same signature, whose formulas
of the ranks below `Rank.succ r` read as `L` reads them at what is known (`L.interp (L.known J)`)
and whose masks contain what `L` reads (`Level.Above`). Every world of `L'` then extends the world
of what is known at `L`, and a claim of `L`, promoted to a claim of `L'` whose postcondition is a
native leaf (`Level.promote`), becomes a known claim of `L'` from its plain weakest precondition
or from the known claim. `Level.above` builds such a level from algebras; the formulas of the
other ranks read by `defaultRest`. The import is one-way, and within one rank there is none
(`Examples/ProgramLogic/Formula/NoSameRankImport.lean`). See `docs/two-foundations.md` §5. -/

@[expose] public noncomputable section

noncomputable section

namespace NoStepIndex
namespace Formula
open Iris Iris.BI ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language

universe u v l

variable {I : Type u} [Rank I] {Mask : Type u} {Expr Val : Type l} {S : Signature.{max u v l}}
  {B : Type (max v l)} [UCMRA B] {GF : Type (max u v l) → Type (max u v l)}
  [∀ X, UCMRA (GF X)] [InvIn GF (Form Mask Expr Val S)]
  {State Obs : Type _} [Language Expr State Obs Val] [ProgramG (IProp I B GF) State Val]
  {r r' : I}

/-! ## A level above a level -/

/-- The level `L'` of the rank `r'` is above the level `L` with the ambient call specification `J`:
`r < r'`, the formulas of the ranks below `Rank.succ r` read as `L` reads them at what is known,
and every mask code reads as a larger set of names. -/
structure Level.Above (L : Level Mask Expr Val S B GF r)
    (J : CallSpec (IProp I B GF) (IName I) Expr Val) (L' : Level Mask Expr Val S B GF r') :
    Prop where
  /-- The rank above is higher. -/
  lt : r < r'
  /-- The formulas of the ranks below `Rank.succ r` read as `L` reads them at what is known. -/
  rest : ∀ s, s < Rank.succ r → ∀ u, L'.rest s u ⊣⊢ L.interp (L.known J) s u
  /-- A mask code is read as a larger set of names above. -/
  mask : ∀ E, NSet.Subset (L.mask E) (L'.mask E)

/-- The claim `c` of `L` as a claim of the rank `r'`, with its postcondition a native leaf holding
its reading at what is known at `L`. When `r < r'` this is the postcondition below
(`Level.Above.post_eq`); at `r' = r` it is its floor at `r`, which is `False` for a postcondition
that asserts a handle of rank `r`. -/
def Level.promote (L : Level Mask Expr Val S B GF r)
    (J : CallSpec (IProp I B GF) (IName I) Expr Val) (r' : I)
    (c : Claim Mask Expr Val S (Carrier B GF r)) :
    Claim Mask Expr Val S (Carrier B GF r') :=
  ⟨c.mask, c.expr, fun v => .native (repr r' (L.eval (L.known J) (c.post v)))⟩

namespace Level.Above
variable {L : Level Mask Expr Val S B GF r} {J : CallSpec (IProp I B GF) (IName I) Expr Val}
  {L' : Level Mask Expr Val S B GF r'} (h : L.Above J L')
include h

theorem subWorld (G : Claim Mask Expr Val S (Carrier B GF r') → IProp I B GF) :
    SubWorld L.domain (L.claims.dec (L.known J)) L'.domain (L'.claims.dec G) :=
  L.subWorld L' h.lt h.rest G

variable [J.FitsAt (Rank.succ r)] {k : I} [ProgramRank I B GF State Val k]
  [RankLe k (Rank.succ r)]
include k

/-- The postcondition of the lower claim above is that of the claim below at what is known below,
since what is known below fits at `Rank.succ r`. -/
theorem post_eq (G : Claim Mask Expr Val S (Carrier B GF r') → IProp I B GF)
    (c : Claim Mask Expr Val S (Carrier B GF r)) (v : Val) :
    L'.eval G ((L.promote J r' c).post v) = L.eval (L.known J) (c.post v) :=
  lift_repr ((L.fits_eval L.fits_known (c.post v)).mono (Rank.succ_le_iff.2 h.lt))

/-- Import a plain weakest precondition: at what is known below it gives the known claim above,
against every `J'` that contains `J`. -/
theorem import_plain {J' : CallSpec (IProp I B GF) (IName I) Expr Val} (hJ : J ≤ J')
    (c : Claim Mask Expr Val S (Carrier B GF r)) :
    L.plainWp J c ⊢ L'.known J' (L.promote J r' c) :=
  (gwp_mono_iface hJ).trans <|
    Claims.known_of_subWorld (c := L.promote J r' c) L'.claims (fun G _ => h.subWorld G)
      (h.mask c.mask) fun G _ v => (BIBase.BiEntails.of_eq (h.post_eq G c v)).2

/-- Import a known claim, if each call of `J` is a call of `J'` or a run of a known claim of `L'`
(`hJ`). -/
theorem import_known {J' : CallSpec (IProp I B GF) (IName I) Expr Val}
    (hJ : ∀ G', L'.Global J' G' →
      J ≤ CallSpec.family (L'.known J') (L'.claims.runOne G') ∪ J')
    (c : Claim Mask Expr Val S (Carrier B GF r)) :
    L.known J c ⊢ L'.known J' (L.promote J r' c) :=
  Claims.known_le_known (A := L.claims) (S := L.domain) (c := c) (A' := L'.claims)
    (S' := L'.domain) (c' := L.promote J r' c) rfl (h.mask c.mask) (fun G _ => h.subWorld G) hJ
    fun G _ v => (BIBase.BiEntails.of_eq (h.post_eq G c v)).2

/-- The imported claim runs above with the postcondition of the claim below at what is known below.
-/
theorem run {J' : CallSpec (IProp I B GF) (IName I) Expr Val}
    (c : Claim Mask Expr Val S (Carrier B GF r)) :
    L'.known J' (L.promote J r' c) ⊢
      L'.wp J' c.mask c.expr (fun v => L.eval (L.known J) (c.post v)) :=
  L'.run_of_eq (h.post_eq _ c)

end Level.Above

/-! ## The level above a level -/

section Above
variable {k : I} [ProgramRank I B GF State Val k] [RankLe k (Rank.succ r)]

open Classical in
/-- The level above `L` at the rank `r' > r`, from the algebras `H`: a mask code reads as the names
that `L` reads and those of the ranks from `Rank.succ r` to `r'`; the formulas of the ranks below
`Rank.succ r` read as `L` reads them at what is known, the others by `defaultRest`. So no mask
code reads above as a mask that leaves out the names of a rank from `Rank.succ r` to `r'`, and a
coded claim cannot run there with such an invariant open. A level whose mask codes are sets of
names, read at each rank as their part below it, has every mask and is above `L` all the same. -/
abbrev Level.above (L : Level Mask Expr Val S B GF r)
    (J : CallSpec (IProp I B GF) (IName I) Expr Val) [J.FitsAt (Rank.succ r)]
    (H : (i : S.Slot) → Algebra Mask Expr Val S B GF r' (S.part i)) (hr : r < r') :
    Level Mask Expr Val S B GF r' where
  algebra := H
  mask E := NSet.union (L.mask E) (NSet.diff (below (Rank.succ r')) (below (Rank.succ r)))
  mask_subset E k hk := hk.elim
    (fun hk => below_mono (Rank.succ_le_succ_iff.2 (Std.le_of_lt hr)) k (L.mask_subset E k hk))
    (fun hk => hk.1)
  rest s u := if s < Rank.succ r then L.interp (L.known J) s u else defaultRest s u
  fits_rest s u := by
    by_cases hs : s < Rank.succ r
    · exact (ite_eq_left hs).symm ▸ (L.stratified L.fits_known).fits s u
    · exact (ite_eq_right hs).symm ▸ fits_defaultRest s u
  rest_native s p := by
    by_cases hs : s < Rank.succ r
    · exact (ite_eq_left hs).trans (L.interp_native _ s p)
    · exact ite_eq_right hs

variable (L : Level Mask Expr Val S B GF r) (J : CallSpec (IProp I B GF) (IName I) Expr Val)
  [J.FitsAt (Rank.succ r)] (H : (i : S.Slot) → Algebra Mask Expr Val S B GF r' (S.part i))
  (hr : r < r')

theorem Level.above_rest_of_lt {s : I} (hs : s < Rank.succ r)
    (u : Form Mask Expr Val S (Carrier B GF s)) :
    (L.above J H hr).rest s u = L.interp (L.known J) s u :=
  ite_eq_left hs

theorem Level.above_rest_of_not_lt {s : I} (hs : ¬s < Rank.succ r)
    (u : Form Mask Expr Val S (Carrier B GF s)) :
    (L.above J H hr).rest s u = defaultRest s u :=
  ite_eq_right hs

theorem Level.above_above : L.Above J (L.above J H hr) where
  lt := hr
  rest _ hs u := .of_eq (L.above_rest_of_lt J H hr hs u)
  mask _ := NSet.subset_union_left _ _

theorem Level.above_mask_eq {E : Mask} (hE : L.mask E = L.domain) :
    (L.above J H hr).mask E = (L.above J H hr).domain := by
  change NSet.union (L.mask E) (NSet.diff (below (Rank.succ r')) (below (Rank.succ r))) =
    below (Rank.succ r')
  rw [hE]
  funext k
  apply propext
  constructor
  · intro hk
    exact hk.elim (fun hk => below_mono (Rank.succ_le_succ_iff.2 (Std.le_of_lt hr)) k hk)
      (fun hk => hk.1)
  · intro hk
    by_cases hb : below (Rank.succ r) k
    · exact Or.inl hb
    · exact Or.inr ⟨hk, hb⟩

end Above

end Formula
end NoStepIndex

end

end
