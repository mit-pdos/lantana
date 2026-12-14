import NoStepIndex.ProgramLogic.Formula.Invariants
import NoStepIndex.ProgramLogic.Knowledge.Positions

/-! # Importing a lower world: a level above a level

A world that is closed at a level `L` of the rank `r` is imported, as it is, by a level `L'` of a
higher rank `r'` over the same signature (`NoStepIndex/ProgramLogic/Formula/Formula.lean`). The
level above is another `Level`, with the same reading `eval`: its names below `Rank.succ r` are
read as the decoder of what is known at `L`, and its masks read the mask codes in its own way,
containing what `L` reads (`Level.Above`). Then every world of the level above, at every
knowledge, extends the world of what is known at `L` (`Level.subWorld`), and the closed results
of `L` become known claims of `L'`.

* **The lower claim above** (`Level.promote`). A claim `c` of `L` is a claim of `L'` with the same
  mask code and expression, and with the postcondition a native leaf that holds the reading of
  the postcondition of `c` at what is known at `L`. That reading fits at `Rank.succ r`, so at
  `r'`, and the native leaf reads it back exactly at every knowledge of `L'`
  (`Level.Above.post_eq`): a postcondition that mentions the claims of `L` keeps their meaning at
  what is known below.
* **The import.** A plain weakest precondition at what is known at `L` gives the known claim of
  `L'` (`Level.Above.import_plain`, by `Claims.known_of_subworld`): it is a weakest precondition
  over a smaller world that every global world of `L'` extends. So does a known claim of `L`,
  which runs (`Level.Above.import_known`). Conversely, the imported claim runs at `L'` with the
  postcondition of `c` at what is known below (`Level.Above.run`), and a proposition of `L'` that
  takes the imported claim takes the plain weakest precondition below
  (`Level.Above.negative_elim`). A weakest precondition at what is known at `L` is one at what is
  known at `L'` (`Level.Above.import_wp`).
* **The level of the invariants above a level** (`Level.invAbove L r' hr`). Its ghost leaves are
  the invariants of the rank `r'`; the names below `Rank.succ r` are read by the decoder of what
  is known at `L`, and the names of the other ranks below `r'` mean `False`; a mask code is read
  as the names that `L` reads together with the names of the new ranks, from `Rank.succ r` to
  `r'`. It is a level above `L` (`Level.invAbove_above`), so an example gets its upper level in
  one line. A mask code that `L` reads as its whole domain is read as the whole domain above
  (`Level.invAbove_mask_eq`).
* **The invariants of the rank of a level.** The accessors of
  `NoStepIndex/ProgramLogic/Formula/Invariants.lean` are stated for `Level.inv r`; they hold at
  every level of the rank `r`, so at the level of the invariants above a level. The invariant of a
  formula of the rank `r` is opened and allocated at every knowledge, with the reading of the
  formula as its body (`Level.invU_acc`, `Level.invU_alloc`), and the invariant of a code of `P`
  at a global knowledge `G`, with `P G` as its body (`Encoded.invU_acc`, `Encoded.invU_alloc`).

The import is one-way: a lower world does not see the invariants of the level above. Within one
rank there is no such import: the world at the top knowledge, which is global, does not extend
the world at what is known (`NoStepIndex/Examples/ProgramLogic/Formula/NoSameRankImport.lean`).
So the level above is at a higher rank.

| Statement | Here |
|---|---|
| a level above a level | `Level.Above` |
| the worlds above extend the world of what is known below | `Level.Above.subWorld` |
| the lower claim above, and its postcondition | `Level.promote`, `Level.Above.post_eq` |
| import a plain weakest precondition | `Level.Above.import_plain` |
| import a known claim | `Level.Above.import_known` |
| the imported claim runs | `Level.Above.run` |
| a negative position above takes the plain one below | `Level.Above.negative_elim` |
| a weakest precondition at what is known below is one above | `Level.Above.import_wp` |
| open, allocate the invariant of a formula at any level | `Level.invU_acc`, `Level.invU_alloc` |
| open, allocate the invariant of a code at any level | `Encoded.invU_acc`, `Encoded.invU_alloc` |
| the level of the invariants above a level | `Level.invAbove`, `Level.invAbove_above` |
| a whole mask below is a whole mask above | `Level.invAbove_mask_eq` | -/

noncomputable section

namespace NoStepIndex
namespace Formula
open Iris Iris.BI ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language

universe u v l a

section
variable {I : Type u} [Rank I] {Mask : Type u} {Expr Val : Type l} {A : Type a} {Code : Type l}
  {El : Type (max u v l a) → Code → Type (max u v l a)}
  {B : Type (max v l a)} [UCMRA B] {GF : Type (max u v l a) → Type (max u v l a)}
  [∀ X, UCMRA (GF X)] [InvIn GF (Form Mask Expr Val A Code El)]
  {State Obs : Type _} [Language Expr State Obs Val] [ProgramG (IProp I B GF) State Val]
  {r r' : I}

/-! ## A level above a level -/

/-- **A level above a level.** The level `L'` of the rank `r'` is above the level `L` of the rank
`r`, over the same signature, when `r < r'`, the names below `Rank.succ r` are read by `L'` as the
decoder of what is known at `L`, and every mask code is read by `L'` as a larger set of names than
by `L`. -/
structure Level.Above (L : Level Mask Expr Val A Code El B GF r)
    (L' : Level Mask Expr Val A Code El B GF r') : Prop where
  /-- The rank above is higher. -/
  lt : r < r'
  /-- The names below `Rank.succ r` are read as the decoder of what is known below. -/
  rest : ∀ s, s < Rank.succ r → ∀ u, L'.rest s u ⊣⊢ L.interp L.known s u
  /-- A mask code is read as a larger set of names above. -/
  mask : ∀ E, NSet.Subset (L.mask E) (L'.mask E)

/-- **The lower claim above.** The claim `c` of the level `L` as a claim of the rank `r'`: the
same mask code and expression, and the postcondition a native leaf that holds the reading of the
postcondition of `c` at what is known at `L`. -/
def Level.promote (L : Level Mask Expr Val A Code El B GF r) (r' : I)
    (c : Claim Mask Expr Val A Code El (Carrier B GF r)) :
    Claim Mask Expr Val A Code El (Carrier B GF r') :=
  ⟨c.mask, c.expr, fun v => .native (repr r' (L.eval L.known (c.post v)))⟩

namespace Level.Above
variable {L : Level Mask Expr Val A Code El B GF r} {L' : Level Mask Expr Val A Code El B GF r'}
  (h : L.Above L')
include h

/-- **The worlds above extend the world of what is known below**, at every knowledge of the
level above (`Level.subWorld`). -/
theorem subWorld (G : Claim Mask Expr Val A Code El (Carrier B GF r') → IProp I B GF) :
    SubWorld L.domain (L.claims.dec L.known) L'.domain (L'.claims.dec G) :=
  L.subWorld L' h.lt h.rest G

/-- **The postcondition of the lower claim above** is the postcondition of the claim below at
what is known below, at every knowledge of the level above: the reading fits at `Rank.succ r`, so
at `r'`, and the native leaf gives it back. -/
theorem post_eq (G : Claim Mask Expr Val A Code El (Carrier B GF r') → IProp I B GF)
    (c : Claim Mask Expr Val A Code El (Carrier B GF r)) (v : Val) :
    L'.eval G ((L.promote r' c).post v) = L.eval L.known (c.post v) :=
  lift_repr ((L.fits_eval L.known (c.post v)).mono (Rank.succ_le_iff.2 h.lt))

/-- **Import a plain weakest precondition.** The weakest precondition at what is known below of
the expression of `c`, at its mask and its postcondition, gives the known claim of the lower claim
above (`Claims.known_of_subworld`): every global world above extends the world below. -/
theorem import_plain (c : Claim Mask Expr Val A Code El (Carrier B GF r)) :
    L.wp c.mask c.expr (fun v => L.eval L.known (c.post v)) ⊢ L'.known (L.promote r' c) :=
  Claims.known_of_subworld (c := L.promote r' c) L'.claims (fun G _ => h.subWorld G)
    (h.mask c.mask) fun G _ v => (BIBase.BiEntails.of_eq (h.post_eq G c v)).2

/-- **Import a known claim**: a known claim below runs (`Level.run`), and its weakest
precondition is imported (`import_plain`). -/
theorem import_known (c : Claim Mask Expr Val A Code El (Carrier B GF r)) :
    L.known c ⊢ L'.known (L.promote r' c) :=
  (L.run c).trans (h.import_plain c)

/-- **The imported claim runs** at the level above, with the postcondition of the claim below at
what is known below. -/
theorem run (c : Claim Mask Expr Val A Code El (Carrier B GF r)) :
    L'.known (L.promote r' c) ⊢ L'.wp c.mask c.expr (fun v => L.eval L.known (c.post v)) := by
  have e : (fun v => L'.eval L'.known ((L.promote r' c).post v)) =
      fun v => L.eval L.known (c.post v) := funext (h.post_eq _ c)
  rw [← e]
  exact L'.run _

/-- **Elimination in a negative position, from below.** A proposition of the level above that
takes the imported claim takes the plain weakest precondition below (`Claims.negative_elim`). -/
theorem negative_elim (c : Claim Mask Expr Val A Code El (Carrier B GF r)) (P : IProp I B GF) :
    (L'.known (L.promote r' c) -∗ P) ⊢
      (L.wp c.mask c.expr (fun v => L.eval L.known (c.post v)) -∗ P) :=
  Claims.negative_elim P (h.import_plain c)

/-- **A weakest precondition at what is known below is one above**, at the same mask code. -/
theorem import_wp (E : Mask) (e : Expr) (Q : Val → IProp I B GF) :
    L.wp E e Q ⊢ L'.wp E e Q :=
  pwp_weaken (h.subWorld L'.known) (Iface.le_refl _) (h.mask E)

end Level.Above

/-! ## The invariants of the rank of a level -/

section Inv
variable {N : Name → Prop} {E : NSet (IName I)} (L : Level Mask Expr Val A Code El B GF r)

/-- **Open the invariant of a formula of the rank of a level**, at every knowledge `G`: the body
is the reading of the formula at `G` (`Level.interp_self`). -/
theorem Level.invU_acc (p : Form Mask Expr Val A Code El (Carrier B GF r))
    (G : Claim Mask Expr Val A Code El (Carrier B GF r) → IProp I B GF)
    (hE : NSet.Subset (nspace r N) E) :
    invU N r p ⊢ fupd L.domain (L.claims.dec G) E (NSet.diff E (nspace r N))
      iprop(L.eval G p ∗
        (L.eval G p -∗ fupd L.domain (L.claims.dec G) (NSet.diff E (nspace r N)) E emp)) :=
  L.interp_self G p ▸
    NoStepIndex.invU_acc (D := L.interp G) p (nspace_subset_cut (Rank.lt_succ r)) hE

/-- **Allocate the invariant of a formula of the rank of a level**, at every knowledge `G`, from
the reading of the formula at `G`, in an infinite namespace. -/
theorem Level.invU_alloc (p : Form Mask Expr Val A Code El (Carrier B GF r))
    (G : Claim Mask Expr Val A Code El (Carrier B GF r) → IProp I B GF)
    (hN : NSet.Infinite N) :
    L.eval G p ⊢ fupd L.domain (L.claims.dec G) E E (invU N r p) :=
  L.interp_self G p ▸
    NoStepIndex.invU_alloc (D := L.interp G) p hN (nspace_subset_cut (Rank.lt_succ r))

variable {L} {P : (Claim Mask Expr Val A Code El (Carrier B GF r) → IProp I B GF) → IProp I B GF}
  (p : Encoded L P) {G : Claim Mask Expr Val A Code El (Carrier B GF r) → IProp I B GF}

/-- **Open the invariant of a code** of any level, at a global knowledge `G`: the body is
`P G`. -/
theorem Encoded.invU_acc (hG : L.Global G) (hE : NSet.Subset (nspace r N) E) :
    invU N r p.form ⊢ fupd L.domain (L.claims.dec G) E (NSet.diff E (nspace r N))
      iprop(P G ∗ (P G -∗ fupd L.domain (L.claims.dec G) (NSet.diff E (nspace r N)) E emp)) :=
  p.read G hG ▸ L.invU_acc p.form G hE

/-- **Allocate the invariant of a code** of any level, at a global knowledge `G`, from `P G`. -/
theorem Encoded.invU_alloc (hG : L.Global G) (hN : NSet.Infinite N) :
    P G ⊢ fupd L.domain (L.claims.dec G) E E (invU N r p.form) :=
  p.read G hG ▸ L.invU_alloc p.form G hN

end Inv

end

/-! ## The level of the invariants above a level -/

section InvAbove
variable {I : Type u} [Rank I] {Mask : Type u} {Expr Val Code : Type l}
  {El : Type (max u v l) → Code → Type (max u v l)}
  {B : Type (max v l)} [UCMRA B] {GF : Type (max u v l) → Type (max u v l)} [∀ X, UCMRA (GF X)]
  [InvIn GF (Form Mask Expr Val (Name → Prop) Code El)]
  {State Obs : Type _} [Language Expr State Obs Val] [ProgramG (IProp I B GF) State Val]
  {r : I}

open Classical in
/-- **The level of the invariants above a level.** Above the level `L` of the rank `r`, at the
rank `r' > r`: a ghost leaf is a namespace `N`, and the leaf about the formula `p` is the handle
of the invariant of `p` of the rank `r'` in `N`; a mask code is read as the names that `L` reads
together with the names of the new ranks, from `Rank.succ r` to `r'`; the names below
`Rank.succ r` are read by the decoder of what is known at `L`, and the others mean `False`. -/
abbrev Level.invAbove
    (L : Level Mask Expr Val (Name → Prop) Code El B GF r) (r' : I) (hr : r < r') :
    Level Mask Expr Val (Name → Prop) Code El B GF r' where
  ghost N p := invU N r' p
  fits_ghost _ _ := HasRank.fits
  mask E := NSet.union (L.mask E) (NSet.diff (cut (Rank.succ r')) (cut (Rank.succ r)))
  mask_subset E k hk := hk.elim
    (fun hk => cut_mono (Rank.succ_le_succ_iff.2 (Rank.le_of_lt hr)) k (L.mask_subset E k hk))
    (fun hk => hk.1)
  rest s u := if s < Rank.succ r then L.interp L.known s u else iprop(False)
  fits_rest s u := by
    split
    · exact (L.stratified L.known).fits s u
    · exact fits_false _

variable (L : Level Mask Expr Val (Name → Prop) Code El B GF r) (r' : I) (hr : r < r')

open Classical in
/-- **The level of the invariants above a level is above it.** -/
theorem Level.invAbove_above : L.Above (L.invAbove r' hr) where
  lt := hr
  rest s hs u := by
    show (if s < Rank.succ r then L.interp L.known s u else iprop(False)) ⊣⊢ _
    simp only [hs, ite_true]
    exact .rfl
  mask _ := NSet.subset_union_left _ _

/-- **A whole mask below is a whole mask above**: a mask code that `L` reads as its domain is read
by the level of the invariants above as its domain. -/
theorem Level.invAbove_mask_eq {E : Mask} (hE : L.mask E = L.domain) :
    (L.invAbove r' hr).mask E = (L.invAbove r' hr).domain := by
  show NSet.union (L.mask E) (NSet.diff (cut (Rank.succ r')) (cut (Rank.succ r))) =
    cut (Rank.succ r')
  rw [hE]
  funext k
  apply propext
  constructor
  · intro hk
    exact hk.elim (fun hk => cut_mono (Rank.succ_le_succ_iff.2 (Rank.le_of_lt hr)) k hk)
      (fun hk => hk.1)
  · intro hk
    by_cases hb : cut (Rank.succ r) k
    · exact Or.inl hb
    · exact Or.inr ⟨hk, hb⟩

end InvAbove

end Formula
end NoStepIndex

end
