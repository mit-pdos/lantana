import NoStepIndex.Model.InvTower.Below
import NoStepIndex.Model.Combined.Support

/-! # Formulas and their reading at a level

The names of a rank `r` are formulas (`Form`) of an open language: fragments of operations
(`Fragment`), a family of them over a small type of slots (`Signature`), a native leaf (a
proposition of the rank) and a call leaf (a claim, read at the knowledge). A level (`Level`) gives
the signature its meaning at `r`: an algebra per slot (`Algebra`), the meaning of the mask codes,
and the reading of the names of the other ranks. A formula reads at a knowledge (`Level.eval`), a
call leaf as the claim itself; at a knowledge that fits at `Rank.succ r` the reading fits there,
so the decoder of the names is stratified (`Level.stratified`). A library proves its rules from
the local reduction law (`Level.reduce`), at every level where its fragment and algebra are
installed (`FragmentIn`, `AlgebraIn`). No claim is run here and no weakest precondition appears:
the claims of a level are in `ProgramLogic/Formula/Formula.lean`. The pattern of fragments
follows CRIS-lean (`NOTICE`). See `docs/two-foundations.md` §5.

## Implementation notes

The formulas over a carrier are in the universe of the carrier, with no lifting. `v` is found by
unification, which compares the arguments of a maximum in the order of their names, so `v` is
named after `l` and `u`; where unification stops at a maximum the universes are given.

## Main statements

`Level.read_call`, `Level.fits_eval`, `Level.reduce`, `Level.stratified`
-/

namespace NoStepIndex
namespace Formula
open Iris Iris.BI ORA

universe u v l m x

/-! ## Syntax -/

/-- A fragment of the formula language: its operations, and for each operation the type of the
positions of its children at a carrier. -/
structure Fragment : Type (x + 1) where
  /-- The operations. -/
  Op : Type x
  /-- The positions of the children of an operation, at a carrier. -/
  Pos : Op → Type x → Type x

/-- A signature: a family of fragments, one at each slot. -/
structure Signature : Type (x + 1) where
  /-- The slots. -/
  Slot : Type
  /-- The fragment at a slot. -/
  part : Slot → Fragment.{x}

/-- The formulas over the carrier `X`. `Mask` are the codes of the masks, read by a level;
`Expr` and `Val` are the expressions and the values of the language; `S` is the signature of the
operations. -/
inductive Form (Mask : Type m) (Expr Val : Type l) (S : Signature.{x}) (X : Type x) :
    Type (max m l x) where
  /-- A proposition of the rank, stored natively: an element of the carrier. -/
  | native (p : X)
  /-- A call leaf: the claim about the expression `e` at the mask `E` with the postcondition `Q`,
  read at the knowledge. -/
  | call (E : Mask) (e : Expr) (Q : Val → Form Mask Expr Val S X)
  /-- A node: the operation `o` of the fragment at the slot `i`, with a formula at each of its
  positions. -/
  | node (i : S.Slot) (o : (S.part i).Op) (kids : (S.part i).Pos o X → Form Mask Expr Val S X)

/-- A claim: a mask, an expression and a postcondition formula. -/
structure Claim (Mask : Type m) (Expr Val : Type l) (S : Signature.{x}) (X : Type x) :
    Type (max m l x) where
  /-- The mask, as a code. -/
  mask : Mask
  /-- The expression. -/
  expr : Expr
  /-- The postcondition. -/
  post : Val → Form Mask Expr Val S X

/-- The fragment `F` is in the signature `S`: it is the fragment at a slot. -/
class FragmentIn (F : Fragment.{x}) (S : Signature.{x}) where
  /-- The slot of the fragment. -/
  slot : S.Slot
  /-- The fragment at the slot is `F`. -/
  atSlot : F = S.part slot

/-- A node of a fragment in the signature: the operation `o` of `F`, at its slot, with the
formulas `kids` at its positions. -/
def Form.put {Mask : Type m} {Expr Val : Type l} {S : Signature.{x}} {F : Fragment.{x}}
    [h : FragmentIn F S] {X : Type x} (o : F.Op) (kids : F.Pos o X → Form Mask Expr Val S X) :
    Form Mask Expr Val S X := by
  obtain ⟨i, hi⟩ := h
  subst hi
  exact .node i o kids

/-- A native leaf is not a node of a fragment in the signature. -/
theorem Form.native_ne_put {Mask : Type m} {Expr Val : Type l} {S : Signature.{x}}
    {F : Fragment.{x}} [h : FragmentIn F S] {X : Type x} (p : X) (o : F.Op)
    (kids : F.Pos o X → Form Mask Expr Val S X) : Form.native p ≠ Form.put o kids := by
  obtain ⟨i, hi⟩ := h
  subst hi
  exact nofun

/-! ## Notation

The formulas, the claims and the knowledges of the rank `r`, and the propositions parametric in a
knowledge, for the files of `ProgramLogic/Formula/` and the examples that `open Formula.Notation`.
They capture the names of the variables in scope: `I Mask Expr Val S B GF r`. -/

namespace Notation

set_option hygiene false in
/-- The formulas of the rank `r`. -/
scoped notation "Fm" => Form Mask Expr Val S (Carrier B GF r)

set_option hygiene false in
/-- The claims of the rank `r`. -/
scoped notation "Cl" => Claim Mask Expr Val S (Carrier B GF r)

set_option hygiene false in
/-- The knowledges of the rank `r`. -/
scoped notation "Know" => Claim Mask Expr Val S (Carrier B GF r) → IProp I B GF

set_option hygiene false in
/-- The propositions parametric in a knowledge of the rank `r`. -/
scoped notation "PredK" =>
  (Claim Mask Expr Val S (Carrier B GF r) → IProp I B GF) → IProp I B GF

end Notation

/-! ## A level -/

variable {I : Type u} [Rank I]

/-- The algebra of a fragment at the rank `r`, in the signature `S`: the meaning of an operation
from the formulas at its positions and from their meanings. It fits at `Rank.succ r` when the
meanings of the children do, whatever the formulas. -/
structure Algebra (Mask : Type u) (Expr Val : Type l) (S : Signature.{max u v l})
    (B : Type (max v l)) [UCMRA B] (GF : Type (max u v l) → Type (max u v l))
    [∀ X, UCMRA (GF X)] (r : I) (F : Fragment.{max u v l}) where
  /-- The meaning of the operation `o`, from the formulas at its positions and their meanings. -/
  run : (o : F.Op) → (F.Pos o (Carrier B GF r) → Form Mask Expr Val S (Carrier B GF r)) →
    (F.Pos o (Carrier B GF r) → IProp I B GF) → IProp I B GF
  /-- The meaning fits at `Rank.succ r` when the meanings of the children do. -/
  fits : ∀ o kids vs, (∀ j, Fits (Rank.succ r) (vs j)) → Fits (Rank.succ r) (run o kids vs)

/-- A level of formulas at the rank `r`: the algebra of each fragment of the signature, what the
masks mean, and how the names of the other ranks are read. A mask means a set of names below
`Rank.succ r`; a name of the rank `s ≠ r` means a proposition that fits at `Rank.succ s`. -/
structure Level (Mask : Type u) (Expr Val : Type l) (S : Signature.{max u v l})
    (B : Type (max v l)) [UCMRA B] (GF : Type (max u v l) → Type (max u v l))
    [∀ X, UCMRA (GF X)] (r : I) where
  /-- The algebra of the fragment at each slot. -/
  algebra : (i : S.Slot) → Algebra Mask Expr Val S B GF r (S.part i)
  /-- The meaning of a mask. -/
  mask : Mask → NSet (IName I)
  /-- A mask lies below `Rank.succ r`. -/
  mask_subset : ∀ E, NSet.Subset (mask E) (below (Rank.succ r))
  /-- The meaning of the names of the other ranks. -/
  rest : (s : I) → Form Mask Expr Val S (Carrier B GF s) → IProp I B GF
  /-- A name of the rank `s` means a proposition that fits at `Rank.succ s`. -/
  fits_rest : ∀ s p, Fits (Rank.succ s) (rest s p)

variable {Mask : Type u} {Expr Val : Type l} {S : Signature.{max u v l}}
  {B : Type (max v l)} [UCMRA B] {GF : Type (max u v l) → Type (max u v l)}
  [∀ X, UCMRA (GF X)]
variable {r : I} (L : Level Mask Expr Val S B GF r)

open Formula.Notation

/-! ### Reading a formula -/

/-- The reading of a formula of the rank `r` at the knowledge `G`: a native leaf is lifted, a
call leaf is the claim at `G`, and a node is read by the algebra of its slot, from its children
and their readings. -/
def Level.eval (G : Know) : Fm → IProp I B GF
  | .native p => lift r p
  | .call E e Q => G ⟨E, e, Q⟩
  | .node i o kids => (L.algebra i).run o kids (fun j => Level.eval G (kids j))

/-- **A call leaf reads as the claim**, at every knowledge. -/
theorem Level.read_call (G : Know) (c : Cl) : L.eval G (.call c.mask c.expr c.post) = G c :=
  rfl

/-- **The reading fits at `Rank.succ r`** at a knowledge that fits there: a native leaf fits at
`r`, a call leaf by the knowledge, a node by its algebra. -/
theorem Level.fits_eval {G : Know} (hG : FitsAll (Rank.succ r) G) (p : Fm) :
    Fits (Rank.succ r) (L.eval G p) := by
  induction p with
  | native p => exact (fits_lift r p).mono (Rank.le_succ r)
  | call E e Q _ => exact hG _
  | node i o kids ih => exact (L.algebra i).fits o kids _ ih

/-- The algebra `a` of the fragment `F` is installed at the level `L`: it is the algebra of the
level at the slot of `F`. -/
class AlgebraIn (L : Level Mask Expr Val S B GF r) {F : Fragment.{max u v l}} [h : FragmentIn F S]
    (a : Algebra Mask Expr Val S B GF r F) : Prop where
  /-- The algebra at the slot of the fragment is `a`. -/
  agrees : cast (congrArg (Algebra Mask Expr Val S B GF r) h.atSlot) a = L.algebra h.slot

/-- **The local reduction law**: a node of a fragment in the signature reads by the algebra
installed for it, from its children and their readings. -/
theorem Level.reduce {F : Fragment.{max u v l}} [h : FragmentIn F S]
    (a : Algebra Mask Expr Val S B GF r F) [ha : AlgebraIn L a] (G : Know) (o : F.Op)
    (kids : F.Pos o (Carrier B GF r) → Fm) :
    L.eval G (Form.put o kids) = a.run o kids (fun j => L.eval G (kids j)) := by
  obtain ⟨i, hi⟩ := h
  subst hi
  obtain ⟨e⟩ := ha
  simp only [cast_eq] at e
  subst e
  rfl

open Classical in
/-- The decoder of the names at the knowledge `G`: a name of the rank `r` is read by `L.eval G`,
a name of another rank by `L.rest`. The test `s = r` is classical. -/
noncomputable def Level.interp (G : Know) (s : I) (u : Form Mask Expr Val S (Carrier B GF s)) :
    IProp I B GF :=
  if h : s = r then L.eval G (h ▸ u) else L.rest s u

/-- At the rank `r`, the decoder is the reading. -/
theorem Level.interp_self (G : Know) (u : Fm) : L.interp G r u = L.eval G u :=
  dite_eq_left rfl

/-- At another rank, the decoder is `L.rest`. -/
theorem Level.interp_of_ne (G : Know) {s : I} (h : s ≠ r)
    (u : Form Mask Expr Val S (Carrier B GF s)) : L.interp G s u = L.rest s u :=
  dite_eq_right h

/-- **The decoder is stratified at a knowledge that fits at `Rank.succ r`.** -/
theorem Level.stratified {G : Know} (hG : FitsAll (Rank.succ r) G) : Stratified (L.interp G) where
  fits s u := by
    by_cases h : s = r
    · subst h; rw [L.interp_self]; exact L.fits_eval hG u
    · rw [L.interp_of_ne G h]; exact L.fits_rest s u

end Formula
end NoStepIndex
