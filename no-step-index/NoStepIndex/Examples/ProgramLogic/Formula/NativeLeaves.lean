module

public import NoStepIndex.Examples.ProgramLogic.Formula.World
public import NoStepIndex.ProgramLogic.Formula.Import
public import NoStepIndex.Model.Ghost.Saved

/-! # Native leaves: the formulas as labels, and their readings

The labels of a formula world are its formulas (`Form`), and the native label of a raw predicate
is its native leaf, so the handle of a native code is `invP` at the same rank, by definition. A
level reads a native leaf of every rank as its lift, at every knowledge (`Level.interp_native`):
at its own rank, at a rank below a ground level, and at a rank between a level made by
`Level.above` and the level below it, which the import does not copy. A call or a node of a rank
that a level does not read otherwise reads as `False`, and a formula of a rank below the import
keeps its reading there. See `docs/two-foundations.md` §5. -/

@[expose] public noncomputable section

noncomputable section

namespace NoStepIndex
namespace Formula.NativeLeaves
open Iris Iris.BI ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language
open Iris.HeapLang (Exp Val)
open Ordinals

universe u v l

/-! ## Formulas as labels -/

section Formulas
variable {I : Type u} [Rank I] {Mask : Type u} {Expr Val : Type l} {S : Signature.{max u v l}}
  {B : Type (max v l)} [UCMRA B] {GF : Type (max u v l) → Type (max u v l)} [∀ X, UCMRA (GF X)]

/-- The labels of a formula world are the formulas, and its components store formulas, by
definition. -/
example (r : I) : LabelAt B GF (Form Mask Expr Val S) r = Form Mask Expr Val S (Carrier B GF r) :=
  rfl

example (X : Type (max u v l)) :
    Over (Form Mask Expr Val S) RegF X = RegF (Form Mask Expr Val S X) := rfl

example (X : Type (max u v l)) :
    Over (Form Mask Expr Val S) SavedF X = SavedF (Form Mask Expr Val S X) := rfl

/-- The label of `invP N P` is the native leaf of the representative of `P`. -/
example [InvIn GF (Form Mask Expr Val S)] (N : Name → Prop) (P : IProp I B GF) {r : I}
    [HasRank P r] :
    invP N P = invAt N r (Form.native (repr r P) : Form Mask Expr Val S (Carrier B GF r)) :=
  rfl

end Formulas

/-- A signature with no slot, at the universe `1`. -/
abbrev bigSig : Signature.{1} := ⟨Empty, fun e => nomatch e⟩

/-- The native label of the formulas is found when the universes of the masks, the expressions
and the carrier differ, as in a world over the ordinals. -/
example : NativeLabel (Form (ULift.{1} Nat) Nat Nat bigSig) := inferInstance

/-- A signature with no slot. -/
abbrev smallSig : Signature.{0} := ⟨Empty, fun e => nomatch e⟩

/-- The formulas over it at the ranks `Nat`. -/
abbrev FormU : Type → Type := Form Unit Nat Nat smallSig

/-- The ghost state of a world with invariants and saved propositions over formulas. -/
abbrev FormGF : Type → Type := GProd (Over FormU RegF) (GNamed (Over FormU SavedF))

example : InvIn FormGF FormU := inferInstance
example : NativeLabel FormU := inferInstance

/-- The invariant with a native body in that world: the registry and the native label are found
by instance search. -/
example (N : Name → Prop) (P : IProp Nat Unit FormGF) [HasRank P 0] :
    invP N P = invAt N 0 (Form.native (repr 0 P) : LabelAt Unit FormGF FormU 0) :=
  rfl

/-! ## The world of the examples -/

section World
open Formula.World

/-- The labels of the world of the examples are its formulas. -/
example (r : Ordinal.{0}) : LabelAt Base GF U r = Form Mask Exp Val sig (Carrier Base GF r) :=
  rfl

/-- The label of the handle of a code is its formula. -/
example (p : Encoded level) (N : Name → Prop) :
    p.handle N = invAt N 0 (p.form : Form Mask Exp Val sig Raw) :=
  rfl

/-- The formula of a native code is the native label of the representative, before any handle. -/
example (P : Logic) (h : Fits 0 P) :
    (Encoded.native (L := level) P h).form = NativeLabel.encode (U := U) (repr 0 P) :=
  rfl

/-- The handle of a native code is `invP` with the same body, at the same rank. -/
example (P : Logic) [HasRank P 0] (N : Name → Prop) :
    (Encoded.native (L := level) P HasRank.fits).handle N = invP N P (r := 0) :=
  rfl

/-- At every knowledge the decoder of the claims reads the native labels, so it stores every
proposition that fits at the rank. -/
example (G : Know) : ReadsNative (level.interp G) := inferInstance

example (G : Know) (P : Logic) [HasRank P 0] :
    claims.dec G ⟨0, Form.native (repr 0 P)⟩ = P :=
  dec_native (D := level.interp G) HasRank.fits

end World

/-! ## Native readings

At its own rank a level reads a native leaf as its lift at every knowledge; `repr r True`
reads as `True`, not as a spurious `False`. -/

section Self
open Formula.World

theorem level_interp_native (G : Know) (p : Raw) : level.interp G 0 (.native p) = lift 0 p :=
  level.interp_native G 0 p

theorem level_interp_native_true (G : Know) :
    level.interp G 0 (.native (repr 0 iprop(True))) = iprop(True) :=
  (level_interp_native G _).trans (lift_repr (fits_true 0))

end Self

/-! ### A ground level of rank `1` -/

section Ground
variable {Expr Val : Type l} {S : Signature.{max v l}} {B : Type (max v l)} [UCMRA B]
  {GF : Type (max v l) → Type (max v l)} [∀ X, UCMRA (GF X)]
  (H : (i : S.Slot) → Algebra (MaskAt (1 : Nat)) Expr Val S B GF (1 : Nat) (S.part i))
  (G : Claim (MaskAt (1 : Nat)) Expr Val S (Carrier B GF (1 : Nat)) → IProp Nat B GF)

theorem ground_interp_native (p : Carrier B GF (0 : Nat)) :
    (Level.ground H).interp G 0 (.native p) = lift 0 p :=
  (Level.ground H).interp_native G 0 p

theorem ground_interp_native_true :
    (Level.ground H).interp G 0 (.native (repr 0 iprop(True))) = iprop(True) :=
  (ground_interp_native H G _).trans (lift_repr (fits_true 0))

theorem ground_interp_call (E : MaskAt (1 : Nat)) (e : Expr)
    (Q : Val → Form (MaskAt (1 : Nat)) Expr Val S (Carrier B GF (0 : Nat))) :
    (Level.ground H).interp G 0 (.call E e Q) = iprop(False) :=
  (Level.ground H).interp_of_ne G (by decide) _

theorem ground_interp_node (i : S.Slot) (o : (S.part i).Op)
    (kids : (S.part i).Pos o (Carrier B GF (0 : Nat)) →
      Form (MaskAt (1 : Nat)) Expr Val S (Carrier B GF (0 : Nat))) :
    (Level.ground H).interp G 0 (.node i o kids) = iprop(False) :=
  (Level.ground H).interp_of_ne G (by decide) _

end Ground

/-! ### A level of rank `2` above the level of rank `0`

The import copies the ranks below `1`; the rank `1` is read by `defaultRest`. -/

section Above
open Formula.World

/-- The rank `1`. -/
abbrev one : Ordinal.{0} := Rank.succ 0

/-- The rank `2`. -/
abbrev two : Ordinal.{0} := Rank.succ one

/-- The algebras of the rank `2`: the handles and the connectives. -/
def algebrasTwo : (i : Bool) → Algebra Mask Exp Val sig Base GF two (sig.part i)
  | false => handlesAlgebra
  | true => logicAlgebra El

theorem zero_lt_two : (0 : Ordinal.{0}) < two := Std.lt_trans (Rank.lt_succ 0) (Rank.lt_succ one)

/-- The level of the rank `2` above `level`, against the empty ambient call specification. -/
abbrev levelTwo : Level Mask Exp Val sig Base GF two := level.above ∅ algebrasTwo zero_lt_two

variable (G : Claim Mask Exp Val sig (Carrier Base GF two) → Logic)

theorem above_interp_native (p : Carrier Base GF one) :
    levelTwo.interp G one (.native p) = lift one p :=
  levelTwo.interp_native G one p

theorem above_interp_native_true :
    levelTwo.interp G one (.native (repr one iprop(True))) = iprop(True) :=
  (above_interp_native G _).trans (lift_repr (fits_true one))

theorem above_interp_call (E : Mask) (e : Exp)
    (Q : Val → Form Mask Exp Val sig (Carrier Base GF one)) :
    levelTwo.interp G one (.call E e Q) = iprop(False) :=
  (levelTwo.interp_of_ne G (Std.ne_of_lt (Rank.lt_succ one)) _).trans
    (level.above_rest_of_not_lt ∅ algebrasTwo _ (Std.lt_irrefl (a := one)) _)

/-- A formula of the rank `0` reads above as below, at what is known. -/
theorem above_interp_below (p : Form Mask Exp Val sig Raw) :
    levelTwo.interp G 0 p = level.interp World.known 0 p :=
  (levelTwo.interp_of_ne G (Std.ne_of_lt zero_lt_two) p).trans
    (level.above_rest_of_lt ∅ algebrasTwo _ (Rank.lt_succ 0) p)

/-- A call leaf of the rank `0` reads above as the known claim, not as `False`. -/
theorem above_interp_below_call (c : C) :
    levelTwo.interp G 0 (.call c.mask c.expr c.post) = World.known c :=
  (above_interp_below G _).trans ((level.interp_self _ _).trans (level.read_call _ c))

end Above

end Formula.NativeLeaves
end NoStepIndex

end

end
