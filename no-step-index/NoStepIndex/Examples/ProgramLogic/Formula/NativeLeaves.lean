module

public import NoStepIndex.Examples.ProgramLogic.Formula.World
public import NoStepIndex.Model.Formula.Above
public import NoStepIndex.Model.Ghost.Saved

/-! # Native leaves: the formulas as labels, and their readings

The labels of a formula world are its formulas (`Form`), and the native label of a carrier predicate
is its native leaf, so the label of `invP` is the native leaf of the representative and the label
of the handle of a code is its formula, by definition. A level reads a native leaf of every rank
as its lift, at every knowledge (`Level.interp_native`): at its own rank, at a rank below a ground
level, and at a rank between a level made by `Level.above` and the level below it, which the
import does not copy. A call or a node of a rank that a level does not read otherwise reads as
`False`, and a formula of a rank below the import keeps its reading at the knowledge below. See
`docs/two-foundations.md` §5. -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Formula.NativeLeaves
open Iris Iris.BI ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language
open Iris.HeapLang (Exp Val)
open Ordinals

universe u v

/-! ## Formulas as labels -/

section Formulas
variable {I : Type u} [Rank I] {S A : Signature.{max u v}} {B : Type v} [UCMRA B]
  {GF : Type (max u v) → Type (max u v)} [∀ X, UCMRA (GF X)]

/-- The labels of a formula world are the formulas, and its components store formulas, by
definition. -/
example (r : I) : LabelAt B GF (Form S A) r = Form S A (Carrier B GF r) :=
  rfl

example (X : Type (max u v)) : Over (Form S A) RegF X = RegF (Form S A X) := rfl

example (X : Type (max u v)) : Over (Form S A) SavedF X = SavedF (Form S A X) := rfl

/-- The label of `invP N P` is the native leaf of the representative of `P`. -/
example [InvIn GF (Form S A)] (N : Name → Prop) (P : IProp I B GF) {r : I} [HasRank P r] :
    invP N P = invAt N r (Form.native (repr r P) : Form S A (Carrier B GF r)) :=
  rfl

end Formulas

/-- A signature with no slot, at the universe `1`. -/
abbrev bigSig : Signature.{1} := ⟨Empty, fun e => nomatch e⟩

/-- The native label of the formulas is found when the universes of the masks, the expressions
and the carrier differ, as in a world over the ordinals. -/
example : NativeLabel (Form bigSig (callsOnly (ULift.{1} Nat) Nat Nat)) := inferInstance

/-- A signature with no slot. -/
abbrev smallSig : Signature.{0} := ⟨Empty, fun e => nomatch e⟩

/-- The formulas over it, with the calls whose mask codes are `Unit` and whose expressions and
values are `Nat`. -/
abbrev FormU : Type → Type := Form smallSig (callsOnly Unit Nat Nat)

/-- The ghost state of a world with invariants and saved propositions over formulas. -/
abbrev FormGF : Type → Type := GProd (Over FormU RegF) (GNamed (Over FormU SavedF))

example : InvIn FormGF FormU := inferInstance
example : NativeLabel FormU := inferInstance

/-! ## The world of the examples -/

section World
open Formula.World

/-- The labels of the world of the examples are its formulas. -/
example (r : Ordinal.{0}) : LabelAt Base GF U r = Form nodes asks (Carrier Base GF r) :=
  rfl

/-- The label of the handle of a code is its formula. -/
example (p : Code level) (N : Name → Prop) : p.handle N = invAt N 0 (p.form : U Raw) :=
  rfl

/-- At every knowledge the interpretation of the level reads the native labels, so the decoder of
the level reads the native leaf of a proposition that fits at the rank as the proposition. -/
example (G : Know) : ReadsNative (level.interp G) := inferInstance

example (G : Know) (P : WProp) [HasRank P 0] : level.dec G ⟨0, Form.native (repr 0 P)⟩ = P :=
  ReadsNative.read_repr (D := level.interp G) HasRank.fits

end World

/-! ## Native readings

At its own rank a level reads a native leaf as its lift at every knowledge; `repr r True`
reads as `True`, not as a spurious `False`. -/

section Self
open Formula.World

theorem level_interp_native_true (G : Know) :
    level.interp G 0 (.native (repr 0 iprop(True))) = iprop(True) :=
  (level.interp_native G 0 _).trans (lift_repr (fits_true 0))

end Self

/-! ### A ground level of the rank `Rank.succ Rank.zero`, at any ranks -/

section Ground
variable {I : Type u} [Rank I] {M Expr Val : Type (max u v)} {S A : Signature.{max u v}}
  {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)} [∀ X, UCMRA (GF X)]
  [FragmentIn (calls M Expr Val) A]
  (algs : (i : S.Slot) → Algebra S A B GF (Rank.succ (Rank.zero : I)) (S.part i))
  (G : Claim S A (Carrier B GF (Rank.succ (Rank.zero : I))) → IProp I B GF)

theorem ground_interp_native_true :
    (Level.ground algs).interp G Rank.zero (.native (repr Rank.zero iprop(True))) =
      iprop(True) :=
  ((Level.ground algs).interp_native G Rank.zero _).trans (lift_repr (fits_true Rank.zero))

theorem ground_interp_call (E : M) (e : Expr)
    (Q : Val → Form S A (Carrier B GF (Rank.zero : I))) :
    (Level.ground algs).interp G Rank.zero (Form.ofClaim (Claim.inject (callClaim E e Q))) =
      iprop(False) :=
  (Level.ground algs).interp_of_ne G (Std.ne_of_lt (Rank.lt_succ _)) _

theorem ground_interp_node (i : S.Slot) (o : (S.part i).Op)
    (kids : (S.part i).Pos o (Carrier B GF (Rank.zero : I)) →
      Form S A (Carrier B GF (Rank.zero : I))) :
    (Level.ground algs).interp G Rank.zero (.node i o kids) = iprop(False) :=
  (Level.ground algs).interp_of_ne G (Std.ne_of_lt (Rank.lt_succ _)) _

end Ground

/-! ### A level of rank `2` above the level of rank `0`

The import copies the ranks below `1`; the rank `1` is read by `defaultRest`. -/

section Above
open Formula.World

/-- The rank `1`. -/
abbrev one : Ordinal.{0} := Rank.succ 0

/-- The rank `2`. -/
abbrev two : Ordinal.{0} := Rank.succ one

theorem zero_lt_two : (0 : Ordinal.{0}) < two := Std.lt_trans (Rank.lt_succ 0) (Rank.lt_succ one)

/-- The level of the rank `2` above `level` at what is known. -/
abbrev levelTwo : Level nodes asks Base GF two :=
  theory.above (algebrasAt two)

variable (G : Formula.Claim nodes asks (Carrier Base GF two) → WProp)

theorem above_interp_native_true :
    levelTwo.interp G one (.native (repr one iprop(True))) = iprop(True) :=
  (levelTwo.interp_native G one _).trans (lift_repr (fits_true one))

theorem above_interp_call (E : Mask) (e : Exp) (Q : Val → U (Carrier Base GF one)) :
    levelTwo.interp G one (Form.ofClaim (Claim.inject (callClaim E e Q))) = iprop(False) :=
  (levelTwo.interp_of_ne G (Std.ne_of_lt (Rank.lt_succ one)) _).trans
    (level.above_rest_of_not_lt _ theory.fits_known (algebrasAt two) (Std.lt_irrefl (a := one)) _)

/-- A formula of the rank `0` reads above as below, at what is known. -/
theorem above_interp_below (x : U Raw) : levelTwo.interp G 0 x = level.interp World.known 0 x :=
  (levelTwo.interp_of_ne G (Std.ne_of_lt zero_lt_two) x).trans
    (level.above_rest_of_lt _ theory.fits_known (algebrasAt two) (Rank.lt_succ 0) x)

/-- The ask of a call claim of the rank `0` reads above as the known claim, not as `False`. -/
theorem above_interp_below_call (a : CallClaim) :
    levelTwo.interp G 0 (Form.ofClaim a) = World.known a :=
  (above_interp_below G _).trans ((level.interp_self _ _).trans (level.eval_ofClaim _ _))

end Above

end Formula.NativeLeaves
end NoStepIndex

end
