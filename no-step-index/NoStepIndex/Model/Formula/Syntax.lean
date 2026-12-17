import NoStepIndex.Model.InvTower.Below
import NoStepIndex.Model.Combined.KnownFits

/-! # Formulas and their reading at a level

The labels of a rank `r` are formulas (`Form`) over two open signatures of fragments
(`Fragment`, `Signature`): a native leaf (a proposition of the rank, the native label of the
family), the nodes of `S`, which build an assertion, and the asks of `A`, each a claim (`Claim`)
that the knowledge answers. A level (`Level`) gives `S` its meaning at `r`: an algebra per slot
(`Algebra`) and a reading of the formulas of the other ranks that reads a native leaf as its lift.
A formula reads at a knowledge (`Level.eval`): an ask as the knowledge at its claim, a node by its
algebra. At a knowledge that fits at `Rank.succ r` the reading fits there, so the interpretation
of the labels is stratified (`Level.stratified`). A library proves its rules from the local laws
(`Level.reduce`, `Level.eval_putAsk`) at every level where its fragment is installed
(`FragmentIn`, `AlgebraIn`). Mask codes are read by a `MaskMap`, a parameter of the judgments
that need masks. The pattern of fragments follows CRIS-lean (`NOTICE`). See
`docs/two-foundations.md` §5.

## Main statements

`Level.eval_ofClaim`, `Level.fits_eval`, `Level.reduce`, `Level.interp_native` -/

namespace NoStepIndex
namespace Formula
open Iris Iris.BI ORA

universe u v m w x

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

/-- The formulas over the carrier `X`, with the nodes of the signature `S` and the asks of the
signature `A`. -/
inductive Form (S A : Signature.{x}) (X : Type x) : Type x where
  /-- A proposition of the rank, stored natively: an element of the carrier. -/
  | native (p : X)
  /-- An ask: the claim of the operation `o` of the fragment at the slot `i` of `A`, with a
  formula at each of its positions, read at the knowledge. -/
  | ask (i : A.Slot) (o : (A.part i).Op) (kids : (A.part i).Pos o X → Form S A X)
  /-- A node: the operation `o` of the fragment at the slot `i` of `S`, with a formula at each of
  its positions. -/
  | node (i : S.Slot) (o : (S.part i).Op) (kids : (S.part i).Pos o X → Form S A X)

/-- An operation of the fragment `F` with an element of `Y` at each of its positions at the
carrier `X`. -/
structure Args (F : Fragment.{x}) (X Y : Type x) : Type x where
  /-- The operation. -/
  op : F.Op
  /-- The children, one at each position. -/
  kids : F.Pos op X → Y

/-- A claim: a slot of `A` and an operation of its fragment with a formula at each position. -/
abbrev Claim (S A : Signature.{x}) (X : Type x) : Type x :=
  (i : A.Slot) × Args (A.part i) X (Form S A X)

/-- The fragment `F` is in the signature `S`: it is the fragment at a slot. -/
class FragmentIn (F : Fragment.{x}) (S : Signature.{x}) where
  /-- The slot of the fragment. -/
  slot : S.Slot
  /-- The fragment at the slot is `F`. -/
  eq_part : F = S.part slot

section Injections
variable {S A : Signature.{x}} {X : Type x} {F : Fragment.{x}}

/-- A node of a fragment in `S`: the operation `o` of `F`, at its slot, with the formulas `kids`
at its positions. -/
def Form.put [h : FragmentIn F S] (o : F.Op) (kids : F.Pos o X → Form S A X) : Form S A X := by
  obtain ⟨i, hi⟩ := h
  subst hi
  exact .node i o kids

/-- A native leaf is not a node: a library that builds its formulas by `Form.put` tells them
apart from the native labels. -/
theorem Form.native_ne_put [h : FragmentIn F S] (p : X) (o : F.Op)
    (kids : F.Pos o X → Form S A X) : Form.native p ≠ Form.put o kids := by
  obtain ⟨i, hi⟩ := h
  subst hi
  exact nofun

/-- The claim of a local claim `a` of a fragment in `A`: `a` at the slot of the fragment. -/
def Claim.inject [h : FragmentIn F A] (a : Args F X (Form S A X)) : Claim S A X := by
  obtain ⟨i, hi⟩ := h
  subst hi
  exact ⟨i, a⟩

/-- The slot of an injected claim is the slot of its fragment. -/
theorem Claim.fst_inject [h : FragmentIn F A] (a : Args F X (Form S A X)) :
    (Claim.inject a).1 = h.slot := by
  obtain ⟨i, hi⟩ := h
  subst hi
  rfl

/-- The injection of one installation of a fragment is injective. -/
theorem Claim.inject_injective [h : FragmentIn F A] :
    Function.Injective (Claim.inject (S := S) (X := X) (h := h)) := by
  obtain ⟨i, hi⟩ := h
  subst hi
  intro a b e
  exact eq_of_heq (Sigma.mk.inj e).2

/-- The claims of two fragments installed at distinct slots are distinct. -/
theorem Claim.inject_ne {F' : Fragment.{x}} [h : FragmentIn F A] [h' : FragmentIn F' A]
    (hs : h.slot ≠ h'.slot) (a : Args F X (Form S A X)) (a' : Args F' X (Form S A X)) :
    Claim.inject a ≠ Claim.inject a' := fun e =>
  hs ((Claim.fst_inject a).symm.trans ((congrArg Sigma.fst e).trans (Claim.fst_inject a')))

/-- The formula of a claim: the ask of its operation and children at its slot. -/
def Form.ofClaim (k : Claim S A X) : Form S A X :=
  .ask k.1 k.2.op k.2.kids

/-- An ask of a fragment in `A`: the formula of the claim of the operation `o` of `F` with the
formulas `kids` at its positions. -/
def Form.putAsk [h : FragmentIn F A] (o : F.Op) (kids : F.Pos o X → Form S A X) : Form S A X :=
  Form.ofClaim (Claim.inject ⟨o, kids⟩)

open Classical in
/-- The family that is `P` at the claims of the fragment `F`, through its injection, and `G` at
the claims of the other slots: a knowledge with the keys of one fragment replaced. The test of the
slot is classical. -/
noncomputable def replaceLocal {Y : Sort w} [h : FragmentIn F A] (G : Claim S A X → Y)
    (P : Args F X (Form S A X) → Y) : Claim S A X → Y := by
  obtain ⟨i, hi⟩ := h
  subst hi
  exact fun k => if hk : k.1 = i then P (hk ▸ k.2) else G k

/-- At an injected claim the replaced family is `P`. -/
theorem replaceLocal_inject {Y : Sort w} [h : FragmentIn F A] (G : Claim S A X → Y)
    (P : Args F X (Form S A X) → Y) (a : Args F X (Form S A X)) :
    replaceLocal G P (Claim.inject a) = P a := by
  obtain ⟨i, hi⟩ := h
  subst hi
  exact dite_eq_left rfl

/-- At a claim of another slot the replaced family is `G`. -/
theorem replaceLocal_of_ne {Y : Sort w} [h : FragmentIn F A] (G : Claim S A X → Y)
    (P : Args F X (Form S A X) → Y) {k : Claim S A X} (hk : k.1 ≠ h.slot) :
    replaceLocal G P k = G k := by
  obtain ⟨i, hi⟩ := h
  subst hi
  exact dite_eq_right hk

/-- At a claim, the family with the keys of one fragment replaced is `P` at a local claim whose
injection is the claim, or `G` at the claim. -/
theorem replaceLocal_cases {Y : Sort w} [h : FragmentIn F A] (G : Claim S A X → Y)
    (P : Args F X (Form S A X) → Y) (k : Claim S A X) :
    (∃ a, Claim.inject a = k ∧ replaceLocal G P k = P a) ∨ replaceLocal G P k = G k := by
  obtain ⟨i, hi⟩ := h
  subst hi
  obtain ⟨j, b⟩ := k
  by_cases hj : j = i
  · subst hj
    exact .inl ⟨b, rfl, replaceLocal_inject (h := ⟨j, rfl⟩) G P b⟩
  · exact .inr (replaceLocal_of_ne (h := ⟨i, rfl⟩) G P hj)

end Injections

/-! ### Restriction and extension -/

section Restrict
variable {S A : Signature.{x}} {X : Type x} {F : Fragment.{x}} [FragmentIn F A] {Y : Sort w}

/-- The restriction of a family on the claims to the local claims of a fragment in `A`. -/
abbrev restrictLocal (G : Claim S A X → Y) : Args F X (Form S A X) → Y :=
  fun a => G (Claim.inject a)

end Restrict

section OneSlot
variable {S A : Signature.{x}} {X : Type x} {F : Fragment.{x}} [h : FragmentIn F A]
  [Subsingleton A.Slot] {Y : Sort w}

/-- In a signature with one slot, the local claim of a claim: the inverse of `Claim.inject`. -/
def Claim.project (k : Claim S A X) : Args F X (Form S A X) := by
  obtain ⟨i, hi⟩ := h
  subst hi
  exact Subsingleton.elim k.1 i ▸ k.2

theorem Claim.project_inject (a : Args F X (Form S A X)) : Claim.project (Claim.inject a) = a := by
  obtain ⟨i, hi⟩ := h
  subst hi
  rfl

theorem Claim.inject_project (k : Claim S A X) :
    Claim.inject (Claim.project k : Args F X (Form S A X)) = k := by
  obtain ⟨i, hi⟩ := h
  subst hi
  obtain ⟨j, b⟩ := k
  obtain rfl := Subsingleton.elim j i
  rfl

/-- In a signature with one slot, the extension of a family on the local claims of the fragment
to the claims. -/
abbrev extendLocal (H : Args F X (Form S A X) → Y) : Claim S A X → Y :=
  fun k => H (Claim.project k)

theorem extendLocal_inject (H : Args F X (Form S A X) → Y) (a : Args F X (Form S A X)) :
    extendLocal H (Claim.inject a) = H a :=
  congrArg H (Claim.project_inject a)

theorem restrictLocal_extendLocal (H : Args F X (Form S A X) → Y) :
    restrictLocal (extendLocal H) = H :=
  funext (extendLocal_inject H)

theorem extendLocal_restrictLocal (G : Claim S A X → Y) :
    extendLocal (restrictLocal G : Args F X (Form S A X) → Y) = G :=
  funext fun k => congrArg G (Claim.inject_project k)

end OneSlot

/-- The native label of a raw predicate is its native leaf. -/
instance Form.nativeLabel {S A : Signature.{x}} : NativeLabel (Form S A) :=
  ⟨Form.native⟩

/-! ## Notation

The formulas, the claims and the knowledges of the rank `r`, the propositions parametric in a
knowledge, and the local claims of a fragment `F`, for the files that `open Formula.Notation`.
They capture the names of the variables in scope: `I S A B GF r`. -/

namespace Notation

set_option hygiene false in
/-- The formulas of the rank `r`. -/
scoped notation "Fm" => Form S A (Carrier B GF r)

set_option hygiene false in
/-- The claims of the rank `r`: the keys of a knowledge. -/
scoped notation "Cl" => Claim S A (Carrier B GF r)

set_option hygiene false in
/-- The knowledges of the rank `r`. -/
scoped notation "Know" => Claim S A (Carrier B GF r) → IProp I B GF

set_option hygiene false in
/-- The propositions parametric in a knowledge of the rank `r`. -/
scoped notation "PredK" => (Claim S A (Carrier B GF r) → IProp I B GF) → IProp I B GF

set_option hygiene false in
/-- The local claims of the fragment `F` at the rank `r`. -/
scoped notation "Local " F:max => Args F (Carrier B GF r) (Form S A (Carrier B GF r))

end Notation

/-! ## A level -/

variable {I : Type u} [Rank I]

/-- The algebra of a fragment at the rank `r`: the meaning of an operation from the formulas at
its positions and from their meanings. It fits at `Rank.succ r` when the meanings of the children
do, whatever the formulas. -/
structure Algebra (S A : Signature.{max u v}) (B : Type v) [UCMRA B]
    (GF : Type (max u v) → Type (max u v)) [∀ X, UCMRA (GF X)] (r : I)
    (F : Fragment.{max u v}) where
  /-- The meaning of the operation `o`, from the formulas at its positions and their meanings. -/
  eval : (o : F.Op) → (F.Pos o (Carrier B GF r) → Form S A (Carrier B GF r)) →
    (F.Pos o (Carrier B GF r) → IProp I B GF) → IProp I B GF
  /-- The meaning fits at `Rank.succ r` when the meanings of the children do. -/
  fits : ∀ o kids vs, (∀ j, Fits (Rank.succ r) (vs j)) → Fits (Rank.succ r) (eval o kids vs)

/-- A level of formulas at the rank `r`: the algebra of each fragment of `S`, and the reading of
the formulas of the other ranks. A formula of the rank `s ≠ r` means a proposition that fits at
`Rank.succ s`, and a native leaf its lift. -/
structure Level (S A : Signature.{max u v}) (B : Type v) [UCMRA B]
    (GF : Type (max u v) → Type (max u v)) [∀ X, UCMRA (GF X)] (r : I) where
  /-- The algebra of the fragment at each slot. -/
  algebra : (i : S.Slot) → Algebra S A B GF r (S.part i)
  /-- The meaning of the formulas of the other ranks. -/
  rest : (s : I) → Form S A (Carrier B GF s) → IProp I B GF
  /-- A formula of the rank `s` means a proposition that fits at `Rank.succ s`. -/
  fits_rest : ∀ s p, Fits (Rank.succ s) (rest s p)
  /-- A native leaf of the rank `s` means its lift. -/
  rest_native : ∀ s (p : Carrier B GF s), rest s (.native p) = lift s p

variable {S A : Signature.{max u v}} {B : Type v} [UCMRA B]
  {GF : Type (max u v) → Type (max u v)} [∀ X, UCMRA (GF X)]
variable {r : I} (L : Level S A B GF r)

open Formula.Notation

/-! ### Reading a formula -/

/-- The reading of a formula of the rank `r` at the knowledge `G`: a native leaf is lifted, an
ask is the knowledge at its claim, and a node is read by the algebra of its slot, from its
children and their readings. -/
def Level.eval (G : Know) : Fm → IProp I B GF
  | .native p => lift r p
  | .ask i o kids => G ⟨i, ⟨o, kids⟩⟩
  | .node i o kids => (L.algebra i).eval o kids (fun j => Level.eval G (kids j))

/-- An ask reads as the knowledge at its claim. -/
theorem Level.eval_ofClaim (G : Know) (k : Cl) : L.eval G (Form.ofClaim k) = G k :=
  rfl

/-- The local reading law of an ask: the knowledge at the injected claim. -/
theorem Level.eval_putAsk {F : Fragment.{max u v}} [h : FragmentIn F A] (G : Know) (o : F.Op)
    (kids : F.Pos o (Carrier B GF r) → Fm) :
    L.eval G (Form.putAsk o kids) = G (Claim.inject ⟨o, kids⟩) :=
  L.eval_ofClaim G _

/-- The reading fits at `Rank.succ r` at a knowledge that fits there: a native leaf fits at `r`,
an ask by the knowledge, a node by its algebra. -/
theorem Level.fits_eval {G : Know} (hG : FitsAll (Rank.succ r) G) (p : Fm) :
    Fits (Rank.succ r) (L.eval G p) := by
  induction p with
  | native p => exact (fits_lift r p).mono (Rank.le_succ r)
  | ask i o kids _ => exact hG _
  | node i o kids ih => exact (L.algebra i).fits o kids _ ih

/-- The algebra `a` of the fragment `F` is installed at the level `L`: it is the algebra of the
level at the slot of `F`. -/
class AlgebraIn (L : Level S A B GF r) {F : Fragment.{max u v}} [h : FragmentIn F S]
    (a : Algebra S A B GF r F) : Prop where
  /-- The algebra at the slot of the fragment is `a`. -/
  agrees : cast (congrArg (Algebra S A B GF r) h.eq_part) a = L.algebra h.slot

/-- The local reduction law: a node of a fragment in the signature reads by the algebra installed
for it, from its children and their readings. -/
theorem Level.reduce {F : Fragment.{max u v}} [h : FragmentIn F S] (a : Algebra S A B GF r F)
    [ha : AlgebraIn L a] (G : Know) (o : F.Op) (kids : F.Pos o (Carrier B GF r) → Fm) :
    L.eval G (Form.put o kids) = a.eval o kids (fun j => L.eval G (kids j)) := by
  obtain ⟨i, hi⟩ := h
  subst hi
  obtain ⟨e⟩ := ha
  simp only [cast_eq] at e
  subst e
  rfl

/-! ### The interpretation of the labels -/

open Classical in
/-- The interpretation of the labels at the knowledge `G`: a formula of the rank `r` is read by
`L.eval G`, a formula of another rank by `L.rest`. The test `s = r` is classical. -/
noncomputable def Level.interp (G : Know) (s : I) (u : Form S A (Carrier B GF s)) :
    IProp I B GF :=
  if h : s = r then L.eval G (h ▸ u) else L.rest s u

/-- At the rank of the level the interpretation is the reading. -/
theorem Level.interp_self (G : Know) (u : Fm) : L.interp G r u = L.eval G u :=
  dite_eq_left rfl

/-- At another rank the interpretation is the reading of the other ranks. -/
theorem Level.interp_of_ne (G : Know) {s : I} (h : s ≠ r) (u : Form S A (Carrier B GF s)) :
    L.interp G s u = L.rest s u :=
  dite_eq_right h

/-- At a knowledge that fits at `Rank.succ r` the interpretation is stratified: the reading of
the rank `r` by `Level.fits_eval`, the others by `Level.fits_rest`. -/
theorem Level.stratified {G : Know} (hG : FitsAll (Rank.succ r) G) : Stratified (L.interp G) where
  fits s u := by
    by_cases h : s = r
    · subst h; rw [L.interp_self]; exact L.fits_eval hG u
    · rw [L.interp_of_ne G h]; exact L.fits_rest s u

/-- A native leaf of any rank reads as its lift, at every knowledge: at the rank of the level by
`Level.eval`, at another rank by `Level.rest_native`. -/
theorem Level.interp_native (G : Know) (s : I) (p : Carrier B GF s) :
    L.interp G s (.native p) = lift s p := by
  by_cases h : s = r
  · subst h
    exact L.interp_self G (.native p)
  · exact (L.interp_of_ne G h (.native p)).trans (L.rest_native s p)

/-- The interpretation reads the native labels, at every knowledge. -/
instance Level.interp_readsNative (G : Know) : ReadsNative (L.interp G) :=
  ⟨L.interp_native G⟩

/-- The decoder of the level at the knowledge `G`: the decoder of `L.interp G`. Reducible, so
that instance search sees the interpretation. -/
noncomputable abbrev Level.dec (G : Know) : Label I B GF (Form S A) → IProp I B GF :=
  NoStepIndex.dec (L.interp G)

/-- The domain of a level: the names below `Rank.succ r`. -/
abbrev Level.domain (_ : Level S A B GF r) : NSet (IName I) :=
  below (Rank.succ r)

/-! ### The default reading of the other ranks -/

/-- The reading of the formulas of the rank `s` that a level does not read otherwise: a native
leaf is its lift, an ask and a node are `False`. -/
def defaultRest (s : I) : Form S A (Carrier B GF s) → IProp I B GF
  | .native p => lift s p
  | .ask .. => iprop(False)
  | .node .. => iprop(False)

variable {s : I}

/-- By default a native leaf reads as its lift. -/
@[simp] theorem defaultRest_native (p : Carrier B GF s) :
    defaultRest s (.native p : Form S A (Carrier B GF s)) = lift s p :=
  rfl

/-- By default an ask reads as `False`. -/
@[simp] theorem defaultRest_ask (i : A.Slot) (o : (A.part i).Op)
    (kids : (A.part i).Pos o (Carrier B GF s) → Form S A (Carrier B GF s)) :
    defaultRest s (.ask i o kids) = iprop(False) :=
  rfl

/-- By default a node reads as `False`. -/
@[simp] theorem defaultRest_node (i : S.Slot) (o : (S.part i).Op)
    (kids : (S.part i).Pos o (Carrier B GF s) → Form S A (Carrier B GF s)) :
    defaultRest s (.node i o kids) = iprop(False) :=
  rfl

/-- The default reading of the rank `s` fits at `Rank.succ s`. -/
theorem fits_defaultRest (s : I) (p : Form S A (Carrier B GF s)) :
    Fits (Rank.succ s) (defaultRest s p) := by
  cases p with
  | native p => exact (fits_lift s p).mono (Rank.le_succ s)
  | ask => exact fits_false _
  | node => exact fits_false _

/-! ### The ground level and the masks -/

/-- The ground level of the rank `r` from the algebras `H`: the formulas of the other ranks are
read by `defaultRest`. -/
abbrev Level.ground (H : (i : S.Slot) → Algebra S A B GF r (S.part i)) : Level S A B GF r where
  algebra := H
  rest := defaultRest
  fits_rest := fits_defaultRest
  rest_native _ _ := rfl

/-- The meaning of the mask codes `M` at the rank `r`: each code reads as a set of names below
`Rank.succ r`. -/
structure MaskMap (r : I) (M : Type m) where
  /-- The set of names of a code. -/
  read : M → NSet (IName I)
  /-- A code reads as a set of names below `Rank.succ r`. -/
  subset : ∀ E, NSet.Subset (read E) (below (Rank.succ r))

/-- The masks of the rank `r`: the sets of names below `Rank.succ r`. -/
abbrev MaskAt (r : I) : Type u := {E : NSet (IName I) // NSet.Subset E (below (Rank.succ r))}

/-- The full mask of the rank `r`: every name below `Rank.succ r`. -/
abbrev MaskAt.full (r : I) : MaskAt r := ⟨below (Rank.succ r), NSet.Subset.refl _⟩

/-- The masks of the rank `r` as codes, each read as itself. -/
abbrev MaskMap.ground (r : I) : MaskMap r (MaskAt r) :=
  ⟨fun E => E.val, fun E => E.property⟩

end Formula
end NoStepIndex
