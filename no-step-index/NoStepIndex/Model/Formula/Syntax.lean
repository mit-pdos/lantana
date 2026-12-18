module

public import NoStepIndex.Model.Inv.Limits
public import NoStepIndex.Model.Combined.KnownFits

/-! # Formulas and their reading at a level

The labels of a rank `r` are formulas (`Form`) over two open signatures of fragments
(`Fragment`, `Signature`), which libraries contribute and a world chooses: the nodes of `S` build
an assertion, the asks of `A` are claims (`Claim`) that the knowledge answers, and a native leaf
is a proposition of the rank, the native label of the family. A fragment in a signature
(`FragmentIn`) has its nodes (`Form.put`) and the injection of its local claims into the claims
(`Claim.inject`, also a coercion). A level (`Level`) gives each slot of `S` an algebra and reads a
formula at a knowledge (`Level.eval`): an ask as the knowledge at its claim, a node by the algebra
installed for its fragment, so a library proves its rules from these local laws at every level
where its fragment is installed. At a knowledge that fits at `Rank.succ r` the reading fits
there, with no proof by the author of a formula, and every level reads a native leaf of any rank
as its lift; the interpretation, the decoder and the bound of a level follow (`Level.interp`,
`Level.dec`, `Level.bound`, the bound `.rank (Rank.succ r)`, which contains the rank `r`), and the
masked update at a knowledge under them (`Level.fupdAt`). A level names the types of its rank:
the formulas `L.Fm`, the claims `L.Claim`, the knowledges `L.Know`, the propositions parametric
in a knowledge `L.PredK`, and the local claims `L.Local F` of a fragment. The pattern of
fragments follows CRIS-lean (`NOTICE`). See `docs/two-foundations.md` §5.

## Main statements

`Level.eval_ofClaim`, `Level.fits_eval`, `Level.reduce`, `Level.interp_native` -/

@[expose] public section

namespace NoStepIndex
namespace Formula
open Iris Iris.BI ORA

universe u v w x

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

/-- The injection of a local claim `a` of a fragment in `A` into the claims: `a` at the slot of
the fragment. -/
@[coe] def Claim.inject [h : FragmentIn F A] (a : Args F X (Form S A X)) : Claim S A X := by
  obtain ⟨i, hi⟩ := h
  subst hi
  exact ⟨i, a⟩

/-- A local claim of a fragment in `A` is a claim, by its injection. -/
instance [FragmentIn F A] : CoeOut (Args F X (Form S A X)) (Claim S A X) := ⟨Claim.inject⟩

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
  intro a b h
  exact eq_of_heq (Sigma.mk.inj h).2

/-- The claims of two fragments installed at distinct slots are distinct. -/
theorem Claim.inject_ne {F' : Fragment.{x}} [h : FragmentIn F A] [h' : FragmentIn F' A]
    (hs : h.slot ≠ h'.slot) (a : Args F X (Form S A X)) (a' : Args F' X (Form S A X)) :
    Claim.inject a ≠ Claim.inject a' := fun heq =>
  hs ((Claim.fst_inject a).symm.trans ((congrArg Sigma.fst heq).trans (Claim.fst_inject a')))

/-- The formula of a claim: the ask of its operation and children at its slot. -/
def Form.ofClaim (c : Claim S A X) : Form S A X :=
  .ask c.1 c.2.op c.2.kids

end Injections

/-! ### Restriction to the local claims -/

section Restrict
variable {S A : Signature.{x}} {X : Type x} {F : Fragment.{x}} [FragmentIn F A] {Y : Sort w}

/-- The restriction of a family on the claims to the local claims of a fragment in `A`. -/
abbrev restrictLocal (G : Claim S A X → Y) : Args F X (Form S A X) → Y :=
  fun a => G (Claim.inject a)

end Restrict

/-- The native label of a carrier predicate is its native leaf. -/
instance Form.nativeLabel {S A : Signature.{x}} : NativeLabel (Form S A) :=
  ⟨Form.native⟩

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
the formulas of the other ranks. A formula of the rank `s ≠ r` reads as a proposition that fits at
`Rank.succ s`, and a native leaf as its lift. -/
structure Level (S A : Signature.{max u v}) (B : Type v) [UCMRA B]
    (GF : Type (max u v) → Type (max u v)) [∀ X, UCMRA (GF X)] (r : I) where
  /-- The algebra of the fragment at each slot. -/
  algebra : (i : S.Slot) → Algebra S A B GF r (S.part i)
  /-- The reading of the formulas of the other ranks. -/
  rest : (s : I) → Form S A (Carrier B GF s) → IProp I B GF
  /-- A formula of the rank `s` reads as a proposition that fits at `Rank.succ s`. -/
  fits_rest : ∀ s x, Fits (Rank.succ s) (rest s x)
  /-- A native leaf of the rank `s` reads as its lift. -/
  rest_native : ∀ s (p : Carrier B GF s), rest s (.native p) = lift s p

variable {S A : Signature.{max u v}} {B : Type v} [UCMRA B]
  {GF : Type (max u v) → Type (max u v)} [∀ X, UCMRA (GF X)]
variable {r : I} (L : Level S A B GF r)

/-! ### The types of a level

The formulas, the claims and the knowledges of the rank of a level, the propositions parametric
in a knowledge, and the local claims of a fragment: abbreviations, so that a statement at a level
names them and instance search, `simp` and the proof mode see the types they stand for. -/

/-- The formulas of a level: those of its rank `r`. -/
abbrev Level.Fm (_ : Level S A B GF r) : Type (max u v) :=
  Form S A (Carrier B GF r)

/-- The claims of a level, at which a knowledge is a proposition. -/
abbrev Level.Claim (_ : Level S A B GF r) : Type (max u v) :=
  Formula.Claim S A (Carrier B GF r)

/-- The knowledges of a level: a proposition at each claim. -/
abbrev Level.Know : Type (max u v) :=
  L.Claim → IProp I B GF

/-- The propositions of a level parametric in a knowledge. -/
abbrev Level.PredK : Type (max u v) :=
  L.Know → IProp I B GF

/-- The local claims of the fragment `F` at a level: an operation of `F` with a formula of the
level at each position. -/
abbrev Level.Local (F : Fragment.{max u v}) : Type (max u v) :=
  Args F (Carrier B GF r) L.Fm

/-! ### Reading a formula -/

/-- The reading of a formula of the rank `r` at the knowledge `G`: a native leaf is lifted, an
ask is the knowledge at its claim, and a node is read by the algebra of its slot, from its
children and their readings. -/
def Level.eval (G : L.Know) : L.Fm → IProp I B GF
  | .native p => lift r p
  | .ask i o kids => G ⟨i, ⟨o, kids⟩⟩
  | .node i o kids => (L.algebra i).eval o kids (fun j => Level.eval G (kids j))

/-- An ask reads as the knowledge at its claim. -/
theorem Level.eval_ofClaim (G : L.Know) (c : L.Claim) : L.eval G (Form.ofClaim c) = G c :=
  rfl

/-- The reading fits at `Rank.succ r` at a knowledge that fits there: a native leaf fits at `r`,
an ask by the knowledge, a node by its algebra. -/
theorem Level.fits_eval {G : L.Know} (hG : FitsAll (Rank.succ r) G) (x : L.Fm) :
    Fits (Rank.succ r) (L.eval G x) := by
  induction x with
  | native p => exact (fits_lift r p).mono (Rank.le_succ r)
  | ask i o kids _ => exact hG _
  | node i o kids ih => exact (L.algebra i).fits o kids _ ih

/-- The algebra `alg` of the fragment `F` is installed at the level `L`: it is the algebra of the
level at the slot of `F`. -/
class AlgebraIn (L : Level S A B GF r) {F : Fragment.{max u v}} [h : FragmentIn F S]
    (alg : Algebra S A B GF r F) : Prop where
  /-- The algebra at the slot of the fragment is `alg`. -/
  agrees : cast (congrArg (Algebra S A B GF r) h.eq_part) alg = L.algebra h.slot

/-- The local reduction law: a node of a fragment in the signature reads by the algebra installed
for it, from its children and their readings. -/
theorem Level.reduce {F : Fragment.{max u v}} [h : FragmentIn F S] (alg : Algebra S A B GF r F)
    [halg : AlgebraIn L alg] (G : L.Know) (o : F.Op) (kids : F.Pos o (Carrier B GF r) → L.Fm) :
    L.eval G (Form.put o kids) = alg.eval o kids (fun j => L.eval G (kids j)) := by
  obtain ⟨i, hi⟩ := h
  subst hi
  obtain ⟨heq⟩ := halg
  simp only [cast_eq] at heq
  subst heq
  rfl

/-! ### The interpretation of the labels -/

open Classical in
/-- The interpretation of the labels at the knowledge `G`: a formula of the rank `r` is read by
`L.eval G`, a formula of another rank by `L.rest`. The test `s = r` is classical. -/
noncomputable def Level.interp (G : L.Know) (s : I) (x : Form S A (Carrier B GF s)) :
    IProp I B GF :=
  if h : s = r then L.eval G (h ▸ x) else L.rest s x

/-- At the rank of the level the interpretation is the reading. -/
theorem Level.interp_self (G : L.Know) (x : L.Fm) : L.interp G r x = L.eval G x :=
  dite_eq_left rfl

/-- At another rank the interpretation is the reading of the other ranks. -/
theorem Level.interp_of_ne (G : L.Know) {s : I} (h : s ≠ r) (x : Form S A (Carrier B GF s)) :
    L.interp G s x = L.rest s x :=
  dite_eq_right h

/-- At a knowledge that fits at `Rank.succ r` the interpretation is stratified: the reading of
the rank `r` by `Level.fits_eval`, the others by `Level.fits_rest`. -/
theorem Level.stratified {G : L.Know} (hG : FitsAll (Rank.succ r) G) :
    Stratified (L.interp G) where
  fits s x := by
    by_cases h : s = r
    · subst h; rw [L.interp_self]; exact L.fits_eval hG x
    · rw [L.interp_of_ne G h]; exact L.fits_rest s x

/-- A native leaf of any rank reads as its lift, at every knowledge: at the rank of the level by
`Level.eval`, at another rank by `Level.rest_native`. -/
theorem Level.interp_native (G : L.Know) (s : I) (p : Carrier B GF s) :
    L.interp G s (.native p) = lift s p := by
  by_cases h : s = r
  · subst h
    exact L.interp_self G (.native p)
  · exact (L.interp_of_ne G h (.native p)).trans (L.rest_native s p)

/-- The interpretation reads the native labels, at every knowledge. -/
instance Level.interp_readsNative (G : L.Know) : ReadsNative (L.interp G) :=
  ⟨L.interp_native G⟩

/-- The decoder of the level at the knowledge `G`: the decoder of `L.interp G`. Reducible, so
that instance search sees the interpretation. -/
noncomputable abbrev Level.dec (G : L.Know) : Label I B GF (Form S A) → IProp I B GF :=
  NoStepIndex.dec (L.interp G)

/-- The bound of a level: `.rank (Rank.succ r)`, which contains the rank `r`. Every masked update
of the level is under it, and every invariant of the rank `r` is allocated and opened there.
Reducible, so that instance search finds `RankIn r L.bound`. -/
abbrev Level.bound (_ : Level S A B GF r) : Bound I :=
  .rank (Rank.succ r)

/-- The masked update of a level at the knowledge `G`: under the bound of the level, at the
decoder at `G`, from the mask `E₁` to the mask `E₂`. The word in which the invariants of formulas
and the libraries of claims state their rules. -/
noncomputable abbrev Level.fupdAt [InvIn GF (Form S A)] (G : L.Know) (E₁ E₂ : NSet Name)
    (P : IProp I B GF) : IProp I B GF :=
  fupd L.bound (L.dec G) E₁ E₂ P

/-! ### The default reading of the other ranks -/

/-- The reading of the formulas of the rank `s` that a level does not read otherwise: a native
leaf is its lift, an ask and a node are `False`. -/
def defaultRest (s : I) : Form S A (Carrier B GF s) → IProp I B GF
  | .native p => lift s p
  | .ask .. => iprop(False)
  | .node .. => iprop(False)

/-- The default reading of the rank `s` fits at `Rank.succ s`. -/
theorem fits_defaultRest (s : I) (x : Form S A (Carrier B GF s)) :
    Fits (Rank.succ s) (defaultRest s x) := by
  cases x with
  | native p => exact (fits_lift s p).mono (Rank.le_succ s)
  | ask => exact fits_false _
  | node => exact fits_false _

/-! ### The ground level -/

/-- The ground level of the rank `r` from the algebras `algs`: the formulas of the other ranks are
read by `defaultRest`. -/
abbrev Level.ground (algs : (i : S.Slot) → Algebra S A B GF r (S.part i)) : Level S A B GF r where
  algebra := algs
  rest := defaultRest
  fits_rest := fits_defaultRest
  rest_native _ _ := rfl

end Formula
end NoStepIndex

end
