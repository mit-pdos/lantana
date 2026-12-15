import NoStepIndex.ProgramLogic.Combined.AtLevel
import NoStepIndex.ProgramLogic.Knowledge.Replacement
import NoStepIndex.Model.InvTower.WorldOrder

/-! # Formulas: one open language for the contracts of a rank

The contracts of a rank `r` are written in one formula language, above the combination of the two
foundations (`docs/two-foundations.md`, §5). The language is open: its operations are grouped in
*fragments*, and a world chooses the fragments it has.

* A *fragment* (`Fragment`) is a type of operations with, for each operation, the type of the
  positions of its children at a carrier. A *signature* (`Signature`) is a family of fragments
  over a small type of slots.
* A *formula* (`Form`) over a carrier `X` is a tree with three kinds of nodes: a *native* leaf is
  an element of `X`, a proposition of the rank stored natively; a *call* leaf is a claim, read at
  the knowledge; a *node* is an operation of the fragment at a slot, with a formula at each
  position. A claim (`Claim`) is a mask code, an expression and a postcondition formula. The
  names of every rank are formulas (`InvIn GF (Form Mask Expr Val S)`), and a knowledge is a
  family over the claims.
* A fragment is *in* a signature (`FragmentIn F S`) when it is the fragment at one of its slots;
  then a node of the fragment is formed without naming the slot (`Form.put`), and it is not a
  native leaf (`Form.native_ne_put`).
* `Fm`, `Cl` and `Know` are the formulas, the claims and the knowledges of the rank `r`, and
  `PredK` the propositions parametric in a knowledge: one set of notations for a section whose
  variables have the names of this file, opened by `open Formula.Notation`.

The pattern of a fragment, of its membership in a signature and of the local reduction law below
follows CRIS-lean (`CRIS/CRIS/Lib/SAT.lean`, see `NOTICE`): its SAT.t, GAT.inG, GATIntp.inG and
SATRed.cur are `Fragment`, `FragmentIn`, `AlgebraIn` and `Level.reduce` here.

**Levels.** A *level* (`Level`) gives the meaning of a signature at the rank `r`: one *algebra*
per slot (`Algebra`: the meaning of the operations of a fragment, from the formulas at its
positions and their meanings, which fits at `Rank.succ r` when the meanings do), the meaning of
the mask codes (sets of names below `Rank.succ r`), and how the names of the other ranks are read
(`rest`). For a level `L` at the rank `r` and a knowledge `G`:

* `L.eval G` reads a formula: a native leaf `p` is `lift r p`, a call leaf `call E e Q` is the
  claim `⟨E, e, Q⟩` at `G` (`Level.read_call`, by `rfl`), and a node is read by the algebra of
  its slot, from its children and their readings. The reading fits at `Rank.succ r` at a
  knowledge that fits there (`Level.fits_eval`), so the decoder of the names (`Level.interp`:
  `L.eval G` at the rank `r`, `L.rest` at the other ranks) is stratified at such a knowledge
  (`Level.stratified`). An algebra never sees the knowledge: a reading depends on it only at its
  call leaves.
* An algebra is *installed* at a level (`AlgebraIn L a`) when it is the algebra of the level at
  the slot of its fragment. Then a node of the fragment reads by that algebra: the *local
  reduction law* (`Level.reduce`). A library proves its rules once from the law, at every level
  where its fragment and its algebra are installed, without unfolding the table of the level.
* The claims of the level (`Level.claims`) have the decoder of `L.interp G`, the masks read by
  `L.mask` and the postconditions read by `L.eval G`. They are at the level `Rank.succ r`
  (`Level.atLevel`) when the program parameters fit at a rank `s` below `Rank.succ r`
  (`ProgramRank` at `s`, and `RankLe s (Rank.succ r)`).
* What is known (`Level.known`) is over the names below `Rank.succ r`, with the empty ambient
  call specification; a global knowledge (`Level.Global`) is one that the validity of the claims
  generates.
  Every global knowledge fits at `Rank.succ r` (`Level.fits_global`, from
  `Claims.AtLevel.fits_global`, `ProgramLogic/Combined/AtLevel.lean`), what is known in
  particular (`Level.fits_known`), so the decoder at what is known is stratified, an instance
  (`Level.stratified_known`) that rank inference finds. This is where the two foundations meet
  in the language.
* A level fixes the empty ambient call specification in `Level.Global`, `Level.known` and
  `Level.wp`. Claims of the level that call an ambient specification `J` are known in
  `L.claims.known L.domain J`, with the rules of `Claims` (which hold at every `J`), the reading
  of a code (`Encoded.read`, at every knowledge) and `Level.atLevel` (which does not depend on
  `J`).
* The plain weakest precondition at what is known of a claim (`Level.plainWp`) is the weakest
  precondition at what is known (`Level.wp`: over the names below `Rank.succ r`, at the decoder of
  what is known, with no interface) of its expression, at its mask, with its postcondition read
  at what is known. It is `Claims.plain` at the claims of the level, by `rfl`
  (`ProgramLogic/Knowledge/Positions.lean`), so the rules of the positions of a claim apply to
  the claims of a level as they are. A known claim runs: it gives its plain weakest
  precondition at what is known (`Level.run`, from `Claims.known_pwp`). In a predicate of the
  knowledge that moves along a polarity (`Moves`, `ProgramLogic/Knowledge/Replacement.lean`),
  such as the meaning of a code, what is known is withdrawn to the plain weakest preconditions
  given a bridge at every negative claim, and deposited back given one at every positive claim
  (`Level.withdraw`, `Level.deposit`, from `Claims.withdraw`, `Claims.deposit`); with no
  negative claim, no bridge is needed to withdraw (`Level.positive`), and with no positive
  claim, none to deposit (`Level.negative`).
* A level at a higher rank that reads the names below `Rank.succ r` as the decoder of what is
  known at `L` extends the world of `L`, at every knowledge (`Level.subWorld`, from
  `subWorld_below_dec`, `Model/InvTower/WorldOrder.lean`): the world of a lower level
  is imported as it is (`ProgramLogic/Formula/Import.lean`).

| Statement | Here |
|---|---|
| fragments, signatures | `Fragment`, `Signature` |
| the formulas and the claims | `Form`, `Claim` |
| a fragment in a signature, and its nodes | `FragmentIn`, `Form.put` |
| a native leaf is not a node | `Form.native_ne_put` |
| the notations of the formulas, claims and knowledges | `Fm`, `Cl`, `Know`, `PredK` |
| the meaning of a fragment at a rank | `Algebra` |
| a level: the algebras, the masks and the other ranks | `Level` |
| the reading of a formula; a call leaf reads as the claim | `Level.eval`, `Level.read_call` |
| at a knowledge that fits at `Rank.succ r`, the reading fits there | `Level.fits_eval` |
| an algebra installed at a level, and the local reduction law | `AlgebraIn`, `Level.reduce` |
| the decoder, stratified at a knowledge that fits | `Level.interp`, `Level.stratified` |
| the claims of a level, at the level `Rank.succ r` | `Level.claims`, `Level.atLevel` |
| a global knowledge, what is known | `Level.Global`, `Level.known`, `Level.global_known` |
| a global knowledge fits at `Rank.succ r` | `Level.fits_global` |
| what is known fits at `Rank.succ r` | `Level.fits_known` |
| the decoder at what is known is stratified, an instance | `Level.stratified_known` |
| the weakest precondition at what is known, the plain one | `Level.wp`, `Level.plainWp` |
| a known claim runs | `Level.run` |
| withdraw and deposit a predicate that moves | `Level.withdraw`, `Level.deposit` |
| withdraw with no negative claim | `Level.positive` |
| deposit with no positive claim | `Level.negative` |
| a level above extends the world of a level below | `Level.subWorld` |

**Universes.** The ranks are in `Type u`, the masks of a level too; the language is in `Type l`;
the base is in `Type (max v l)` and the carriers in `Type (max u v l)`. The fragments and the
signature are at the universe of the carriers, so the formulas over a carrier are in the universe
of the carrier, as the signature of a world must be, with no lifting; the slots are a small type
(a family of fragments over a large index is one fragment). `Form` itself takes the universe of
each of its parameters. The universe `v` is found by unification, which compares the arguments of
a maximum in the order of their names: the name of `v` comes after those of `l` and `u`. Where
unification stops at a maximum, the universes are given explicitly. At the HeapLang world of the
examples the ranks are the ordinals, in `Type 1`, and the language and the base are in `Type`
(`Examples/ProgramLogic/Formula/World.lean`). -/

noncomputable section

namespace NoStepIndex
namespace Formula
open Iris Iris.BI ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language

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
knowledge, in a section whose variables have the names of the section `Level` below. A section
opens them with `open Formula.Notation`. -/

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

section Level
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
def Level.interp (G : Know) (s : I) (u : Form Mask Expr Val S (Carrier B GF s)) :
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

/-! ### The claims of a level -/

variable [InvIn GF (Form Mask Expr Val S)]

/-- The domain of a level: the names below `Rank.succ r`. -/
abbrev Level.domain (_ : Level Mask Expr Val S B GF r) : NSet (IName I) :=
  below (Rank.succ r)

/-- The claims of a level: the decoder at `G` is the decoder of `L.interp G`, a mask is read by
`L.mask`, a postcondition by `L.eval G`. -/
abbrev Level.claims : Claims (IProp I B GF) (IName I) (Label I B GF (Form Mask Expr Val S))
    Expr Val Cl where
  dec G := dec (L.interp G)
  mask c := L.mask c.mask
  expr c := c.expr
  post G c v := L.eval G (c.post v)

variable {State Obs : Type _} [Language Expr State Obs Val] [ProgramG (IProp I B GF) State Val]

/-- A global knowledge of a level: one that the validity of its claims generates, over its
domain and with the empty ambient call specification. With an ambient call specification `J`,
the global knowledges are `L.claims.Global L.domain J`. -/
abbrev Level.Global (G : Know) : Prop := L.claims.Global L.domain ∅ G

/-- What is known at a level, with the empty ambient call specification: its claims call
nothing but claims. Claims that call an ambient specification `J` are known in
`L.claims.known L.domain J`, with the rules of `Claims`, which hold at every `J`; a code reads
as its meaning at every knowledge (`Encoded.read`), and `Level.atLevel` does not depend on `J`
(with `J.FitsAt (Rank.succ r)`, `L.atLevel.fits_global` fits the global knowledges). -/
def Level.known : Know := L.claims.known L.domain ∅

/-- What is known is a global knowledge. -/
theorem Level.global_known : L.Global L.known := Claims.global_known

/-- The weakest precondition at what is known: over the domain of the level, at the decoder of
what is known, with no interface, at the mask read from the code `E`. With an ambient call
specification `J`, the weakest precondition of a claim at what is known is
`L.claims.plain L.domain J (L.claims.known L.domain J)` (`Claims.plain`). -/
abbrev Level.wp (E : Mask) (e : Expr) (Q : Val → IProp I B GF) : IProp I B GF :=
  pwp L.domain (L.claims.dec L.known) ∅ ⊥ (L.mask E) e Q

/-- **The plain weakest precondition at what is known** of a claim of the level: the weakest
precondition at what is known of its expression, at its mask, with its postcondition read at
what is known. -/
abbrev Level.plainWp (c : Cl) : IProp I B GF :=
  L.wp c.mask c.expr (fun v => L.eval L.known (c.post v))

/-- **A known claim runs**: it gives its plain weakest precondition at what is known. This is
`Claims.known_pwp` at the claims of the level. -/
theorem Level.run (c : Cl) : L.known c ⊢ L.plainWp c :=
  Claims.known_pwp (A := L.claims) (S := L.domain) (c := c)

section Replacement
variable {s : Polarity Cl} {P : PredK}

/-- **Withdraw** at a level: a predicate of the knowledge that moves along `s`, at what is known,
gives itself at the plain weakest preconditions at what is known, given a bridge at every
negative claim (`Claims.withdraw`). The meaning of a code is such a predicate. -/
theorem Level.withdraw (hP : Moves s P) (bridge : ∀ c, s.neg c → L.plainWp c ⊢ L.known c) :
    P L.known ⊢ P L.plainWp :=
  Claims.withdraw (A := L.claims) (S := L.domain) hP bridge

/-- **Deposit** at a level: a predicate of the knowledge that moves along `s`, at the plain
weakest preconditions at what is known, gives itself at what is known, given a bridge at every
positive claim (`Claims.deposit`). -/
theorem Level.deposit (hP : Moves s P) (bridge : ∀ c, s.pos c → L.plainWp c ⊢ L.known c) :
    P L.plainWp ⊢ P L.known :=
  Claims.deposit (A := L.claims) (S := L.domain) hP bridge

/-- **A predicate with no negative claim is withdrawn with no bridge** (`Claims.positive`). -/
theorem Level.positive (hP : Moves s P) (h : ∀ c, ¬ s.neg c) : P L.known ⊢ P L.plainWp :=
  Claims.positive (A := L.claims) (S := L.domain) hP h

/-- **A predicate with no positive claim is deposited with no bridge** (`Claims.negative`). -/
theorem Level.negative (hP : Moves s P) (h : ∀ c, ¬ s.pos c) : P L.plainWp ⊢ P L.known :=
  Claims.negative (A := L.claims) (S := L.domain) hP h

end Replacement

/-- **The claims are at the level `Rank.succ r`** when the program parameters fit at a rank `s`
below it: at a knowledge that fits, world satisfaction fits (`fits_wsat`, at the stratified
decoder, `Level.stratified`) and so do the postconditions (`Level.fits_eval`); the masks lie
below `Rank.succ r`. -/
theorem Level.atLevel {s : I} [ProgramRank I B GF State Val s] [hs : RankLe s (Rank.succ r)] :
    L.claims.AtLevel (Rank.succ r) where
  wsat _ hG := haveI := L.stratified hG; fits_wsat
  mask c := L.mask_subset c.mask
  post _ hG _ _ := L.fits_eval hG _
  state σ := (ProgramRank.fits_stateInterp σ).mono hs.le
  fork v := (ProgramRank.fits_forkPost v).mono hs.le

/-- **Every global knowledge fits at `Rank.succ r`** (`Claims.AtLevel.fits_global`). -/
theorem Level.fits_global {s : I} [ProgramRank I B GF State Val s] [RankLe s (Rank.succ r)]
    {G : Know} (h : L.Global G) : FitsAll (Rank.succ r) G :=
  L.atLevel.fits_global h

/-- **What is known fits at `Rank.succ r`.** -/
theorem Level.fits_known {s : I} [ProgramRank I B GF State Val s] [RankLe s (Rank.succ r)] :
    FitsAll (Rank.succ r) L.known :=
  L.fits_global L.global_known

/-- **The decoder at what is known is stratified**, an instance (`Level.stratified` at
`Level.fits_known`): rank inference on `L.wp` and on a masked update of the level finds it. -/
instance Level.stratified_known {s : I} [ProgramRank I B GF State Val s]
    [RankLe s (Rank.succ r)] : Stratified (L.interp L.known) :=
  L.stratified L.fits_known

/-- **A level above extends the world of a level below.** A level `L'` at a higher rank `r'`,
over the same signature, whose names below `Rank.succ r` are read as the decoder of what is known
at `L`, extends the world of what is known at `L` (`SubWorld`), at every knowledge `G` of `L'`:
its domain is larger and its decoder agrees below `Rank.succ r`. -/
theorem Level.subWorld {r' : I} (L' : Level Mask Expr Val S B GF r') (hr : r < r')
    (hrest : ∀ s, s < Rank.succ r → ∀ u, L'.rest s u ⊣⊢ L.interp L.known s u)
    (G : Claim Mask Expr Val S (Carrier B GF r') → IProp I B GF) :
    SubWorld L.domain (L.claims.dec L.known) L'.domain (L'.claims.dec G) := by
  refine subWorld_below_dec (Rank.succ_le_succ_iff.2 (Std.le_of_lt hr)) ?_
  intro s hs u
  have hne : s ≠ r' := Std.ne_of_lt (Std.lt_of_le_of_lt (Rank.lt_succ_iff.1 hs) hr)
  rw [L'.interp_of_ne G hne]
  exact (hrest s hs u).symm

end Level

end Formula
end NoStepIndex

end
