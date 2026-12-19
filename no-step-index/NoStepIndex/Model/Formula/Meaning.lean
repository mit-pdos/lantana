module

public import NoStepIndex.Model.Formula.Binders
public import NoStepIndex.Model.Formula.Invariants

/-! # Propositions as codes, and what a code means

A proposition with a rank in the bound of a level, `.rank (Rank.succ r)`, so at most `r`, is a
code at the level: its native code (`Code.ofProp`, written `↑P`), which a coercion that depends on
the proposition inserts where a code is expected, with the rank found by instance search
(`HasRank P s`, `RankIn s L.bound`: a bound that contains `ω` contains every finite rank). It
means `P` at every knowledge.

The meaning of a code is a field, `p.pred G`, which the proof mode sees through but does not show
as the proposition a user wrote. `Code.Means p P` (the code `p` means `P`) computes that
proposition, `P`, a function of the knowledge, by instance search on the syntax of the code: a
native code means its proposition, an ask the knowledge at its claim, a connective and a
quantifier themselves on what their children mean, the code of a handle that handle, and any
other code its meaning as the field holds it (`Code.Means.pred`, the default). A library whose
node has a meaning to show declares it, one instance proved by `rfl`. A rule whose body is the
meaning of a code states it as `P G` under `[p.Means P]`, so that the hypotheses and goals it
makes show `P`, as the invariants of a signature do (`HeapLang/Sig/Invariants.lean`).

## Main statements
`Code.ofProp`, `Code.Means`, `Code.Means.pred_eq` -/

@[expose] public section

namespace NoStepIndex
namespace Formula
open Iris Iris.BI ORA

universe u v d e

section Propositions
variable {I : Type u} [Rank I] {S A : Signature.{max u v}} {B : Type v} [UCMRA B]
  {GF : Type (max u v) → Type (max u v)} [∀ X, UCMRA (GF X)] {r : I} {L : Level S A B GF r}

namespace Code

/-! ## A proposition with a rank is a code -/

/-- The native code of a proposition whose rank `s`, found by instance search, is in the bound
of the level, so at most its rank `r`. -/
@[coe] abbrev ofProp (P : IProp I B GF) {s : I} [h : HasRank P s] [hs : RankIn s L.bound] :
    Code L :=
  native P (h.fits.mono (Rank.lt_succ_iff.1 (RankIn.lt (h := hs))))

/-- A proposition with a rank in the bound of a level is a code at the level: `↑P`. -/
instance coeDep_ofProp (P : IProp I B GF) {s : I} [HasRank P s] [RankIn s L.bound] :
    CoeDep (IProp I B GF) P (Code L) :=
  ⟨ofProp P⟩

/-! ## What a code means -/

/-- The code `p` means `P`: its meaning is `P` at every knowledge, where `P` is the proposition
that instance search computes from the syntax of `p` (an `outParam`), as the user wrote it. -/
class Means (p : Code L) (P : outParam L.PredK) : Prop where
  /-- The meaning of the code is `P`. -/
  pred_eq : p.pred = P

/-- Every code means its meaning as the field holds it: the default, when no other instance
applies. -/
instance (priority := low) Means.pred (p : Code L) : Means p p.pred :=
  ⟨rfl⟩

/-- A native code means its proposition. -/
instance Means.native (P : IProp I B GF) (h : Fits r P) : Means (native (L := L) P h) fun _ => P :=
  ⟨rfl⟩

/-- The native code of a proposition with a rank means the proposition. Under a reducible
definition, as `abbrev c : Code L := ↑P`, the instance `Means.native` would leave its proof
argument unassigned (its type is a proposition, which the unifier equates by proof irrelevance),
and instance search skips an answer with a metavariable. -/
instance Means.ofProp (P : IProp I B GF) {s : I} [HasRank P s] [RankIn s L.bound] :
    Means (ofProp (L := L) P) fun _ => P :=
  ⟨rfl⟩

/-- An ask means the knowledge at its claim. -/
instance Means.ofClaim (c : L.Claim) : Means (ofClaim c) fun G => G c :=
  ⟨rfl⟩

variable {p q : Code L} {P Q : L.PredK}

/-- The code of the handle of the invariant of `p` in `N` means that handle. -/
instance Means.inv [InvIn GF (Form S A)] [FragmentIn handles.{max u v} S] [Handles L]
    (N : NSet Name) : Means (p.inv N) fun _ => p.handle N :=
  ⟨rfl⟩

/-- The conditional of two codes means the conditional of what they mean. -/
instance Means.ite {c : Prop} [Decidable c] [hp : Means p P] [hq : Means q Q] :
    Means (if c then p else q) fun G => if c then P G else Q G :=
  ⟨by rw [← hp.pred_eq, ← hq.pred_eq]; split <;> rfl⟩

/-- The dependent conditional of two codes means the conditional of what they mean. -/
instance Means.dite {c : Prop} [Decidable c] {p : c → Code L} {q : ¬c → Code L}
    {P : c → L.PredK} {Q : ¬c → L.PredK} [hp : ∀ h, Means (p h) (P h)]
    [hq : ∀ h, Means (q h) (Q h)] :
    Means (if h : c then p h else q h) fun G => if h : c then P h G else Q h G :=
  ⟨by split <;> simp only [(hp _).pred_eq, (hq _).pred_eq, *]⟩

section Connectives
variable {TyCode : Type (max u v)} {El : Type (max u v) → TyCode → Type (max u v)}
  [Connectives L El]

/-- A pure proposition means itself. -/
instance Means.pure (φ : Prop) : Means (Code.pure (L := L) φ) fun _ => iprop(⌜φ⌝) :=
  ⟨rfl⟩

/-- The separating conjunction means that of what its children mean. -/
instance Means.sep [hp : Means p P] [hq : Means q Q] : Means (p.sep q) fun G => iprop(P G ∗ Q G) :=
  ⟨by rw [← hp.pred_eq, ← hq.pred_eq]⟩

/-- The magic wand means that of what its children mean. -/
instance Means.wand [hp : Means p P] [hq : Means q Q] :
    Means (p.wand q) fun G => iprop(P G -∗ Q G) :=
  ⟨by rw [← hp.pred_eq, ← hq.pred_eq]⟩

/-- The disjunction means that of what its children mean. -/
instance Means.or [hp : Means p P] [hq : Means q Q] : Means (p.or q) fun G => iprop(P G ∨ Q G) :=
  ⟨by rw [← hp.pred_eq, ← hq.pred_eq]⟩

/-- The intuitionistic modality means that of what its child means. -/
instance Means.box [hp : Means p P] : Means p.box fun G => iprop(□ P G) :=
  ⟨by rw [← hp.pred_eq]⟩

variable {t : TyCode} {p' : El (Carrier B GF r) t → Code L} {P' : El (Carrier B GF r) t → L.PredK}

/-- The universal quantifier over a type code means that of what its children mean. -/
instance Means.forall [hp : ∀ x, Means (p' x) (P' x)] :
    Means (Code.forall t p') fun G => iprop(∀ x, P' x G) :=
  ⟨funext fun G => by simp only [fun x => (hp x).pred_eq]⟩

/-- The existential quantifier over a type code means that of what its children mean. -/
instance Means.exists [hp : ∀ x, Means (p' x) (P' x)] :
    Means (Code.exists t p') fun G => iprop(∃ x, P' x G) :=
  ⟨funext fun G => by simp only [fun x => (hp x).pred_eq]⟩

/-- The finite separating conjunction means that of what its children mean. -/
instance Means.bigSepL {α : Type _} {p : α → Code L} {P : α → L.PredK}
    [hp : ∀ x, Means (p x) (P x)] (xs : List α) :
    Means (bigSepL p xs) fun G => iprop([∗list] x ∈ xs, P x G) :=
  ⟨funext fun G => by simp only [fun x => (hp x).pred_eq]⟩

end Connectives

end Code

end Propositions

section Data
variable {I : Type (max d e + 1)} [Rank I] {S A : Signature.{max d e + 1}} {B : Type (max d e)}
  [UCMRA B] {GF : Type (max d e + 1) → Type (max d e + 1)} [∀ X, UCMRA (GF X)] {r : I}
  {Ops : TyOps.{max d e}} {L : Level.{max d e + 1, max d e} S A B GF r}
  [Connectives L (Ty.El (Ops := Ops))] {α : Type e} {p : α → Code L} {P : α → L.PredK}

namespace Code

/-- The existential quantifier over a type of data means that of what its children mean. -/
instance Means.existsData [hp : ∀ x, Means (p x) (P x)] :
    Means (existsData p) fun G => iprop(∃ x, P x G) :=
  ⟨funext fun G => by simp only [fun x => (hp x).pred_eq]⟩

/-- The universal quantifier over a type of data means that of what its children mean. -/
instance Means.forallData [hp : ∀ x, Means (p x) (P x)] :
    Means (forallData p) fun G => iprop(∀ x, P x G) :=
  ⟨funext fun G => by simp only [fun x => (hp x).pred_eq]⟩

end Code

end Data

/-! ## A proposition with a code

A proposition whose rank is not in the bound of a level has no native code: a library's handle,
as the spin lock's `isLock γ lk R := ∃ l, ⌜lk = #l⌝ ∧ inv N (lockInv γ l R)`, holds an invariant
of the level's own rank, and so has the rank above it (`HasRank.handle`). It is a code when a code
means it at every knowledge, as the handle of an invariant is the meaning of the code of that
invariant (`Code.inv`): `HasCode L P`, the code of `P`, the class in the direction opposite to
`Code.Means`. A library declares one instance per handle, which instance search finds from the
definition of the handle, taking the proposition apart as `code(…)` takes its syntax: the
connectives and the quantifiers that codes have; a conjunction `P ∧ Q` with a persistent side,
which equals `P ∗ Q`; the handle of an invariant; a proposition with a code; a proposition with a
rank in the bound, as its native code:

    instance isLock_hasCode (γ : GName) (lk : Val) (R : S.Code) :
        HasCode S.level (isLock γ lk R) := by
      unfold isLock; infer_instance

An interface whose handle a client stores has the instance as a field (`HeapLang.Lock`). The code
of the proposition under its name is `Code.ofHasCode P`, written `↑P`, and `P` inside `code(…)`,
whose leaf takes it for a proposition with no rank in the bound (`Model/Formula/Notation.lean`):
its formula is that of the declared code, so its invariant is that code's, and it means `P`
(`Code.Means.ofHasCode`), so an invariant that stores a handle opens to the handle under its
name. The handles of handles follow: the code of a handle in a code is itself a leaf of the
code. -/

section Handles
variable {I : Type u} [Rank I] {S A : Signature.{max u v}} {B : Type v} [UCMRA B]
  {GF : Type (max u v) → Type (max u v)} [∀ X, UCMRA (GF X)] {r : I}

/-- The proposition `P` has a code at the level `L`: a code that means `P` at every knowledge.
A library declares it for its handle, which holds an invariant and so has no rank in the bound,
by the instances below. -/
class HasCode (L : Level S A B GF r) (P : IProp I B GF) where
  /-- The code. -/
  code : Code L
  /-- The code means `P` at every knowledge. -/
  pred_eq : code.pred = fun _ => P

namespace Code
variable {L : Level S A B GF r}

/-- The code of a proposition with a code, under the proposition's name: the formula of the
declared code, and the meaning `P`. Written `↑P`, and `P` inside `code(…)`. -/
@[coe] def ofHasCode (P : IProp I B GF) [h : HasCode L P] : Code L :=
  h.code.stated (fun _ => P) h.pred_eq

/-- The code of a proposition with a code means the proposition. -/
instance Means.ofHasCode (P : IProp I B GF) [HasCode L P] :
    Means (ofHasCode (L := L) P) fun _ => P :=
  ⟨rfl⟩

/-- A proposition with a code is a code, where a code is expected; a proposition with a rank in
the bound is its native code first (`Code.coeDep_ofProp`). -/
instance (priority := low) coeDep_ofHasCode (P : IProp I B GF) [HasCode L P] :
    CoeDep (IProp I B GF) P (Code L) :=
  ⟨ofHasCode P⟩

end Code

namespace HasCode
variable {L : Level S A B GF r} {P Q : IProp I B GF}

/-- A proposition with a rank in the bound has its native code. -/
instance (priority := low) ofRank (P : IProp I B GF) {s : I} [HasRank P s] [RankIn s L.bound] :
    HasCode L P :=
  ⟨Code.ofProp P, rfl⟩

/-- The handle of the invariant of a code has the code of that invariant. -/
noncomputable instance handle [InvIn GF (Form S A)] [FragmentIn handles.{max u v} S] [Handles L]
    (p : Code L) (N : NSet Name) : HasCode L (p.handle N) :=
  ⟨p.inv N, rfl⟩

section Connectives
variable {TyCode : Type (max u v)} {El : Type (max u v) → TyCode → Type (max u v)}
  [Connectives L El]

/-- A pure proposition has its code. -/
instance pure (φ : Prop) : HasCode L iprop(⌜φ⌝) :=
  ⟨Code.pure φ, rfl⟩

/-- A separating conjunction has the separating conjunction of the codes of its sides. -/
instance sep [HasCode L P] [HasCode L Q] : HasCode L iprop(P ∗ Q) :=
  ⟨(Code.ofHasCode P).sep (Code.ofHasCode Q), rfl⟩

/-- A conjunction with a persistent side is the separating conjunction of its sides, and has its
code. -/
instance and [HasCode L P] [HasCode L Q] [Std.TCOr (Persistent P) (Persistent Q)] :
    HasCode L iprop(P ∧ Q) :=
  ⟨(Code.ofHasCode P).sep (Code.ofHasCode Q),
    funext fun _ => BI.equiv_iff.2 (persistent_and_sep (P := P) (Q := Q)).symm⟩

/-- A disjunction has the disjunction of the codes of its sides. -/
instance or [HasCode L P] [HasCode L Q] : HasCode L iprop(P ∨ Q) :=
  ⟨(Code.ofHasCode P).or (Code.ofHasCode Q), rfl⟩

/-- A magic wand has the magic wand of the codes of its sides. -/
instance wand [HasCode L P] [HasCode L Q] : HasCode L iprop(P -∗ Q) :=
  ⟨(Code.ofHasCode P).wand (Code.ofHasCode Q), rfl⟩

/-- The intuitionistic modality of a proposition has that of its code. -/
instance box [HasCode L P] : HasCode L iprop(□ P) :=
  ⟨(Code.ofHasCode P).box, rfl⟩

/-- A finite separating conjunction has that of the codes of its members. -/
noncomputable instance bigSepL {α : Type _} {P : α → IProp I B GF} [∀ x, HasCode L (P x)]
    (xs : List α) : HasCode L iprop([∗list] x ∈ xs, P x) :=
  ⟨Code.bigSepL (fun x => Code.ofHasCode (P x)) xs, rfl⟩

end Connectives

end HasCode

end Handles

section HandlesData
variable {I : Type (max d e + 1)} [Rank I] {S A : Signature.{max d e + 1}} {B : Type (max d e)}
  [UCMRA B] {GF : Type (max d e + 1) → Type (max d e + 1)} [∀ X, UCMRA (GF X)] {r : I}
  {Ops : TyOps.{max d e}} {L : Level.{max d e + 1, max d e} S A B GF r}
  [Connectives L (Ty.El (Ops := Ops))] {α : Type e} {P : α → IProp I B GF}

/-- An existential quantifier over a type of data has the quantifier of the codes of its body. -/
instance HasCode.«exists» [∀ x, HasCode L (P x)] : HasCode L iprop(∃ x, P x) :=
  ⟨Code.existsData fun x => Code.ofHasCode (P x), rfl⟩

/-- A universal quantifier over a type of data has the quantifier of the codes of its body. -/
instance HasCode.«forall» [∀ x, HasCode L (P x)] : HasCode L iprop(∀ x, P x) :=
  ⟨Code.forallData fun x => Code.ofHasCode (P x), rfl⟩

end HandlesData

end Formula
end NoStepIndex

end
