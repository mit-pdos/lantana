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

end Formula
end NoStepIndex

end
