module

public import NoStepIndex.HeapLang.Lib.Counter
public import NoStepIndex.HeapLang.Lib.SpinLock
public import NoStepIndex.HeapLang.Lib.LandinsKnot
public import NoStepIndex.HeapLang.Lib.TicketLock
public import NoStepIndex.HeapLang.Lib.RwSpinLock
public import NoStepIndex.HeapLang.Lib.LockedQueue
public import NoStepIndex.HeapLang.Lib.Mailbox
public import NoStepIndex.HeapLang.Lib.Spawn

/-! # Codes written as propositions, pinned

The notation `code(…)` (`Model/Formula/Notation.lean`) at a variable signature: each form and the
constructor of codes it gives, by an equality of terms (`#guard_expr … =ₛ …`); the codes as they
print; what each form means, found by instance search (`Code.Means`), under binders too; the
invariant `inv N P`, which reads its argument as a code, and the allocation of an invariant whose
code is written `code(…)`. The invariants of the libraries, written once as abbreviations: the
spin lock's, also in place, and Landin's knot's, with their meanings found and one `iinv` on
each, which gives the proposition as written (the bound variables of its binders named `x`, by
the instances). The code of a library's handle (`HasCode`): the forms with a handle in them, a
handle of a handle, as they print, what they mean, one `iinv` that gives the handle back under
its name, the allocation of an invariant that stores a handle, a lock in a lock at the interface,
the spin lock's code found from its definition, and the code of every library's handle. The
meaning of each form found through abbreviations: under one, under two, and under two whose inner
one is applied to arguments, as the counter's invariants are written (`mcounterInv`,
`ccounterInv`). The refusals are pinned by
their messages: a proposition with no rank and no code, one whose rank is not in the bound and
that has no code, a code under a connective that codes do not have, a leaf that is neither a code
nor a proposition, a form whose type of codes is not known or is not one, data in a universe the
level does not quantify over, a proposition given to a rule that takes a code, in a term and in
a tactic proof, and the refusals of the coercion of a proposition to a code (`↑P`). The codes
that `code(…)` does not write are pinned with their meanings too: the default, which means the
predicate of the code, a native code, and the quantifiers over the carrier.

## Main statements
None: the file is a test. -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Tests.Interface.Codes
open Iris Iris.BI Iris.ProofMode
open Iris.ProgramLogic Iris.ProgramLogic.Language
open Iris.HeapLang (Loc Exp Val State)
open HeapLangNotation
open Formula
open scoped Sig

/-! ## The forms and the constructors they give -/

section Grammar
variable {S : Sig} (l : Loc) (N : Namespace) (c : S.Claim) (φ : Prop) [Decidable φ] (b : Bool)
  (xs : List Loc) {p q : S.Code} (A B : S.iProp) [HasRank A Rank.zero] [HasRank B Rank.zero]

#guard_expr (code(p ∗ q) : S.Code) =ₛ (Code.sep p q : S.Code)
#guard_expr (code(p -∗ q) : S.Code) =ₛ (Code.wand p q : S.Code)
#guard_expr (code(p ∨ q) : S.Code) =ₛ (Code.or p q : S.Code)
#guard_expr (code(□ p) : S.Code) =ₛ (Code.box p : S.Code)
#guard_expr (code(⌜φ⌝) : S.Code) =ₛ (Code.pure φ : S.Code)
#guard_expr (code(True) : S.Code) =ₛ (Code.pure True : S.Code)
#guard_expr (code(False) : S.Code) =ₛ (Code.pure False : S.Code)
#guard_expr (code((p ∗ q) ∗ p) : S.Code) =ₛ (Code.sep (Code.sep p q) p : S.Code)
#guard_expr (code(p ∗ q ∨ p -∗ q) : S.Code) =ₛ (Code.wand (Code.or (Code.sep p q) p) q : S.Code)
-- A leaf: a code is itself; a proposition with a rank is its native code; `known(…)` and
-- `inv N P` are the codes of the claim and of the invariant.
#guard_expr (code(p) : S.Code) =ₛ p
#guard_expr (code(A) : S.Code) =ₛ (↑A : S.Code)
#guard_expr (code(A ∗ p) : S.Code) =ₛ (Code.sep ↑A p : S.Code)
#guard_expr (code(l ↦ hl_val(#0) ∗ p) : S.Code) =ₛ (Code.sep ↑(l ↦ hl_val(#0)) p : S.Code)
-- A polymorphic proposition is one of the level, `IProp I B GF`, which `S.iProp` abbreviates.
#guard_expr (code(emp ∗ p) : S.Code) =~ (Code.sep ↑(emp : S.iProp) p : S.Code)
#guard_expr (code(known(c) ∗ p) : S.Code) =ₛ (Code.sep (Code.ofClaim c) p : S.Code)
#guard_expr (code(inv N p ∗ p) : S.Code) =ₛ (Code.sep (inv N p) p : S.Code)
#guard_expr (code(inv N (A ∗ p)) : S.Code) =ₛ (Code.inv (Code.sep ↑A p) ↑N : S.Code)
-- A form that a code has not: the native code of the proposition.
#guard_expr (code(A ∧ B) : S.Code) =ₛ (↑iprop(A ∧ B) : S.Code)
#guard_expr (code((A ∧ B) ∗ p) : S.Code) =ₛ (Code.sep ↑iprop(A ∧ B) p : S.Code)
#guard_expr (code(iprop(A ∗ B)) : S.Code) =ₛ (↑iprop(A ∗ B) : S.Code)
-- The binders: over a type of data, with no universe written, or over a type code.
#guard_expr (code(∃ v : Val, l ↦ v ∗ p) : S.Code) =ₛ
  (Code.existsData fun v : Val => Code.sep ↑(l ↦ v) p : S.Code)
#guard_expr (code(∀ v : Val, l ↦ v -∗ p) : S.Code) =ₛ
  (Code.forallData fun v : Val => Code.wand ↑(l ↦ v) p : S.Code)
#guard_expr (code(∃ v w : Val, ⌜v = w⌝) : S.Code) =ₛ
  (Code.existsData fun v : Val => Code.existsData fun w : Val => Code.pure (v = w) : S.Code)
#guard_expr (code(∀ (v : Val) (k : Loc), k ↦ v) : S.Code) =ₛ
  (Code.forallData fun v : Val => Code.forallData fun k : Loc => ↑(k ↦ v) : S.Code)
#guard_expr (code(∃ k, ⌜k = l⌝) : S.Code) =ₛ
  (Code.existsData fun k : Loc => Code.pure (k = l) : S.Code)
#guard_expr (code(∃ x : .carrier, Code.native (lift S.rank x) (fits_lift S.rank x)) : S.Code) =ₛ
  (Code.exists .carrier fun x => Code.native (lift S.rank x) (fits_lift S.rank x) : S.Code)
#guard_expr (code(∀ x : .carrier, Code.native (lift S.rank x) (fits_lift S.rank x)) : S.Code) =ₛ
  (Code.forall .carrier fun x => Code.native (lift S.rank x) (fits_lift S.rank x) : S.Code)
#guard_expr (code([∗list] k ∈ xs, k ↦ hl_val(#0) ∗ p) : S.Code) =ₛ
  (Code.bigSepL (fun k => Code.sep ↑(k ↦ hl_val(#0)) p) xs : S.Code)
-- The conditional and a family.
#guard_expr (code(if b then p else q ∗ p) : S.Code) =ₛ
  (if b then p else Code.sep q p : S.Code)
#guard_expr (code(if _h : φ then p else q) : S.Code) =ₛ
  (if _h : φ then p else q : S.Code)
#guard_expr (code(fun v : Val => l ↦ v ∗ p) : Val → S.Code) =ₛ
  (fun v : Val => Code.sep ↑(l ↦ v) p : Val → S.Code)
-- With no type written, the type of codes is that of the leaves.
#guard_expr code(p ∗ q) =ₛ (Code.sep p q : S.Code)

end Grammar

/-! ## The printing -/

section Printing
variable {S : Sig} (l : Loc) (N : Namespace) (c : S.Claim) (φ : Prop) [Decidable φ] (b : Bool)
  (xs : List Loc) {p q : S.Code} (A B : S.iProp) [HasRank A Rank.zero] [HasRank B Rank.zero]

/-- info: code(p ∗ q ∗ p) : S.Code -/
#guard_msgs in
#check (Code.sep p (Code.sep q p) : S.Code)
/-- info: code((p ∗ q) ∗ p) : S.Code -/
#guard_msgs in
#check (Code.sep (Code.sep p q) p : S.Code)
/-- info: code(p ∗ q ∨ p -∗ □ (p ∨ q)) : S.Code -/
#guard_msgs in
#check (code(p ∗ q ∨ p -∗ □ (p ∨ q)) : S.Code)
/-- info: code(⌜φ⌝ ∗ True ∗ False) : S.Code -/
#guard_msgs in
#check (code(⌜φ⌝ ∗ True ∗ False) : S.Code)
-- A native code: its proposition inside `code(…)`, `↑P` alone; a proposition printed as a form
-- of codes stays in `iprop(…)`, where it is a leaf.
/-- info: code(l ↦ hl_val(#0) ∗ A ∗ p) : S.Code -/
#guard_msgs in
#check (code(l ↦ hl_val(#0) ∗ A ∗ p) : S.Code)
/-- info: ↑A : S.Code -/
#guard_msgs in
#check (code(A) : S.Code)
/-- info: code(iprop(A ∗ B) ∗ p) : S.Code -/
#guard_msgs in
#check (Code.sep ↑iprop(A ∗ B) p : S.Code)
/-- info: code((A ∧ B) ∗ p) : S.Code -/
#guard_msgs in
#check (code((A ∧ B) ∗ p) : S.Code)
/-- info: code(∃ v w, l ↦ v ∗ ⌜v = w⌝) : S.Code -/
#guard_msgs in
#check (code(∃ v w : Val, l ↦ v ∗ ⌜v = w⌝) : S.Code)
/-- info: code(∀ v, l ↦ v -∗ p) : S.Code -/
#guard_msgs in
#check (code(∀ v : Val, l ↦ v -∗ p) : S.Code)
/-- info: code(∃ x : Ty.carrier, Code.native (lift S.rank x) ⋯) : S.Code -/
#guard_msgs in
#check (code(∃ x : .carrier, Code.native (lift S.rank x) (fits_lift S.rank x)) : S.Code)
/-- info: code([∗list] k ∈ xs, k ↦ hl_val(#0) ∗ p) : S.Code -/
#guard_msgs in
#check (code([∗list] k ∈ xs, k ↦ hl_val(#0) ∗ p) : S.Code)
/-- info: code(if b = true then p else q ∗ p) : S.Code -/
#guard_msgs in
#check (code(if b then p else q ∗ p) : S.Code)
/-- info: code(known(c) ∗ inv N (A ∗ p)) : S.Code -/
#guard_msgs in
#check (code(known(c) ∗ inv N (A ∗ p)) : S.Code)
-- The invariant prints its code as the proposition `inv N P` reads.
/-- info: inv N (l ↦ hl_val(#true) ∨ l ↦ hl_val(#false) ∗ A ∗ p) : S.iProp -/
#guard_msgs in
#check (inv N (l ↦ hl_val(#true) ∨ l ↦ hl_val(#false) ∗ A ∗ p) : S.iProp)
/-- info: inv N A : S.iProp -/
#guard_msgs in
#check (inv N A : S.iProp)
/-- info: inv N iprop(A ∗ B) : S.iProp -/
#guard_msgs in
#check (inv N iprop(A ∗ B) : S.iProp)
/-- info: inv N (∃ v, l ↦ v ∗ p) : S.iProp -/
#guard_msgs in
#check (inv N (∃ v : Val, l ↦ v ∗ p) : S.iProp)

end Printing

/-! ## What the forms mean -/

section Meanings
variable {S : Sig} (l : Loc) (N : Namespace) (c : S.Claim) (φ : Prop) [Decidable φ] (b : Bool)
  (xs : List Loc) {p q : S.Code} {P Q : S.Know → S.iProp} [p.Means P] [q.Means Q]
  (A : S.iProp) [HasRank A Rank.zero]

-- The meaning that instance search finds, printed: a fall back to the default would print the
-- code's predicate, `Code.pred`. The bound variables are named by the instances (`x`).
/-- info: inferInstance : code(p ∗ q ∨ p -∗ □ q).Means fun G => iprop(P G ∗ Q G ∨ P G -∗ □ Q G) -/
#guard_msgs in
#check (inferInstance : (code(p ∗ q ∨ p -∗ □ q) : S.Code).Means _)
/-- info: inferInstance : code(⌜φ⌝ ∗ True ∗ emp).Means fun G => iprop(⌜φ⌝ ∗ True ∗ emp) -/
#guard_msgs in
#check (inferInstance : (code(⌜φ⌝ ∗ True ∗ emp) : S.Code).Means _)
/--
info: inferInstance : code(l ↦ hl_val(#0) ∗ A ∧ A).Means fun G => iprop(l ↦ hl_val(#0) ∗ A ∧ A)
-/
#guard_msgs in
#check (inferInstance : (code(l ↦ hl_val(#0) ∗ A ∧ A) : S.Code).Means _)
/-- info: inferInstance : code(known(c) ∗ inv N p).Means fun G => iprop(known[G](c) ∗ inv N p) -/
#guard_msgs in
#check (inferInstance : (code(known(c) ∗ inv N p) : S.Code).Means _)
/-- info: inferInstance : code(∃ v, l ↦ v ∗ p).Means fun G => iprop(∃ x, l ↦ x ∗ P G) -/
#guard_msgs in
#check (inferInstance : (code(∃ v : Val, l ↦ v ∗ p) : S.Code).Means _)
/--
info: inferInstance : code(∀ v, ∃ w, ⌜v = w⌝ -∗ q).Means fun G =>
  iprop(∀ x, ∃ x_1, ⌜x = x_1⌝ -∗ Q G)
-/
#guard_msgs (whitespace := lax) in
#check (inferInstance : (code(∀ v : Val, ∃ w : Val, ⌜v = w⌝ -∗ q) : S.Code).Means _)
/--
info: inferInstance : code([∗list] k ∈ xs, k ↦ hl_val(#0) ∗ p).Means fun G =>
  [∗list] x ∈ xs, iprop(x ↦ hl_val(#0) ∗ P G)
-/
#guard_msgs (whitespace := lax) in
#check (inferInstance : (code([∗list] k ∈ xs, k ↦ hl_val(#0) ∗ p) : S.Code).Means _)
/--
info: inferInstance : Code.Means code(if b = true then p else q ∗ p) fun G =>
  if b = true then P G else iprop(Q G ∗ P G)
-/
#guard_msgs (whitespace := lax) in
#check (inferInstance : (code(if b then p else q ∗ p) : S.Code).Means _)
/--
info: inferInstance : Code.Means (if _h : φ then p else q) fun G =>
  if h : φ then P G else Q G
-/
#guard_msgs (whitespace := lax) in
#check (inferInstance : (code(if _h : φ then p else q) : S.Code).Means _)
/--
info: inferInstance : code(∃ v, if v = hl_val(#0) then l ↦ v else p).Means fun G =>
  iprop(∃ x, if x = hl_val(#0) then l ↦ x else P G)
-/
#guard_msgs (whitespace := lax) in
#check (inferInstance : (code(∃ v : Val, if v = hl_val(#0) then l ↦ v else p) : S.Code).Means _)

-- The codes that `code(…)` does not write: one with no other instance, which means its predicate
-- (the default); a native code of a proposition that fits at the rank of the signature; the
-- quantifiers over the carrier, whose body means a family of propositions.
variable (x : S.level.Fm) in
/--
info: inferInstance : (Code.ofForm x).Means (Code.ofForm x).pred
-/
#guard_msgs (whitespace := lax) in
#check (inferInstance : (Code.ofForm x : S.Code).Means _)
variable (y : Carrier S.Base S.GF S.rank) in
/--
info: inferInstance : (Code.native (lift S.rank y) ⋯).Means fun x => lift S.rank y
-/
#guard_msgs (whitespace := lax) in
#check (inferInstance : (Code.native (L := S.level) (lift S.rank y) (fits_lift S.rank y)).Means _)
/--
info: inferInstance : code(∀ y : Ty.carrier, Code.native (lift S.rank y) ⋯).Means fun G =>
  iprop(∀ x, (Code.native (lift S.rank x) ⋯).pred G)
-/
#guard_msgs (whitespace := lax) in
#check (inferInstance : (Code.forall (L := S.level) .carrier fun y =>
  Code.native (lift S.rank y) (fits_lift S.rank y)).Means _)
/--
info: inferInstance : code(∃ y : Ty.carrier, Code.native (lift S.rank y) ⋯).Means fun G =>
  iprop(∃ x, (Code.native (lift S.rank x) ⋯).pred G)
-/
#guard_msgs (whitespace := lax) in
#check (inferInstance : (Code.exists (L := S.level) .carrier fun y =>
  Code.native (lift S.rank y) (fits_lift S.rank y)).Means _)

/-- The native code under an abbreviation (`Code.Means.ofProp`). -/
abbrev pointsToZero (l : Loc) : S.Code := ↑(l ↦ hl_val(#0))

/-- info: inferInstance : Code.Means (pointsToZero l) fun x => l ↦ hl_val(#0) -/
#guard_msgs in
#check (inferInstance : (pointsToZero (S := S) l).Means _)
/--
info: inferInstance : code(∀ k, pointsToZero k ∗ p).Means fun G => iprop(∀ x, x ↦ hl_val(#0) ∗ P G)
-/
#guard_msgs in
#check (inferInstance : (code(∀ k : Loc, pointsToZero k ∗ p) : S.Code).Means _)

end Meanings

/-! ## The spin lock's invariant -/

section Lock
variable {S : Sig} [Component (GenMap TokenR) S.Base]
open HeapLang.SpinLock (locked spinLockN lockInv)

-- The body of the spin lock's invariant is the library's abbreviation
-- (`HeapLang/Lib/SpinLock.lean`), `code(l ↦ #true ∨ l ↦ #false ∗ locked γ ∗ R)`.

/-- The handle of the lock, with the invariant written in place. -/
def isLock (γ : GName) (lk : Val) (R : S.Code) : S.iProp :=
  iprop(∃ l : Loc, ⌜lk = hl_val(#l)⌝ ∗
    inv spinLockN (l ↦ hl_val(#true) ∨ l ↦ hl_val(#false) ∗ locked γ ∗ R))

-- The meaning of the abbreviation, found.
variable (γ : GName) (l : Loc) (R : S.Code) {P : S.Know → S.iProp} [R.Means P] in
/--
info: inferInstance : Code.Means (lockInv γ l R) fun G =>
  iprop(l ↦ hl_val(#true) ∨ l ↦ hl_val(#false) ∗ locked γ ∗ P G)
-/
#guard_msgs (whitespace := lax) in
#check (inferInstance : (lockInv γ l R).Means _)

/-- The invariant written in place is that of the abbreviation. -/
example (γ : GName) (l : Loc) (R : S.Code) :
    (inv spinLockN (l ↦ hl_val(#true) ∨ l ↦ hl_val(#false) ∗ locked γ ∗ R) : S.iProp) =
      inv spinLockN (lockInv γ l R) :=
  rfl

/--
trace: S : Sig
inst✝¹ : Component (GenMap TokenR) S.Base
γ : GName
l : Loc
R : S.Code
P : S.Know → S.iProp
inst✝ : Code.Means R P
✝ : Unit
⊢
  □H : inv spinLockN (lockInv γ l R)
  ∗HR : l ↦ hl_val(#true) ∨ l ↦ hl_val(#false) ∗ locked γ ∗ P S.known
  ∗Hclose : l ↦ hl_val(#true) ∨ l ↦ hl_val(#false) ∗ locked γ ∗ P S.known ={⊤ \ ↑spinLockN,⊤}=∗ emp
  ⊢ |={⊤ \ ↑spinLockN,⊤}=> True
-/
#guard_msgs (whitespace := lax) in
example (γ : GName) (l : Loc) (R : S.Code) {P : S.Know → S.iProp} [R.Means P] :
    inv spinLockN (lockInv γ l R) ⊢ |={⊤}=> True := by
  iintro #H
  iinv H with HR Hclose
  trace_state
  imod Hclose $$ HR
  imodintro
  itrivial

/--
trace: S : Sig
inst✝¹ : Component (GenMap TokenR) S.Base
γ : GName
lk : Val
R : S.Code
P : S.Know → S.iProp
inst✝ : Code.Means R P
l : Loc
x✝ : lk = hl_val(#l)
✝ : Unit
⊢
  □Hinv : inv spinLockN (l ↦ hl_val(#true) ∨ l ↦ hl_val(#false) ∗ locked γ ∗ R)
  ∗Hl : l ↦ hl_val(#false)
  ∗Hγ : locked γ
  ∗HR : P S.known
  ∗Hclose : l ↦ hl_val(#true) ∨ l ↦ hl_val(#false) ∗ locked γ ∗ P S.known ={⊤ \ ↑spinLockN,⊤}=∗ emp
  ⊢ |={⊤ \ ↑spinLockN,⊤}=> True
-/
#guard_msgs (whitespace := lax) in
example (γ : GName) (lk : Val) (R : S.Code) {P : S.Know → S.iProp} [R.Means P] :
    isLock γ lk R ⊢ |={⊤}=> True := by
  unfold isLock
  iintro ⟨%l, %_, #Hinv⟩
  iinv Hinv with (Hl | ⟨Hl, Hγ, HR⟩) Hclose
  · imod Hclose $$ [Hl]
    · ileft; iexact Hl
    imodintro
    itrivial
  · trace_state
    imod Hclose $$ [Hl Hγ HR]
    · iright; iframe
    imodintro
    itrivial

/-- The allocation of the invariant written in place, as the lock's `newlock` does, the code
written `code(…)`. -/
example (γ : GName) (l : Loc) (R : S.Code) {P : S.Know → S.iProp} [R.Means P] :
    l ↦ hl_val(#false) ∗ locked γ ∗ P S.known ⊢ |={⊤}=> isLock γ hl_val(#l) R := by
  iintro ⟨Hl, Hγ, HR⟩
  imod Sig.inv_alloc spinLockN code(l ↦ hl_val(#true) ∨ l ↦ hl_val(#false) ∗ locked γ ∗ R)
    $$ [Hl Hγ HR] with #Hinv
  · iright; iframe
  imodintro
  unfold isLock
  iexists l
  iframe Hinv
  ipureintro; rfl

/-- The same allocation in a term. -/
example (γ : GName) (l : Loc) (R : S.Code) {P : S.Know → S.iProp} [R.Means P] :
    iprop(l ↦ hl_val(#true) ∨ l ↦ hl_val(#false) ∗ locked γ ∗ P S.known) ⊢
      |={⊤}=> inv spinLockN (lockInv γ l R) :=
  Sig.inv_alloc spinLockN code(l ↦ hl_val(#true) ∨ l ↦ hl_val(#false) ∗ locked γ ∗ R)

end Lock

/-! ## The code of a library's handle

A library's handle holds an invariant, and so has no rank in the bound of the codes; it has a code
(`HasCode`), found from its definition by the instance the library declares, and a leaf of
`code(…)` that is a handle is that code (`Code.ofHasCode`), under the handle's name: in a
connective, under binders, in a finite separating conjunction, as the protected resource of a
lock (a lock in a lock), at an interface (`Lock.isLock_hasCode`) and at an instance. An invariant
that stores the handle opens to it under its name. -/

section HandleCode
open HeapLang (Lock)
variable {S : Sig} [L : Lock S] (γ γ' : L.name) (lk lk' : Val) (R : S.Code) (c : Loc)
  (N : Namespace) (xs : List Val)

-- The forms and the constructors they give: the handle is `Code.ofHasCode` of itself.
#guard_expr (code(L.isLock γ lk R) : S.Code) =ₛ (Code.ofHasCode (L.isLock γ lk R) : S.Code)
#guard_expr (code(c ↦ lk ∗ L.isLock γ lk R) : S.Code) =ₛ
  (Code.sep ↑(c ↦ lk) (Code.ofHasCode (L.isLock γ lk R)) : S.Code)
#guard_expr (↑(L.isLock γ lk R) : S.Code) =ₛ (Code.ofHasCode (L.isLock γ lk R) : S.Code)
-- A handle given where a code is expected, as the resource of a lock, is coerced to its code.
#guard_expr (L.isLock γ lk (L.isLock γ' lk' R) : S.iProp) =ₛ
  (L.isLock γ lk (Code.ofHasCode (L.isLock γ' lk' R)) : S.iProp)
-- The handle of an invariant written as a proposition has the code of the invariant.
#guard_expr (code((inv N R : S.iProp) ∗ R) : S.Code) =ₛ
  (Code.sep (Code.ofHasCode (inv N R : S.iProp)) R : S.Code)

-- The codes as they print.
/-- info: code(c ↦ lk ∗ Lock.isLock γ lk R) : S.Code -/
#guard_msgs in
#check (code(c ↦ lk ∗ L.isLock γ lk R) : S.Code)
/-- info: code(∃ γ lk, c ↦ lk ∗ Lock.isLock γ lk R) : S.Code -/
#guard_msgs in
#check (code(∃ (γ : L.name) (lk : Val), c ↦ lk ∗ L.isLock γ lk R) : S.Code)
/-- info: code([∗list] lk ∈ xs, Lock.isLock γ lk R) : S.Code -/
#guard_msgs in
#check (code([∗list] lk ∈ xs, L.isLock γ lk R) : S.Code)
/-- info: inv N (c ↦ lk ∗ Lock.isLock γ lk R) : S.iProp -/
#guard_msgs in
#check (inv N (c ↦ lk ∗ L.isLock γ lk R) : S.iProp)
/-- info: ↑(Lock.isLock γ lk R) : S.Code -/
#guard_msgs in
#check (↑(L.isLock γ lk R) : S.Code)
/-- info: Lock.isLock γ lk ↑(Lock.isLock γ' lk' R) : S.iProp -/
#guard_msgs in
#check (L.isLock γ lk (L.isLock γ' lk' R) : S.iProp)
/-- info: Lock.isLock γ lk code(∃ γ lk, c ↦ lk ∗ Lock.isLock γ lk R) : S.iProp -/
#guard_msgs in
#check (L.isLock γ lk code(∃ (γ : L.name) (lk : Val), c ↦ lk ∗ L.isLock γ lk R) : S.iProp)

-- What the forms mean: the handle, under its name.
/--
info: inferInstance : code(c ↦ lk ∗ Lock.isLock γ lk R).Means fun G =>
  iprop(c ↦ lk ∗ Lock.isLock γ lk R)
-/
#guard_msgs (whitespace := lax) in
#check (inferInstance : (code(c ↦ lk ∗ L.isLock γ lk R) : S.Code).Means _)
/--
info: inferInstance : code([∗list] lk ∈ xs, Lock.isLock γ lk R).Means fun G =>
  [∗list] x ∈ xs, Lock.isLock γ x R
-/
#guard_msgs (whitespace := lax) in
#check (inferInstance : (code([∗list] lk ∈ xs, L.isLock γ lk R) : S.Code).Means _)
-- A conjunction with a persistent side, which equals the separating conjunction, and the
-- handle's own conjunction: they mean what is written.
/--
info: inferInstance : (↑iprop(c ↦ lk ∧ Lock.isLock γ lk R)).Means fun x =>
  iprop(c ↦ lk ∧ Lock.isLock γ lk R)
-/
#guard_msgs (whitespace := lax) in
#check (inferInstance : (code(c ↦ lk ∧ L.isLock γ lk R) : S.Code).Means _)

-- The invariant that stores a handle opens to the handle under its name, and closes with it.
/--
trace: S : Sig
L : Lock S
γ γ'✝ : Lock.name S
lk lk'✝ : Val
R : S.Code
c : Loc
N : Namespace
xs : List Val
✝ : Unit
γ' : Lock.name S
lk' : Val
⊢
  □H : inv N (∃ γ lk, c ↦ lk ∗ Lock.isLock γ lk R)
  ∗Hc : c ↦ lk'
  □Hl : Lock.isLock γ' lk' R
  ∗Hclose : (∃ x x_1, c ↦ x_1 ∗ Lock.isLock x x_1 R) ={⊤ \ ↑N,⊤}=∗ emp
  ⊢ |={⊤ \ ↑N,⊤}=> True
-/
#guard_msgs (whitespace := lax) in
example : inv N (∃ (γ : L.name) (lk : Val), c ↦ lk ∗ L.isLock γ lk R) ⊢ |={⊤}=> True := by
  iintro #H
  iinv H with ⟨%γ', %lk', Hc, #Hl⟩ Hclose
  trace_state
  imod Hclose $$ [Hc Hl]
  · iexists γ', lk'
    iframe Hc Hl
  imodintro
  itrivial

-- The allocation of an invariant that stores a handle.
example : c ↦ lk ∗ L.isLock γ lk R ⊢ |={⊤}=> inv N (c ↦ lk ∗ L.isLock γ lk R) := by
  iintro ⟨Hc, #Hl⟩
  imod Sig.inv_alloc N code(c ↦ lk ∗ L.isLock γ lk R) $$ [Hc Hl] with #Hinv
  · iframe Hc Hl
  iexact Hinv

-- A lock in a lock: taking the outer lock gives the inner lock under its name.
example (G : S.Know) :
    {{ L.isLock γ lk code(∃ (γ' : L.name) (lk' : Val), c ↦ lk' ∗ L.isLock γ' lk' R) }}
      hl(&L.acquire &lk) @ G ; ⊤
    {{ RET hl_val(#()); L.locked γ ∗ ∃ (γ' : L.name) (lk' : Val), c ↦ lk' ∗ L.isLock γ' lk' R }} :=
  L.acquire_spec γ lk code(∃ (γ' : L.name) (lk' : Val), c ↦ lk' ∗ L.isLock γ' lk' R)

end HandleCode

/-! The spin lock's handle has the code found from its definition: the existential quantifier over
the cell, of the separating conjunction of the equation and of the code of the invariant, since
the equation is persistent. -/

section SpinLockCode
variable {S : Sig} [Component (GenMap TokenR) S.Base] (γ : GName) (lk : Val) (R : S.Code)
open HeapLang.SpinLock (spinLockN lockInv)

example : (HasCode.code (L := S.level) (HeapLang.SpinLock.isLock γ lk R)).form =
    (code(∃ l : Loc, ⌜lk = hl_val(#l)⌝ ∗ inv spinLockN (lockInv γ l R)) : S.Code).form :=
  rfl

end SpinLockCode

/-! ### The codes of the libraries' handles

Every handle of `HeapLang/Lib/` has its code: declared once after the handle's definition and
found from it, or, for the counters' handles, which are reducible, found with no declaration.
Each is shown in a code under its name. -/

section LibraryHandles
open HeapLang

example {S : Sig} [Component (GenMap TokenR) S.Base] (γ : GName) (lk : Val) (R : S.Code) :
    HasCode S.level (SpinLock.isLock γ lk R) := inferInstance
example {S : Sig} [Component (GenMap TicketLock.TicketR) S.Base] (γ : GName) (lk : Val)
    (R : S.Code) : HasCode S.level (TicketLock.isLock γ lk R) := inferInstance
example {S : Sig} [Component (GenMap RwSpinLock.RwSpinLockR) S.Base] (γ : GName) (lk : Val)
    (Φ : Qp → S.Code) : HasCode S.level (RwSpinLock.isRwLock γ lk Φ) := inferInstance
example {S : Sig} [L : RwLock S] (γ : L.name) (lk : Val) (Φ : Qp → S.Code) :
    HasCode S.level (L.isRwLock γ lk Φ) := inferInstance
example {S : Sig} [Lock S] (Φ : Val → S.Code) (q : Val) :
    HasCode S.level (LockedQueue.isQueue Φ q) := inferInstance
example {S : Sig} (Φ : Val → S.Code) (q : Val) :
    HasCode S.level (Mailbox.isMailbox Φ q) := inferInstance
example {S : Sig} [Q : TaskQueue S] (q : Val) : HasCode S.level (Q.isQueue q) := inferInstance
example {S : Sig} [Component (GenMap TokenR) S.Base] (N : Namespace) (l : Loc)
    (Ψ : Val → S.Code) : HasCode S.level (Spawn.joinHandle N l Ψ) := inferInstance

section Counters
variable {S : Sig} [Component (GenMap MonoNat) S.Base]
  [Component (GenMap (FracAuth (A := Nat))) S.Base] (N : Namespace) (γ : GName) (l c : Loc)
  (n : Nat)

-- The counters' handles, reducible definitions, under their names in a code.
/-- info: code(c ↦ hl_val(#0) ∗ Counter.mcounter N l n) : S.Code -/
#guard_msgs in
#check (code(c ↦ hl_val(#0) ∗ Counter.mcounter N l n) : S.Code)
/-- info: code(c ↦ hl_val(#0) ∗ Counter.ccounterCtx N γ l) : S.Code -/
#guard_msgs in
#check (code(c ↦ hl_val(#0) ∗ Counter.ccounterCtx N γ l) : S.Code)

end Counters

end LibraryHandles

/-! ## Landin's knot's invariant -/

section Knot
variable {S : Sig} (p : Val → S.Code) (q : Val → Val → S.Code) (l : Loc)
open HeapLang.LandinsKnot (knotInv landinN)

-- The library's body of the invariant (`HeapLang/Lib/LandinsKnot.lean`), written once: the cell
-- holds a function with its known triple claims at every argument. Its meaning, found, its bound
-- variables named by the instances.
/--
info: inferInstance : Code.Means (knotInv p q l) fun G =>
  iprop(∃ x, l ↦ x ∗ □ ∀ x_1, known[G]({{ p x_1 }} hl(v(&x) v(&x_1)) {{ u, q u x_1 }}))
-/
#guard_msgs (whitespace := lax) in
#check (inferInstance : (knotInv p q l).Means _)

/-- The abbreviation is the code written with the constructors. -/
example :
    knotInv p q l = Code.existsData fun f : Val => Code.sep ↑(l ↦ f)
      (Code.box (Code.forallData fun v : Val =>
        known({{ p v }} hl(&f &v) {{ u, q u v }}))) :=
  rfl

-- `iinv` gives what the code means: the proposition as written, its bound variables named by the
-- instances of the meaning of the binders (`x`), which instance search introduces.
/--
trace: S : Sig
p : Val → S.Code
q : Val → Val → S.Code
l : Loc
✝ : Unit
f : Val
⊢ 
  □H : inv landinN (knotInv p q l)
  ∗Hl : l ↦ f
  □Hf : ∀ x, known({{ p x }} hl(v(&f) v(&x)) {{ u, q u x }})
  ∗Hclose : (∃ x, l ↦ x ∗ □ ∀ x_1, known({{ p x_1 }} hl(v(&x) v(&x_1)) {{ u, q u x_1 }}))
    ={⊤ \ ↑landinN,⊤}=∗ emp
  ⊢ |={⊤ \ ↑landinN,⊤}=> True
-/
#guard_msgs (whitespace := lax) in
example : inv landinN (knotInv p q l) ⊢ |={⊤}=> True := by
  iintro #H
  iinv H with ⟨%f, Hl, #Hf⟩ Hclose
  trace_state
  imod Hclose $$ [Hl]
  · iexists f
    iframe Hl Hf
  imodintro
  itrivial

end Knot

/-! ## Meanings through abbreviations

A code is named, and the name used in the body of another: the counter's invariant,
`mcounterInv γ l := counterInv (mcounterAuth γ) l` (`HeapLang/Lib/Counter.lean`). The meaning of
each form is found under one abbreviation (`sepCode A`), under two (`again (sepCode A)`, `again`
one abbreviation more), and under two whose inner one is applied to arguments that are not
variables (`again (sepCode (l ↦ hl_val(#0)))`); then the shape of the counter's invariant, whose
inner abbreviation is applied to a family, and the counter's invariants themselves. -/

section Abbreviations
variable {S : Sig}

/-- The code `p` under one abbreviation more. -/
abbrev again (p : S.Code) : S.Code := p

/-- The native code of a proposition, named. -/
abbrev nativeCode (A : S.iProp) [HasRank A Rank.zero] : S.Code := code(A)

/-- A pure proposition, named. -/
abbrev pureCode (φ : Prop) : S.Code := code(⌜φ⌝)

/-- A claim, named. -/
abbrev claimCode (e : Exp) : S.Code := code(known(WP e {{ v, ⌜v = v⌝ }}))

/-- An invariant, named. -/
abbrev invCode (N : Namespace) (A : S.iProp) [HasRank A Rank.zero] : S.Code := code(inv N A)

/-- A separating conjunction, named. -/
abbrev sepCode (A : S.iProp) [HasRank A Rank.zero] : S.Code := code(A ∗ True)

/-- A magic wand, named. -/
abbrev wandCode (A : S.iProp) [HasRank A Rank.zero] : S.Code := code(A -∗ True)

/-- A disjunction, named. -/
abbrev orCode (A : S.iProp) [HasRank A Rank.zero] : S.Code := code(A ∨ True)

/-- The intuitionistic modality, named. -/
abbrev boxCode (A : S.iProp) [HasRank A Rank.zero] : S.Code := code(□ A)

/-- An existential quantifier over data, named. -/
abbrev existsCode (B : Nat → S.iProp) [∀ n, HasRank (B n) Rank.zero] : S.Code :=
  code(∃ n : Nat, B n)

/-- A universal quantifier over data, named. -/
abbrev forallCode (B : Nat → S.iProp) [∀ n, HasRank (B n) Rank.zero] : S.Code :=
  code(∀ n : Nat, B n)

/-- An existential quantifier over a type code, named. -/
abbrev existsTyCode (A : S.iProp) [HasRank A Rank.zero] : S.Code :=
  code(∃ x : .carrier, ⌜x = x⌝ ∗ A)

/-- A universal quantifier over a type code, named. -/
abbrev forallTyCode (A : S.iProp) [HasRank A Rank.zero] : S.Code :=
  code(∀ x : .carrier, ⌜x = x⌝ ∗ A)

/-- A finite separating conjunction, named. -/
abbrev listCode (xs : List Loc) : S.Code := code([∗list] k ∈ xs, k ↦ hl_val(#0))

/-- A conditional, named. -/
abbrev iteCode (b : Bool) (A : S.iProp) [HasRank A Rank.zero] : S.Code :=
  code(if b then A else True)

/-- A dependent conditional, named. -/
abbrev diteCode (b : Bool) (A : S.iProp) [HasRank A Rank.zero] : S.Code :=
  code(if _h : b = true then A else True)

/-- The shape of the counter's invariant: a family of propositions over its value. -/
abbrev counterCode (B : Nat → S.iProp) [∀ n, HasRank (B n) Rank.zero] (l : Loc) : S.Code :=
  code(∃ n : Nat, B n ∗ l ↦ hl_val(#n))

/-- The shape of the counter's invariant, named again at a family that is a function. -/
abbrev boundCode (k : Nat) (l : Loc) : S.Code := counterCode (fun n => iprop(⌜k ≤ n⌝)) l

variable (l : Loc) (N : Namespace) (φ : Prop) (c : Exp) (b : Bool) (xs : List Loc)
  (A : S.iProp) [HasRank A Rank.zero] (B : Nat → S.iProp) [∀ n, HasRank (B n) Rank.zero]

-- Each form under one abbreviation, under two, and under two with arguments.
/-- info: inferInstance : Code.Means (nativeCode A) fun x => A -/
#guard_msgs in
#check (inferInstance : (nativeCode A).Means _)
/-- info: inferInstance : Code.Means (again (nativeCode A)) fun x => A -/
#guard_msgs in
#check (inferInstance : (again (nativeCode A)).Means _)
/--
info: inferInstance : Code.Means (again (nativeCode (l ↦ hl_val(#0)))) fun x =>
  l ↦ hl_val(#0)
-/
#guard_msgs (whitespace := lax) in
#check (inferInstance : (again (nativeCode (l ↦ hl_val(#0)))).Means _)
/-- info: inferInstance : Code.Means (pureCode φ) fun x => iprop(⌜φ⌝) -/
#guard_msgs in
#check (inferInstance : (pureCode (S := S) φ).Means _)
/-- info: inferInstance : Code.Means (again (pureCode φ)) fun x => iprop(⌜φ⌝) -/
#guard_msgs in
#check (inferInstance : (again (pureCode (S := S) φ)).Means _)
/-- info: inferInstance : Code.Means (again (pureCode (l = l))) fun x => iprop(⌜l = l⌝) -/
#guard_msgs in
#check (inferInstance : (again (pureCode (S := S) (l = l))).Means _)
/-- info: inferInstance : Code.Means (claimCode c) fun G => known[G](WP c {{ v, ⌜v = v⌝ }}) -/
#guard_msgs in
#check (inferInstance : (claimCode (S := S) c).Means _)
/--
info: inferInstance : Code.Means (again (claimCode c)) fun G =>
  known[G](WP c {{ v, ⌜v = v⌝ }})
-/
#guard_msgs (whitespace := lax) in
#check (inferInstance : (again (claimCode (S := S) c)).Means _)
/--
info: inferInstance : Code.Means (again (claimCode hl(#0))) fun G =>
  known[G](WP hl(#0) {{ v, ⌜v = v⌝ }})
-/
#guard_msgs (whitespace := lax) in
#check (inferInstance : (again (claimCode (S := S) hl(#0))).Means _)
/-- info: inferInstance : Code.Means (invCode N A) fun x => inv N A -/
#guard_msgs in
#check (inferInstance : (invCode N A).Means _)
/-- info: inferInstance : Code.Means (again (invCode N A)) fun x => inv N A -/
#guard_msgs in
#check (inferInstance : (again (invCode N A)).Means _)
/--
info: inferInstance : Code.Means (again (invCode N (l ↦ hl_val(#0)))) fun x =>
  inv N (l ↦ hl_val(#0))
-/
#guard_msgs (whitespace := lax) in
#check (inferInstance : (again (invCode (S := S) N (l ↦ hl_val(#0)))).Means _)
/-- info: inferInstance : Code.Means (sepCode A) fun G => iprop(A ∗ True) -/
#guard_msgs in
#check (inferInstance : (sepCode A).Means _)
/-- info: inferInstance : Code.Means (again (sepCode A)) fun G => iprop(A ∗ True) -/
#guard_msgs in
#check (inferInstance : (again (sepCode A)).Means _)
/--
info: inferInstance : Code.Means (again (sepCode (l ↦ hl_val(#0)))) fun G =>
  iprop(l ↦ hl_val(#0) ∗ True)
-/
#guard_msgs (whitespace := lax) in
#check (inferInstance : (again (sepCode (S := S) (l ↦ hl_val(#0)))).Means _)
/-- info: inferInstance : Code.Means (wandCode A) fun G => iprop(A -∗ True) -/
#guard_msgs in
#check (inferInstance : (wandCode A).Means _)
/-- info: inferInstance : Code.Means (again (wandCode A)) fun G => iprop(A -∗ True) -/
#guard_msgs in
#check (inferInstance : (again (wandCode A)).Means _)
/--
info: inferInstance : Code.Means (again (wandCode (l ↦ hl_val(#0)))) fun G =>
  iprop(l ↦ hl_val(#0) -∗ True)
-/
#guard_msgs (whitespace := lax) in
#check (inferInstance : (again (wandCode (S := S) (l ↦ hl_val(#0)))).Means _)
/-- info: inferInstance : Code.Means (orCode A) fun G => iprop(A ∨ True) -/
#guard_msgs in
#check (inferInstance : (orCode A).Means _)
/-- info: inferInstance : Code.Means (again (orCode A)) fun G => iprop(A ∨ True) -/
#guard_msgs in
#check (inferInstance : (again (orCode A)).Means _)
/--
info: inferInstance : Code.Means (again (orCode (l ↦ hl_val(#0)))) fun G =>
  iprop(l ↦ hl_val(#0) ∨ True)
-/
#guard_msgs (whitespace := lax) in
#check (inferInstance : (again (orCode (S := S) (l ↦ hl_val(#0)))).Means _)
/-- info: inferInstance : Code.Means (boxCode A) fun G => iprop(□ A) -/
#guard_msgs in
#check (inferInstance : (boxCode A).Means _)
/-- info: inferInstance : Code.Means (again (boxCode A)) fun G => iprop(□ A) -/
#guard_msgs in
#check (inferInstance : (again (boxCode A)).Means _)
/--
info: inferInstance : Code.Means (again (boxCode (l ↦ hl_val(#0)))) fun G =>
  iprop(□ l ↦ hl_val(#0))
-/
#guard_msgs (whitespace := lax) in
#check (inferInstance : (again (boxCode (S := S) (l ↦ hl_val(#0)))).Means _)
/-- info: inferInstance : Code.Means (existsCode B) fun G => iprop(∃ x, B x) -/
#guard_msgs in
#check (inferInstance : (existsCode B).Means _)
/-- info: inferInstance : Code.Means (again (existsCode B)) fun G => iprop(∃ x, B x) -/
#guard_msgs in
#check (inferInstance : (again (existsCode B)).Means _)
/--
info: inferInstance : Code.Means (again (existsCode fun n =>
  l ↦ hl_val(#↑n))) fun G => iprop(∃ x, l ↦ hl_val(#↑x))
-/
#guard_msgs (whitespace := lax) in
#check (inferInstance : (again (existsCode (S := S) fun n => l ↦ hl_val(#n))).Means _)
/-- info: inferInstance : Code.Means (forallCode B) fun G => iprop(∀ x, B x) -/
#guard_msgs in
#check (inferInstance : (forallCode B).Means _)
/-- info: inferInstance : Code.Means (again (forallCode B)) fun G => iprop(∀ x, B x) -/
#guard_msgs in
#check (inferInstance : (again (forallCode B)).Means _)
/--
info: inferInstance : Code.Means (again (forallCode fun n =>
  l ↦ hl_val(#↑n))) fun G => iprop(∀ x, l ↦ hl_val(#↑x))
-/
#guard_msgs (whitespace := lax) in
#check (inferInstance : (again (forallCode (S := S) fun n => l ↦ hl_val(#n))).Means _)
/-- info: inferInstance : Code.Means (existsTyCode A) fun G => iprop(∃ x, ⌜x = x⌝ ∗ A) -/
#guard_msgs in
#check (inferInstance : (existsTyCode A).Means _)
/-- info: inferInstance : Code.Means (again (existsTyCode A)) fun G => iprop(∃ x, ⌜x = x⌝ ∗ A) -/
#guard_msgs in
#check (inferInstance : (again (existsTyCode A)).Means _)
/--
info: inferInstance : Code.Means (again (existsTyCode (l ↦ hl_val(#0)))) fun G =>
  iprop(∃ x, ⌜x = x⌝ ∗ l ↦ hl_val(#0))
-/
#guard_msgs (whitespace := lax) in
#check (inferInstance : (again (existsTyCode (S := S) (l ↦ hl_val(#0)))).Means _)
/-- info: inferInstance : Code.Means (forallTyCode A) fun G => iprop(∀ x, ⌜x = x⌝ ∗ A) -/
#guard_msgs in
#check (inferInstance : (forallTyCode A).Means _)
/-- info: inferInstance : Code.Means (again (forallTyCode A)) fun G => iprop(∀ x, ⌜x = x⌝ ∗ A) -/
#guard_msgs in
#check (inferInstance : (again (forallTyCode A)).Means _)
/--
info: inferInstance : Code.Means (again (forallTyCode (l ↦ hl_val(#0)))) fun G =>
  iprop(∀ x, ⌜x = x⌝ ∗ l ↦ hl_val(#0))
-/
#guard_msgs (whitespace := lax) in
#check (inferInstance : (again (forallTyCode (S := S) (l ↦ hl_val(#0)))).Means _)
/-- info: inferInstance : Code.Means (listCode xs) fun G => [∗list] x ∈ xs, x ↦ hl_val(#0) -/
#guard_msgs in
#check (inferInstance : (listCode (S := S) xs).Means _)
/--
info: inferInstance : Code.Means (again (listCode xs)) fun G =>
  [∗list] x ∈ xs, x ↦ hl_val(#0)
-/
#guard_msgs (whitespace := lax) in
#check (inferInstance : (again (listCode (S := S) xs)).Means _)
/--
info: inferInstance : Code.Means (again (listCode [l, l])) fun G =>
  [∗list] x ∈ [l, l], x ↦ hl_val(#0)
-/
#guard_msgs (whitespace := lax) in
#check (inferInstance : (again (listCode (S := S) [l, l])).Means _)
/-- info: inferInstance : Code.Means (iteCode b A) fun G => if b = true then A else iprop(True) -/
#guard_msgs in
#check (inferInstance : (iteCode b A).Means _)
/--
info: inferInstance : Code.Means (again (iteCode b A)) fun G =>
  if b = true then A else iprop(True)
-/
#guard_msgs (whitespace := lax) in
#check (inferInstance : (again (iteCode b A)).Means _)
/--
info: inferInstance : Code.Means (again (iteCode true (l ↦ hl_val(#0)))) fun G =>
  if true = true then l ↦ hl_val(#0) else iprop(True)
-/
#guard_msgs (whitespace := lax) in
#check (inferInstance : (again (iteCode (S := S) true (l ↦ hl_val(#0)))).Means _)
/--
info: inferInstance : Code.Means (diteCode b A) fun G =>
  if h : b = true then A else iprop(True)
-/
#guard_msgs (whitespace := lax) in
#check (inferInstance : (diteCode b A).Means _)
/--
info: inferInstance : Code.Means (again (diteCode b A)) fun G =>
  if h : b = true then A else iprop(True)
-/
#guard_msgs (whitespace := lax) in
#check (inferInstance : (again (diteCode b A)).Means _)
/--
info: inferInstance : Code.Means (again (diteCode true (l ↦ hl_val(#0)))) fun G =>
  if h : true = true then l ↦ hl_val(#0) else iprop(True)
-/
#guard_msgs (whitespace := lax) in
#check (inferInstance : (again (diteCode (S := S) true (l ↦ hl_val(#0)))).Means _)

-- The shape of the counter's invariant: its inner abbreviation applied to a family.
/-- info: inferInstance : Code.Means (counterCode B l) fun G => iprop(∃ x, B x ∗ l ↦ hl_val(#↑x)) -/
#guard_msgs in
#check (inferInstance : (counterCode B l).Means _)
/--
info: inferInstance : Code.Means (boundCode 0 l) fun G =>
  iprop(∃ x, ⌜0 ≤ x⌝ ∗ l ↦ hl_val(#↑x))
-/
#guard_msgs (whitespace := lax) in
#check (inferInstance : (boundCode (S := S) 0 l).Means _)
/--
info: inferInstance : Code.Means (again (boundCode 0 l)) fun G =>
  iprop(∃ x, ⌜0 ≤ x⌝ ∗ l ↦ hl_val(#↑x))
-/
#guard_msgs (whitespace := lax) in
#check (inferInstance : (again (boundCode (S := S) 0 l)).Means _)

end Abbreviations

section Counter
variable {S : Sig} [Component (GenMap MonoNat) S.Base]
  [Component (GenMap (FracAuth (A := Nat))) S.Base] (γ : GName) (l : Loc)
open HeapLang.Counter (mcounterInv mcounterAuth ccounterInv ccounterAuth)

-- The counter's invariants, named as Iris-Lean names them.
/--
info: inferInstance : Code.Means (mcounterInv γ l) fun G =>
  iprop(∃ x, mcounterAuth γ x ∗ l ↦ hl_val(#↑x))
-/
#guard_msgs (whitespace := lax) in
#check (inferInstance : (mcounterInv (S := S) γ l).Means _)
/--
info: inferInstance : Code.Means (ccounterInv γ l) fun G =>
  iprop(∃ x, ccounterAuth γ x ∗ l ↦ hl_val(#↑x))
-/
#guard_msgs (whitespace := lax) in
#check (inferInstance : (ccounterInv (S := S) γ l).Means _)

end Counter

/-! ## The refusals -/

section Refusals
variable {S : Sig} (l : Loc) (N : Namespace) {p q : S.Code} {P : S.Know → S.iProp}
  (A : S.iProp) [HasRank A Rank.zero]

-- A proposition with no rank and no code: the message names the three ways in which a leaf is a
-- code.
/--
error: the proposition
  B
has no rank (no instance of `HasRank`) and no code (no instance of `HasCode`), so it is not a
code: a leaf of a code is a code, a proposition with a rank in the bound of the codes, or a
proposition with a code, as a library's handle
-/
#guard_msgs (whitespace := lax) in
example (B : S.iProp) : S.Code := code(B ∗ p)

-- The same at the invariant `inv N B`, which reads its argument as a code.
/--
error: the proposition
  B
has no rank (no instance of `HasRank`) and no code (no instance of `HasCode`), so it is not a
code: a leaf of a code is a code, a proposition with a rank in the bound of the codes, or a
proposition with a code, as a library's handle
-/
#guard_msgs in
example (B : S.iProp) : S.iProp := inv N B

-- At an argument of type `S.Code` with no notation, Lean coerces the proposition to its native code
-- (`Code.coeDep_ofProp`), and a failed coercion has no message of its own: Lean's mismatch.
/--
error: Application type mismatch: The argument
  B
has type
  S.iProp
but is expected to have type
  S.Code
in the application
  inv N B
-/
#guard_msgs in
example (B : S.iProp) : S.iProp := S.inv N B

-- A proposition whose rank is not in the bound of the codes and that has no code: the negation of
-- a handle, which is above the rank of the signature (a handle itself has the code of its
-- invariant).
/--
error: the proposition
  iprop(¬inv N p)
has the rank
  Rank.succ S.rank
which is not in the bound
  S.bound
of the codes, and no code (no instance of `HasCode`), so it is not a code: a leaf of a code is a
code, a proposition with a rank in the bound of the codes, or a proposition with a code, as a
library's handle
-/
#guard_msgs (whitespace := lax) in
example : S.Code := code(¬(inv N p : S.iProp))

-- A code under a connective that codes have not.
/--
error: a code has no `∧`, and the form is not a proposition of the level of the codes:
  Application type mismatch: The argument
    p
  has type
    S.Code
  but is expected to have type
    S.iProp
  in the application
    BI.and p
-/
#guard_msgs in
example : S.Code := code(p ∧ A)

/--
error: a code has no `▷`, and the form is not a proposition of the level of the codes:
  Application type mismatch: The argument
    p
  has type
    S.Code
  but is expected to have type
    S.iProp
  in the application
    iprop(▷ p)
-/
#guard_msgs in
example : S.Code := code(▷ p)

-- A leaf that is neither a code nor a proposition: a family of propositions.
/--
error: a leaf of a code is a code or a proposition of its level, and
  P
has the type
  S.Know → S.iProp
-/
#guard_msgs in
example : S.Code := code(P ∗ p)

-- The type of codes is not known, or is not one.
/--
error: code(…): the type of the code is not known; write it, `(code(…) : S.Code)`
-/
#guard_msgs in
#check code(A)

/--
error: code(…) is a code, and the expected type is not a type of codes:
  S.iProp
-/
#guard_msgs in
example : S.iProp := code(p)

-- Data in a universe that the level does not quantify over: a signature's data are in `Type`.
/--
error: Application type mismatch: The argument
  fun x => code(⌜x = x⌝)
has type
  Type 1 → S.Code
of sort `Type 2` but is expected to have type
  ?m.21 → S.Code
of sort `Type 1` in the application
  code(∃ x, ⌜x = x⌝)
-/
#guard_msgs in
example : S.Code := code(∃ x : Type 1, ⌜x = x⌝)

-- A proposition given to a rule that takes a code: the coercion waits for the type of the
-- proposition, which the rule does not give; the code is written `code(…)` (or `↑(…)`).
/--
error: Application type mismatch: The argument
  l ↦ hl_val(#0)
has type
  iProp ?_ ?_
but is expected to have type
  Sig.Code ?_
in the application
  @Sig.inv_alloc ?_ ?_ ?_ ?_ N (l ↦ hl_val(#0))
-/
#guard_msgs in
set_option pp.mvars false in
example : True := by
  have := Sig.inv_alloc N (l ↦ hl_val(#0))
  trivial

-- The same proposition in a tactic proof: the update to open is not found, and the code is
-- written `code(…)` (or `↑(…)`).
/--
error: icases: IntoWand type class synthesis failed with iprop(?_ ?_ ={?_}=∗[?_] inv N ?_) and l ↦
  hl_val(#0)
-/
#guard_msgs (whitespace := lax) in
set_option pp.mvars false in
example : (l ↦ hl_val(#0) : S.iProp) ⊢ |={⊤}=> inv N (l ↦ hl_val(#0)) := by
  iintro Hl
  imod Sig.inv_alloc N (l ↦ hl_val(#0)) $$ Hl with #Hinv
  iexact Hinv

/-! ### The refusals of the coercion

The coercion of a proposition to a code, `↑P`, takes the proposition as a leaf of `code(…)` does:
a proposition whose rank the bound of the signature contains (`Code.coeDep_ofProp`), or one with
a code (`Code.coeDep_ofHasCode`), and is refused with the same messages. -/

-- The negation of a handle has the rank above the signature's, which its bound does not contain,
-- and no code.
/--
error: the proposition
  iprop(¬inv N p)
has the rank
  Rank.succ S.rank
which is not in the bound
  S.bound
of the codes, and no code (no instance of `HasCode`), so it is not a code: a leaf of a code is a
code, a proposition with a rank in the bound of the codes, or a proposition with a code, as a
library's handle
-/
#guard_msgs (whitespace := lax) in
example : S.Code := ↑(iprop(¬inv N p) : S.iProp)

-- A proposition of no known rank and no code.
/--
error: the proposition
  B
has no rank (no instance of `HasRank`) and no code (no instance of `HasCode`), so it is not a
code: a leaf of a code is a code, a proposition with a rank in the bound of the codes, or a
proposition with a code, as a library's handle
-/
#guard_msgs (whitespace := lax) in
example (B : S.iProp) : S.Code := ↑B

-- A proposition whose type is not yet the signature's: the coercion is not tried, and the
-- proposition is given its type first, `(iprop(…) : S.iProp)`.
/--
error: Type mismatch
  l ↦ hl_val(#0)
has type
  iProp ?m.9 ?m.11
but is expected to have type
  S.Code
-/
#guard_msgs in
example : S.Code := iprop(l ↦ hl_val(#0))

/-- With its type given, it is coerced. -/
example : S.Code := (iprop(l ↦ hl_val(#0)) : S.iProp)

end Refusals

end Tests.Interface.Codes
end NoStepIndex

end
