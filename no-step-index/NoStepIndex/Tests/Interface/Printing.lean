module

public import NoStepIndex.Tests.Interface.Par
public import NoStepIndex.Tests.Interface.Total
public import NoStepIndex.Tests.Interface.Saved
public import NoStepIndex.Tests.Interface.Linking
public import NoStepIndex.Tests.Interface.Iterate
public import NoStepIndex.Examples.RecursiveMailbox
public import NoStepIndex.Examples.Callback
public import NoStepIndex.Examples.Twice
public import NoStepIndex.Examples.LandinsKnot
public import NoStepIndex.HeapLang.Lib.LandinsKnot
public import NoStepIndex.HeapLang.Lib.SpinLock

/-! # The printing of a signature, pinned

The forms of `HeapLang/Sig/Notation.lean` as they print (`HeapLang/Sig/Printing.lean`,
`HeapLang/Sig/Triple.lean`): written, the known triple claims, the plain weakest precondition and
the triples in a proposition among them, with the forms of that shape that are not triples, in the
spellings of the model that the rules and the tactics leave (`fupd`, `pwp`, `gwp`, `twp`,
`Code.handle`, `Theory.known`), in the words of the signature and in the level's and the theory's
words at its level and theory (`S.level.gwpAt`, `S.theory.wp`, …), and the types of its level
(`S.Code`, `S.Know`, `S.Claim`, `S.bound`); the error of a form whose signature is not determined,
of a triple in a proposition that names no knowledge, and of a proposition given to a rule that
takes a code; the statements of the libraries, of the tests of `Tests/Interface/`, of case studies
(`Examples/`: a user's node, the stored callback, `twice`, Landin's knot), of the rules of known
claims and of the adequacy of a triple; the goals after Iris-Lean's tactics and those of HeapLang
(`HeapLang/Tactics.lean`), `iinv` at a code variable and at a concrete code built from
abbreviations, which gives what the code means, the refusal of a known claim in the plain weakest
precondition that an invariant opened around an atomic expression leaves, and a triple in a
proposition in the context. Each output is pinned by `#guard_msgs`.

## Main statements
None: the file is a test. -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Tests.Interface.Printing
open Iris Iris.BI Iris.ProofMode
open Iris.ProgramLogic Iris.ProgramLogic.Language
open Iris.HeapLang (Loc Exp Val State)
open HeapLangNotation
open Formula
open scoped Sig

/-! ## The forms, written and printed -/

section Forms
variable {S : Sig} (G : S.Know) (J : CallSpec S.Base S.GF Exp Val)
  (r g : Conf S.Base S.GF Exp Val → S.iProp) (E : NSet Name) (e : Exp) (Φ : Val → S.iProp)
  (P Q : S.iProp) (N : Namespace) (p : S.Code) (l : Loc) (n : Nat)

-- The masked update, at what is known and at a knowledge.
/--
info: iprop(|={E}=> P) : S.iProp
-/
#guard_msgs in
#check (|={E}=> P : S.iProp)
/--
info: iprop(|={E,∅}=> P) : S.iProp
-/
#guard_msgs in
#check (|={E,∅}=> P : S.iProp)
/--
info: iprop(|={E,∅}=>[G] P) : S.iProp
-/
#guard_msgs in
#check (|={E,∅}=>[G] P : S.iProp)
/--
info: ⊢ P ={⊤}=∗ Q : Prop
-/
#guard_msgs in
#check (P ={⊤}=∗ Q)
/--
info: ⊢ P ={⊤,∅}=∗[G] Q : Prop
-/
#guard_msgs in
#check (P ={⊤,∅}=∗[G] Q)
-- The weakest preconditions.
/--
info: WP e {{ v, Φ v }} : S.iProp
-/
#guard_msgs in
#check (WP e {{ v, Φ v }} : S.iProp)
/--
info: WP e @ E {{ Φ }} : S.iProp
-/
#guard_msgs in
#check (WP e @ E {{ Φ }} : S.iProp)
/--
info: WP e @ G ; E {{ Φ }} : S.iProp
-/
#guard_msgs in
#check (WP e @ G ; E {{ Φ }} : S.iProp)
/--
info: WP[r, g] e @ G ; E {{ Φ }} : S.iProp
-/
#guard_msgs in
#check (WP[r, g] e @ G ; E {{ Φ }} : S.iProp)
/--
info: WP[r, g] e @ E {{ Φ }} : S.iProp
-/
#guard_msgs in
#check (WP[r, g] e @ E {{ Φ }} : S.iProp)
/--
info: WP e [{ Φ }] : S.iProp
-/
#guard_msgs in
#check (WP e [{ Φ }] : S.iProp)
/--
info: WP e @ G ; E [{ v, Φ v }] : S.iProp
-/
#guard_msgs in
#check (WP e @ G ; E [{ v, Φ v }] : S.iProp)
-- The invariant, of a code and of a proposition, and the code of an invariant.
/--
info: inv N p : S.iProp
-/
#guard_msgs in
#check (inv N p : S.iProp)
/--
info: inv N (l ↦ hl_val(#0) ∗ ⌜N = N⌝) : S.iProp
-/
#guard_msgs in
#check (inv N (l ↦ hl_val(#0) ∗ ⌜N = N⌝) : S.iProp)
/--
info: inv N (inv N (l ↦ hl_val(#0))) : S.iProp
-/
#guard_msgs in
#check (inv N (inv N (l ↦ hl_val(#0))) : S.iProp)
-- A proposition given to a rule that takes a code, at the expected type: the coercion waits for
-- the type of the proposition, which the rule does not give, and the statement of the rule does not
-- match, at once (the handle is sealed); the code is written `code(…)` (or `↑(…)`). In `inv N (…)`
-- the signature is known, and the coercion is made.
/--
error: Type mismatch
  Sig.inv_alloc N ?_
has type
  ?_ ?_ ⊢ |={?_}=>[?_] inv N ?_
but is expected to have type
  l ↦ hl_val(#0) ⊢ |={⊤}=> inv N (l ↦ hl_val(#0))
-/
#guard_msgs in
set_option pp.mvars false in
example : (l ↦ hl_val(#0) : S.iProp) ⊢ |={⊤}=> inv N (l ↦ hl_val(#0)) :=
  Sig.inv_alloc N (l ↦ hl_val(#0))
/--
error: Type mismatch
  Sig.inv_alloc_self N ?_
has type
  (inv N ?_ -∗ ?_ ?_) ⊢ |={?_}=>[?_] inv N ?_
but is expected to have type
  (inv N (l ↦ hl_val(#0)) -∗ l ↦ hl_val(#0)) ⊢ |={⊤}=> inv N (l ↦ hl_val(#0))
-/
#guard_msgs in
set_option pp.mvars false in
example :
    (inv N (l ↦ hl_val(#0)) -∗ (l ↦ hl_val(#0) : S.iProp)) ⊢ |={⊤}=> inv N (l ↦ hl_val(#0)) :=
  Sig.inv_alloc_self N (l ↦ hl_val(#0))
example : (l ↦ hl_val(#0) : S.iProp) ⊢ |={⊤}=> inv N (l ↦ hl_val(#0)) :=
  Sig.inv_alloc N code(l ↦ hl_val(#0))
-- The known claims.
/--
info: known(WP e @ E {{ v, ⌜v = hl_val(#0)⌝ }}) : S.iProp
-/
#guard_msgs in
#check (known(WP e @ E {{ v, ⌜v = hl_val(#0)⌝ }}) : S.iProp)
/--
info: known[G](WP e {{ v, ⌜v = hl_val(#0)⌝ }}) : S.iProp
-/
#guard_msgs in
#check (known[G](WP e {{ v, ⌜v = hl_val(#0)⌝ }}) : S.iProp)
/--
info: known(WP e [{ v, l ↦ v }] at 3) : S.iProp
-/
#guard_msgs in
#check (known(WP e [{ v, l ↦ v }] at 3) : S.iProp)
/--
info: known(WP e [{ v, l ↦ v }] at n + 1) : S.iProp
-/
#guard_msgs in
#check (known(WP e [{ v, l ↦ v }] at n + 1) : S.iProp)
/--
info: known(|={E,∅}=> l ↦ hl_val(#0)) : S.iProp
-/
#guard_msgs in
#check (known(|={E,∅}=> l ↦ hl_val(#0)) : S.iProp)
/--
info: code(l ↦ hl_val(#0) ∗ known(WP e {{ v, ⌜v = hl_val(#0)⌝ }})) : S.Code
-/
#guard_msgs in
#check (Formula.Code.sep ↑(l ↦ hl_val(#0)) known(WP e {{ v, ⌜v = hl_val(#0)⌝ }}) : S.Code)
-- The known triple claims, their precondition and postcondition read as codes.
/--
info: known({{ p }} e @ E {{ v, l ↦ v }}) : S.iProp
-/
#guard_msgs in
#check (known({{ p }} e @ E {{ v, l ↦ v }}) : S.iProp)
/--
info: known[G]({{ l ↦ hl_val(#0) ∗ p }} e {{ v, ⌜v = hl_val(#0)⌝ }}) : S.iProp
-/
#guard_msgs in
#check (known[G]({{ l ↦ hl_val(#0) ∗ p }} e {{ v, ⌜v = hl_val(#0)⌝ }}) : S.iProp)
/--
info: known([{ p }] e [{ v, l ↦ v }] at n + 1) : S.iProp
-/
#guard_msgs in
#check (known([{ p }] e [{ v, l ↦ v }] at n + 1) : S.iProp)
/--
info: code(∃ v, l ↦ v ∗ □ known({{ p }} hl(v(&v) #()) {{ u, ⌜u = v⌝ }})) : S.Code
-/
#guard_msgs in
#check (code(∃ v : Val, l ↦ v ∗ □ known({{ p }} hl(&v #()) {{ u, ⌜u = v⌝ }})) : S.Code)
-- A triple claim with the precondition of the claims with no precondition prints as one.
/--
info: known(WP e @ E {{ v, l ↦ v }}) : S.iProp
-/
#guard_msgs in
#check S.known (S.tripleClaim E e (.native iprop(True) (fits_true _)) fun v => ↑(l ↦ v))
-- A triple in a proposition, at the knowledge it names: Iris-Lean's persistent proposition, with
-- no later; partial and total, with binders, at what is known, under a quantifier.
/--
info: iprop({{ P }} e @ G ; E {{ v, RET v; l ↦ v }}) : S.iProp
-/
#guard_msgs in
#check (iprop({{ P }} e @ G ; E {{ v, RET v; l ↦ v }}) : S.iProp)
#guard_expr (iprop({{ P }} e @ G ; E {{ v, RET v; l ↦ v }}) : S.iProp) =ₛ
  (iprop(□ ∀ Ψ, P -∗ (∀ v, l ↦ v -∗ Ψ v) -∗ WP e @ G ; E {{ Ψ }}) : S.iProp)
/--
info: iprop({{ P }} e @ G ; ⊤ {{ RET hl_val(#0); Q }}) : S.iProp
-/
#guard_msgs in
#check (iprop({{ P }} e @ G ; ⊤ {{ RET hl_val(#0); Q }}) : S.iProp)
/--
info: iprop([{ P }] e @ G ; E [{ b m, RET hl_val((#b, #m)); Q }]) : S.iProp
-/
#guard_msgs in
#check (iprop([{ P }] e @ G ; E [{ (b : Bool) (m : Int), RET hl_val((#b, #m)); Q }]) : S.iProp)
#guard_expr (iprop([{ P }] e @ G ; E [{ v, RET v; l ↦ v }]) : S.iProp) =ₛ
  (iprop(□ ∀ Ψ, P -∗ (∀ v, l ↦ v -∗ Ψ v) -∗ WP e @ G ; E [{ Ψ }]) : S.iProp)
/--
info: iprop({{ P }} e @ S.known ; E {{ v, RET v; l ↦ v }}) : S.iProp
-/
#guard_msgs in
#check (iprop({{ P }} e @ S.known ; E {{ v, RET v; l ↦ v }}) : S.iProp)
/--
info: iprop(□ ∀ v, {{ l ↦ v }} e @ G ; E {{ RET v; Q }}) : S.iProp
-/
#guard_msgs in
#check (iprop(□ ∀ v : Val, {{ l ↦ v }} e @ G ; E {{ RET v; Q }}) : S.iProp)
-- A proposition of that shape that is not a triple prints as it is: the postcondition `Ψ` in the
-- precondition, in the continuation, not that of the weakest precondition; a weakest precondition
-- at what is known in its own word (`S.wp`).
/--
info: iprop(□ ∀ Ψ, Ψ hl_val(#0) -∗ (∀ v, P -∗ Ψ v) -∗ WP e @ G ; E {{ Ψ }}) : S.iProp
-/
#guard_msgs in
#check (iprop(□ ∀ Ψ : Val → S.iProp, Ψ hl_val(#0) -∗ (∀ v, P -∗ Ψ v) -∗ WP e @ G ; E {{ Ψ }}) :
  S.iProp)
/--
info: iprop(□ ∀ Ψ, P -∗ (∀ v, Ψ v -∗ Ψ v) -∗ WP e @ G ; E {{ Ψ }}) : S.iProp
-/
#guard_msgs in
#check (iprop(□ ∀ Ψ : Val → S.iProp, P -∗ (∀ v, Ψ v -∗ Ψ v) -∗ WP e @ G ; E {{ Ψ }}) : S.iProp)
/--
info: iprop(□ ∀ Ψ, P -∗ (∀ v, Q -∗ Ψ v) -∗ WP e @ G ; E {{ Φ }}) : S.iProp
-/
#guard_msgs in
#check (iprop(□ ∀ Ψ : Val → S.iProp, P -∗ (∀ v, Q -∗ Ψ v) -∗ WP e @ G ; E {{ Φ }}) : S.iProp)
/--
info: iprop(□ ∀ Ψ, P -∗ (∀ v, Q -∗ Ψ v) -∗ WP e @ E {{ Ψ }}) : S.iProp
-/
#guard_msgs in
#check (iprop(□ ∀ Ψ : Val → S.iProp, P -∗ (∀ v, Q -∗ Ψ v) -∗ WP e @ E {{ Ψ }}) : S.iProp)
-- A triple in a proposition names its knowledge; a code does not take it, a weakest precondition
-- being no code.
/--
error: a triple in a proposition names its knowledge: `{{ P }} e @ G ; E {{ v, RET w; Q }}`
-/
#guard_msgs in
#check (iprop({{ P }} e @ E {{ v, RET v; l ↦ v }}) : S.iProp)
/--
error: a triple in a proposition names its knowledge: `[{ P }] e @ G ; E [{ v, RET w; Q }]`
-/
#guard_msgs in
#check (iprop([{ P }] e [{ v, RET v; l ↦ v }]) : S.iProp)
/--
error: the proposition
  iprop({{ P }} e @ G ; E {{ v, RET v; l ↦ v }})
has no rank (no instance of `HasRank`) and no code (no instance of `HasCode`), so it is not a
code: a leaf of a code is a code, a proposition with a rank in the bound of the codes, or a
proposition with a code, as a library's handle
---
info: ↑iprop({{ P }} e @ G ; E {{ v, RET v; l ↦ v }}) : S.Code
-/
#guard_msgs (whitespace := lax) in
#check (code({{ P }} e @ G ; E {{ v, RET v; l ↦ v }}) : S.Code)
-- The plain weakest precondition, against no call.
/--
info: WP[plain] e @ G ; E {{ Φ }} : S.iProp
-/
#guard_msgs in
#check (WP[plain] e @ G ; E {{ Φ }} : S.iProp)
/--
info: WP[plain] e @ E {{ v, l ↦ v }} : S.iProp
-/
#guard_msgs in
#check (WP[plain] e @ E {{ v, l ↦ v }} : S.iProp)
/--
info: WP[plain] e {{ Φ }} : S.iProp
-/
#guard_msgs in
#check (WP[plain] e {{ Φ }} : S.iProp)

-- The model's spellings, as the rules and the tactics leave them.
/--
info: iprop(|={E,∅}=> P) : S.iProp
-/
#guard_msgs in
#check fupd S.bound (S.level.dec S.known) E ∅ P
/--
info: iprop(|={E}=>[G] P) : S.iProp
-/
#guard_msgs in
#check fupd S.level.bound (S.level.dec G) E E P
/--
info: WP e @ E {{ Φ }} : S.iProp
-/
#guard_msgs in
#check pwp S.bound (S.level.dec S.known) (S.callsAt S.known) ⊥ E e Φ
/--
info: WP e {{ Φ }} : S.iProp
-/
#guard_msgs in
#check gwp S.bound (S.level.dec S.known) (callsRelative S.level ∅ S.known) ⊥ ⊥ ⊤ e Φ
/--
info: WP[r, g] e @ G ; E {{ Φ }} : S.iProp
-/
#guard_msgs in
#check gwp S.bound (S.level.dec G) (S.callsAt G) r g E e Φ
-- Against no call, at no hypothesis, the plain weakest precondition.
/--
info: WP[plain] e @ E {{ Φ }} : S.iProp
-/
#guard_msgs in
#check pwp S.bound (S.level.dec S.known) ∅ ⊥ E e Φ
/--
info: WP[plain] e @ G ; E {{ Φ }} : S.iProp
-/
#guard_msgs in
#check gwp S.bound (S.level.dec G) ∅ ⊥ ⊥ E e Φ
-- Against another call specification, the level's word: at no call with a hypothesis, at the
-- calls at another knowledge, at any `J`.
/--
info: S.level.gwpAt G ∅ r g E e Φ : S.iProp
-/
#guard_msgs in
#check gwp S.bound (S.level.dec G) ∅ r g E e Φ
/--
info: S.level.gwpAt G (S.callsAt S.known) ⊥ ⊥ ⊤ e Φ : S.iProp
-/
#guard_msgs in
#check gwp S.bound (S.level.dec G) (S.callsAt S.known) ⊥ ⊥ ⊤ e Φ
/--
info: S.level.gwpAt G J r g E e Φ : S.iProp
-/
#guard_msgs in
#check gwp S.bound (S.level.dec G) J r g E e Φ
/--
info: WP e @ G ; E [{ Φ }] : S.iProp
-/
#guard_msgs in
#check twp S.bound (S.level.dec G) E e Φ
/--
info: inv N p : S.iProp
-/
#guard_msgs in
#check p.handle ↑N
/--
info: inv N (l ↦ hl_val(#0)) : S.iProp
-/
#guard_msgs in
#check S.inv N ↑(l ↦ hl_val(#0))
/--
info: known(WP e @ E {{ v, l ↦ v }}) : S.iProp
-/
#guard_msgs in
#check S.known (S.callClaim E e fun v => ↑(l ↦ v))
/--
info: known({{ p }} e @ E {{ v, l ↦ v }}) : S.iProp
-/
#guard_msgs in
#check S.known (S.tripleClaim E e p fun v => ↑(l ↦ v))
/--
info: known([{ p }] e @ E [{ v, l ↦ v }] at n) : S.iProp
-/
#guard_msgs in
#check S.known (S.totalTripleClaim E e n p fun v => ↑(l ↦ v))
/--
info: known(|={E}=> p) : S.iProp
-/
#guard_msgs in
#check S.theory.known (S.storedUpdateClaim E E p)
/--
info: fun x => x : S.iProp → S.iProp
-/
#guard_msgs in
#check fun x : iProp S.Base S.GF => x
-- The words of the signature, and the level's and the theory's words at its level and theory,
-- as the rules of the formula tier leave them.
/--
info: iprop(|={E}=>[G] P) : S.iProp
-/
#guard_msgs in
#check S.fupdAt G E E P
/--
info: iprop(|={E,∅}=>[G] P) : S.iProp
-/
#guard_msgs in
#check S.level.fupdAt G E ∅ P
/--
info: WP e @ G ; E {{ Φ }} : S.iProp
-/
#guard_msgs in
#check S.wpAt G E e Φ
/--
info: WP[r, g] e @ G ; E {{ Φ }} : S.iProp
-/
#guard_msgs in
#check S.gwpAt G r g E e Φ
/--
info: WP[r, g] e @ G ; E {{ Φ }} : S.iProp
-/
#guard_msgs in
#check S.level.gwpAt G (S.callsAt G) r g E e Φ
/--
info: S.level.gwpAt G J r g E e Φ : S.iProp
-/
#guard_msgs in
#check S.level.gwpAt G J r g E e Φ
/--
info: WP e @ G ; E [{ Φ }] : S.iProp
-/
#guard_msgs in
#check S.level.twpAt G E e Φ
-- The theory's weakest preconditions, against no call: the plain ones.
/--
info: WP[plain] e @ G ; E {{ Φ }} : S.iProp
-/
#guard_msgs in
#check S.theory.wpAt G E e Φ
/--
info: WP[plain] e @ E {{ Φ }} : S.iProp
-/
#guard_msgs in
#check S.theory.wp E e Φ
/--
info: WP[plain] e @ G ; E {{ Φ }} : S.iProp
-/
#guard_msgs in
#check S.level.gwpAt G ∅ ⊥ ⊥ E e Φ
/--
info: WP e @ E [{ Φ }] : S.iProp
-/
#guard_msgs in
#check S.theory.twp E e Φ
/--
info: S.known : S.Know
-/
#guard_msgs in
#check S.theory.known
-- The types of the level of the signature.
/--
info: fun G c => known[G](c) : S.Know → S.Claim → S.iProp
-/
#guard_msgs in
#check fun (G : S.level.Know) (c : S.level.Claim) => G c
/--
info: code(True) : S.Code
-/
#guard_msgs in
#check (Code.pure True : Code S.level)
/--
info: S.bound : Bound Ordinals.Ordinal
-/
#guard_msgs in
#check S.level.bound

end Forms

-- The standard signature, its arguments at their defaults not printed.
/--
info: heapSig : Sig
-/
#guard_msgs in
#check (heapSig : Sig)
/--
info: heapSig (ExtRes := GenMap TokenR) : Sig
-/
#guard_msgs in
#check (heapSig (ExtRes := GenMap TokenR) : Sig)

/-! ## The signature of a form -/

-- With no signature in the context, a closed form says so.
/--
error: the signature of this form is not determined: write its type, `⊢@{S.iProp} …` or
  `(… : S.iProp)`, or a knowledge `G : S.Know`
---
info: ⊢ WP Par.par {{ v, ⌜v = hl_val(#0)⌝ }} : Prop
-/
#guard_msgs (whitespace := lax) in
#check ⊢ WP Par.par {{ v, ⌜v = hl_val(#0)⌝ }}
-- With two, it says which.
/--
error: the signature of this form is not determined, and the context has several: [S,
 _S']; write its type, `⊢@{S.iProp} …` or `(… : S.iProp)`
---
info: fun S _S' => ⊢ WP Par.par {{ v, ⌜v = hl_val(#0)⌝ }} : Sig → Sig → Prop
-/
#guard_msgs in
#check fun (S _S' : Sig) => ⊢ WP Par.par {{ v, ⌜v = hl_val(#0)⌝ }}
-- A type names it.
/--
info: fun _S S' => ⊢ WP Par.par {{ v, ⌜v = hl_val(#0)⌝ }} : Sig → Sig → Prop
-/
#guard_msgs in
#check fun (_S S' : Sig) => ⊢@{S'.iProp} WP Par.par {{ v, ⌜v = hl_val(#0)⌝ }}

/-! ## The statements of the libraries and of the tests -/

/--
info: @Par.par_wp : ∀ {S : Sig}, ⊢ WP Par.par {{ v, ⌜v = hl_val(#0) ∨ v = hl_val(#1)⌝ }}
-/
#guard_msgs in
#check @Par.par_wp
/--
info: @HeapLang.SpinLock.newlock_spec : ∀ {S : Sig} [inst : Component (GenMap TokenR) S.Base]
  {G : S.Know} (R : S.Code)
  {P : S.Know → S.iProp} [Code.Means R P],
  {{ True }} hl(v(&HeapLang.SpinLock.newlock) #()) @ G ; ⊤
    {{ lk γ, RET lk; ∀ E, P G ={E}=∗[G] HeapLang.SpinLock.isLock γ lk R }}
-/
#guard_msgs (whitespace := lax) in
#check @HeapLang.SpinLock.newlock_spec
/--
info: @HeapLang.SpinLock.acquire_spec : ∀ {S : Sig} [inst : Component (GenMap TokenR) S.Base]
  {G : S.Know} (γ : GName)
  (lk : Val) (R : S.Code) {P : S.Know → S.iProp} [Code.Means R P],
  {{ HeapLang.SpinLock.isLock γ lk R }} hl(v(&HeapLang.SpinLock.acquire) v(&lk)) @ G ; ⊤
    {{ RET hl_val(#()); HeapLang.SpinLock.locked γ ∗ P G }}
-/
#guard_msgs (whitespace := lax) in
#check @HeapLang.SpinLock.acquire_spec
/--
info: @HeapLang.SpinLock.release_spec : ∀ {S : Sig} [inst : Component (GenMap TokenR) S.Base]
  {G : S.Know} (γ : GName)
  (lk : Val) (R : S.Code) {P : S.Know → S.iProp} [Code.Means R P],
  {{ HeapLang.SpinLock.isLock γ lk R ∗ HeapLang.SpinLock.locked γ ∗ P G }}
    hl(v(&HeapLang.SpinLock.release) v(&lk)) @
    G ; ⊤ {{ RET hl_val(#()); True }}
-/
#guard_msgs (whitespace := lax) in
#check @HeapLang.SpinLock.release_spec
/--
info: @Examples.Callback.exchange_known : ∀ {S : Sig} (l : Loc),
  inv Examples.Callback.taskN (Examples.Callback.taskCell l) ⊢
    known(Examples.Callback.runs (Examples.Callback.exchange l))
-/
#guard_msgs (whitespace := lax) in
#check @Examples.Callback.exchange_known
/--
info: @Examples.Twice.twice_known : ∀ {S : Sig} (p : Int → Val → S.Code) (f x : Val) (n : Int),
  ⊢ known(Examples.Twice.twiceClaim p Examples.Twice.twice f x n)
-/
#guard_msgs (whitespace := lax) in
#check @Examples.Twice.twice_known
/--
info: @Examples.Twice.twice_known_above : ∀ {S : Sig} (n : Int),
  ⊢
    known(Examples.Twice.twiceClaim Examples.Twice.intStage Examples.Twice.twice
        Examples.Twice.incr hl_val(#n) n) -∗
      known(WP hl(v(&Examples.Twice.twice) v(&Examples.Twice.incr) #n)
        {{ z, ⌜∃ m, z = hl_val(#m) ∧ n < m⌝ }})
-/
#guard_msgs (whitespace := lax) in
#check @Examples.Twice.twice_known_above
/--
info: @Examples.RecursiveMailbox.take_spec : ∀ {S : Sig}
  [inst : FragmentIn Examples.RecursiveMailbox.mailboxes S.nodes]
  [AlgebraIn S.level Examples.RecursiveMailbox.mailboxAlgebra] (q : Val),
  {{ Examples.RecursiveMailbox.isMailbox q }} hl(v(&HeapLang.Mailbox.take) v(&q))
    {{ v, RET v;
      ⌜v = hl_val(injl(#()))⌝ ∨
        ∃ m, ⌜v = hl_val(injr(&m))⌝ ∗ Examples.RecursiveMailbox.isMailbox m }}
-/
#guard_msgs (whitespace := lax) in
#check @Examples.RecursiveMailbox.take_spec
/--
info: @Total.countdown_spec : ∀ {S : Sig} {E : NSet Name} (n : Nat) (l : Loc),
  [{ l ↦ hl_val(#↑n) }] hl(v(&Total.countdown) #l) @ E [{ RET hl_val(#()); l ↦ hl_val(#0) }]
-/
#guard_msgs (whitespace := lax) in
#check @Total.countdown_spec
/--
info: @Examples.LandinsKnot.main_total_spec : ∀ {S : Sig},
  [{ emp }] Examples.LandinsKnot.main @ S.known ; ⊤ [{ v, RET v; ⌜v = hl_val(#120)⌝ }]
-/
#guard_msgs (whitespace := lax) in
#check @Examples.LandinsKnot.main_total_spec
/--
info: @Saved.saved_runs : ∀ {S : Sig} (f : Val), ⊢ |==> ∃ γ, S.savedProp S.known γ DFrac.discard
  known(Saved.runs f)
-/
#guard_msgs (whitespace := lax) in
#check @Saved.saved_runs
/--
info: @Saved.storedInv_run : ∀ {S : Sig} (l : Loc), known(Saved.storedInv l) ⊢ |={⊤}=> inv
  Saved.cellN (l ↦ hl_val(#0))
-/
#guard_msgs (whitespace := lax) in
#check @Saved.storedInv_run
/--
info: @Saved.stored_handle : ∀ {S : Sig} (l : Loc) (N N' : Namespace),
  inv N (inv N' (l ↦ hl_val(#0))) ⊢ |={⊤}=> inv N' (l ↦ hl_val(#0))
-/
#guard_msgs in
#check @Saved.stored_handle
/--
info: @Linking.twice_wp : ∀ {S : Sig} (f : Val) (n : Int) (G : S.Know) (E : NSet Name),
  ⊢
    S.level.gwpAt G (Linking.incrSpec f) ⊥ ⊥ E
      hl(v(&(ProgramLogic.Knowledge.Ambient.twice f)) #n) fun v =>
      iprop(⌜v = hl_val(#(n + 2))⌝)
-/
#guard_msgs (whitespace := lax) in
#check @Linking.twice_wp
/--
info: @Linking.client_closed : ∀ {S : Sig} (G : S.Know) (E : NSet Name),
  ⊢ WP (ProgramLogic.Knowledge.Ambient.client ProgramLogic.Knowledge.Ambient.incr) @ G ; E
    {{ v, ⌜v = hl_val(#4)⌝ }}
-/
#guard_msgs (whitespace := lax) in
#check @Linking.client_closed
/--
info: @Examples.Twice.twice_spec : ∀ {S : Sig} (P : Int → Val → S.iProp) (f x : Val) (n : Int)
  {G : S.Know} {E : NSet Name},
  {{ (□ ∀ k y, {{ P k y }} hl(v(&f) v(&y)) @ G ; E {{ z, RET z; P (k + 1) z }}) ∗ P n x }}
    hl(v(&Examples.Twice.twice) v(&f) v(&x)) @ G ; E {{ z, RET z; P (n + 2) z }}
-/
#guard_msgs (whitespace := lax) in
#check @Examples.Twice.twice_spec
/--
info: @Examples.Twice.incr_spec : ∀ {S : Sig} {G : S.Know} {E : NSet Name},
  ⊢ □ ∀ k y, {{ ⌜y = hl_val(#k)⌝ }} hl(v(&Examples.Twice.incr) v(&y)) @ G ; E
    {{ z, RET z; ⌜z = hl_val(#(k + 1))⌝ }}
-/
#guard_msgs (whitespace := lax) in
#check @Examples.Twice.incr_spec
/--
info: @Iterate.iter_spec : ∀ {S : Sig} (f : Val) (n m : Int),
  0 ≤ n →
    ∀ {G : S.Know} {E : NSet Name},
      {{ (□ ∀ k, {{ ⌜0 ≤ k⌝ }} hl(v(&f) #k) @ G ; E {{ v, RET v; ⌜v = hl_val(#(k + 1))⌝ }}) ∗
          ⌜0 ≤ m⌝ }}
        hl(v(&Iterate.iter) v(&f) #n #m) @ G ; E {{ v, RET v; ⌜v = hl_val(#(m + n))⌝ }}
-/
#guard_msgs (whitespace := lax) in
#check @Iterate.iter_spec
/--
info: @HeapLang.LandinsKnot.landinsKnot_spec : ∀ {S : Sig} (p : Val → S.Code)
  (q : Val → Val → S.Code)
  {P : Val → S.Know → S.iProp} {Q : Val → Val → S.Know → S.iProp}
    [∀ (v : Val), Code.Means (p v) (P v)]
  [∀ (u v : Val), Code.Means (q u v) (Q u v)] (F : Val),
  (∀ {G : S.Know} [S.Generated G] (f v : Val),
      {{ (□ ∀ v', known[G]({{ p v' }} hl(v(&f) v(&v')) {{ u, q u v' }})) ∗ P v G }}
        hl(v(&F) v(&f) v(&v)) @ G ; ⊤
        {{ u, RET u; Q u v G }}) →
    ∀ {G : S.Know} [S.Generated G] (v : Val),
      {{ P v G }} hl(v(&HeapLang.LandinsKnot.landinsKnot) v(&F) v(&v)) @ G ; ⊤
        {{ u, RET u; Q u v G }}
-/
#guard_msgs (whitespace := lax) in
#check @HeapLang.LandinsKnot.landinsKnot_spec
/--
info: @HeapLang.LandinsKnot.wp_landinsKnot : ∀ {S : Sig} (p : Val → S.Code) (q : Val → Val → S.Code)
  {P : Val → S.Know → S.iProp} {Q : Val → Val → S.Know → S.iProp}
    [∀ (v : Val), Code.Means (p v) (P v)]
  [∀ (u v : Val), Code.Means (q u v) (Q u v)] (F : Val) {G : S.Know} [S.Generated G] (v : Val),
  {{
      (□
          ∀ f v',
            known({{ (□ ∀ v'', known({{ p v'' }} hl(v(&f) v(&v'')) {{ u, q u v'' }})) ∗ p v' }}
              hl(v(&F) v(&f) v(&v'))
                {{ u, q u v' }})) ∗
        P v G }}
    hl(v(&HeapLang.LandinsKnot.landinsKnot) v(&F) v(&v)) @ G ; ⊤ {{ u, RET u; Q u v G }}
-/
#guard_msgs (whitespace := lax) in
#check @HeapLang.LandinsKnot.wp_landinsKnot
/--
info: @HeapLang.LandinsKnot.landinsKnot_total_spec : ∀ {S : Sig} (p : Val → S.Code) (q : Val → Val
  → S.Code)
  {P : Val → S.Know → S.iProp} {Q : Val → Val → S.Know → S.iProp} [∀ (v : Val), Code.Means (p v)
    (P v)]
  [∀ (u v : Val), Code.Means (q u v) (Q u v)] (μ : Val → Nat) (F : Val),
  (∀ {G : S.Know} [S.Generated G] (f v : Val),
      [{ (□ ∀ v', [{ ⌜μ v' < μ v⌝ ∗ P v' G }] hl(v(&f) v(&v')) @ G ; ⊤ [{ u, RET u; Q u v' G }]) ∗
        P v G }]
        hl(v(&F) v(&f) v(&v)) @ G ; ⊤ [{ u, RET u; Q u v G }]) →
    ∀ (v : Val),
      [{ P v S.known }] hl(v(&HeapLang.LandinsKnot.landinsKnot) v(&F) v(&v)) @ S.known ; ⊤ [{ u,
        RET u; Q u v S.known }]
-/
#guard_msgs (whitespace := lax) in
#check @HeapLang.LandinsKnot.landinsKnot_total_spec

/-! ## The statements of the rules of known claims -/

/--
info: @Sig.known_le : ∀ {S : Sig} {G : S.Know} [h : S.Generated G] (c : S.Claim), known(c) ⊢
  known[G](c)
-/
#guard_msgs (whitespace := lax) in
#check @Sig.known_le
/--
info: @Sig.known_wp_triple : ∀ {S : Sig} {G : S.Know} {E : NSet Name} {e : Exp} {p : S.Code}
  {q : Val → S.Code}
  {P : S.Know → S.iProp} {Q : Val → S.Know → S.iProp} [hp : Code.Means p P]
    [hq : ∀ (v : Val), Code.Means (q v) (Q v)]
  {E' : NSet Name} {r g : Conf S.Base S.GF Exp Val → S.iProp} {Φ : Val → S.iProp},
  autoParam (E ⊆ E') Sig.known_wp_triple._auto_1 →
    autoParam (toVal e = none) Sig.known_wp_triple._auto_3 →
      ⊢ known[G]({{ p }} e @ E {{ q }}) -∗ P G -∗ (∀ v, Q v G -∗ Φ v) -∗ WP[r, g] e @ G ; E' {{ Φ }}
-/
#guard_msgs (whitespace := lax) in
#check @Sig.known_wp_triple
/--
info: @Sig.known_wp : ∀ {S : Sig} {G : S.Know} {E : NSet Name} {e : Exp} {p : Val → S.Code}
  {P : Val → S.Know → S.iProp}
  [h : ∀ (v : Val), Code.Means (p v) (P v)] {E' : NSet Name}
    {r g : Conf S.Base S.GF Exp Val → S.iProp}
  {Φ : Val → S.iProp},
  autoParam (E ⊆ E') Sig.known_wp._auto_1 →
    autoParam (toVal e = none) Sig.known_wp._auto_3 →
      ⊢ known[G](WP e @ E {{ p }}) -∗ (∀ v, P v G -∗ Φ v) -∗ WP[r, g] e @ G ; E' {{ Φ }}
-/
#guard_msgs (whitespace := lax) in
#check @Sig.known_wp
/--
info: @Sig.known_intro_pure_step_triple : ∀ {S : Sig} {E : NSet Name} {e : Exp} {p : S.Code}
  {q : Val → S.Code}
  {P : S.Know → S.iProp} {Q : Val → S.Know → S.iProp} [hp : Code.Means p P]
    [hq : ∀ (v : Val), Code.Means (q v) (Q v)]
  {R : S.iProp} {e' : Exp},
  (∀ (G : S.Know) [S.Generated G], R ⊢ P G -∗ WP e' @ G ; E {{ v, Q v G }}) →
    autoParam (PurePrimStep e e') Sig.known_intro_pure_step_triple._auto_1 → R ⊢
      known({{ p }} e @ E {{ q }})
-/
#guard_msgs (whitespace := lax) in
#check @Sig.known_intro_pure_step_triple
/--
info: @Sig.known_intro_pure_step : ∀ {S : Sig} {E : NSet Name} {e : Exp} {p : Val → S.Code}
  {P : Val → S.Know → S.iProp}
  [h : ∀ (v : Val), Code.Means (p v) (P v)] {R : S.iProp} {e' : Exp},
  (∀ (G : S.Know) [S.Generated G], R ⊢ WP e' @ G ; E {{ v, P v G }}) →
    autoParam (PurePrimStep e e') Sig.known_intro_pure_step._auto_1 → R ⊢ known(WP e @ E {{ p }})
-/
#guard_msgs (whitespace := lax) in
#check @Sig.known_intro_pure_step
/--
info: @Sig.known_cofix_pure_step_triple : ∀ {S : Sig} {E : NSet Name} {e : Exp} {p : S.Code}
  {q : Val → S.Code}
  {P : S.Know → S.iProp} {Q : Val → S.Know → S.iProp} [Code.Means p P]
    [∀ (v : Val), Code.Means (q v) (Q v)]
  {R : S.iProp} {e' : Exp},
  (∀ (G : S.Know) [S.Generated G], (R ⊢ known[G]({{ p }} e @ E {{ q }})) → R ⊢ P G -∗ WP e' @ G ; E
    {{ v, Q v G }}) →
    autoParam (PurePrimStep e e') Sig.known_cofix_pure_step_triple._auto_1 → R ⊢
      known({{ p }} e @ E {{ q }})
-/
#guard_msgs (whitespace := lax) in
#check @Sig.known_cofix_pure_step_triple
/--
info: @Sig.known_cofix_pure_step : ∀ {S : Sig} {E : NSet Name} {e : Exp} {p : Val → S.Code}
  {P : Val → S.Know → S.iProp}
  [∀ (v : Val), Code.Means (p v) (P v)] {R : S.iProp} {e' : Exp},
  (∀ (G : S.Know) [S.Generated G], (R ⊢ known[G](WP e @ E {{ p }})) → R ⊢ WP e' @ G ; E
    {{ v, P v G }}) →
    autoParam (PurePrimStep e e') Sig.known_cofix_pure_step._auto_1 → R ⊢ known(WP e @ E {{ p }})
-/
#guard_msgs (whitespace := lax) in
#check @Sig.known_cofix_pure_step
/--
info: @Sig.known_cofix_map_pure_step_triple : ∀ {S : Sig} {α : Type u_1} {E : α → NSet Name}
  {e e' : α → Exp} {p : α → S.Code}
  {q : α → Val → S.Code} {P : α → S.Know → S.iProp} {Q : α → Val → S.Know → S.iProp}
  [hp : ∀ (i : α), Code.Means (p i) (P i)] [hq : ∀ (i : α) (v : Val), Code.Means (q i v) (Q i v)]
  {R : α → S.iProp},
  (∀ (G : S.Know) [S.Generated G],
      (∀ (j : α), R j ⊢ known[G]({{ p j }} (e j) @ (E j) {{ q j }})) →
        ∀ (i : α), R i ⊢ P i G -∗ WP (e' i) @ G ; (E i) {{ v, Q i v G }}) →
    (∀ (i : α), PurePrimStep (e i) (e' i)) → ∀ (i : α), R i ⊢
      known({{ p i }} (e i) @ (E i) {{ q i }})
-/
#guard_msgs (whitespace := lax) in
#check @Sig.known_cofix_map_pure_step_triple
/--
info: @Sig.known_cofix_map_pure_step : ∀ {S : Sig} {α : Type u_1} {E : α → NSet Name}
  {e e' : α → Exp} {p : α → Val → S.Code}
  {P : α → Val → S.Know → S.iProp} [h : ∀ (i : α) (v : Val), Code.Means (p i v) (P i v)]
  {R : α → S.iProp},
  (∀ (G : S.Know) [S.Generated G],
      (∀ (j : α), R j ⊢ known[G](WP (e j) @ (E j) {{ p j }})) →
        ∀ (i : α), R i ⊢ WP (e' i) @ G ; (E i) {{ v, P i v G }}) →
    (∀ (i : α), PurePrimStep (e i) (e' i)) → ∀ (i : α), R i ⊢ known(WP (e i) @ (E i) {{ p i }})
-/
#guard_msgs (whitespace := lax) in
#check @Sig.known_cofix_map_pure_step
/--
info: @Sig.triple_adequacy : ∀ {S : Sig} {e : Exp} {φ : Val → Prop},
  {{ emp }} e @ S.known ; ⊤ {{ v, RET v; ⌜φ v⌝ }} → ∀ (σ : State), Adequate e σ φ
-/
#guard_msgs (whitespace := lax) in
#check @Sig.triple_adequacy
/--
info: @Sig.total_triple_adequacy : ∀ {S : Sig} {e : Exp} {φ : Val → Prop},
  [{ emp }] e @ S.known ; ⊤ [{ v, RET v; ⌜φ v⌝ }] →
    ∀ (σ : State), Adequate e σ φ ∧ Relation.StronglyNormalizing ErasedStep ([e], σ)
-/
#guard_msgs (whitespace := lax) in
#check @Sig.total_triple_adequacy
/--
info: @Sig.wp_wand : ∀ {S : Sig} {G : S.Know} {r g : Conf S.Base S.GF Exp Val → S.iProp}
  {E : NSet Name} {e : Exp} {Φ Ψ : Val → S.iProp},
  WP[r, g] e @ G ; E {{ Φ }} ⊢ (∀ v, Φ v -∗ Ψ v) -∗ WP[r, g] e @ G ; E {{ Ψ }}
-/
#guard_msgs (whitespace := lax) in
#check @Sig.wp_wand
/--
info: @Sig.known_consequence_triple : ∀ {S : Sig} {E : NSet Name} {e : Exp} {p : S.Code}
  {q : Val → S.Code}
  {P : S.Know → S.iProp} {Q : Val → S.Know → S.iProp} {E' : NSet Name} {p' : S.Code}
    {q' : Val → S.Code}
  {P' : S.Know → S.iProp} {Q' : Val → S.Know → S.iProp} [hp : Code.Means p P]
    [hq : ∀ (v : Val), Code.Means (q v) (Q v)]
  [hp' : Code.Means p' P'] [hq' : ∀ (v : Val), Code.Means (q' v) (Q' v)] {R : S.iProp},
  (∀ (G : S.Know) [S.Generated G], R ∗ P' G ⊢ |={E'}=>[G] P G ∗ ∀ v, Q v G ={E}=∗[G] Q' v G) →
    autoParam (E ⊆ E') Sig.known_consequence_triple._auto_1 →
      R ⊢ known({{ p }} e @ E {{ q }}) -∗ known({{ p' }} e @ E' {{ q' }})
-/
#guard_msgs (whitespace := lax) in
#check @Sig.known_consequence_triple
/--
info: @Sig.known_twp_triple : ∀ {S : Sig} {E : NSet Name} {e : Exp} {n : Nat} {p : S.Code} {q :
  Val → S.Code}
  {P : S.Know → S.iProp} {Q : Val → S.Know → S.iProp} [hp : Code.Means p P] [hq : ∀ (v : Val),
    Code.Means (q v) (Q v)]
  {Φ : Val → S.iProp}, ⊢ known([{ p }] e @ E [{ q }] at n) -∗ P S.known -∗ (∀ v, Q v S.known -∗ Φ
    v) -∗ WP e @ E [{ Φ }]
-/
#guard_msgs (whitespace := lax) in
#check @Sig.known_twp_triple
/--
info: @Sig.known_twp : ∀ {S : Sig} {E : NSet Name} {e : Exp} {n : Nat} {p : Val → S.Code} {P : Val
  → S.Know → S.iProp}
  [h : ∀ (v : Val), Code.Means (p v) (P v)] {Φ : Val → S.iProp},
  ⊢ known(WP e @ E [{ p }] at n) -∗ (∀ v, P v S.known -∗ Φ v) -∗ WP e @ E [{ Φ }]
-/
#guard_msgs (whitespace := lax) in
#check @Sig.known_twp
/--
info: @Sig.known_of_twp_triple : ∀ {S : Sig} {E : NSet Name} {e : Exp} {n : Nat} {p : S.Code} {q :
  Val → S.Code}
  {P : S.Know → S.iProp} {Q : Val → S.Know → S.iProp} [hp : Code.Means p P] [hq : ∀ (v : Val),
    Code.Means (q v) (Q v)]
  {R : S.iProp},
  (∀ (G : S.Know) [S.Generated G],
      (∀ {E' : NSet Name} {e' : Exp} {m : Nat} {p' : S.Code} {q' : Val → S.Code} {P' : S.Know →
        S.iProp}
          {Q' : Val → S.Know → S.iProp} [Code.Means p' P'] [∀ (v : Val), Code.Means (q' v) (Q' v)]
            {Φ : Val → S.iProp},
          m < n →
            ⊢ known[G]([{ p' }] e' @ E' [{ q' }] at m) -∗ P' G -∗ (∀ v, Q' v G -∗ Φ v) -∗ WP e' @
              G ; E' [{ Φ }]) →
        R ⊢ P G -∗ WP e @ G ; E [{ v, Q v G }]) →
    R ⊢ known([{ p }] e @ E [{ q }] at n)
-/
#guard_msgs (whitespace := lax) in
#check @Sig.known_of_twp_triple
/--
info: @Sig.known_of_twp : ∀ {S : Sig} {E : NSet Name} {e : Exp} {n : Nat} {p : Val → S.Code} {P :
  Val → S.Know → S.iProp}
  [h : ∀ (v : Val), Code.Means (p v) (P v)] {R : S.iProp},
  (∀ (G : S.Know) [S.Generated G],
      (∀ {E' : NSet Name} {e' : Exp} {m : Nat} {q : Val → S.Code} {Q : Val → S.Know → S.iProp}
          [∀ (v : Val), Code.Means (q v) (Q v)] {Φ : Val → S.iProp},
          m < n → ⊢ known[G](WP e' @ E' [{ q }] at m) -∗ (∀ v, Q v G -∗ Φ v) -∗ WP e' @ G ; E' [{
            Φ }]) →
        R ⊢ WP e @ G ; E [{ v, P v G }]) →
    R ⊢ known(WP e @ E [{ p }] at n)
-/
#guard_msgs (whitespace := lax) in
#check @Sig.known_of_twp

/-! ## Goals after the tactics -/

section Goals
variable {S : Sig}

-- `iintro`, `wp_alloc`, `wp_pures`, `imod`, `wp_fork`, `iinv`, `wp_store`, `wp_load`.
/--
trace: S : Sig
l : Loc
⊢ 
  ∗Hl : l ↦ hl_val(#0)
  ⊢ WP hl(fork(#l ← #1); !#l) {{ v, ⌜v = hl_val(#0) ∨ v = hl_val(#1)⌝ }}
---
trace: S : Sig
l : Loc
✝ : Unit
n : Int
a✝ : n = 0 ∨ n = 1
⊢ 
  □Hinv : inv Par.parN (Par.parBody l)
  ∗Hl : l ↦ hl_val(#n)
  ∗Hclose : Par.parBody l ={⊤ \ ↑Par.parN,⊤}=∗ emp
  ⊢ WP[plain] hl(#l ← #1) @ (⊤ \ ↑Par.parN) {{ v, |={⊤ \ ↑Par.parN,⊤}=> True }}
---
trace: S : Sig
l : Loc
✝ : Unit
n : Int
a✝ : n = 0 ∨ n = 1
⊢ 
  □Hinv : inv Par.parN (Par.parBody l)
  ∗Hclose : Par.parBody l ={⊤ \ ↑Par.parN,⊤}=∗ emp
  ∗Hl : l ↦ hl_val(#1)
  ⊢ |={⊤ \ ↑Par.parN,⊤}=> True
---
trace: S : Sig
l : Loc
✝ : Unit
n : Int
hn : n = 0 ∨ n = 1
⊢ 
  □Hinv : inv Par.parN (Par.parBody l)
  ∗Hclose : emp
  ⊢ |={⊤}=> ⌜hl_val(#n) = hl_val(#0) ∨ hl_val(#n) = hl_val(#1)⌝
-/
#guard_msgs (whitespace := lax) in
example : ⊢ WP Par.par {{ v, ⌜v = hl_val(#0) ∨ v = hl_val(#1)⌝ }} := by
  unfold Par.par
  wp_alloc l with Hl
  wp_pures
  trace_state
  imod Sig.inv_alloc Par.parN ↑(Par.parBody l) $$ [Hl] with #Hinv
  · iexists 0
    iframe Hl
    ipureintro; exact Or.inl rfl
  wp_fork
  · iinv Hinv with ⟨%n, Hl, %_⟩ Hclose
    trace_state
    wp_store
    trace_state
    imod Hclose $$ [Hl]
    · iexists 1
      iframe Hl
      ipureintro; exact Or.inr rfl
    imodintro
    itrivial
  · wp_pures
    iinv Hinv with ⟨%n, Hl, %hn⟩ Hclose
    wp_load
    imod Hclose $$ [Hl]
    · iexists n
      iframe Hl %hn
    trace_state
    imodintro
    ipureintro
    rcases hn with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl

-- `wp_start`, `iintro`, `wp_bind`, `iinv` at a concrete code built from abbreviations
-- (`lockInv γ l R`), which gives what it means, and leaves the plain weakest precondition of the
-- atomic expression; `wp_cmpxchg_suc`.
/--
trace: S : Sig
inst✝¹ : Component (GenMap TokenR) S.Base
G : S.Know
γ : GName
lk : Val
R : S.Code
P : S.Know → S.iProp
inst✝ : Code.Means R P
⊢ ⊢
    ∀ Φ,
      HeapLang.SpinLock.isLock γ lk R -∗
        (∀ b, (if b = true then HeapLang.SpinLock.locked γ ∗ P G else True) -∗ Φ hl_val(#b)) -∗
          WP hl(v(&HeapLang.SpinLock.tryAcquire) v(&lk)) @ G ; ⊤ {{ Φ }}
---
trace: S : Sig
inst✝¹ : Component (GenMap TokenR) S.Base
G : S.Know
γ : GName
R : S.Code
P : S.Know → S.iProp
inst✝ : Code.Means R P
Φ : Val → S.iProp
l : Loc
✝ : Unit
⊢ 
  ∗HΦ : ∀ b, (if b = true then HeapLang.SpinLock.locked γ ∗ P G else True) -∗ Φ hl_val(#b)
  □Hinv : inv HeapLang.SpinLock.spinLockN (HeapLang.SpinLock.lockInv γ l R)
  ∗Hl : l ↦ hl_val(#false)
  ∗Hγ : HeapLang.SpinLock.locked γ
  ∗HR : P G
  ∗Hclose :
  l ↦ hl_val(#true) ∨ l ↦ hl_val(#false) ∗ HeapLang.SpinLock.locked γ ∗ P G
    ={⊤ \ ↑HeapLang.SpinLock.spinLockN,⊤}=∗[G]
    emp
  ⊢
  WP[plain] hl(cmpXchg(#l, #false, #true)) @ G ; (⊤ \ ↑HeapLang.SpinLock.spinLockN)
    {{ v, |={⊤ \ ↑HeapLang.SpinLock.spinLockN,⊤}=>[G] WP hl(snd(v(&v))) @ G ; ⊤ {{ Φ }} }}
---
trace: S : Sig
inst✝¹ : Component (GenMap TokenR) S.Base
G : S.Know
γ : GName
R : S.Code
P : S.Know → S.iProp
inst✝ : Code.Means R P
Φ : Val → S.iProp
l : Loc
✝ : Unit
⊢ 
  ∗HΦ : ∀ b, (if b = true then HeapLang.SpinLock.locked γ ∗ P G else True) -∗ Φ hl_val(#b)
  □Hinv : inv HeapLang.SpinLock.spinLockN (HeapLang.SpinLock.lockInv γ l R)
  ∗Hγ : HeapLang.SpinLock.locked γ
  ∗HR : P G
  ∗Hclose :
  l ↦ hl_val(#true) ∨ l ↦ hl_val(#false) ∗ HeapLang.SpinLock.locked γ ∗ P G
    ={⊤ \ ↑HeapLang.SpinLock.spinLockN,⊤}=∗[G]
    emp
  ∗Hl : l ↦ hl_val(#true)
  ⊢ |={⊤ \ ↑HeapLang.SpinLock.spinLockN,⊤}=>[G] WP hl(snd(v((#false, #true)))) @ G ; ⊤ {{ Φ }}
-/
#guard_msgs (whitespace := lax) in
example [Component (GenMap TokenR) S.Base] {G : S.Know} (γ : GName) (lk : Val) (R : S.Code)
    {P : S.Know → S.iProp} [R.Means P] :
    {{ HeapLang.SpinLock.isLock γ lk R }} hl(&HeapLang.SpinLock.tryAcquire &lk) @ G ; ⊤
    {{ (b : Bool), RET hl_val(#b); if b then HeapLang.SpinLock.locked γ ∗ P G else True }} := by
  wp_start
  trace_state
  iintro %Φ #Hlock HΦ
  wp_rec
  unfold HeapLang.SpinLock.isLock
  icases Hlock with ⟨%l, %hlk, #Hinv⟩
  subst hlk
  wp_bind (cmpXchg(_, _, _))
  iinv Hinv with (Hl | ⟨Hl, Hγ, HR⟩) Hclose
  · wp_cmpxchg_fail
    imod Hclose $$ [Hl]
    · ileft; iexact Hl
    imodintro
    wp_pures
    imodintro
    iapply HΦ
    simp only [Bool.false_eq_true, ↓reduceIte]
    itrivial
  · trace_state
    wp_cmpxchg_suc
    trace_state
    imod Hclose $$ [Hl]
    · ileft; iexact Hl
    imodintro
    wp_pures
    imodintro
    iapply HΦ
    simp only [↓reduceIte]
    iframe

-- `wp_cofix`, and `wp_apply` of a triple under the hypotheses of coinduction.
/--
trace: S : Sig
inst✝¹ : Component (GenMap TokenR) S.Base
G : S.Know
γ : GName
lk : Val
R : S.Code
P : S.Know → S.iProp
inst✝ : Code.Means R P
Φ : Val → S.iProp
g' : Conf S.Base S.GF Exp Val → S.iProp
hg : ∀ (a : Conf S.Base S.GF Exp Val), ⊥ a ⊢ g' a
⊢
  □Hlock : HeapLang.SpinLock.isLock γ lk R
  □IH :
  (HeapLang.SpinLock.locked γ ∗ P G -∗ Φ hl_val(#())) -∗
    WP[g', g'] hl(v(&HeapLang.SpinLock.acquire) v(&lk)) @ G ; ⊤ {{ Φ }}
  ∗HΦ : HeapLang.SpinLock.locked γ ∗ P G -∗ Φ hl_val(#())
  ⊢ WP[⊥, g'] hl(v(&HeapLang.SpinLock.acquire) v(&lk)) @ G ; ⊤ {{ Φ }}
---
trace: S : Sig
inst✝¹ : Component (GenMap TokenR) S.Base
G : S.Know
γ : GName
lk : Val
R : S.Code
P : S.Know → S.iProp
inst✝ : Code.Means R P
Φ : Val → S.iProp
g' : Conf S.Base S.GF Exp Val → S.iProp
hg : ∀ (a : Conf S.Base S.GF Exp Val), ⊥ a ⊢ g' a
b : Bool
⊢
  □Hlock : HeapLang.SpinLock.isLock γ lk R
  □IH :
  (HeapLang.SpinLock.locked γ ∗ P G -∗ Φ hl_val(#())) -∗
    WP[g', g'] hl(v(&HeapLang.SpinLock.acquire) v(&lk)) @ G ; ⊤ {{ Φ }}
  ∗HΦ : HeapLang.SpinLock.locked γ ∗ P G -∗ Φ hl_val(#())
  ∗Hb : if b = true then HeapLang.SpinLock.locked γ ∗ P G else True
  ⊢ WP[g', g'] hl(if #b then #() else v(&HeapLang.SpinLock.acquire) v(&lk)) @ G ; ⊤ {{ Φ }}
-/
#guard_msgs (whitespace := lax) in
example [Component (GenMap TokenR) S.Base] {G : S.Know} (γ : GName) (lk : Val) (R : S.Code)
    {P : S.Know → S.iProp} [R.Means P] :
    {{ HeapLang.SpinLock.isLock γ lk R }} hl(&HeapLang.SpinLock.acquire &lk) @ G ; ⊤
    {{ RET hl_val(#()); HeapLang.SpinLock.locked γ ∗ P G }} := by
  wp_start
  iintro %Φ #Hlock HΦ
  wp_cofix as IH
  trace_state
  wp_rec
  wp_apply HeapLang.SpinLock.tryAcquire_spec $$ Hlock with %b Hb
  trace_state
  cases b
  · wp_pure
    iapply IH $$ HΦ
  · wp_pure
    simp only [↓reduceIte]
    iapply HΦ $$ Hb

-- A claim does not run in the plain weakest precondition: `wp_apply` of a known claim there is
-- refused, its weakest precondition against the calls not that of the goal.
/--
error: wp_apply: cannot apply iprop((∀ v, Q v G -∗ ?m.103 v) -∗
    WP[?m.101, ?m.102] hl(v(&f) #()) @ G ; ?m.100 {{ ?m.103 }}) at a subexpression of hl(v(&f) #()):
  wp_apply: cannot apply WP[?m.101, ?m.102] hl(v(&f) #()) @ G ; ?m.100
    {{ ?m.103 }} to WP[plain] hl(v(&f)) @ G ; E {{ v, WP[plain] hl(v(&v) #()) @ G ; E {{ Φ }} }}
-/
#guard_msgs (whitespace := lax) in
example (G : S.Know) [S.Generated G] (E : NSet Name) (f : Val) (p : S.Code) (q : Val → S.Code)
    {P : S.Know → S.iProp} {Q : Val → S.Know → S.iProp} [p.Means P] [∀ v, (q v).Means (Q v)]
    (Φ : Val → S.iProp) :
    known[G]({{ p }} hl(&f #()) @ E {{ v, q v }}) ⊢
      P G -∗ WP[plain] hl(&f #()) @ G ; E {{ Φ }} := by
  iintro Hc HP
  wp_apply Sig.known_wp_triple $$ Hc HP

-- `Sig.known_intro_pure_step` and `wp_apply Sig.known_wp` with a known claim, which is a claim of
-- the generated knowledge of the goal: the goals are the signature's weakest preconditions at the
-- generated knowledge, its calls not printed.
/--
trace: S : Sig
f : Val
G : S.Know
x✝ : S.Generated G
⊢ known(Examples.Callback.runs f) ⊢ WP hl(v(&f) #()) @ G ; ⊤ {{ v, True }}
---
trace: S : Sig
f : Val
G : S.Know
x✝ : S.Generated G
⊢
  ∗Hf : known(Examples.Callback.runs f)
  ⊢ WP hl(v(&f) #()) @ G ; ⊤ {{ v, True }}
---
trace: S : Sig
f : Val
G : S.Know
x✝ : S.Generated G
⊢
  ⊢ ∀ v, True -∗ True
-/
#guard_msgs (whitespace := lax) in
example (f : Val) :
    known(Examples.Callback.runs (S := S) f) ⊢
      known(Examples.Callback.runs (S := S) hl_val(λ x, &f x)) := by
  refine Sig.known_intro_pure_step fun G _ => ?_
  trace_state
  iintro Hf
  trace_state
  wp_apply Sig.known_wp $$ Hf
  trace_state
  iintro %_ -
  itrivial

-- `wp_apply Sig.known_wp $$ Hc HΦ` at a concrete code: the meaning of the code is found once `Hc`
-- is given, before `HΦ` meets it, and no goal is left.
#guard_msgs in
example (G : S.Know) (f : Val) (n : Int) (Φ : Val → S.iProp) :
    known[G](WP hl(&f #n) {{ v, ⌜v = hl_val(#n)⌝ }}) ⊢
      (∀ v, ⌜v = hl_val(#n)⌝ -∗ Φ v) -∗ WP hl(&f #n) @ G ; ⊤ {{ Φ }} := by
  iintro Hc HΦ
  wp_apply Sig.known_wp $$ Hc HΦ

-- `wp_apply Sig.known_wp_triple $$ Hc [] HΦ` at concrete codes: the goal of `[]` is the meaning
-- of the precondition, and `HΦ` meets that of the postcondition.
/--
trace: S : Sig
G : S.Know
f : Val
m : Int
Φ : Val → S.iProp
hm : 0 ≤ m
⊢
  ⊢ ⌜0 ≤ m⌝
-/
#guard_msgs (whitespace := lax) in
example (G : S.Know) (f : Val) (m : Int) (Φ : Val → S.iProp) (hm : 0 ≤ m) :
    known[G]({{ code(⌜0 ≤ m⌝) }} hl(&f #m) @ ⊤ {{ v, code(⌜v = hl_val(#((m + 1 : Int)))⌝) }}) ⊢
      (∀ v, ⌜v = hl_val(#((m + 1 : Int)))⌝ -∗ Φ v) -∗ WP hl(&f #m) @ G ; ⊤ {{ Φ }} := by
  iintro Hc HΦ
  wp_apply Sig.known_wp_triple $$ Hc [] HΦ
  trace_state
  ipureintro
  exact hm

-- `iinv` at a code variable gives what it means, at what is known and at a knowledge `G`.
/--
trace: S : Sig
N : Namespace
p : S.Code
P : S.Know → S.iProp
inst✝ : Code.Means p P
✝ : Unit
⊢ 
  □H : inv N p
  ∗HP : P S.known
  ∗Hclose : P S.known ={⊤ \ ↑N,⊤}=∗ emp
  ⊢ |={⊤ \ ↑N,⊤}=> True
-/
#guard_msgs in
example (N : Namespace) (p : S.Code) {P : S.Know → S.iProp} [p.Means P] :
    inv N p ⊢ |={⊤}=> True := by
  iintro #H
  iinv H with HP Hclose
  trace_state
  imod Hclose $$ HP
  imodintro
  itrivial

/--
trace: S : Sig
G : S.Know
N : Namespace
p : S.Code
P : S.Know → S.iProp
inst✝ : Code.Means p P
✝ : Unit
⊢ 
  □H : inv N p
  ∗HP : P G
  ∗Hclose : P G ={⊤ \ ↑N,⊤}=∗[G] emp
  ⊢ |={⊤ \ ↑N,⊤}=>[G] True
-/
#guard_msgs in
example (G : S.Know) (N : Namespace) (p : S.Code) {P : S.Know → S.iProp} [p.Means P] :
    inv N p ⊢ |={⊤}=>[G] True := by
  iintro #H
  iinv N with HP Hclose
  trace_state
  imod Hclose $$ HP
  imodintro
  itrivial

-- `iinv` at a code `code(∃ f : Val, …)`: what it means binds `x`, the name of the binder of the
-- meaning of an existential (`Code.Means.exists`), not the user's `f`; the pattern names it.
/--
trace: S : Sig
G : S.Know
l : Loc
✝ : Unit
⊢ 
  □H : inv Examples.Callback.taskN (Examples.Callback.taskCell l)
  ∗Hb : ∃ x, l ↦ x ∗ □ known[G](Examples.Callback.runs x)
  ∗Hclose : (∃ x, l ↦ x ∗ □ known[G](Examples.Callback.runs x))
      ={⊤ \ ↑Examples.Callback.taskN,⊤}=∗[G] emp
  ⊢ |={⊤ \ ↑Examples.Callback.taskN,⊤}=>[G] True
-/
#guard_msgs (whitespace := lax) in
example (G : S.Know) (l : Loc) :
    inv Examples.Callback.taskN (Examples.Callback.taskCell (S := S) l) ⊢ |={⊤}=>[G] True := by
  iintro #H
  iinv H with Hb Hclose
  trace_state
  imod Hclose $$ Hb
  imodintro
  itrivial

-- `wp_apply` of a triple, `ispecialize`.
/--
trace: S : Sig
inst✝¹ : Component (GenMap TokenR) S.Base
γ : GName
lk : Val
R : S.Code
P : S.Know → S.iProp
inst✝ : Code.Means R P
Q : S.iProp
⊢ 
  □Hlk : HeapLang.SpinLock.isLock γ lk R
  ∗HP : HeapLang.SpinLock.locked γ ∗ P S.known -∗ Q
  ⊢ WP hl(v(&HeapLang.SpinLock.acquire) v(&lk)) {{ _v, Q }}
---
trace: S : Sig
inst✝¹ : Component (GenMap TokenR) S.Base
γ : GName
lk : Val
R : S.Code
P : S.Know → S.iProp
inst✝ : Code.Means R P
Q : S.iProp
⊢ 
  □Hlk : HeapLang.SpinLock.isLock γ lk R
  ∗HP : HeapLang.SpinLock.locked γ ∗ P S.known -∗ Q
  ∗HR : HeapLang.SpinLock.locked γ ∗ P S.known
  ⊢ Q
---
trace: S : Sig
inst✝¹ : Component (GenMap TokenR) S.Base
γ : GName
lk : Val
R : S.Code
P : S.Know → S.iProp
inst✝ : Code.Means R P
Q : S.iProp
⊢ 
  □Hlk : HeapLang.SpinLock.isLock γ lk R
  ∗HP : Q
  ⊢ Q
-/
#guard_msgs (whitespace := lax) in
example [Component (GenMap TokenR) S.Base] (γ : GName) (lk : Val) (R : S.Code)
    {P : S.Know → S.iProp} [R.Means P] (Q : S.iProp) :
    ⊢ HeapLang.SpinLock.isLock γ lk R -∗ (HeapLang.SpinLock.locked γ ∗ P S.known -∗ Q) -∗
      WP hl(&HeapLang.SpinLock.acquire &lk) {{ _v, Q }} := by
  iintro #Hlk HP
  trace_state
  wp_apply HeapLang.SpinLock.acquire_spec γ lk R $$ Hlk with HR
  trace_state
  ispecialize HP $$ HR
  trace_state
  iexact HP

-- A triple in a proposition in the context: under a quantifier, it prints as the triple; a
-- triple taken as an intuitionistic hypothesis prints as the proposition under its `□`, as in
-- Iris-Lean. `wp_apply` of the one under the quantifier, under a bind, gives the postcondition.
/--
trace: S : Sig
f : Val
G : S.Know
E : NSet Name
k : Int
hk : 0 ≤ k
Φ : Val → S.iProp
⊢ 
  □Hf : ∀ k, {{ ⌜0 ≤ k⌝ }} hl(v(&f) #k) @ G ; E {{ v, RET v; ⌜v = hl_val(#(k + 1))⌝ }}
  ∗HΦ : ∀ v, ⌜v = hl_val(#(k + 2))⌝ -∗ Φ v
  ⊢ WP hl(v(&f) (v(&f) #k)) @ G ; E {{ Φ }}
---
trace: S : Sig
f : Val
G : S.Know
E : NSet Name
k : Int
hk : 0 ≤ k
Φ : Val → S.iProp
v : Val
hv : v = hl_val(#(k + 1))
⊢ 
  □Hf : ∀ k, {{ ⌜0 ≤ k⌝ }} hl(v(&f) #k) @ G ; E {{ v, RET v; ⌜v = hl_val(#(k + 1))⌝ }}
  ∗HΦ : ∀ v, ⌜v = hl_val(#(k + 2))⌝ -∗ Φ v
  ⊢ WP hl(v(&f) v(&v)) @ G ; E {{ Φ }}
-/
#guard_msgs (whitespace := lax) in
example (f : Val) {G : S.Know} {E : NSet Name} (k : Int) (hk : 0 ≤ k) :
    {{ □ ∀ k : Int, {{ ⌜0 ≤ k⌝ }} hl(&f #k) @ G ; E
        {{ v, RET v; ⌜v = hl_val(#((k + 1 : Int)))⌝ }} }}
      hl(&f (&f #k)) @ G ; E {{ v, RET v; ⌜v = hl_val(#((k + 2 : Int)))⌝ }} := by
  wp_start
  iintro %Φ #Hf HΦ
  trace_state
  wp_apply Hf $$ [] with %v %hv
  · ipureintro
    exact hk
  trace_state
  subst hv
  wp_apply Hf $$ [] with %u %hu
  · ipureintro
    omega
  iapply HΦ
  ipureintro
  rw [hu]
  congr 2
  omega
/--
trace: S : Sig
G : S.Know
E : NSet Name
e : Exp
P : S.iProp
Φ : Val → S.iProp
⊢ 
  □H : ∀ Φ_1, P -∗ (∀ v, Φ v -∗ Φ_1 v) -∗ WP e @ G ; E {{ Φ_1 }}
  ∗HP : P
  ⊢ WP e @ G ; E {{ Φ }}
-/
#guard_msgs (whitespace := lax) in
example (G : S.Know) (E : NSet Name) (e : Exp) (P : S.iProp) (Φ : Val → S.iProp) :
    ({{ P }} e @ G ; E {{ v, RET v; Φ v }}) ⊢ P -∗ WP e @ G ; E {{ Φ }} := by
  iintro #H HP
  trace_state
  iapply H $$ HP
  iintro %v Hv
  iexact Hv

end Goals

end Tests.Interface.Printing
end NoStepIndex

end
