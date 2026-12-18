module

public import NoStepIndex.Examples.Sig.Par
public import NoStepIndex.Examples.Sig.LockClients
public import NoStepIndex.Examples.Sig.Mailbox
public import NoStepIndex.Examples.Sig.Total
public import NoStepIndex.Examples.Sig.Saved
public import NoStepIndex.Examples.Sig.Knot
public import NoStepIndex.Examples.Sig.Linking
public import NoStepIndex.HeapLang.Lib.LandinsKnot
public import NoStepIndex.HeapLang.Lib.SpinLock

/-! # The printing of a signature, pinned

The forms of `HeapLang/Sig/Notation.lean` as they print (`HeapLang/Sig/Printing.lean`,
`HeapLang/Sig/Triple.lean`): written, in the spellings of the model that the rules and the
tactics leave (`fupd`, `pwp`, `gwp`, `twp`, `Code.handle`, `Theory.known`), in the words of the
signature and in the level's and the theory's words at its level and theory (`S.level.gwpAt`,
`S.theory.wp`, …), and the types of its level (`S.Code`, `S.Know`, `S.Claim`, `S.bound`); the
error of a form whose signature is not determined; the statements of the tests of `Examples/Sig/`
and of the rules of known claims; the goals after Iris-Lean's tactics and those of HeapLang
(`HeapLang/Tactics.lean`), `iinv` at a code variable and at a concrete code built from
abbreviations, which gives what the code means. Each output is pinned by `#guard_msgs`.

## Main statements
None: the file is a test. -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Examples.Interface.Printing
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
info: inv N iprop(l ↦ hl_val(#0) ∗ ⌜N = N⌝) : S.iProp
-/
#guard_msgs in
#check (inv N (l ↦ hl_val(#0) ∗ ⌜N = N⌝) : S.iProp)
/--
info: inv N (inv N (l ↦ hl_val(#0))) : S.iProp
-/
#guard_msgs in
#check (inv N (inv N (l ↦ hl_val(#0))) : S.iProp)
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
info: (↑(l ↦ hl_val(#0))).sep known(WP e {{ v, ⌜v = hl_val(#0)⌝ }}) : S.Code
-/
#guard_msgs in
#check (Formula.Code.sep ↑(l ↦ hl_val(#0)) known(WP e {{ v, ⌜v = hl_val(#0)⌝ }}) : S.Code)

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
#check gwp S.bound (S.level.dec S.known) (callsRelative S.level ∅ S.known) ⊥ ⊥ NSet.univ e Φ
/--
info: WP[r, g] e @ G ; E {{ Φ }} : S.iProp
-/
#guard_msgs in
#check gwp S.bound (S.level.dec G) (S.callsAt G) r g E e Φ
-- Against another call specification, the level's word: at no call, at the calls at another
-- knowledge, at any `J`.
/--
info: S.level.gwpAt S.known ∅ ⊥ ⊥ E e Φ : S.iProp
-/
#guard_msgs in
#check pwp S.bound (S.level.dec S.known) ∅ ⊥ E e Φ
/--
info: S.level.gwpAt G (S.callsAt S.known) ⊥ ⊥ ⊤ e Φ : S.iProp
-/
#guard_msgs in
#check gwp S.bound (S.level.dec G) (S.callsAt S.known) ⊥ ⊥ NSet.univ e Φ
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
-- The theory's weakest preconditions, against no call: not the signature's.
/--
info: S.theory.wpAt G E e Φ : S.iProp
-/
#guard_msgs in
#check S.theory.wpAt (J := ∅) G E e Φ
/--
info: S.theory.wp E e Φ : S.iProp
-/
#guard_msgs in
#check S.theory.wp (J := ∅) E e Φ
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
info: Code.pure True : S.Code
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
error: the signature of this form is not determined: write its type, `⊢@{S.iProp} …` or `(… :
  S.iProp)`, or a knowledge `G : S.Know`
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

/-! ## The statements of the tests -/

/--
info: @Par.par_wp : ∀ {S : Sig}, ⊢ WP Par.par {{ v, ⌜v = hl_val(#0) ∨ v = hl_val(#1)⌝ }}
-/
#guard_msgs in
#check @Par.par_wp
/--
info: @SpinLock.newLock_spec : ∀ {S : Sig} {G : S.Know} {P : S.Know → S.iProp} (R : S.Code)
  [Code.Means R P],
  {{ P G }} hl(v(&SpinLock.newLock) #HeapLang.BaseLit.unit) @ G ; ⊤ {{ lk, RET lk; SpinLock.isLock
    lk R }}
-/
#guard_msgs (whitespace := lax) in
#check @SpinLock.newLock_spec
/--
info: @SpinLock.acquire_spec : ∀ {S : Sig} {G : S.Know} {lk : Val} {P : S.Know → S.iProp} (R :
  S.Code) [Code.Means R P],
  {{ SpinLock.isLock lk R }} hl(v(&SpinLock.acquire) v(&lk)) @ G ; ⊤ {{ RET
    hl_val(#HeapLang.BaseLit.unit); P G }}
-/
#guard_msgs (whitespace := lax) in
#check @SpinLock.acquire_spec
/--
info: @SpinLock.release_spec : ∀ {S : Sig} {G : S.Know} {lk : Val} {P : S.Know → S.iProp} (R :
  S.Code) [Code.Means R P],
  {{ SpinLock.isLock lk R ∗ P G }} hl(v(&SpinLock.release) v(&lk)) @ G ; ⊤ {{ RET
    hl_val(#HeapLang.BaseLit.unit); emp }}
-/
#guard_msgs (whitespace := lax) in
#check @SpinLock.release_spec
/--
info: @LockClients.callbackClient_wp : ∀ {S : Sig}, ⊢ WP LockClients.callbackClient {{ _v, True }}
-/
#guard_msgs in
#check @LockClients.callbackClient_wp
/--
info: @LockClients.known_idle : ∀ {S : Sig}, ⊢ known(LockClients.runs LockClients.idle)
-/
#guard_msgs in
#check @LockClients.known_idle
/--
info: @Mailbox.take_spec : ∀ {S : Sig} [inst : FragmentIn Mailbox.mailboxes S.nodes] [inst_1 :
  Mailbox.Mailboxes S.level]
  {q : Val},
  {{ Mailbox.isMailbox q }} hl(v(&Mailbox.take) v(&q))
    {{ v, RET v; ⌜v = hl_val(injl(#HeapLang.BaseLit.unit))⌝ ∨ ∃ m, ⌜v = hl_val(injr(&m))⌝ ∗
      Mailbox.isMailbox m }}
-/
#guard_msgs (whitespace := lax) in
#check @Mailbox.take_spec
/--
info: @Total.countdown_spec : ∀ {S : Sig} {E : NSet Name} (n : Nat) (l : Loc),
  [{ l ↦ hl_val(#↑n) }] hl(v(&Total.countdown) #l) @ E [{ RET hl_val(#HeapLang.BaseLit.unit); l ↦
    hl_val(#0) }]
-/
#guard_msgs (whitespace := lax) in
#check @Total.countdown_spec
/--
info: @Total.total_twp : ∀ {S : Sig}, ⊢ WP Total.total [{ v, ∃ n, ⌜v = hl_val(#n) ∧ 0 ≤ n⌝ }]
-/
#guard_msgs in
#check @Total.total_twp
/--
info: @Saved.saved_runs : ∀ {S : Sig} (f : Val), ⊢ |==> ∃ γ, S.savedProp S.known γ
  DFrac.discard known(Saved.runs f)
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
info: @Knot.factorial_known : ∀ {S : Sig} (l : Loc) (n : Nat),
  inv Knot.factN (Knot.factCell l) ⊢ known(Knot.factClaim (Knowledge.KnotFactorial.fact l) n)
-/
#guard_msgs (whitespace := lax) in
#check @Knot.factorial_known
/--
info: @Linking.twice_wp : ∀ {S : Sig} (f : Val) (n : Int) (G : S.Know) (E : NSet Name),
  ⊢ S.level.gwpAt G (Linking.incrSpec f) ⊥ ⊥ E hl(v(&(Knowledge.Ambient.twice f)) #n) fun v =>
      iprop(⌜v = hl_val(#(n + 2))⌝)
-/
#guard_msgs (whitespace := lax) in
#check @Linking.twice_wp
/--
info: @Linking.client_closed : ∀ {S : Sig} (G : S.Know) (E : NSet Name),
  ⊢ WP (Knowledge.Ambient.client Knowledge.Ambient.incr) @ G ; E {{ v, ⌜v = hl_val(#4)⌝ }}
-/
#guard_msgs (whitespace := lax) in
#check @Linking.client_closed
/--
info: @Linking.twice_spec : ∀ {S : Sig} (f : Val) (n : Int) {G : S.Know} {E : NSet Name},
  {{ □ ∀ m Ψ, (∀ v, ⌜v = hl_val(#(m + 1))⌝ -∗ Ψ v) -∗ WP hl(v(&f) #m) @ G ; E {{ Ψ }} }}
    hl(v(&(Knowledge.Ambient.twice f)) #n) @ G ; E {{ v, RET v; ⌜v = hl_val(#(n + 2))⌝ }}
-/
#guard_msgs (whitespace := lax) in
#check @Linking.twice_spec
/--
info: @HeapLang.LandinsKnot.landinsKnot_spec : ∀ {S : Sig} {α : Type} (arg : α → Val)
  {P : α → Val → S.Know → S.iProp} (Q : α → Val → S.Code)
  [hQ : ∀ (a : α) (v : Val), Code.Means (Q a v) (P a v)] (F : Val),
  (∀ {G : S.Know} [S.Generated G] (f : Val) (a : α),
      {{ □ ∀ a', known[G](WP hl(v(&f) v(&(arg a'))) {{ v, Q a' v }}) }}
        hl(v(&F) v(&f) v(&(arg a))) @ G ; ⊤ {{ v, RET v; P a v G }}) →
    ∀ {G : S.Know} [S.Generated G] (a : α),
      {{ True }} hl(v(&HeapLang.LandinsKnot.landinsKnot) v(&F) v(&(arg a))) @ G ; ⊤
        {{ v, RET v; P a v G }}
-/
#guard_msgs (whitespace := lax) in
#check @HeapLang.LandinsKnot.landinsKnot_spec

/-! ## The statements of the rules of known claims -/

/--
info: @Sig.known_le : ∀ {S : Sig} {G : S.Know} [h : S.Generated G] (c : S.Claim),
  known(c) ⊢ known[G](c)
-/
#guard_msgs (whitespace := lax) in
#check @Sig.known_le
/--
info: @Sig.known_wp : ∀ {S : Sig} {G : S.Know} {E : NSet Name} {e : Exp} {p : Val → S.Code}
  {P : Val → S.Know → S.iProp} [h : ∀ (v : Val), Code.Means (p v) (P v)] {E' : NSet Name}
  {r g : Conf S.Base S.GF Exp Val → S.iProp} {Φ : Val → S.iProp},
  autoParam (E ⊆ E') Sig.known_wp._auto_1 →
    autoParam (toVal e = none) Sig.known_wp._auto_3 →
      ⊢ known[G](WP e @ E {{ p }}) -∗ (∀ v, P v G -∗ Φ v) -∗ WP[r, g] e @ G ; E' {{ Φ }}
-/
#guard_msgs (whitespace := lax) in
#check @Sig.known_wp
/--
info: @Sig.known_intro_pure_step : ∀ {S : Sig} {E : NSet Name} {e : Exp} {p : Val → S.Code}
  {P : Val → S.Know → S.iProp}
  [h : ∀ (v : Val), Code.Means (p v) (P v)] {Q : S.iProp} {e' : Exp},
  (∀ (G : S.Know) [S.Generated G], Q ⊢ WP e' @ G ; E {{ v, P v G }}) →
    autoParam (PurePrimStep e e') Sig.known_intro_pure_step._auto_1 → Q ⊢ known(WP e @ E {{ p }})
-/
#guard_msgs (whitespace := lax) in
#check @Sig.known_intro_pure_step
/--
info: @Sig.known_cofix_pure_step : ∀ {S : Sig} {E : NSet Name} {e : Exp} {p : Val → S.Code}
  {P : Val → S.Know → S.iProp}
  [h : ∀ (v : Val), Code.Means (p v) (P v)] {Q : S.iProp} {e' : Exp},
  (∀ (G : S.Know) [S.Generated G], (Q ⊢ known[G](WP e @ E {{ p }})) →
      Q ⊢ WP e' @ G ; E {{ v, P v G }}) →
    autoParam (PurePrimStep e e') Sig.known_cofix_pure_step._auto_1 → Q ⊢ known(WP e @ E {{ p }})
-/
#guard_msgs (whitespace := lax) in
#check @Sig.known_cofix_pure_step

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
  ⊢ S.level.gwpAt S.known ∅ ⊥ ⊥ (⊤ \ ↑Par.parN) hl(#l ← #1) fun v =>
    iprop(|={⊤ \ ↑Par.parN,⊤}=> True)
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

-- `wp_start`, `iintro`, `wp_cofix`, `wp_bind`, `iinv` at a concrete code built from abbreviations
-- (`lockCode l R`), which gives what it means; `wp_xchg`, `iapply`.
/--
trace: S : Sig
G : S.Know
lk : Val
R : S.Code
P : S.Know → S.iProp
inst✝ : Code.Means R P
⊢ ⊢
    ∀ Φ,
      SpinLock.isLock lk R -∗
        (P G -∗ Φ hl_val(#HeapLang.BaseLit.unit)) -∗ WP hl(v(&SpinLock.acquire) v(&lk)) @ G ; ⊤
          {{ Φ }}
---
trace: S : Sig
G : S.Know
R : S.Code
P : S.Know → S.iProp
inst✝ : Code.Means R P
Φ : Val → S.iProp
l : Loc
g' : Conf S.Base S.GF Exp Val → S.iProp
hg : ∀ (a : Conf S.Base S.GF Exp Val), ⊥ a ⊢ g' a
✝ : Unit
⊢ 
  □Hinv : inv SpinLock.lockN (SpinLock.lockCode l R)
  □IH : (P G -∗ Φ hl_val(#HeapLang.BaseLit.unit)) -∗ WP[g', g'] hl(v(&SpinLock.acquire) #l) @ G ;
    ⊤ {{ Φ }}
  ∗HΦ : P G -∗ Φ hl_val(#HeapLang.BaseLit.unit)
  ∗Hl : l ↦ hl_val(#true)
  ∗Hclose : l ↦ hl_val(#true) ∨ l ↦ hl_val(#false) ∗ P G ={⊤ \ ↑SpinLock.lockN,⊤}=∗[G] emp
  ⊢
  S.level.gwpAt G ∅ ⊥ ⊥ (⊤ \ ↑SpinLock.lockN) hl(xchg(#l, #true)) fun v =>
    iprop(|={⊤ \ ↑SpinLock.lockN,⊤}=>[G]
        WP[g', g'] hl(if v(&v) then v(&SpinLock.acquire) #l else #HeapLang.BaseLit.unit) @ G ;
          ⊤ {{ Φ }})
-/
#guard_msgs (whitespace := lax) in
example {G : S.Know} {lk : Val} (R : S.Code) {P : S.Know → S.iProp} [R.Means P] :
    {{ SpinLock.isLock lk R }} hl(v(&SpinLock.acquire) v(&lk)) @ G ; ⊤
      {{ RET hl_val(#()); P G }} := by
  wp_start
  trace_state
  iintro %Φ ⟨%l, %hlk, #Hinv⟩ HΦ
  subst hlk
  wp_cofix as IH
  wp_rec
  wp_bind
  iinv Hinv with (Hl | ⟨Hl, HR⟩) Hclose
  · trace_state
    wp_xchg
    imod Hclose $$ [Hl]
    · ileft; iexact Hl
    imodintro
    wp_pures
    iapply IH $$ HΦ
  · wp_xchg
    imod Hclose $$ [Hl]
    · ileft; iexact Hl
    imodintro
    wp_pures
    iapply HΦ $$ HR

-- `Sig.known_intro_pure_step`, `Sig.known_le` and `wp_apply Sig.known_wp`: the goals are the
-- signature's weakest preconditions at the generated knowledge, its calls not printed.
/--
trace: S : Sig
f : Val
G : S.Know
x✝ : S.Generated G
⊢ known(Knot.runs f) ⊢
    WP
      (Exp.subst hl_binder(x) hl_val(#HeapLang.BaseLit.unit)
        (Exp.subst hl_binder(_) (hl_val(λ x, v(&f) x)) hl(v(&f) x))) @
      G ; ⊤ {{ v, True }}
---
trace: S : Sig
f : Val
G : S.Know
x✝ : S.Generated G
⊢ 
  ∗Hc : known[G](Knot.runs f)
  ⊢ WP hl(v(&f) #HeapLang.BaseLit.unit) @ G ; ⊤ {{ v, True }}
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
    known(Knot.runs (S := S) f) ⊢ known(Knot.runs (S := S) hl_val(λ x, v(&f) x)) := by
  refine Sig.known_intro_pure_step fun G _ => ?_
  trace_state
  iintro Hf
  ihave Hc := Sig.known_le (G := G) _ $$ Hf
  wp_expr_simp
  trace_state
  wp_apply Sig.known_wp $$ Hc
  trace_state
  iintro %_ -
  itrivial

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

-- `wp_apply` of a triple, `ispecialize`, `simp only`.
/--
trace: S : Sig
lk : Val
R : S.Code
P : S.Know → S.iProp
inst✝ : Code.Means R P
Q : S.iProp
⊢ 
  □Hlk : ∃ l, ⌜lk = hl_val(#l)⌝ ∗ inv SpinLock.lockN (SpinLock.lockCode l R)
  ∗HP : P S.known -∗ Q
  ⊢ WP hl(v(&SpinLock.acquire) v(&lk)) {{ _v, Q }}
---
trace: S : Sig
lk : Val
R : S.Code
P : S.Know → S.iProp
inst✝ : Code.Means R P
Q : S.iProp
⊢ 
  □Hlk : ∃ l, ⌜lk = hl_val(#l)⌝ ∗ inv SpinLock.lockN (SpinLock.lockCode l R)
  ∗HP : P S.known -∗ Q
  ∗HR : P S.known
  ⊢ Q
---
trace: S : Sig
lk : Val
R : S.Code
P : S.Know → S.iProp
inst✝ : Code.Means R P
Q : S.iProp
⊢ 
  □Hlk : ∃ l, ⌜lk = hl_val(#l)⌝ ∗ inv SpinLock.lockN (SpinLock.lockCode l R)
  ∗HP : Q
  ⊢ Q
-/
#guard_msgs in
example (lk : Val) (R : S.Code) {P : S.Know → S.iProp} [R.Means P] (Q : S.iProp) :
    ⊢ SpinLock.isLock lk R -∗ (P S.known -∗ Q) -∗
      WP hl(v(&SpinLock.acquire) v(&lk)) {{ _v, Q }} := by
  iintro #Hlk HP
  simp only [SpinLock.isLock]
  trace_state
  wp_apply SpinLock.acquire_spec R $$ Hlk with HR
  trace_state
  ispecialize HP $$ HR
  trace_state
  iexact HP

end Goals

end Examples.Interface.Printing
end NoStepIndex

end
