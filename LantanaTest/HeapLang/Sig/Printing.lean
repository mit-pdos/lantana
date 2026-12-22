/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Sig.Printing
public import Lantana.HeapLang.Sig.Standard
public import LantanaTest.HeapLang.Lib.TicketLock
public import Lantana.HeapLang.Lib.Flag

/-! # Tests of the printing of HeapLang's signature

At a variable signature, at two signatures in one context and at closed signatures: the words of
a signature and their unfoldings, which print as the words only when they are them. A level of
rank zero over the parts of `S` has a bound that is not `S.bound`, and prints otherwise; so do a
level of another language, a theory on the level of `S` with other validities and what such a
theory knows, a level that is no signature's, and a base whose definitions are unfolded. -/

@[expose] public noncomputable section

namespace LantanaTest.HeapLang.Sig.Printing
open Iris Iris.BI Iris.ProofMode NoStepIndex NoStepIndex.Formula
open Lantana Lantana.Model Lantana.HeapLang Lantana.HeapLangNotation
open scoped Lantana.HeapLang.Sig

/-! ## The words of a signature and their unfoldings -/

section Words
variable {S : Sig}

/-- info: S.level : Level S.nodes S.asks S.Base S.GF S.rank -/
#guard_msgs in
#check Standard.levelOf Exp Val (HeapLang.Core S.Idx) S.ExtRes S.ExtGF S.extNodes S.extAsks S.rank
  S.extAlgebras

/-- info: S.theory : Theory S.level -/
#guard_msgs in
#check Standard.theoryOf Exp Val (HeapLang.Core S.Idx) S.ExtRes S.ExtGF S.extNodes S.extAsks S.rank
  S.extAlgebras S.extValidities

/-- info: S.bound : Bound Ordinals.Ordinal -/
#guard_msgs in
#check S.level.bound

/-- info: S.bound : Bound Ordinals.Ordinal -/
#guard_msgs in
#check (Standard.levelOf Exp Val (HeapLang.Core S.Idx) S.ExtRes S.ExtGF S.extNodes S.extAsks S.rank
  S.extAlgebras).bound

/-- info: S.bound : Bound Ordinals.Ordinal -/
#guard_msgs in
#check (Bound.rank (Rank.succ S.rank) : Bound Ordinals.Ordinal)

/-- info: S.known : S.Know -/
#guard_msgs in
#check Theory.known S.theory

/-- info: (S.Code, S.Know, S.Claim) : Type 3 × Type 3 × Type 3 -/
#guard_msgs in
#check (Code S.level, S.level.Know, S.level.Claim)

/-- info: (S.nodes, S.asks) : Signature × Signature -/
#guard_msgs in
#check (Standard.nodesOf S.extNodes, Standard.asksOf Exp Val S.extAsks)

/-- info: S.iProp : Type 3 -/
#guard_msgs in
#check Lantana.iProp S.Base S.GF

/-- info: S.iProp : Type 3 -/
#guard_msgs in
#check NoStepIndex.IProp Ordinals.Ordinal.{2} S.Base S.GF

-- The base and the ghost constructor written out are the words.
/-- info: S.iProp : Type 3 -/
#guard_msgs in
#check Lantana.iProp (Standard.BaseOf (HeapLang.Core S.Idx) S.ExtRes)
  (Standard.GFOf Exp Val S.extNodes S.extAsks S.ExtGF)

-- The base unfolded is not: `Standard.BaseOf` is a definition, which the check does not unfold.
/-- info: iProp (Core S.Idx × S.ExtRes) S.GF : Type 3 -/
#guard_msgs in
#check Lantana.iProp (HeapLang.Core S.Idx × S.ExtRes) S.GF

-- With the notation off, the words as they are.
/--
info: (Standard.levelOf Exp Val (Core S.Idx) S.ExtRes S.ExtGF S.extNodes S.extAsks S.rank
    S.extAlgebras).bound : Bound Ordinals.Ordinal
-/
#guard_msgs in
set_option pp.notation false in
#check (Standard.levelOf Exp Val (HeapLang.Core S.Idx) S.ExtRes S.ExtGF S.extNodes S.extAsks S.rank
  S.extAlgebras).bound

/-! The unequal pair: the bound of a level of rank zero over the parts of `S` is not `S.bound`,
and prints otherwise. -/

/--
info: (Standard.levelOf Exp Val (Core S.Idx) S.ExtRes S.ExtGF Signature.none Signature.none
    Rank.zero Algebras.none).bound : Bound Ordinals.Ordinal
-/
#guard_msgs (whitespace := lax) in
#check (Standard.levelOf Exp Val (HeapLang.Core S.Idx) S.ExtRes S.ExtGF .none .none Rank.zero
  .none).bound

example : (Standard.levelOf Exp Val (HeapLang.Core S.Idx) S.ExtRes S.ExtGF .none .none Rank.zero
    .none).bound ≠ S.bound := by
  intro h
  have eq : Rank.succ (Rank.zero : Ordinals.Ordinal.{2}) = Rank.succ S.rank := Bound.rank.inj h
  have hpos : (Rank.zero : Ordinals.Ordinal.{2}) < S.rank :=
    Std.lt_of_lt_of_le (Ordinals.Ordinal.ofNat_lt_omega 0) S.omega_le.le
  exact (Std.ne_of_lt (Std.lt_of_le_of_lt (Rank.succ_le_iff.2 hpos) (Rank.lt_succ S.rank))) eq

end Words

/-! ## Levels and theories that are not a signature's -/

section Others
variable {S : Sig}

-- A level of another language over the parts of `S`.
/--
info: (Standard.levelOf Nat Nat (Core S.Idx) S.ExtRes S.ExtGF S.extNodes S.extAsks S.rank
  algs).bound : Bound Ordinals.Ordinal
-/
#guard_msgs (whitespace := lax) in
variable (algs : Algebras (Standard.nodesOf S.extNodes) (Standard.asksOf Nat Nat S.extAsks)
  (Standard.BaseOf (HeapLang.Core S.Idx) S.ExtRes)
  (Standard.GFOf Nat Nat S.extNodes S.extAsks S.ExtGF) S.rank S.extNodes) in
#check (Standard.levelOf Nat Nat (HeapLang.Core S.Idx) S.ExtRes S.ExtGF S.extNodes S.extAsks S.rank
  algs).bound

-- A theory on the level of `S` with other validities, and what it knows.
/--
info: (Standard.theoryOf Exp Val (Core S.Idx) S.ExtRes S.ExtGF S.extNodes S.extAsks S.rank
  S.extAlgebras vals).known : S.Know
-/
#guard_msgs (whitespace := lax) in
variable (vals : Validities S.level S.extAsks) in
#check Theory.known (Standard.theoryOf Exp Val (HeapLang.Core S.Idx) S.ExtRes S.ExtGF S.extNodes
  S.extAsks S.rank S.extAlgebras vals)

/-- info: T.known : S.Know -/
#guard_msgs in
variable (T : Theory S.level) in
#check T.known

-- A level that is no signature's.
/-- info: (L.bound, Code L, L.Know) : Bound Ordinals.Ordinal × Type 3 × Type 3 -/
#guard_msgs in
variable (L : Formula.Level S.nodes S.asks S.Base S.GF S.rank) in
#check (L.bound, Code L, L.Know)

end Others

/-! ## Two signatures in one context -/

section Two
variable {S S' : Sig}

/--
info: (S.bound, S'.bound, S.Code, S'.Code) : Bound Ordinals.Ordinal × Bound Ordinals.Ordinal ×
  Type 3 × Type 3
-/
#guard_msgs (whitespace := lax) in
#check (S.level.bound, S'.level.bound, Code S.level, Code S'.level)

-- The base of one beside the resources of the other is the base of neither.
/-- info: iProp (Standard.BaseOf (Core S.Idx) S'.ExtRes) S.GF : Type 3 -/
#guard_msgs in
#check Lantana.iProp (Standard.BaseOf (HeapLang.Core S.Idx) S'.ExtRes) S.GF

end Two

/-! ## The forms -/

section Forms
variable {S : Sig} {E E₁ E₂ : NSet Name} {P Q : S.iProp} {G : S.Know} {i : ThreadId} {e : Exp}
  {Φ : Val → S.iProp} {r g : LConf S.Base S.GF Exp Val → S.iProp} {N : Namespace}
  {p q : S.Code} {qv : Val → S.Code} {c : S.Claim} {k : OblId}
  {T : TrProp (EventCfg Exp State Empty)}

/-! The updates, their wands, and their unfoldings. -/

/-- info: iprop(|={E₁,E₂}=> P) : S.iProp -/
#guard_msgs in
#check (|={E₁,E₂}=> P : S.iProp)

/-- info: iprop(|={E}=> P) : S.iProp -/
#guard_msgs in
#check (|={E}=> P : S.iProp)

/-- info: iprop(|={E₁,E₂}=>[G] P) : S.iProp -/
#guard_msgs in
#check (|={E₁,E₂}=>[G] P : S.iProp)

/-- info: iprop(|={E}=>[G] P) : S.iProp -/
#guard_msgs in
#check (|={E}=>[G] P : S.iProp)

/-- info: iprop(|={E}=> P) : S.iProp -/
#guard_msgs in
#check (|={E}=>[S.known] P : S.iProp)

/-- info: iprop(|={E₁,E₂}=>m P) : S.iProp -/
#guard_msgs in
#check (|={E₁,E₂}=>m P : S.iProp)

/-- info: iprop(|={E}=>m P) : S.iProp -/
#guard_msgs in
#check (|={E}=>m P : S.iProp)

/-- info: iprop(|={E₁,E₂}=>m[G] P) : S.iProp -/
#guard_msgs in
#check (|={E₁,E₂}=>m[G] P : S.iProp)

/-- info: iprop(|={E}=>m[G] P) : S.iProp -/
#guard_msgs in
#check (|={E}=>m[G] P : S.iProp)

/-- info: ⊢ P ={E₁,E₂}=∗ Q : Prop -/
#guard_msgs in
#check P ={E₁,E₂}=∗ Q

/-- info: ⊢ P ={E}=∗[G] Q : Prop -/
#guard_msgs in
#check P ={E}=∗[G] Q

/-- info: ⊢ P ={E₁,E₂}=∗m Q : Prop -/
#guard_msgs in
#check P ={E₁,E₂}=∗m Q

/-- info: ⊢ P ={E}=∗m[G] Q : Prop -/
#guard_msgs in
#check P ={E}=∗m[G] Q

/-- info: iprop(P ={E}=∗m[G] Q) : S.iProp -/
#guard_msgs in
#check (iprop(P -∗ |={E}=>m[G] Q) : S.iProp)

/-- info: iprop(|={E₁,E₂}=>[G] P) : S.iProp -/
#guard_msgs in
#check S.level.fupdAt G E₁ E₂ P

/-- info: iprop(|={E}=>[G] P) : S.iProp -/
#guard_msgs in
#check NoStepIndex.fupd S.bound (S.level.dec G) E E P

/-- info: iprop(|={E}=>m P) : S.iProp -/
#guard_msgs in
#check S.level.mupdAt S.known E E P

/-- info: iprop(|={E₁,E₂}=>m[G] P) : S.iProp -/
#guard_msgs in
#check Lantana.mupd S.bound (S.level.dec G) E₁ E₂ P

/-! The judgment and its unfoldings. -/

/-- info: LWP e @ i {{ Φ }} : S.iProp -/
#guard_msgs in
#check LWP e @ i {{ Φ }}

/-- info: LWP e @ i ; E {{ v, Φ v ∗ P }} : S.iProp -/
#guard_msgs in
#check LWP e @ i ; E {{ v, Φ v ∗ P }}

/-- info: LWP e @ G ; i ; E {{ Φ }} : S.iProp -/
#guard_msgs in
#check LWP e @ G ; i ; E {{ Φ }}

/-- info: LWP e @ G ; i ; ⊤ {{ Φ }} : S.iProp -/
#guard_msgs in
#check LWP e @ G ; i ; ⊤ {{ Φ }}

/-- info: LWP e @ i ; E {{ Φ }} : S.iProp -/
#guard_msgs in
#check LWP e @ S.known ; i ; E {{ Φ }}

/-- info: LWP[r, g] e @ G ; i ; E {{ Φ }} : S.iProp -/
#guard_msgs in
#check LWP[r, g] e @ G ; i ; E {{ Φ }}

/-- info: LWP[r, g] e @ i {{ Φ }} : S.iProp -/
#guard_msgs in
#check LWP[r, g] e @ i {{ Φ }}

/-- info: LWP[r, g] e @ G ; i ; E {{ Φ }} : S.iProp -/
#guard_msgs in
#check S.level.glwpAt G (S.callsAt G) r g i E e Φ

/-- info: LWP e @ G ; i ; E {{ Φ }} : S.iProp -/
#guard_msgs in
#check S.level.glwpAt G (S.callsAt G) noHyp noHyp i E e Φ

/-- info: LWP e @ i {{ Φ }} : S.iProp -/
#guard_msgs in
#check Lantana.glwp S.bound (S.level.dec S.known) (S.callsAt S.known) noHyp noHyp i ⊤ e Φ

/-! Invariants and claims. -/

/-- info: inv N p : S.iProp -/
#guard_msgs in
#check (inv N p : S.iProp)

/-- info: inv N p : S.Code -/
#guard_msgs in
#check (inv N p : S.Code)

/-- info: inv N (p ∗ q) : S.iProp -/
#guard_msgs in
#check (inv N (p ∗ q) : S.iProp)

/-- info: inv N p : S.iProp -/
#guard_msgs in
#check Formula.Code.handle p (nclose N)

/-- info: known(c) : S.iProp -/
#guard_msgs in
#check (known(c) : S.iProp)

/-- info: known(c) : S.Code -/
#guard_msgs in
#check (known(c) : S.Code)

/-- info: known[G](c) : S.iProp -/
#guard_msgs in
#check (known[G](c) : S.iProp)

/-- info: known(|={E}=> p) : S.iProp -/
#guard_msgs in
#check (known(|={E}=> p) : S.iProp)

/-- info: known(|={E₁,E₂}=> p ∗ q) : S.Code -/
#guard_msgs in
#check (known(|={E₁,E₂}=> p ∗ q) : S.Code)

/-- info: known(l{{ p }} e @ i l{{ v, qv v }}) : S.iProp -/
#guard_msgs in
#check (known(l{{ p }} e @ i l{{ v, qv v }}) : S.iProp)

/-- info: known(l{{ p }} e @ i ; E l{{ v, qv v }}) : S.Code -/
#guard_msgs in
#check (known(l{{ p }} e @ i ; E l{{ v, qv v }}) : S.Code)

/-- info: known[G](l{{ p }} e @ i ; E l{{ v, qv v }}) : S.iProp -/
#guard_msgs in
#check (known[G](l{{ p }} e @ i ; E l{{ v, qv v }}) : S.iProp)

/-- info: known(c) : S.iProp -/
#guard_msgs in
#check Theory.known S.theory c

/-! The triple, at every knowledge, at a named knowledge, in a proposition. -/

/-- info: l{{ P }} e @ i l{{ v, RET v; Q }} : Prop -/
#guard_msgs in
#check l{{ P }} e @ i l{{ v, RET v; Q }}

/-- info: l{{ P }} e @ i ; E l{{ v, RET v; Q }} : Prop -/
#guard_msgs in
#check l{{ P }} e @ i ; E l{{ v, RET v; Q }}

/-- info: l{{ P }} e @ G ; i ; E l{{ v, RET v; Q }} : Prop -/
#guard_msgs in
#check l{{ P }} e @ G ; i ; E l{{ v, RET v; Q }}

/-- info: l{{ P }} e @ i l{{ RET hl_val(#1); Q }} : Prop -/
#guard_msgs in
#check l{{ P }} e @ i l{{ RET hl_val(#1); Q }}

/-- info: l{{ P }} e @ i l{{ (n : Nat), RET hl_val(#↑n); Q }} : Prop -/
#guard_msgs in
#check l{{ P }} e @ i l{{ (n : Nat), RET hl_val(#n); Q }}

/-- info: l{{ P }} e @ i l{{ v (n : Nat), RET v; ⌜v = hl_val(#↑n)⌝ ∗ Q }} : Prop -/
#guard_msgs in
#check l{{ P }} e @ i l{{ v (n : Nat), RET v; ⌜v = hl_val(#n)⌝ ∗ Q }}

/-- info: iprop(l{{ P }} e @ G ; i ; E l{{ v, RET v; Q }}) : S.iProp -/
#guard_msgs in
#check (iprop(l{{ P }} e @ G ; i ; E l{{ v, RET v; Q }}) : S.iProp)

/-- info: ⊢ l{{ P }} e @ G ; i ; E l{{ v, RET v; Q }} ∗ P : Prop -/
#guard_msgs in
#check ⊢ (l{{ P }} e @ G ; i ; E l{{ v, RET v; Q }}) ∗ P

/-- info: ∀ (G : S.Know), l{{ known[G](c) }} e @ G ; i ; E l{{ v, RET v; Q }} : Prop -/
#guard_msgs in
#check ∀ G : S.Know, l{{ known[G](c) }} e @ G ; i ; E l{{ v, RET v; Q }}

/-! The guarantee. -/

/-- info: P ⊨ₜ[0] T : S.iProp -/
#guard_msgs in
#check P ⊨ₜ[0] T

/-- info: P ⊨ₜ[1][G] T : S.iProp -/
#guard_msgs in
#check P ⊨ₜ[1][G] T

/-- info: P ⊨ₜ[0] T : S.iProp -/
#guard_msgs in
#check P ⊨ₜ[0][S.known] T

/-- info: P ⊨ₜ[0] ⊤ : S.iProp -/
#guard_msgs in
#check P ⊨ₜ[0] (⊤ : TrProp (EventCfg Exp State Empty))

/-- info: P ⊨ₜ[2][G] T : S.iProp -/
#guard_msgs in
#check S.level.guarAt G 2 P T

/-! The temporal formulas, as propositions and as codes. -/

/-- info: alwaysI 0 N p : S.iProp -/
#guard_msgs in
#check (alwaysI 0 N p : S.iProp)

/-- info: alwaysI 0 N p : S.Code -/
#guard_msgs in
#check (alwaysI 0 N p : S.Code)

/-- info: alwaysIAs 0 N p T : S.iProp -/
#guard_msgs in
#check (alwaysIAs 0 N p T : S.iProp)

/-- info: alwaysIAs 0 N p T : S.Code -/
#guard_msgs in
#check (alwaysIAs 0 N p T : S.Code)

/-- info: untilI 0 N k 1 p q : S.iProp -/
#guard_msgs in
#check (untilI 0 N k 1 p q : S.iProp)

/-- info: untilI 0 N k 1 p q : S.Code -/
#guard_msgs in
#check (untilI 0 N k 1 p q : S.Code)

/-- info: untilIPers 0 N k p q : S.iProp -/
#guard_msgs in
#check (untilIPers 0 N k p q : S.iProp)

/-- info: untilIPers 0 N k p q : S.Code -/
#guard_msgs in
#check (untilIPers 0 N k p q : S.Code)

/-- info: finallyI 0 N k 1 q : S.iProp -/
#guard_msgs in
#check (finallyI 0 N k 1 q : S.iProp)

/-- info: finallyI 0 N k 1 q : S.Code -/
#guard_msgs in
#check (finallyI 0 N k 1 q : S.Code)

/-- info: Obl.inv N k p q : S.iProp -/
#guard_msgs in
#check (Obl.inv N k p q : S.iProp)

/-- info: Obl.inv N k p q : S.Code -/
#guard_msgs in
#check (Obl.inv N k p q : S.Code)

/-- info: alwaysI 0 N p : S.iProp -/
#guard_msgs in
#check S.level.alwaysI 0 N p

/-- info: code(alwaysI 0 N p ∗ inv N q) : S.Code -/
#guard_msgs in
#check (code(alwaysI 0 N p ∗ inv N q) : S.Code)

/-! The binders of codes over data, with their types: unused binders over `Nat`, `Layer` and
`Fuel`. -/

/-- info: code(∃ _n : Nat, p) : S.Code -/
#guard_msgs in
#check (code(∃ _n : Nat, p) : S.Code)

/-- info: code(∃ (_n : Nat) (_ℓ : Layer), p) : S.Code -/
#guard_msgs in
#check (code(∃ (_n : Nat) (_ℓ : Layer), p) : S.Code)

/-- info: code(∀ (_n : Nat) (_μ : Fuel), p ∗ q) : S.Code -/
#guard_msgs in
#check (code(∀ (_n : Nat) (_μ : Fuel), p ∗ q) : S.Code)

/-- info: code(∀ _ℓ : Layer, p) : S.Code -/
#guard_msgs in
#check (code(∀ _ℓ : Layer, p) : S.Code)

/-! With the notation off, and with explicit arguments, the words. -/

/-- info: S.lwpAt G i E e Φ : S.iProp -/
#guard_msgs in
set_option pp.notation false in
#check LWP e @ G ; i ; E {{ Φ }}

/-- info: ↑(S.alwaysI 0 N p) : Code S.level -/
#guard_msgs in
set_option pp.notation false in
#check (alwaysI 0 N p : S.Code)

/--
info: ∀ {G : S.Know} {r g : LConf S.Base S.GF Exp Val → S.iProp} (C : List ECtxItem),
  BIBase.EmpValid
    («forall» fun Φ =>
      wand (sep (threadExpr i C e) P)
        (wand («forall» fun v => wand (sep (threadExpr i C hl(v(&v))) Q) (Φ v))
          (S.glwpAt G r g i Std.top e Φ))) : Prop
-/
#guard_msgs (whitespace := lax) in
set_option pp.notation false in
#check l{{ P }} e @ i l{{ v, RET v; Q }}

end Forms

/-! ## Fallbacks -/

section Fallbacks
variable {S S' : Sig} {E : NSet Name} {P : S.iProp} {G : S.Know} {i : ThreadId} {e : Exp}
  {Φ : Val → S.iProp} {N : Namespace}

-- A mask that is a set of names, and a mask `⊤` at another instance: written.
/-- info: iprop(|={↑N}=> P) : S.iProp -/
#guard_msgs in
#check (|={↑N}=> P : S.iProp)

/-- info: LWP e @ i ; ⊤ {{ Φ }} : S.iProp -/
#guard_msgs in
#check LWP e @ i ; (@Iris.Std.Top.top (NSet Name) ⟨∅⟩) {{ Φ }}

-- The bound of a level of rank zero over the parts of `S`, at the decoder of `S`: no update.
/--
info: NoStepIndex.fupd (Standard.levelOf Exp Val (Core S.Idx) S.ExtRes S.ExtGF Signature.none
Signature.none Rank.zero Algebras.none).bound (S.level.dec G) E E P : S.iProp
-/
#guard_msgs (whitespace := lax) in
#check NoStepIndex.fupd (Standard.levelOf Exp Val (HeapLang.Core S.Idx) S.ExtRes S.ExtGF .none .none
  Rank.zero .none).bound (S.level.dec G) E E P

-- The judgment of the theory of `S` is against the calls of the theory, not those of `S`.
/-- info: Formula.Theory.lwpAt S.theory G i E e Φ : S.iProp -/
#guard_msgs in
#check Formula.Theory.lwpAt S.theory G i E e Φ

/-- info: LWP e @ G ; i ; E {{ Φ }} : S.iProp -/
#guard_msgs in
#check S.lwpAt G i E e Φ

-- An update at a level that is no signature's.
/-- info: L.fupdAt G' E E P : S.iProp -/
#guard_msgs in
variable (L : Formula.Level S.nodes S.asks S.Base S.GF S.rank) (G' : L.Know) in
#check L.fupdAt G' E E P

-- The bound of `S` at the decoder of a level that is no signature's.
/-- info: NoStepIndex.fupd S.bound (L.dec G') E E P : S.iProp -/
#guard_msgs in
variable (L : Formula.Level S.nodes S.asks S.Base S.GF S.rank) (G' : L.Know) in
#check NoStepIndex.fupd S.bound (L.dec G') E E P

-- A judgment at one signature, written at the decoder of another.
/-- info: LWP e @ G' ; i ; E {{ Φ' }} : S'.iProp -/
#guard_msgs in
variable (Φ' : Val → S'.iProp) (G' : S'.Know) in
#check LWP e @ G' ; i ; E {{ Φ' }}

-- A statement of the shape of a triple whose second token is of another thread.
/--
info: ∀ {G : S.Know} {r g : LConf S.Base S.GF Exp Val → S.iProp} (C : List ECtxItem), ⊢ ∀ Φ,
threadExpr i C e ∗ P -∗ (∀ v, threadExpr j C hl(v(&v)) ∗ Q -∗ Φ v) -∗ LWP[r, g] e @ G ; i ; E {{ Φ
}} : Prop
-/
#guard_msgs (whitespace := lax) in
variable (j : ThreadId) (Q : S.iProp) in
#check ∀ {G : S.Know} {r g : LConf S.Base S.GF Exp Val → S.iProp} (C : List ECtxItem),
  ⊢ ∀ Φ, threadExpr i C e ∗ P -∗ (∀ v, threadExpr j C (Iris.ProgramLogic.ToVal.ofVal v) ∗ Q -∗
    Φ v) -∗ S.glwpAt G r g i E e Φ

-- Explicit arguments: the words.
/--
info: @Code Ordinals.Ordinal instRankOrdinal S.nodes S.asks S.Base
(@Standard.BaseOf.instUCMRA (Core S.Idx) (@Core.instUCMRA S.Idx) S.ExtRes S.instUCMRAExtRes) S.GF
(fun X => @Standard.GFOf.instUCMRA Exp Val S.extNodes S.extAsks S.ExtGF S.instUCMRAExtGF X) S.rank
S.level : Type 3
-/
#guard_msgs (whitespace := lax) in
set_option pp.explicit true in
#check Code S.level

end Fallbacks

/-! ## Goals -/

section Goals
variable {S : Sig}

-- The goal that `lwp_start` leaves.
/--
trace: S : Sig
i : ThreadId
P : S.iProp
G : S.Know
C : List ECtxItem
Φ : Val → S.iProp
⊢
  ∗HT : threadExpr i C hl(#1)
  ⊢ P -∗ (∀ v, threadExpr i C hl(v(&v)) ∗ P -∗ Φ v) -∗ LWP hl(#1) @ G ; i ; ⊤ {{ Φ }}
-/
#guard_msgs (whitespace := lax) in
example (i : ThreadId) (P : S.iProp) : l{{ P }} hl(#1) @ i l{{ v, RET v; P }} := by
  lwp_start
  trace_state
  iintro HP HΦ
  lwp_value
  imodintro
  iapply HΦ
  iframe HT HP

-- An update unfolded in the goal and in a hypothesis.
/--
trace: S : Sig
E : NSet Name
G : S.Know
P Q : S.iProp
h : ⊢ P ={E}=∗[G] Q
⊢
  ∗HP : P
  ⊢ |={E}=>[G] Q
-/
#guard_msgs (whitespace := lax) in
example (E : NSet Name) (G : S.Know) (P Q : S.iProp)
    (h : ⊢ P -∗ NoStepIndex.fupd S.bound (S.level.dec G) E E Q) : ⊢ P ={E}=∗[G] Q := by
  iintro HP
  trace_state
  iapply h $$ HP

-- A triple in the context.
/--
trace: S : Sig
i : ThreadId
P : S.iProp
h : l{{ P }} hl(#1) @ i l{{ v, RET v; P }}
⊢ l{{ P }} hl(#1) @ i l{{ v, RET v; P }}
-/
#guard_msgs (whitespace := lax) in
example (i : ThreadId) (P : S.iProp) (h : l{{ P }} hl(#1) @ i l{{ v, RET v; P }}) :
    l{{ P }} hl(#1) @ i l{{ v, RET v; P }} := by
  trace_state
  exact h

end Goals

/-! ## Statements of the library -/

/--
info: Lantana.HeapLang.Flag.set_spec {S : Sig} : ∃ μ, ∀ (i : ThreadId) (D : OblIds) (l : Loc) (k :
OblId) (ℓ : Layer) (p : Parent) (K : OblIds), l{{ thCarriers i D ∗ ([∗set] g ∈ D, Obl.fuel g 0 μ) ∗
Par.kids p K ∗ ⌜k ∈ K⌝ ∗ Par.kids (Parent.obl k) ∅ ∗ Flag.flagTk l k ∗ Flag.isFlag l k ℓ }}
hl(v(&Flag.set) #l) @ i l{{ RET hl_val(#()); thCarriers i D ∗ Par.kids p (Std.ExtTreeSet.erase K k)
∗ Obl.discharged k }}
-/
#guard_msgs (whitespace := lax) in
#check Flag.set_spec

/--
info: Lantana.HeapLang.Flag.init_spec {S : Sig} : ∃ μ, ∀ (i : ThreadId) (D : OblIds) (ℓ : Layer) (m
: Measure) (p : Parent) (K D' : OblIds), l{{ thCarriers i D ∗ ([∗set] g ∈ D, Obl.fuel g 0 μ) ∗
Par.le p ℓ ∗ Par.kids p K ∗ Par.bill p D' }} hl(v(&Flag.init) #()) @ i l{{ (l : Loc) (k : OblId),
RET hl_val(#l); thCarriers i D ∗ ⌜¬k ∈ K⌝ ∗ Par.kids p (Std.ExtTreeSet.insert K k) ∗ Par.bill p
(Std.ExtTreeSet.insert D' k) ∗ Par.kids (Parent.obl k) ∅ ∗ Obl.fuel k ℓ m ∗ Flag.flagTk l k ∗
Flag.isFlag l k ℓ }}
-/
#guard_msgs (whitespace := lax) in
#check Flag.init_spec

/--
info: Lantana.HeapLang.Flag.guar_isFlag {S : Sig} (l : Loc) (k : OblId) (ℓ : Layer) :
  ⊢ Flag.isFlag l k ℓ ⊨ₜ[2] Flag.flagTrSpec l
-/
#guard_msgs in
#check Flag.guar_isFlag

/--
info: Lantana.HeapLang.TicketLock.acquire_spec {S : Sig} [GhostMapIn Int TicketLock.TicketInfo
TicketLock.IntMap S.Base] [GhostMapIn Int (Option OblId) TicketLock.IntMap S.Base] [Component
(GenMap (GhostVarR Int)) S.Base] [Component (GenMap LockLevelR) S.Base] [Component (GenMap
(GhostVarR Unit)) S.Base] : ∃ μ, ∀ (m : Measure) (i : ThreadId) (D : OblIds) (tl : Val) (γ :
TicketLock.TicketLockName) (dq₁ dq₂ : DFrac) (ℓ : Layer) (R : S.Code) {P : S.Know → S.iProp}
[Code.Means R P] (G : S.Know), l{{ thCarriers i D ∗ ([∗set] g ∈ D, Obl.fuel g (Ordinals.Ordinal.succ
ℓ) μ) ∗ Par.kids (Parent.thread i) D ∗ (γ.γa ↪VAR{dq₁} ()) ∗ lockLevel γ.γc dq₂ ℓ ∗
TicketLock.isFairLock tl γ R }} hl(v(&TicketLock.acquire) v(&tl)) @ G ; i ; ⊤ l{{ (κu : OblId), RET
hl_val(#()); ⌜¬κu ∈ D⌝ ∗ thCarriers i (Std.ExtTreeSet.insert D κu) ∗ Par.kids (Parent.thread i)
(Std.ExtTreeSet.insert D κu) ∗ Par.kids (Parent.obl κu) ∅ ∗ Obl.fuel κu ℓ m ∗ (γ.γa ↪VAR{dq₁} ()) ∗
lockLevel γ.γc dq₂ ℓ ∗ TicketLock.lockToken γ κu ∗ P G }}
-/
#guard_msgs (whitespace := lax) in
#check TicketLock.acquire_spec

/--
info: Lantana.HeapLang.TicketLock.init_spec {S : Sig} [GhostMapIn Int (Option OblId)
TicketLock.IntMap S.Base] [Component (GenMap (GhostVarR Int)) S.Base] [GhostMapIn Int
TicketLock.TicketInfo TicketLock.IntMap S.Base] [Component (GenMap LockLevelR) S.Base] [Component
(GenMap (GhostVarR Unit)) S.Base] : ∃ μ, ∀ (ℓ : Layer) (i : ThreadId) (D : OblIds) (G : S.Know), l{{
thCarriers i D ∗ [∗set] g ∈ D, Obl.fuel g 0 μ }} hl(v(&TicketLock.init) #()) @ G ; i ; ⊤ l{{ tl (γ :
TicketLock.TicketLockName), RET tl; thCarriers i D ∗ (γ.γa ↪VAR ()) ∗ lockLevel γ.γc (DFrac.own 1) ℓ
∗ ∀ E₁ R, R.pred G ={E₁}=∗m[G] TicketLock.isFairLock tl γ R }}
-/
#guard_msgs (whitespace := lax) in
#check TicketLock.init_spec

/-! ## Closed signatures -/

section Closed

/-- The standard signature, closed. -/
abbrev sig₀ : Sig := heapSig

/-- info: (sig₀.bound, sig₀.Code, sig₀.iProp) : Bound Ordinals.Ordinal × Type 3 × Type 3 -/
#guard_msgs in
#check (sig₀.level.bound, Code sig₀.level, Lantana.iProp sig₀.Base sig₀.GF)

/-- info: LWP e @ i {{ Φ }} : sig₀.iProp -/
#guard_msgs in
variable {e : Exp} {i : ThreadId} {Φ : Val → sig₀.iProp} in
#check LWP e @ i {{ Φ }}

/--
info: acquire_spec : ∃ μ, ∀ (m : Measure) (i : ThreadId) (D : OblIds) (tl : Val) (γ :
TicketLockName) (dq₁ dq₂ : DFrac) (ℓ : Layer) (R : tlSig.Code) {P : tlSig.Know → tlSig.iProp}
[Code.Means R P] (G : tlSig.Know), l{{ thCarriers i D ∗ ([∗set] g ∈ D, Obl.fuel g
(Ordinals.Ordinal.succ ℓ) μ) ∗ Par.kids (Parent.thread i) D ∗ (γ.γa ↪VAR{dq₁} ()) ∗ lockLevel γ.γc
dq₂ ℓ ∗ isFairLock tl γ R }} hl(v(&acquire) v(&tl)) @ G ; i ; ⊤ l{{ (κu : OblId), RET hl_val(#());
⌜¬κu ∈ D⌝ ∗ thCarriers i (Std.ExtTreeSet.insert D κu) ∗ Par.kids (Parent.thread i)
(Std.ExtTreeSet.insert D κu) ∗ Par.kids (Parent.obl κu) ∅ ∗ Obl.fuel κu ℓ m ∗ (γ.γa ↪VAR{dq₁} ()) ∗
lockLevel γ.γc dq₂ ℓ ∗ lockToken γ κu ∗ P G }}
-/
#guard_msgs (whitespace := lax) in
open LantanaTest.HeapLang.Lib.TicketLock Lantana.HeapLang.TicketLock in
#check acquire_spec (S := tlSig)

end Closed

/-! ## Readback: the text printed elaborates to the term printed -/

section Readback
variable {S : Sig} {E E₁ E₂ : NSet Name} {P Q : S.iProp} {G : S.Know} {i : ThreadId} {e : Exp}
  {Φ : Val → S.iProp} {r g : LConf S.Base S.GF Exp Val → S.iProp} {N : Namespace}
  {p q : S.Code} {qv : Val → S.Code} {c : S.Claim} {k : OblId}
  {T : TrProp (EventCfg Exp State Empty)}
open Iris.ProgramLogic.ToVal (ofVal)

-- The words, and the bound before the meanings.
#guard_expr S.bound = (Standard.levelOf Exp Val (HeapLang.Core S.Idx) S.ExtRes S.ExtGF S.extNodes
  S.extAsks S.rank S.extAlgebras).bound
#guard_expr S.known = Theory.known S.theory
#guard_expr S.iProp = Lantana.iProp (Standard.BaseOf (HeapLang.Core S.Idx) S.ExtRes)
  (Standard.GFOf Exp Val S.extNodes S.extAsks S.ExtGF)

-- The updates.
#guard_expr (|={E}=>[G] P : S.iProp) = NoStepIndex.fupd S.bound (S.level.dec G) E E P
#guard_expr (|={E₁,E₂}=>m P : S.iProp) =ₐ S.mupd E₁ E₂ P
#guard_expr (⊢ P ={E}=∗m[G] Q) =ₐ (⊢ P -∗ S.mupdAt G E E Q)

-- The judgment.
#guard_expr (LWP e @ i {{ Φ }}) =
  Lantana.glwp S.bound (S.level.dec S.known) (S.callsAt S.known) noHyp noHyp i ⊤ e Φ
#guard_expr (LWP e @ i ; E {{ v, Φ v ∗ P }}) =ₐ S.lwp i E e fun v => iprop(Φ v ∗ P)
#guard_expr (LWP e @ G ; i ; E {{ Φ }}) =ₐ S.lwpAt G i E e Φ
#guard_expr (LWP[r, g] e @ G ; i ; E {{ Φ }}) = S.level.glwpAt G (S.callsAt G) r g i E e Φ

-- Invariants and claims.
#guard_expr (inv N p : S.iProp) = Formula.Code.handle p (nclose N)
#guard_expr (inv N (p ∗ q) : S.Code) =ₐ Formula.Code.inv (Formula.Code.sep p q) (nclose N)
#guard_expr (known(c) : S.iProp) = Theory.known S.theory c
#guard_expr (known(|={E₁,E₂}=> p ∗ q) : S.Code) =ₐ
  Formula.Code.ofClaim (S.storedUpdateClaim E₁ E₂ (Formula.Code.sep p q))
#guard_expr (known(l{{ p }} e @ i ; E l{{ v, qv v }}) : S.Code) =ₐ
  S.knownTripleCode E e (fun _ => p) fun _ v => qv v
#guard_expr (known[G](l{{ p }} e @ i l{{ v, qv v }}) : S.iProp) =ₐ
  S.knownTriple G ⊤ e (fun _ => p) fun _ v => qv v

-- The triple, at every knowledge, at a named knowledge, in a proposition.
#guard_expr (l{{ P }} e @ i l{{ (n : Nat), RET hl_val(#n); Q }}) =ₐ
  ∀ {G : S.Know} {r g : LConf S.Base S.GF Exp Val → S.iProp} (C : List ECtxItem),
    ⊢ ∀ Φ, threadExpr i C e ∗ P -∗ (∀ n : Nat, threadExpr i C (ofVal hl_val(#n)) ∗ Q -∗
      Φ hl_val(#n)) -∗ S.glwpAt G r g i ⊤ e Φ
#guard_expr (l{{ P }} e @ G ; i ; E l{{ v, RET v; Q }}) =ₐ
  ∀ {r g : LConf S.Base S.GF Exp Val → S.iProp} (C : List ECtxItem),
    ⊢ ∀ Φ, threadExpr i C e ∗ P -∗ (∀ v, threadExpr i C (ofVal v) ∗ Q -∗ Φ v) -∗
      S.glwpAt G r g i E e Φ
#guard_expr (iprop(l{{ P }} e @ G ; i ; E l{{ v, RET v; Q }}) : S.iProp) =ₐ
  (iprop(□ ∀ (C : List ECtxItem) Φ, threadExpr i C e ∗ P -∗
    (∀ v, threadExpr i C (ofVal v) ∗ Q -∗ Φ v) -∗ S.lwpAt G i E e Φ) : S.iProp)

#guard_expr (l{{ P }} e @ i l{{ (n : Nat), RET hl_val(#↑n); Q }}) =ₐ
  (l{{ P }} e @ i l{{ (n : Nat), RET hl_val(#n); Q }})

-- The guarantee.
#guard_expr (P ⊨ₜ[1][G] T) =ₐ S.guarAt G 1 P T
#guard_expr (P ⊨ₜ[2] T) = S.level.guarAt S.known 2 P T

-- The temporal formulas, as propositions and as codes.
#guard_expr (alwaysI 0 N p : S.iProp) = S.level.alwaysI 0 N p
#guard_expr (untilI 0 N k 1 p q : S.iProp) =ₐ S.untilI 0 N k 1 p q
#guard_expr (alwaysI 0 N p : S.Code) =ₐ Formula.Code.ofHasCode (L := S.level) (S.alwaysI 0 N p)
#guard_expr (Obl.inv N k p q : S.Code) =ₐ Formula.Code.ofHasCode (L := S.level) (S.oblInv N k p q)

-- The binders of codes over data, unused, over `Nat`, `Layer` and `Fuel`.
#guard_expr (code(∃ (_n : Nat) (_ℓ : Layer), p) : S.Code) =ₐ
  (code(∃ _n : Nat, ∃ _ℓ : Layer, p) : S.Code)
#guard_expr (code(∀ (_n : Nat) (_μ : Fuel), p ∗ q) : S.Code) =ₐ
  (code(∀ _n : Nat, ∀ _μ : Fuel, p ∗ q) : S.Code)

end Readback

end LantanaTest.HeapLang.Sig.Printing

end
