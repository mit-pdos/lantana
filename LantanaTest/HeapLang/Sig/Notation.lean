/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Sig.Notation
public import LantanaTest.HeapLang.Sig.Basic
public import Lantana.HeapLang.Sig.Adequacy

/-! # Tests of the notation of a signature

Each form of `Lantana/HeapLang/Sig/Notation.lean` elaborates to its word, checked syntactically
(`#guard_expr … =ₛ …`) or by `rfl`, at a variable signature: the updates at what is known and at
a named knowledge, at the top and in a proposition; the judgment; the triple, at the top and in a
proposition; the claims in a proposition and in a code, the thread a binder; the invariant; the
temporal formulas and their codes, with an always registered with a chosen property allocated,
opened by `iinv` and its guarantee inferred; the guarantee, and the premise of adequacy for one
main thread; the coercion to a code. Then the signature: the one of the context, a closed one
written in the type, none, two. Then each refusal, pinned by its message. -/

@[expose] public noncomputable section

namespace LantanaTest.HeapLang.Sig.Notation
open Iris Iris.BI NoStepIndex NoStepIndex.Formula
open Lantana Lantana.Model Lantana.HeapLang Lantana.HeapLangNotation
open LantanaTest.HeapLang.Sig.Basic (sig₀)
open scoped Lantana.HeapLang.Sig
open Iris.ProgramLogic.ToVal (ofVal)
open Ordinals (Ordinal)

section Variable
variable {S : Sig} {G : S.Know} {E E₁ E₂ : NSet Name} {P Q : S.iProp} {e : Exp} {i : ThreadId}
  {Φ : Val → S.iProp} {r g : LConf S.Base S.GF Exp Val → S.iProp} {p p' : S.Code}
  {N : Namespace} {l : Loc} {c : S.Claim}

/-! ## Updates -/

#guard_expr (|={E₁,E₂}=> P) =ₛ S.fupd E₁ E₂ P
#guard_expr (|={E}=> P) =ₛ S.fupd E E P
#guard_expr iprop(P ={E₁,E₂}=∗ Q) =ₛ iprop(P -∗ S.fupd E₁ E₂ Q)
#guard_expr iprop(P ={E}=∗ Q) =ₛ iprop(P -∗ S.fupd E E Q)
#guard_expr (|={E₁,E₂}=>[G] P) =ₛ S.fupdAt G E₁ E₂ P
#guard_expr (|={E}=>[G] P) =ₛ S.fupdAt G E E P
#guard_expr iprop(P ={E₁,E₂}=∗[G] Q) =ₛ iprop(P -∗ S.fupdAt G E₁ E₂ Q)
#guard_expr iprop(P ={E}=∗[G] Q) =ₛ iprop(P -∗ S.fupdAt G E E Q)
#guard_expr (|={E₁,E₂}=>m P) =ₛ S.mupd E₁ E₂ P
#guard_expr (|={E}=>m P) =ₛ S.mupd E E P
#guard_expr iprop(P ={E₁,E₂}=∗m Q) =ₛ iprop(P -∗ S.mupd E₁ E₂ Q)
#guard_expr iprop(P ={E}=∗m Q) =ₛ iprop(P -∗ S.mupd E E Q)
#guard_expr (|={E₁,E₂}=>m[G] P) =ₛ S.mupdAt G E₁ E₂ P
#guard_expr (|={E}=>m[G] P) =ₛ S.mupdAt G E E P
#guard_expr iprop(P ={E₁,E₂}=∗m[G] Q) =ₛ iprop(P -∗ S.mupdAt G E₁ E₂ Q)
#guard_expr iprop(P ={E}=∗m[G] Q) =ₛ iprop(P -∗ S.mupdAt G E E Q)

/-- A wand of an update at the top is a statement: `⊢` and the wand of the logic. -/
example : (P ={E₁,E₂}=∗ Q) = (⊢ P -∗ S.fupd E₁ E₂ Q) := rfl
example : (P ={E}=∗[G] Q) = (⊢ P -∗ S.fupdAt G E E Q) := rfl
example : (P ={E₁,E₂}=∗m Q) = (⊢ P -∗ S.mupd E₁ E₂ Q) := rfl
example : (P ={E}=∗m[G] Q) = (⊢ P -∗ S.mupdAt G E E Q) := rfl

/-- Updates nest inside the connectives of a proposition. -/
example : iprop(P ∗ |={E}=>m |={E₁,E₂}=>[G] Q) = iprop(P ∗ S.mupd E E (S.fupdAt G E₁ E₂ Q)) :=
  rfl

/-! ## The judgment -/

#guard_expr LWP e @ i {{ Φ }} =ₛ S.lwp i ⊤ e Φ
#guard_expr LWP e @ i ; E {{ Φ }} =ₛ S.lwp i E e Φ
#guard_expr LWP e @ i ; E {{ v, Φ v ∗ P }} =ₛ S.lwp i E e fun v => iprop(Φ v ∗ P)
#guard_expr LWP e @ G ; i ; E {{ Φ }} =ₛ S.lwpAt G i E e Φ
#guard_expr LWP[r, g] e @ G ; i ; E {{ Φ }} =ₛ S.glwpAt G r g i E e Φ
#guard_expr LWP[r, g] e @ i ; E {{ Φ }} =ₛ S.glwpAt S.known r g i E e Φ

/-! ## The triple -/

-- At the top, at every knowledge, context and hypotheses of coinduction, the token absorbed.
#guard_expr (l{{ P }} e @ i ; E l{{ v, RET v; Q }}) =ₐ
  (∀ {G : S.Know} {r g : LConf S.Base S.GF Exp Val → S.iProp} (C : List ECtxItem),
    ⊢ ∀ Φ, threadExpr i C e ∗ P -∗ (∀ v, threadExpr i C (ofVal v) ∗ Q -∗ Φ v) -∗
      S.glwpAt G r g i E e Φ)

-- At the mask `⊤`, with no binder in the postcondition.
#guard_expr (l{{ P }} e @ i l{{ RET hl_val(#1); Q }}) =ₐ
  (∀ {G : S.Know} {r g : LConf S.Base S.GF Exp Val → S.iProp} (C : List ECtxItem),
    ⊢ ∀ Φ, threadExpr i C e ∗ P -∗ (threadExpr i C (ofVal hl_val(#1)) ∗ Q -∗ Φ hl_val(#1)) -∗
      S.glwpAt G r g i ⊤ e Φ)

-- At a named knowledge, with two binders, one of them typed.
#guard_expr (l{{ P }} e @ G ; i ; E l{{ (n : Int) m, RET hl_val(#n); ⌜n = m⌝ ∗ Q }}) =ₐ
  (∀ {r g : LConf S.Base S.GF Exp Val → S.iProp} (C : List ECtxItem),
    ⊢ ∀ Φ, threadExpr i C e ∗ P -∗
      (∀ (n : Int) m, threadExpr i C (ofVal hl_val(#n)) ∗ (⌜n = m⌝ ∗ Q) -∗ Φ hl_val(#n)) -∗
      S.glwpAt G r g i E e Φ)

-- In a proposition, at a named knowledge, at the plain judgment.
#guard_expr iprop(l{{ P }} e @ G ; i ; E l{{ v, RET v; Q }}) =ₐ
  iprop(□ ∀ (C : List ECtxItem) Φ, threadExpr i C e ∗ P -∗
    (∀ v, threadExpr i C (ofVal v) ∗ Q -∗ Φ v) -∗ S.lwpAt G i E e Φ)

/-! ## Claims -/

-- A triple claim, in a proposition: the thread is a binder, the codes are read as codes.
#guard_expr (known(l{{ thCarriers i ∅ }} e @ i ; E l{{ v, ⌜v = hl_val(#1)⌝ ∗ p }}) : S.iProp) =ₛ
  S.knownTriple S.known E e (fun i => code(thCarriers i ∅)) fun _ v => code(⌜v = hl_val(#1)⌝ ∗ p)

-- In a code, the code of the claims at every context.
#guard_expr (known(l{{ thCarriers i ∅ }} e @ i ; E l{{ v, ⌜v = hl_val(#1)⌝ ∗ p }}) : S.Code) =ₛ
  S.knownTripleCode E e (fun i => code(thCarriers i ∅)) fun _ v => code(⌜v = hl_val(#1)⌝ ∗ p)

-- At a named knowledge; a postcondition written as a family.
#guard_expr (known[G](l{{ p }} e @ i ; E l{{ fun _ => p' }}) : S.iProp) =ₛ
  S.knownTriple G E e (fun _ => code(p)) fun _ => fun _ => p'

/-- The thread of the claim is bound: a thread `i` of the context is not the claim's. -/
example : (known(l{{ thCarriers i ∅ }} e @ j ; E l{{ _v, p }}) : S.iProp) =
    S.knownTriple S.known E e (fun _ => code(thCarriers i ∅)) fun _ _ => p := rfl

#guard_expr (known(|={E₁,E₂}=> p) : S.iProp) =ₛ S.known (S.storedUpdateClaim E₁ E₂ p)
#guard_expr (known(|={E}=> p) : S.iProp) =ₛ S.known (S.storedUpdateClaim E E p)
#guard_expr (known[G](|={E₁,E₂}=> p) : S.iProp) =ₛ G (S.storedUpdateClaim E₁ E₂ p)
#guard_expr (known(|={E₁,E₂}=> p) : S.Code) =ₛ (Code.ofClaim (S.storedUpdateClaim E₁ E₂ p))
#guard_expr (known(c) : S.iProp) =ₛ S.known c
#guard_expr (known[G](c) : S.iProp) =ₛ G c
#guard_expr (known(c) : S.Code) =ₛ (Code.ofClaim c : S.Code)

-- A known triple claim inside the code of a formula.
#guard_expr (code(∀ n : Int, known(l{{ p }} hl(#n) @ i ; ⊤ l{{ _v, p' }})) : S.Code) =ₛ
  (code(∀ n : Int, S.knownTripleCode ⊤ hl(#n) (fun _ => code(p)) fun _ _ => code(p')) : S.Code)

/-! ## Invariants -/

#guard_expr (inv N (l ↦ hl_val(#1)) : S.iProp) =ₛ S.inv N code(l ↦ hl_val(#1))
#guard_expr (inv N p : S.iProp) =ₛ S.inv N p
#guard_expr (inv N (l ↦ hl_val(#1)) : S.Code) =ₛ (Code.inv code(l ↦ hl_val(#1)) ↑N : S.Code)
#guard_expr (code(inv N p ∗ p') : S.Code) =ₛ (Code.sep (Code.inv p ↑N) p' : S.Code)

/-! ## Temporal formulas -/

section Temporal
variable {s : Ordinal.{0}} {k : OblId} {q : Qp} {T : TrProp (EventCfg Exp State Empty)}

#guard_expr (alwaysI s N p : S.iProp) =ₛ S.alwaysI s N p
#guard_expr (alwaysI s N (l ↦ hl_val(#1)) : S.iProp) =ₛ S.alwaysI s N code(l ↦ hl_val(#1))
#guard_expr (alwaysIAs s N p T : S.iProp) =ₛ S.alwaysIAs s N p T
#guard_expr (alwaysIAs s N (l ↦ hl_val(#1)) T : S.iProp) =ₛ
  S.alwaysIAs s N code(l ↦ hl_val(#1)) T
#guard_expr (untilI s N k q p p' : S.iProp) =ₛ S.untilI s N k q p p'
#guard_expr (untilIPers s N k p p' : S.iProp) =ₛ S.untilIPers s N k p p'
#guard_expr (finallyI s N k q p' : S.iProp) =ₛ S.finallyI s N k q p'
#guard_expr (Obl.inv N k p p' : S.iProp) =ₛ S.oblInv N k p p'

-- In a code, the code of the formula.
#guard_expr (alwaysI s N p : S.Code) =ₛ Code.ofHasCode (L := S.level) (S.alwaysI s N p)
#guard_expr (alwaysIAs s N p T : S.Code) =ₛ Code.ofHasCode (L := S.level) (S.alwaysIAs s N p T)
#guard_expr (untilI s N k q p p' : S.Code) =ₛ Code.ofHasCode (L := S.level) (S.untilI s N k q p p')
#guard_expr (untilIPers s N k p p' : S.Code) =ₛ
  Code.ofHasCode (L := S.level) (S.untilIPers s N k p p')
#guard_expr (finallyI s N k q p' : S.Code) =ₛ Code.ofHasCode (L := S.level) (S.finallyI s N k q p')
#guard_expr (Obl.inv N k p p' : S.Code) =ₛ Code.ofHasCode (L := S.level) (S.oblInv N k p p')

-- A formula nests in the code of another with one spelling.
#guard_expr (alwaysI s N (alwaysI s N p ∗ p') : S.iProp) =ₛ
  S.alwaysI s N (Code.sep (Code.ofHasCode (L := S.level) (S.alwaysI s N p)) p')
#guard_expr (alwaysI s N (alwaysIAs s N p T ∗ p') : S.iProp) =ₛ
  S.alwaysI s N (Code.sep (Code.ofHasCode (L := S.level) (S.alwaysIAs s N p T)) p')

/-- An always is the always registered with the canonical property of its code. -/
example : (alwaysI s N p : S.iProp) = alwaysIAs s N p (S.canon s p) := S.level.alwaysI_eq s N p

/-- An always registered with a chosen property, allocated from the guarantee of that property,
opened by `iinv`, and its guarantee inferred. -/
example : (p.pred G ⊨ₜ[s][G] T) ⊢ p.pred G -∗ |={⊤}=>m[G] alwaysIAs s N p T :=
  Level.alwaysIAs_alloc s N p

example : (alwaysIAs s N p T : S.iProp) ⊢ |={⊤}=>[G] True := by
  iintro #H
  iinv H with Hp Hclose
  imod Hclose $$ Hp
  imodintro
  ipureintro
  trivial

example : ⊢ alwaysIAs 1 N p T ⊨ₜ[2][G] TrProp.always T := GuarOfAt.guar_of

#guard_expr (P ⊨ₜ[s] T) =ₛ S.guar s P T
#guard_expr (P ⊨ₜ[s][G] T) =ₛ S.guarAt G s P T
#guard_expr iprop(P ∗ (Q ⊨ₜ[s] T)) =ₛ iprop(P ∗ S.guar s Q T)

/-- The premise of temporal adequacy for one main thread (`Sig.plwp_adequacy_temporal_main`). -/
example (σ : State) (Ψ : ThreadId → Val → S.iProp) :
    (threadExpr 0 [] e ⊢ thActive 0 -∗ thKids 0 ∅ -∗ thCarriers 0 ∅ -∗
      Fair.counts (fun _ : S.Idx => some 0) -∗ S.heapPointsTo σ -∗
      |={⊤}=>m ∃ (s : Ordinal.{0}) (P : S.iProp), (P ⊨ₜ[s] T) ∗ P ∗
        (P -∗ |={⊤}=>m LWP e @ 0 {{ lwp.liftTerm 0 Ψ }})) =
    (threadExpr 0 [] e ⊢ thActive 0 -∗ thKids 0 ∅ -∗ thCarriers 0 ∅ -∗
      Fair.counts (fun _ : S.Idx => some 0) -∗ S.heapPointsTo σ -∗
      S.mupd ⊤ ⊤ iprop(∃ (s : Ordinal.{0}) (P : S.iProp),
        S.guar s P T ∗ P ∗ (P -∗ S.mupd ⊤ ⊤ (S.lwp 0 ⊤ e (lwp.liftTerm 0 Ψ))))) := rfl

end Temporal

/-! ## The coercion to a code -/

#guard_expr (↑(l ↦ hl_val(#1)) : S.Code) =ₛ (code(l ↦ hl_val(#1)) : S.Code)
/-- At an unrelated type, Lean's coercion. -/
example (n : Nat) : ((↑n : Int) : Int) = Int.ofNat n := rfl

/-! ## The signature of a form -/

/-- The one signature of the context. -/
example : (|={⊤}=> True : S.iProp) = S.fupd ⊤ ⊤ iprop(True) := rfl
#guard_expr (⊢ |={⊤}=> True) =ₛ (⊢ S.fupd ⊤ ⊤ iprop(True))

end Variable

/-- A closed signature, a reducible alias, is fixed by the type written. -/
example : (⊢@{sig₀.iProp} |={⊤}=> True) = (⊢ sig₀.fupd ⊤ ⊤ iprop(True)) := rfl
example (e : Exp) (Φ : Val → sig₀.iProp) : LWP e @ 0 {{ Φ }} = sig₀.lwp 0 ⊤ e Φ := rfl

-- A closed signature is not one of the context: a form that nothing types is refused.
/--
error: the signature of this form is not determined: write its type, `⊢@{S.iProp} …` or
`(… : S.iProp)`, or a knowledge `G : S.Know`
-/
#guard_msgs (whitespace := lax) in
example : Prop := ⊢ |={⊤}=> True

-- Two signatures in the context.
/--
error: the signature of this form is not determined, and the context has several: [S, S']; write
its type, `⊢@{S.iProp} …` or `(… : S.iProp)`
-/
#guard_msgs (whitespace := lax) in
example (S S' : Sig) (_ : S.Know) (_ : S'.Know) : Prop := ⊢ |={⊤}=> True

/-! ## Refusals -/

section Refusals
variable {S : Sig} {G G' : S.Know} {E : NSet Name} {P Q : S.iProp} {e : Exp} {i : ThreadId}
  {Φ : Val → S.iProp} {p : S.Code}

-- `known[G](…)` is a proposition, never a code.
/--
error: `known[G](…)` is what the knowledge `G` holds, a proposition and not a code; in a code,
write `known(…)`
-/
#guard_msgs (whitespace := lax) in
example : S.Code := known[G](l{{ p }} e @ i ; E l{{ _v, p }})

-- A leaf of a code that is neither a code nor a proposition.
/--
error: a leaf of a code is a code or a proposition of its level, and
  5
has the type
  Nat
-/
#guard_msgs in
example (N : Namespace) : S.iProp := inv N (5 : Nat)

-- There is no call claim.
/--
error: there is no call claim: a claim is a triple, whose precondition pays the first step,
`known(l{{ p }} e @ i ; E l{{ v, q }})`
-/
#guard_msgs (whitespace := lax) in
example : S.iProp := known(LWP e @ i ; E {{ _v, p }})

-- One place for the knowledge of a claim.
/--
error: a claim has no knowledge, which is outside it: `known[G](l{{ p }} e @ i ; E l{{ v, q }})`
-/
#guard_msgs in
example : S.iProp := known(l{{ p }} e @ G ; i ; E l{{ _v, p }})

/--
error: a claim has no knowledge, which is outside it: `known[G](l{{ p }} e @ i ; E l{{ v, q }})`
-/
#guard_msgs in
example : S.iProp := known[G](l{{ p }} e @ G' ; i ; E l{{ _v, p }})

-- The thread of a claim is a binder.
/--
error: the thread of a claim is a binder, an identifier: the claim is for every thread
-/
#guard_msgs in
example : S.iProp := known(l{{ p }} e @ 0 ; E l{{ _v, p }})

-- A triple claim has no `RET`, and a triple has one.
/--
error: a triple claim has no `RET`: `known(l{{ p }} e @ i ; E l{{ v, q }})`
-/
#guard_msgs in
example : S.iProp := known(l{{ p }} e @ i ; E l{{ v, RET v; p }})

/--
error: a triple claim is written in `known(…)` or `known[G](…)`; a triple has `RET`:
`l{{ P }} e @ i ; E l{{ v, RET v; Q }}`
-/
#guard_msgs (whitespace := lax) in
example : Prop := l{{ P }} e @ i ; E l{{ _v, Q }}

-- A triple in a proposition names its knowledge.
/--
error: a triple in a proposition names its knowledge: `l{{ P }} e @ G ; i ; E l{{ v, RET w; Q }}`
-/
#guard_msgs in
example : S.iProp := iprop(l{{ P }} e @ i ; E l{{ v, RET v; Q }})

-- The judgment is partial.
/--
error: Lantana's judgment is partial: its postcondition is `{{ … }}`
-/
#guard_msgs in
example : S.iProp := LWP e @ i ; E [{ Φ }]

end Refusals

end LantanaTest.HeapLang.Sig.Notation

end
