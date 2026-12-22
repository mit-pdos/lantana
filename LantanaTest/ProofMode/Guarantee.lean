/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ProofMode.Guarantee
public import Lantana.ProofMode.CodeBinders
public import Lantana.Lib.Token
public import Lantana.Prelude.Ordinal

/-! # Tests of the inference of guarantees

`GuarOfAt` and `IntoGuarAt` under any bound at any decoder, over any language. At the general layer:
ghost and trace-visible existentials, checking mode and the inferred trace property, a big
separating conjunction, a guarded state fact, a state predicate with an argument that plays no role
(accepted by inference, refused by a check), the tokens over labels at a level above theirs (the
comparison of levels by instance search, and its refusal pinned), an until over a label given as a
local instance, a done until, the parts of a whole checked at its level, a target that leaves out
parts, and raising the level of an instance. At a level given as a variable, with handles and the
standard connectives: an always over a code with a binder, an always over a stored code, a finally
beside a stored code, an existential over codes, checking against canonical properties, a done until
of a stored code, the flag by inference, a stable flag, a part that no instance reads (and the
report of a failing `guar_check`), a client's code in a finally (inferred, and checked against
`⌜True⌝ₜ`), the commitments of a main thread, with two obligations bound around a finally that
names one, and the words of a signature as reducible abbreviations. See
`Lantana/ProofMode/Guarantee.lean`. -/

@[expose] public noncomputable section

namespace LantanaTest.ProofMode.Guarantee

open Iris Iris.BI Iris.ProofMode NoStepIndex Lantana
open Iris.ProgramLogic (Language)
open Lantana.Model
open Ordinals (Ordinal)
open scoped Lantana.TrProp

/-! ## The general layer -/

section General

variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)]
  {U : Type 3 → Type 3} [InvIn GF U] {Idx : Type} [ModelIn Idx B] {Expr State Event Val : Type}
  [TraceIn Expr State Event B] [LProgramG B GF Expr State Event Val]
  [Language Expr State Event Val] [Crash Expr State Event Val]
  [Fairness.Assumptions Idx Expr State]
  {β : Bound Ordinal.{2}} {d : Label Ordinal.{2} B GF U → iProp B GF} {s : Ordinal.{0}}
  (N N' : Namespace)

/-! ### Levels -/

/-- The numeral zero is below a level that is a variable. -/
example : RankLe (0 : Ordinal.{0}) s := inferInstance

/-- So a formula at the level zero is read below any successor level. -/
example : RankLe (Rank.succ (0 : Ordinal.{0})) (Rank.succ s) := inferInstance

/-! ### Existentials and checking -/

/-- An existential over the fuel whose body's guarantee depends on the witness is
trace-visible. -/
example (c : Label Ordinal.{2} B GF U) (f : Fuel → Prop) :
    TrProp.inferredAt β d (Rank.succ s) iprop(∃ a : Fuel, alwaysIGuarAt s N c ⌜f a⌝ₜ) =
      TrProp.exists fun a : Fuel => □ₜ ⌜f a⌝ₜ :=
  rfl

/-- An existential over the labels is ghost when the guarantee of its body does not depend on
the witness. -/
example (G : TrProp (EventCfg Expr State Event)) :
    TrProp.inferredAt β d (Rank.succ s)
      iprop(∃ c : Label Ordinal.{2} B GF U, alwaysIGuarAt s N c G) = □ₜ G :=
  rfl

/-- An existential over a proposition is ghost. -/
example (φ ψ : Prop) :
    TrProp.inferredAt β d s (iprop(∃ _ : φ, ⌜ψ⌝) : iProp B GF) = ⌜ψ⌝ₜ :=
  rfl

/-- Checking mode: an existential is trace-visible against an existential target over the
same type, ghost otherwise. -/
example (c : Nat → Label Ordinal.{2} B GF U) (f : Nat → Prop) :
    ⊢ guarAt β d (Rank.succ s) iprop(∃ n : Nat, alwaysIGuarAt s N (c n) ⌜f n⌝ₜ)
      (TrProp.exists fun n : Nat => □ₜ ⌜f n⌝ₜ) :=
  IntoGuarAt.into_guar

example (c : Nat → Label Ordinal.{2} B GF U) (G : TrProp (EventCfg Expr State Event)) :
    ⊢ guarAt β d (Rank.succ s) iprop(∃ n : Nat, alwaysIGuarAt s N (c n) G) (□ₜ G) :=
  IntoGuarAt.into_guar

/-- A big separating conjunction over a list: the guarded family of the elements'
guarantees. -/
example (l : List Nat) (f : Nat → Prop) :
    TrProp.inferredAt β d s (iprop([∗list] x ∈ l, ⌜f x⌝) : iProp B GF) =
      ∀ₜ (k : Nat), ∀ₜ (x : Nat), (⌜l[k]? = some x⌝ₜ →ₜ ⌜f x⌝ₜ) :=
  rfl

/-- The trace property of a guarded state fact. -/
example (φ : Prop) (Q : iProp B GF) (ψ : State → ThreadPool Expr → Prop) [StateFact Q ψ] :
    TrProp.inferredAt β d s iprop(⌜φ⌝ → Q) = (⌜φ⌝ₜ →ₜ TrProp.state ψ) :=
  rfl

/-- An implication exported on traces: the canonical property of a case split implies it. -/
example (φ : Prop) (P Q : iProp B GF) (G H : TrProp (EventCfg Expr State Event))
    [GuarOfAt β d s P G] [GuarOfAt β d s Q H] :
    TrProp.canonAt β d s iprop((⌜φ⌝ ∗ P) ∨ (⌜¬φ⌝ ∗ Q)) ⊆ (⌜φ⌝ₜ →ₜ G) :=
  fun τ h hφ => by
    rcases TrProp.canonAt_le GuarOfAt.guar_of τ h with ⟨-, hG⟩ | ⟨hnφ, -⟩
    · exact hG
    · exact absurd hφ hnφ

/-! ### A predicate with an argument that plays no role

Behind a definition that instance search does not unfold, as the fraction of a points-to would be
if its state predicate (`PointsToSat`) were not reducible. -/

/-- `φ`, with an argument `q` that plays no role. -/
def Dropped (φ : State → ThreadPool Expr → Prop) (_q : Qp) : State → ThreadPool Expr → Prop :=
  φ

/-- An inferred property is compared with the stated one by unfolding definitions, so a state
fact at one value of the argument guarantees a stated property at another. -/
example (A : iProp B GF) (φ : State → ThreadPool Expr → Prop) (q : Qp)
    [StateFact A (Dropped φ q)] :
    ⊢ guarAt β d s A (TrProp.state (Dropped φ 1)) :=
  GuarOfAt.guar_of

-- A check compares the parts without unfolding definitions: refused.
/--
error: failed to synthesize instance of type class
  IntoGuarAt β d s A (TrProp.state (Dropped φ 1))

Hint: Type class instance resolution failures can be inspected with the
`set_option trace.Meta.synthInstance true` command.
-/
#guard_msgs (whitespace := lax) in
example (A : iProp B GF) (φ : State → ThreadPool Expr → Prop) (q : Qp)
    [StateFact A (Dropped φ q)] :
    ⊢ guarAt β d s A (TrProp.state (Dropped φ 1)) :=
  IntoGuarAt.into_guar

/-! ### The tokens over labels -/

/-- An always registered at the level `1`, read at `2`: the levels are compared as numerals. -/
example (c : Label Ordinal.{2} B GF U) (G : TrProp (EventCfg Expr State Event)) :
    ⊢ guarAt β d 2 (alwaysIGuarAt 1 N c G) (□ₜ G) :=
  GuarOfAt.guar_of

/-- Two successors above, and a comparison given by hand. -/
example (c : Label Ordinal.{2} B GF U) (G : TrProp (EventCfg Expr State Event)) :
    ⊢ guarAt β d (Rank.succ (Rank.succ s)) (alwaysIGuarAt s N c G) (□ₜ G) :=
  IntoGuarAt.into_guar

example {t : Ordinal.{0}} [RankLe (Rank.succ s) t] (c : Label Ordinal.{2} B GF U)
    (G : TrProp (EventCfg Expr State Event)) :
    ⊢ guarAt β d t (alwaysIGuarAt s N c G) (□ₜ G) :=
  GuarOfAt.guar_of

/-- At its own level, an always guarantees nothing that inference sees. -/
example (c : Label Ordinal.{2} B GF U) (G : TrProp (EventCfg Expr State Event)) :
    TrProp.inferredAt β d s (alwaysIGuarAt s N c G) = ⌜True⌝ₜ :=
  rfl

-- The level `3` is not below `Rank.succ 1`: refused.
/--
error: failed to synthesize instance of type class
  RankLe 3 (Rank.succ 1)

Hint: Type class instance resolution failures can be inspected with the
`set_option trace.Meta.synthInstance true` command.
-/
#guard_msgs (whitespace := lax) in
example : RankLe (3 : Ordinal.{0}) (Rank.succ 1) := inferInstance

/-- Comparisons of closed levels. -/
example : RankLe (Rank.succ (Rank.succ (2 : Ordinal.{0}))) 4 := inferInstance

example : RankLe (Rank.zero : Ordinal.{0}) (max 0 0) ∧ RankLe (max 1 2 : Ordinal.{0}) 2 :=
  ⟨inferInstance, inferInstance⟩

/-- An until over a label is not inferred: its guarantee needs the equation of the decoder at
its label. Given as a local instance, inference uses it. -/
example (k : OblId) (q : Qp) (P : iProp B GF) (c : Label Ordinal.{2} B GF U) [RankIn c.1 β]
    (G₁ G₂ : TrProp (EventCfg Expr State Event))
    (hc : d c = Obl.content k P (untilDischarged s k G₂)) (A : iProp B GF)
    (φ : State → ThreadPool Expr → Prop) [StateFact A φ] :
    ⊢ guarAt β d (Rank.succ s) iprop(untilIGuar s N k q c G₁ G₂ ∗ A)
      ((G₁ Uₜ G₂) ∧ₜ TrProp.state φ) :=
  have : GuarOfAt β d (Rank.succ s) (untilIGuar s N k q c G₁ G₂) (G₁ Uₜ G₂) :=
    ⟨guarAt_untilIGuar hc (Ordinal.lt_succ s)⟩
  GuarOfAt.guar_of

/-- A done until is inferred as the finally of what its right formula guarantees, and checked
against an until of any left property and against a finally. -/
example (k : OblId) (Q : iProp B GF) (ψ : State → ThreadPool Expr → Prop) [StateFact Q ψ] :
    TrProp.inferredAt β d s (untilIDone k Q) = ◇ₜ TrProp.state ψ :=
  rfl

example (k : OblId) (Q : iProp B GF) (ψ : State → ThreadPool Expr → Prop) [StateFact Q ψ]
    (G₁ : TrProp (EventCfg Expr State Event)) :
    ⊢ guarAt β d s (untilIDone k Q) (G₁ Uₜ TrProp.state ψ) :=
  IntoGuarAt.into_guar

example (k : OblId) (Q : iProp B GF) (ψ : State → ThreadPool Expr → Prop) [StateFact Q ψ] :
    ⊢ guarAt β d s (untilIDone k Q) (◇ₜ TrProp.state ψ) :=
  IntoGuarAt.into_guar

/-! ### The parts at the level of the whole -/

section Parts
variable {A A' R : iProp B GF} {φ φ' : State → ThreadPool Expr → Prop}
  {G G₁ : TrProp (EventCfg Expr State Event)}

/-- The parts are checked at the level of the whole. -/
example [StateFact A φ] [IntoGuarAt β d 1 R G] :
    ⊢ guarAt β d 1 iprop(A ∗ R) (TrProp.state φ ∧ₜ G) :=
  IntoGuarAt.into_guar

/-- A disjunction. -/
example [StateFact A φ] [IntoGuarAt β d 1 R G] :
    ⊢ guarAt β d 1 iprop(A ∨ R) (TrProp.state φ ∨ₜ G) :=
  IntoGuarAt.into_guar

/-- Under an existential, a conjunction of a family. -/
example {X : Type} {C : X → iProp B GF} {H : X → TrProp (EventCfg Expr State Event)}
    [∀ x, IntoGuarAt β d 2 (C x) (H x)] [StateFact A φ] :
    ⊢ guarAt β d 2 iprop(∃ x, A ∗ C x) (TrProp.exists fun x => TrProp.state φ ∧ₜ H x) :=
  IntoGuarAt.into_guar

/-- Nested. -/
example [IntoGuarAt β d 3 R G₁] [StateFact A φ] [StateFact A' φ'] :
    ⊢ guarAt β d 3 iprop((A ∨ A') ∗ R) ((TrProp.state φ ∨ₜ TrProp.state φ') ∧ₜ G₁) :=
  IntoGuarAt.into_guar

/-- A target that leaves out parts of the resource, as the property of a handle leaves out its
ghost state: the parts it leaves out are dropped. -/
example (ψ : Prop) [IntoGuarAt β d 1 R G] :
    ⊢ guarAt β d 1 iprop(⌜ψ⌝ ∗ A ∗ R ∗ A') (⌜ψ⌝ₜ ∧ₜ G) :=
  IntoGuarAt.into_guar

/-- An instance given at the level `1`, raised to the level `3` of the whole. -/
example [StateFact A φ] (h : IntoGuarAt β d 1 R G) :
    ⊢ guarAt β d 3 iprop(A ∗ R) (TrProp.state φ ∧ₜ G) :=
  have := h.mono_level (t := 3)
  IntoGuarAt.into_guar

/-- The instance of a token at a level, raised. -/
example (c : Label Ordinal.{2} B GF U) :
    GuarOfAt β d 3 (alwaysIGuarAt 1 N c G) (□ₜ G) :=
  GuarOfAt.mono_level (s := 2) inferInstance

end Parts

end General

/-! ## At a level -/

section AtLevel
open NoStepIndex.Formula

variable {S A : Signature.{3}} {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3}
  [∀ X, UCMRA (GF X)] [InvIn GF (Form S A)] {r : Ordinal.{2}} {L : Level S A B GF r}
  [Connectives L (Ty.El (Ops := TyOps.none.{2}))] [Component (GenMap TokenR) B]
  {Idx : Type} [ModelIn Idx B] {Expr State Event Val : Type} [TraceIn Expr State Event B]
  [LProgramG B GF Expr State Event Val] [Language Expr State Event Val]
  [Crash Expr State Event Val] [Fairness.Assumptions Idx Expr State]
  {s : Ordinal.{0}} (N N' : Namespace) (G : L.Know)

/-! ### Formulas over codes -/

section Codes
variable (γ : GName) (k : OblId) (p b c : Code L)

/-- A token and a number under a binder. -/
abbrev cell : Code L := code(∃ n : Nat, ⌜n = 0⌝ ∗ token γ)

/-- An always over a code with a binder: the meaning of the code, read at every knowledge. -/
example :
    TrProp.inferredAt L.bound (L.dec G) (Rank.succ s) (L.alwaysI s N (cell γ)) =
      □ₜ TrProp.exists fun n : Nat => ⌜n = 0⌝ₜ ∧ₜ ⌜True⌝ₜ :=
  rfl

/-- An always over a stored code: its canonical property. -/
example : TrProp.inferredAt L.bound (L.dec G) (Rank.succ s) (L.alwaysI s N p) = □ₜ L.canon s p :=
  rfl

/-- A finally beside the meaning of a stored code. -/
example :
    TrProp.inferredAt L.bound (L.dec G) (Rank.succ s) iprop(L.finallyI s N k 1 b ∗ c.pred G) =
      (◇ₜ L.canon s b ∧ₜ L.canon (Rank.succ s) c) :=
  rfl

/-- An existential over codes, scoping over two formulas: trace-visible. -/
example :
    TrProp.inferredAt L.bound (L.dec G) (Rank.succ s)
      iprop(∃ q : Code L, L.alwaysI s N q ∗ L.finallyI s N' k 1 q) =
      TrProp.exists fun q : Code L => □ₜ L.canon s q ∧ₜ ◇ₜ L.canon s q :=
  rfl

/-- Checking against canonical properties: an always against the always of the canonical
property of its code, and a done until of the meaning of a code against an until of the
canonical property of the code at a lower level. -/
example : ⊢ L.guarAt G (Rank.succ s) (L.alwaysI s N (cell γ)) (□ₜ L.canon s (cell γ)) :=
  IntoGuarAt.into_guar

example {Q : L.PredK} [p.Means Q] (T₁ : TrProp (EventCfg Expr State Event)) :
    ⊢ L.guarAt G (Rank.succ s) (untilIDone k (Q G)) (T₁ Uₜ L.canon s p) :=
  IntoGuarAt.into_guar

/-- The inferred guarantee of a done until of the meaning of a stored code: the finally of its
canonical property. -/
example :
    TrProp.inferredAt L.bound (L.dec G) s (untilIDone k (p.pred G)) = ◇ₜ L.canon s p :=
  rfl

end Codes

/-! ### The flag

An always of an until of `PA` and `PB`, or the discharge with `PB`, where `PA` and `PB`
determine state predicates. -/

section Flag
variable [FragmentIn handles.{3} S] [Handles L] {φ ψ : State → ThreadPool Expr → Prop}
  (PA PB : iProp B GF) [HasRank PA Rank.zero] [HasRank PB Rank.zero] [StateFact PA φ]
  [StateFact PB ψ] (k : OblId) (q : Qp)

/-- The content of the flag. -/
abbrev flag : Code L := code(L.untilI s N' k q PA PB ∨ Obl.discharged k ∗ PB)

/-- The flag's guarantee by inference, at the levels `0`, `1`, `2`. -/
example :
    ⊢ L.guarAt G 2 (L.alwaysI 1 N (flag (L := L) (s := 0) N' PA PB k q))
      (□ₜ ((TrProp.state φ Uₜ TrProp.state ψ) ∨ₜ (⌜True⌝ₜ ∧ₜ TrProp.state ψ))) :=
  GuarOfAt.guar_of

/-- The same at successors of a level, checked. -/
example :
    ⊢ L.guarAt G (Rank.succ (Rank.succ s))
      (L.alwaysI (Rank.succ s) N (flag (L := L) (s := s) N' PA PB k q))
      (□ₜ ((TrProp.state φ Uₜ TrProp.state ψ) ∨ₜ (⌜True⌝ₜ ∧ₜ TrProp.state ψ))) :=
  IntoGuarAt.into_guar

/-- An until beside a state fact, under an always: the until at the level `1`, the always at
`2`, read at `3`. -/
example (PA' : iProp B GF) [HasRank PA' Rank.zero] {φ' : State → ThreadPool Expr → Prop}
    [StateFact PA' φ'] :
    ⊢ L.guarAt G 3 (L.alwaysI 2 N code(L.untilI 1 N' k q PA PB ∗ PA'))
      (□ₜ ((TrProp.state φ Uₜ TrProp.state ψ) ∧ₜ TrProp.state φ')) :=
  GuarOfAt.guar_of

/-- The commitments of a main thread: two finallies and six opaque resources under two ghost
existentials, checked against two finallies and `True`. -/
example (C : OblId → OblId → iProp B GF) (F : iProp B GF) [HasRank F Rank.zero]
    (ρ : TrProp (EventCfg Expr State Event)) [∀ G', IntoGuarAt L.bound (L.dec G') s F ρ] :
    ⊢ L.guarAt G (Rank.succ s) iprop(∃ kr kc : OblId, L.finallyI s N kr 1 PA ∗
        L.finallyI s N' kc 1 F ∗
        (C kr kc ∗ C kc kr ∗ C kr kr ∗ C kc kc ∗ ⌜kr ≠ kc⌝ ∗ C kr kc))
      (◇ₜ TrProp.state φ ∧ₜ ◇ₜ ρ ∧ₜ ⌜True⌝ₜ) :=
  IntoGuarAt.into_guar

/-- The content of a stable flag: an until whose right code is an always, or the discharge with
the same always. -/
abbrev stable : Code L :=
  code(L.untilI 1 N' k q PA (L.alwaysI 0 N PB) ∨ Obl.discharged k ∗ L.alwaysI 0 N PB)

/-- Each formula reads its content once, so the answer for the stable flag stays below
`synthInstance.maxSize` and its inferred property keeps the always of the second disjunct. -/
example :
    TrProp.inferredAt L.bound (L.dec G) 3 (L.alwaysI 2 N (stable N N' PA PB k q)) =
      □ₜ ((TrProp.state φ Uₜ □ₜ TrProp.state ψ) ∨ₜ (⌜True⌝ₜ ∧ₜ □ₜ TrProp.state ψ)) :=
  rfl

/-- A part that no instance reads is named in the inferred property: a resource whose state
fact is not in scope (its instance not imported, say) is inferred as `TrProp.unread` of it. -/
example (PC : iProp B GF) [HasRank PC Rank.zero] : True := by
  have h := (inferInstance : GuarOfAt L.bound (L.dec G) 1 (L.finallyI 0 N k 1 PC) _)
  guard_hyp h :ₛ GuarOfAt L.bound (L.dec G) 1 (L.finallyI 0 N k 1 PC) (◇ₜ TrProp.unread PC)
  trivial

/-- `guar_check` proves what a check proves. -/
example :
    ⊢ L.guarAt G 1 iprop(L.finallyI 0 N k 1 PA ∗ PA) (◇ₜ TrProp.state φ ∧ₜ TrProp.state φ) := by
  guar_check

-- A failing check by `guar_check` reports the property inferred for the resource, where the part
-- that no instance reads shows.
/--
error: the check fails: the resource guarantees
  ◇ₜ TrProp.unread PC ∧ₜ TrProp.state φ
not the stated property
  ◇ₜ TrProp.state φ ∧ₜ TrProp.state φ
-/
#guard_msgs (whitespace := lax) in
example (PC : iProp B GF) [HasRank PC Rank.zero] :
    ⊢ L.guarAt G 1 iprop(L.finallyI 0 N k 1 PC ∗ PA) (◇ₜ TrProp.state φ ∧ₜ TrProp.state φ) := by
  guar_check

/-- A finally over a state fact and a client's code `R`: inferred, `R` guarantees its canonical
property. -/
example (R : Code L) :
    TrProp.inferredAt L.bound (L.dec G) 1 (L.finallyI 0 N k 1 code(PA ∗ R)) =
      ◇ₜ (TrProp.state φ ∧ₜ L.canon 0 R) :=
  rfl

/-- A library that holds its client's code states `⌜True⌝ₜ` for it, which a check accepts
without reading the code. -/
example (R : Code L) :
    ⊢ L.guarAt G 1 (L.finallyI 0 N k 1 code(PA ∗ R)) (◇ₜ (TrProp.state φ ∧ₜ ⌜True⌝ₜ)) :=
  IntoGuarAt.into_guar

/-- A content with formulas nested in it: a state fact, an always and a finally on `kf`. -/
abbrev nested (kf : OblId) : Code L :=
  code(PA ∗ L.alwaysI 0 N PB ∗ L.finallyI 0 N' kf 1 PB)

/-- Two obligations bound around a finally whose content names the second: the resource of a
main thread that discharges `kq` and then `kf`. Each formula reads its content once, so the
answer stays below `synthInstance.maxSize` under the binders of the obligations and of the
knowledge, at the default heartbeats. -/
example :
    ⊢ L.guarAt G 2 iprop(∃ kq kf : OblId, L.finallyI 1 N kq 1 (nested N N' PA PB kf) ∗
        L.finallyI 0 N' kf 1 PB ∗ PA ∗ ⌜kq ≠ kf⌝)
      (◇ₜ (TrProp.state φ ∧ₜ □ₜ TrProp.state ψ ∧ₜ ◇ₜ TrProp.state ψ) ∧ₜ ◇ₜ TrProp.state ψ ∧ₜ
        TrProp.state φ ∧ₜ ⌜True⌝ₜ) :=
  IntoGuarAt.into_guar

/-- The same resource, inferred. -/
example :
    TrProp.inferredAt L.bound (L.dec G) 2 iprop(∃ kq kf : OblId,
        L.finallyI 1 N kq 1 (nested N N' PA PB kf) ∗ L.finallyI 0 N' kf 1 PB ∗ PA ∗ ⌜kq ≠ kf⌝) =
      ∃ₜ kq kf : OblId, (◇ₜ (TrProp.state φ ∧ₜ □ₜ TrProp.state ψ ∧ₜ ◇ₜ TrProp.state ψ) ∧ₜ
        ◇ₜ TrProp.state ψ ∧ₜ TrProp.state φ ∧ₜ ⌜kq ≠ kf⌝ₜ) :=
  rfl

end Flag

/-! ### The words of a signature

A signature's words are reducible abbreviations of the level's, so that inference goes through
them as it stands. -/

section Words

/-- A stand-in for a signature: a structure that holds a level. -/
structure MiniSig (S A : Signature.{3}) (B : Type 2) [UCMRA B] (GF : Type 3 → Type 3)
    [∀ X, UCMRA (GF X)] (r : Ordinal.{2}) where
  /-- The level. -/
  level : Level S A B GF r

variable (M : MiniSig S A B GF r)

/-- The guarantee of the signature at a knowledge. -/
abbrev MiniSig.guarAt (G : M.level.Know) (s : Ordinal.{0}) (P : iProp B GF)
    (T : TrProp (EventCfg Expr State Event)) : iProp B GF :=
  M.level.guarAt G s P T

/-- The always of the signature. -/
abbrev MiniSig.alwaysI (s : Ordinal.{0}) (N : Namespace) (p : Code M.level) : iProp B GF :=
  M.level.alwaysI s N p

/-- The canonical property of the signature. -/
abbrev MiniSig.canon (s : Ordinal.{0}) (p : Code M.level) : TrProp (EventCfg Expr State Event) :=
  M.level.canon s p

/-- Inference through the words. -/
example (G : M.level.Know) (p : Code M.level) :
    ⊢ M.guarAt G (Rank.succ s) (M.alwaysI s N p) (□ₜ M.canon s p) :=
  GuarOfAt.guar_of

end Words

end AtLevel

end LantanaTest.ProofMode.Guarantee

end
