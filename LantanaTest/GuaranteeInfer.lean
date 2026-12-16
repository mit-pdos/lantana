/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LantanaTest.Cameras

/-! Tests for guarantee inference at an explicit rank (`GuarOfAt`, `IntoGuarAt`), where no rank
of a connective or of a temporal formula is computed: ghost and trace-visible existentials (over
`Nat`, over `Fuel : Type 2`, over the propositions of a rank, over a `Prop`), checking mode and the
inferred trace property; the until family; the guarantee at the rank found; worked examples, from a
guarantee proved by hand and inferred to a higher-order specification; at the closed world of
`LantanaTest.Cameras`, the rank side conditions decided by evaluation and a long separating
conjunction under two ghost existentials, as in the commitments of a main thread, checked at the
default bound of instance search; and raising the rank of an instance. -/

namespace LantanaTest.GuaranteeInfer

open Iris Iris.BI Lantana
open NoStepIndex (HasRank Rank)
open Iris.ProgramLogic (Language)
open scoped Lantana.TrProp

section Open

variable {Expr State Event Val : Type} {GF : WorldSig} [Language Expr State Event Val]
  [Crash Expr State Event Val] {Idx : Type} [InvGS GF] [ModelGS Idx GF]
  [TemporalGS Expr State Event GF]
  [StateInterp Expr State Event GF]
  [Fairness.Assumptions Idx Expr State]

/-- An existential over `Fuel : Type 2` whose body depends on the witness is trace-visible. -/
example (N : Namespace) (f : Fuel → Prop) :
    TrProp.inferredAt (Expr := Expr) (State := State) (Rank.succ Rank.zero)
      iprop(∃ a : Fuel, alwaysI (Expr := Expr) (State := State) N (iprop(⌜f a⌝) : IProp GF)) =
      TrProp.exists fun a : Fuel => □ₜ ⌜f a⌝ₜ :=
  rfl

/-- An existential over the propositions of a rank is ghost when the guarantee of its body does
not depend on the witness. -/
example (N : Namespace) (s : GF.I) :
    TrProp.inferredAt (Expr := Expr) (State := State) (Rank.succ s)
      iprop(∃ P : IPropAt GF s, alwaysI (Expr := Expr) (State := State) N P.1) = □ₜ ⌜True⌝ₜ :=
  rfl

/-- An existential over a proposition is ghost. -/
example (s : GF.I) (φ ψ : Prop) :
    TrProp.inferredAt (Expr := Expr) (State := State) s (iprop(∃ _ : φ, ⌜ψ⌝) : IProp GF) =
      ⌜ψ⌝ₜ :=
  rfl

/-- Checking mode: an existential is trace-visible against an existential target over the
same type, ghost otherwise. -/
example (N : Namespace) (f : Nat → Prop) :
    ⊢@{IProp GF} iprop(∃ n : Nat, alwaysI (Expr := Expr) (State := State) N iprop(⌜f n⌝))
      ⊨ₜ[Rank.succ Rank.zero] TrProp.exists fun n : Nat => □ₜ ⌜f n⌝ₜ :=
  IntoGuarAt.into_guar

example (N : Namespace) :
    ⊢@{IProp GF} iprop(∃ n : Nat, alwaysI (Expr := Expr) (State := State) N iprop(⌜n = n⌝))
      ⊨ₜ[Rank.succ Rank.zero] (□ₜ ⌜True⌝ₜ : TrProp (EventCfg Expr State Event)) :=
  IntoGuarAt.into_guar

/-- A big separating conjunction over a list: the guarded family of the elements'
guarantees. -/
example (s : GF.I) (l : List Nat) (f : Nat → Prop) :
    TrProp.inferredAt (Expr := Expr) (State := State) s
      (iprop([∗list] x ∈ l, ⌜f x⌝) : IProp GF) =
      ∀ₜ (k : Nat), ∀ₜ (x : Nat), (⌜l[k]? = some x⌝ₜ →ₜ ⌜f x⌝ₜ) :=
  rfl

/-- The trace property of a guarded state fact: the rank of `Q` plays no part. -/
example (s : GF.I) (φ : Prop) (Q : IProp GF) (ψ : State → ThreadPool Expr → Prop)
    [StateFact Q ψ] :
    TrProp.inferredAt (Expr := Expr) (State := State) s iprop(⌜φ⌝ → Q) =
      (⌜φ⌝ₜ →ₜ TrProp.state ψ) :=
  rfl

/-- A content of any rank packed with its guarantee at a lower rank, under a ghost existential. -/
example (r s : GF.I) [RankLe r s]
    (G : TrProp (EventCfg Expr State Event)) :
    ⊢@{IProp GF} iprop(∃ P : IProp GF, (P ⊨ₜ[r] G) ∗ P) ⊨ₜ[s] G :=
  IntoGuarAt.into_guar

/-- The until family: an until of state facts, a finally, a done until. -/
example (N : Namespace) (k : OblId) (q : Qp) (A B : IProp GF) {r r' s : GF.I} [HasRank A r]
    [HasRank B r'] [RankLe (Rank.succ (max r r')) s] (φ ψ : State → ThreadPool Expr → Prop)
    [StateFact A φ] [StateFact B ψ] :
    TrProp.inferredAt (Expr := Expr) (State := State) s
      (untilI (Expr := Expr) (State := State) N k q A B) = (TrProp.state φ Uₜ TrProp.state ψ) :=
  rfl

example (N : Namespace) (k : OblId) (q : Qp) (B : IProp GF) {r' : GF.I} [HasRank B r']
    (ψ : State → ThreadPool Expr → Prop) [StateFact B ψ] :
    TrProp.inferredAt (Expr := Expr) (State := State) (Rank.succ r')
      (finallyI (Expr := Expr) (State := State) N k q B) = ◇ₜ TrProp.state ψ :=
  rfl

example (k : OblId) (B : IProp GF) {r' : GF.I} [HasRank B r']
    (G₁ : TrProp (EventCfg Expr State Event)) (ψ : State → ThreadPool Expr → Prop)
    [StateFact B ψ] :
    ⊢@{IProp GF} untilIDone (Expr := Expr) (State := State) k B ⊨ₜ[r'] (G₁ Uₜ TrProp.state ψ) :=
  IntoGuarAt.into_guar

/-- A finally checked as an until whose left formula is guaranteed by `True` at `Rank.zero`. -/
example (N : Namespace) (k : OblId) (q : Qp) (B : IProp GF) {r' : GF.I} [HasRank B r']
    (ψ : State → ThreadPool Expr → Prop) [StateFact B ψ] :
    ⊢@{IProp GF} finallyI (Expr := Expr) (State := State) N k q B ⊨ₜ[Rank.succ r']
      (⌜True⌝ₜ Uₜ TrProp.state ψ) :=
  IntoGuarAt.into_guar

/-- An always read as the canonical property of another proposition. -/
example (N : Namespace) (P V : IProp GF) {s r : GF.I} [HasRank P s] [HasRank V r]
    (ψ : State → ThreadPool Expr → Prop) [StateFact V ψ] :
    TrProp.inferredAt (Expr := Expr) (State := State) (Rank.succ s)
      (alwaysIAs (Expr := Expr) (State := State) N P V) = □ₜ TrProp.state ψ :=
  rfl

/-- A done until with its guarantee, inferred as a finally. -/
example (k : OblId) (B : IProp GF) {r' : GF.I} [HasRank B r']
    (G₂ : TrProp (EventCfg Expr State Event)) :
    TrProp.inferredAt (Expr := Expr) (State := State) r'
      (untilIDoneGuar (Expr := Expr) (State := State) r' k B G₂) = ◇ₜ G₂ :=
  rfl

/-! ### The guarantee at the rank found -/

/-- `P ⊨ₜ G` is inferred at the rank found for `P`, here with an instance of a part given at that
rank. -/
example (A B : IProp GF) [HasRank A Rank.zero] [HasRank B Rank.zero]
    (G : TrProp (EventCfg Expr State Event)) [GuarOfAt Rank.zero A G]
    (ψ : State → ThreadPool Expr → Prop) [StateFact B ψ] :
    ⊢ iprop(A ∗ B) ⊨ₜ (G ∧ₜ TrProp.state ψ) :=
  GuarOfAt.guar_of

/-! ### Worked examples -/

section Examples
open Iris.ProofMode Lantana.Model
variable {E : CoPset} {N N₁ N₂ : Namespace} {k : OblId} {s : GF.I}

/-- Ghost quantification over the propositions of a rank, scoping over two temporal operators. -/
theorem example_iprop :
    ⊢@{IProp GF} iprop(∃ Ψ : IPropAt GF s, alwaysI (Expr := Expr) (State := State) N₁ Ψ.1 ∗
      finallyI (Expr := Expr) (State := State) N₂ k 1 Ψ.1) ⊨ₜ (□ₜ ⌜True⌝ₜ ∧ₜ ◇ₜ ⌜True⌝ₜ) := by
  iapply guarAt_exists_ghost
  iintro %Ψ
  iapply guar_sep Rank.le_rfl Rank.le_rfl $$ [] []
  · iapply guarAt_alwaysI_valid (Rank.lt_succ s) guarAt_true
  · iapply (show ⊢ finallyI (Expr := Expr) (State := State) N₂ k 1 Ψ.1 ⊨ₜ ◇ₜ ⌜True⌝ₜ from
      guarAt_finallyI_valid (Rank.lt_succ s) guarAt_true guarAt_true)

/-- An invariant whose content changes over time, each content with a valid guarantee. -/
example (G : TrProp (EventCfg Expr State Event)) :
    ⊢@{IProp GF} alwaysI (Expr := Expr) (State := State) N
      iprop(∃ P : IPropAt GF s, P.1 ∗ ⌜⊢ P.1 ⊨ₜ G⌝) ⊨ₜ □ₜ G :=
  guarAt_alwaysI_valid (Rank.lt_succ s) (guar_packed s G)

/-- The same guarantee as `example_iprop`, inferred. -/
example :
    ⊢@{IProp GF} iprop(∃ Ψ : IPropAt GF s, alwaysI (Expr := Expr) (State := State) N₁ Ψ.1 ∗
      finallyI (Expr := Expr) (State := State) N₂ k 1 Ψ.1) ⊨ₜ (□ₜ ⌜True⌝ₜ ∧ₜ ◇ₜ ⌜True⌝ₜ) :=
  GuarOfAt.guar_of

/-- Trace-visible quantification is inferred when the guarantee of the body depends on the
witness. -/
example (f : Nat → Prop) :
    ⊢@{IProp GF} iprop(∃ n : Nat, alwaysI (Expr := Expr) (State := State) N iprop(⌜f n⌝)) ⊨ₜ
      TrProp.exists fun n : Nat => □ₜ ⌜f n⌝ₜ :=
  GuarOfAt.guar_of

/-- The inferred trace property of `example_iprop`. -/
example : TrProp.inferredAt (Expr := Expr) (State := State) (Event := Event) (Rank.succ s)
      iprop(∃ Ψ : IPropAt GF s, alwaysI (Expr := Expr) (State := State) N₁ Ψ.1 ∗
        finallyI (Expr := Expr) (State := State) N₂ k 1 Ψ.1) =
    (□ₜ ⌜True⌝ₜ ∧ₜ ◇ₜ ⌜True⌝ₜ) :=
  rfl

/-- A done until, allocated with its right formula at hand, exports the until of any left
formula in the form the adequacy takes: a formula of the rank of `Q`, its guarantee, and `Q`
back. The bill of `p` becomes its children. -/
example (p : Parent) (K B : OblIds) (ℓ : Layer)
    (μ : Measure) (Q : IProp GF) {r' : GF.I} [HasRank Q r'] (φ : State → ThreadPool Expr → Prop)
    [StateFact Q φ] (G₁ : TrProp (EventCfg Expr State Event)) :
    (Par.le p ℓ : IProp GF) ⊢ Par.kids p K -∗ Par.bill p B -∗ Q -∗
      |={E}=>m Par.kids p K ∗ Par.bill p K ∗
        ∃ P : IPropAt GF r', (P.1 ⊨ₜ (G₁ Uₜ TrProp.state φ)) ∗ P.1 ∗ (P.1 -∗ Q) := by
  iintro Hl Kp HB HQ
  imod Obl.new E p K B ℓ μ $$ Hl Kp HB with ⟨%k, %hk, Kp, HB, Kk, Oa, -, -⟩
  have hmem : k ∈ K.insert k := Std.ExtTreeSet.mem_insert_self
  have heq : (K.insert k).erase k = K := Std.ExtTreeSet.ext_mem fun a => by
    simp only [Std.ExtTreeSet.mem_erase, Std.ExtTreeSet.mem_insert, ne_eq,
      Std.LawfulEqCmp.compare_eq_iff_eq]
    constructor
    · rintro ⟨hne, h | h⟩
      · exact absurd h hne
      · exact h
    · intro h
      exact ⟨fun hka => by subst hka; exact hk h, .inr h⟩
  have hinit := untilIDone_init (E := E) (Expr := Expr) (State := State) (Q := Q) p
    (K.insert k) hmem
  rw [heq] at hinit
  imod hinit $$ Oa Kp Kk HQ with ⟨U, Kp⟩
  imod Par.bill_resync E p K (B.insert k) $$ Kp HB with ⟨Kp, HB⟩
  imodintro
  iframe Kp HB
  iexists ⟨untilIDone (Expr := Expr) (State := State) k Q, HasRank.fits⟩
  iframe U
  isplitl []
  · iapply (IntoGuarAt.into_guar :
      ⊢ untilIDone (Expr := Expr) (State := State) k Q ⊨ₜ (G₁ Uₜ TrProp.state φ))
  · iintro U
    icases untilIDone_elim $$ U with ⟨HQ, -⟩
    iexact HQ

/-- A strong until, once discharged, is a done until with the same guarantee. -/
example (p : Parent) (K : OblIds)
    (Q : IProp GF) {r r' : GF.I} [HasRank Q r'] (φ : State → ThreadPool Expr → Prop)
    [StateFact Q φ] (P : IProp GF) [HasRank P r] (hN : ↑N ⊆ E) (hk : k ∈ K) :
    untilI (Expr := Expr) (State := State) N k 1 P Q ⊢ Par.kids p K -∗ oblKids k ∅ -∗ Q -∗
      |={E}=>m P ∗ ∃ U : IPropAt GF r',
        (U.1 ⊨ₜ (TrProp.canon (Expr := Expr) (State := State) P Uₜ TrProp.state φ)) ∗ U.1 ∗
        Par.kids p (K.erase k) := by
  iintro HU Kp Kk HQ
  imod untilI_discharge_done hN $$ HU with HU
  icases HU with ⟨HP, HU⟩
  imod HU $$ %p %K %hk Kp Kk HQ %(E \ ↑N) with HU
  imod HU with ⟨U, Kp⟩
  imodintro
  iframe HP
  iexists ⟨untilIDone (Expr := Expr) (State := State) k Q, HasRank.fits⟩
  iframe U Kp
  iapply (IntoGuarAt.into_guar :
    ⊢ untilIDone (Expr := Expr) (State := State) k Q ⊨ₜ
      (TrProp.canon (Expr := Expr) (State := State) P Uₜ TrProp.state φ))

/-- The inferred trace property of a done until is the finally of its right formula. -/
example (Q : IProp GF) {r' : GF.I} [HasRank Q r'] (φ : State → ThreadPool Expr → Prop)
    [StateFact Q φ] :
    TrProp.inferredAt (Expr := Expr) (State := State) r'
      (untilIDone (Expr := Expr) (State := State) k Q) = ◇ₜ TrProp.state φ :=
  rfl

example (Q : IProp GF) {r' : GF.I} [HasRank Q r']
    (φ : State → ThreadPool Expr → Prop) [StateFact Q φ] :
    ⊢@{IProp GF} untilIDone (Expr := Expr) (State := State) k Q ⊨ₜ ◇ₜ TrProp.state φ :=
  IntoGuarAt.into_guar

/-- A higher-order specification quantifies over the content of a rank together with its
guarantee (the guarantee of the content of an `alwaysI` must be valid, not a hypothesis). -/
theorem example_higher_order (G : TrProp (EventCfg Expr State Event)) :
    ⊢@{IProp GF} iprop(∃ P : IPropAt GF s, alwaysI (Expr := Expr) (State := State) N
      iprop(P.1 ∗ ⌜⊢ P.1 ⊨ₜ G⌝)) ⊨ₜ □ₜ G := by
  have hP : ∀ P : IPropAt GF s, ⊢ iprop(P.1 ∗ ⌜⊢ P.1 ⊨ₜ G⌝) ⊨ₜ G := fun P => by
    iapply guar_mono (P := iprop(∃ P' : IPropAt GF s, P'.1 ∗ ⌜⊢ P'.1 ⊨ₜ G⌝)) Rank.le_rfl $$ []
    · imodintro
      iintro ⟨HP, %hG⟩
      iexists P
      iframe HP
      ipureintro
      exact hG
    · iapply guar_packed
  exact (forall_intro fun P => guarAt_alwaysI_valid (Rank.lt_succ s) (hP P)).trans
    (guarAt_exists_ghost _)

/-- A temporal antecedent: the trace reading of "eventually `φ`" strengthens a guarantee, by
weakening. -/
example (P : IProp GF) [HasRank P s] (φ : State → ThreadPool Expr → Prop)
    (G : TrProp (EventCfg Expr State Event)) :
    (P ⊨ₜ G) ⊢ P ⊨ₜ (◇ₜ TrProp.state φ →ₜ (◇ₜ TrProp.state φ ∧ₜ G)) :=
  guarAt_weaken fun _ hG hA => ⟨hA, hG⟩

/-- An implication exported on traces: the canonical property of a case split implies it
(compare `guarAt_imp`). The guarantees of `P` and `Q` hold at every rank above their own. -/
example (φ : Prop) (P Q : IProp GF) {r r' : GF.I} [HasRank P r] [HasRank Q r']
    (G H : TrProp (EventCfg Expr State Event)) [∀ s, [RankLe r s] → GuarOfAt s P G]
    [∀ s, [RankLe r' s] → GuarOfAt s Q H] :
    TrProp.canon (Expr := Expr) (State := State) iprop((⌜φ⌝ ∗ P) ∨ (⌜¬φ⌝ ∗ Q)) ⊆
      (⌜φ⌝ₜ →ₜ G) :=
  TrProp.subset_trans (TrProp.canon_le GuarOfAt.guar_of) fun _ h hφ => by
    rcases h with ⟨-, hG⟩ | ⟨hnφ, -⟩
    · exact hG
    · exact absurd hφ hnφ

end Examples

end Open

/-! ## At a closed world -/

section Closed
open Cameras

variable {Idx Expr State Event Val : Type} [Language Expr State Event Val]
  [Crash Expr State Event Val] [ModelGS Idx (modelSig Idx Expr State Event)]
  [TemporalGS Expr State Event (modelSig Idx Expr State Event)]
  [StateInterp Expr State Event (modelSig Idx Expr State Event)]
  [Fairness.Assumptions Idx Expr State]

local notation "W" => modelSig Idx Expr State Event

variable {N N' : Namespace} {k : OblId} {q : Qp} {A A' B R : IProp (modelSig Idx Expr State Event)}
  {φ φ' ψ : State → ThreadPool Expr → Prop} {G G₁ G₂ : TrProp (EventCfg Expr State Event)}

/-- Comparisons of closed ranks, by evaluation (`RankLe.offset`). -/
example : RankLe (Rank.succ (max (2 : (W).I) 1)) (max 3 (Rank.succ 0)) := inferInstance

example : RankLe (Rank.zero : (W).I) (max 0 0) ∧ RankLe (1 + 1 : (W).I) 2 :=
  ⟨inferInstance, inferInstance⟩

example : True := by
  fail_if_success have : RankLe (3 : (W).I) (Rank.succ 1) := inferInstance
  trivial

/-- The parts are checked at the rank of the whole, with no rank of their own. -/
example [StateFact A φ] [IntoGuarAt 1 B G] :
    ⊢@{IProp W} iprop(A ∗ B) ⊨ₜ[1] (TrProp.state φ ∧ₜ G) :=
  IntoGuarAt.into_guar

/-- A disjunction. -/
example [StateFact A φ] [IntoGuarAt 1 B G] :
    ⊢@{IProp W} iprop(A ∨ B) ⊨ₜ[1] (TrProp.state φ ∨ₜ G) :=
  IntoGuarAt.into_guar

/-- Under an existential, a conjunction of a family. -/
example {X : Type} {C : X → IProp W} {H : X → TrProp (EventCfg Expr State Event)}
    [∀ x, IntoGuarAt 2 (C x) (H x)] [StateFact A φ] :
    ⊢@{IProp W} iprop(∃ x, A ∗ C x) ⊨ₜ[2] (TrProp.exists fun x => TrProp.state φ ∧ₜ H x) :=
  IntoGuarAt.into_guar

/-- Nested. -/
example [IntoGuarAt 3 R G₁] [StateFact A φ] [StateFact A' φ'] :
    ⊢@{IProp W} iprop((A ∨ A') ∗ R) ⊨ₜ[3] ((TrProp.state φ ∨ₜ TrProp.state φ') ∧ₜ G₁) :=
  IntoGuarAt.into_guar

/-- The shape of a flag, by inference: the until at `Rank.succ 0`, the always above it. -/
example [HasRank A 0] [StateFact A φ] [HasRank B 0] [StateFact B ψ] :
    ⊢ alwaysI (Expr := Expr) (State := State) N
        iprop(untilI (Expr := Expr) (State := State) N' k q A B ∨ (Obl.discharged k ∗ B)) ⊨ₜ[2]
      □ₜ ((TrProp.state φ Uₜ TrProp.state ψ) ∨ₜ (⌜True⌝ₜ ∧ₜ TrProp.state ψ)) :=
  GuarOfAt.guar_of

/-- An until of contents at the ranks `1` and `2` beside a state fact of rank `3`, under an
always. -/
example [HasRank A 1] [StateFact A φ] [HasRank B 2] [StateFact B ψ] [HasRank A' 3]
    [StateFact A' φ'] :
    ⊢ alwaysI (Expr := Expr) (State := State) N
        iprop(untilI (Expr := Expr) (State := State) N' k q A B ∗ A') ⊨ₜ[4]
      □ₜ ((TrProp.state φ Uₜ TrProp.state ψ) ∧ₜ TrProp.state φ') :=
  GuarOfAt.guar_of

/-- A goal rank given by hand, above the rank found. -/
example [HasRank A 0] [StateFact A φ] [HasRank A' 1] [StateFact A' φ'] :
    ⊢ @guar Expr State Event Val W Idx _ _ _ _ _ _ _ iprop(A ∗ A') 3
      (HasRank.mono (P := iprop(A ∗ A')) RankLe.le) (TrProp.state φ ∧ₜ TrProp.state φ') :=
  IntoGuarAt.into_guar

/-- A finally of a content at rank `2`, checked as an until of any left formula of `True`. -/
example [HasRank B 2] [StateFact B ψ] :
    ⊢@{IProp W} finallyI (Expr := Expr) (State := State) N k q B ⊨ₜ[3]
      (⌜True⌝ₜ Uₜ TrProp.state ψ) :=
  IntoGuarAt.into_guar

/-- The commitments of a main thread: two finallies and six opaque resources under two ghost
existentials, checked against two finallies and `True`. -/
example (C : OblId → OblId → IProp W) (fin : IProp W) [HasRank fin 1]
    (ρ : TrProp (EventCfg Expr State Event)) [IntoGuarAt 1 fin ρ] [HasRank A 0] [StateFact A φ] :
    ⊢@{IProp W} iprop(∃ kr kc : OblId, finallyI (Expr := Expr) (State := State) N kr 1 A ∗
        finallyI (Expr := Expr) (State := State) N' kc 1 fin ∗
        (C kr kc ∗ C kc kr ∗ C kr kr ∗ C kc kc ∗ ⌜kr ≠ kc⌝ ∗ C kr kc))
      ⊨ₜ[3] (◇ₜ TrProp.state φ ∧ₜ ◇ₜ ρ ∧ₜ ⌜True⌝ₜ) :=
  IntoGuarAt.into_guar

end Closed

end LantanaTest.GuaranteeInfer

/-! ## Raising the rank of an instance (`GuarOfAt.mono_rank`, `IntoGuarAt.mono_rank`) -/

namespace LantanaTest.GuaranteeInfer

open Iris Iris.BI Lantana
open NoStepIndex (HasRank Rank)
open Iris.ProgramLogic (Language)
open scoped Lantana.TrProp

section MonoRank
open Cameras

variable {Idx Expr State Event Val : Type} [Language Expr State Event Val]
  [Crash Expr State Event Val] [ModelGS Idx (modelSig Idx Expr State Event)]
  [TemporalGS Expr State Event (modelSig Idx Expr State Event)]
  [StateInterp Expr State Event (modelSig Idx Expr State Event)]
  [Fairness.Assumptions Idx Expr State]

local notation "W" => modelSig Idx Expr State Event

variable {N : Namespace} {A B : IProp (modelSig Idx Expr State Event)}
  {φ : State → ThreadPool Expr → Prop} {G : TrProp (EventCfg Expr State Event)}

/-- The instance of a definition at its own rank, found by inference, holds at a rank above. -/
example [HasRank A 0] [StateFact A φ] :
    GuarOfAt (Expr := Expr) (State := State) 3 (alwaysI (Expr := Expr) (State := State) N A)
      (□ₜ TrProp.state φ) :=
  GuarOfAt.mono_rank (r := 1) inferInstance

/-- A guarantee given at the rank `1`, raised to the rank `3` of the whole. -/
example [StateFact A φ] (h : IntoGuarAt 1 B G) :
    ⊢@{IProp W} iprop(A ∗ B) ⊨ₜ[3] (TrProp.state φ ∧ₜ G) :=
  have := h.mono_rank (s := 3)
  IntoGuarAt.into_guar

end MonoRank

end LantanaTest.GuaranteeInfer
