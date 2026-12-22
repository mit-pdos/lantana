/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Sig.Standard
public import Lantana.Lib.Token
public import Lantana.Lib.GhostVar
public import Lantana.Lib.MonoList
public import Lantana.Prelude.NatMap
public import NoStepIndex.ProofMode.Invariants

/-! # Tests of the signature of a HeapLang user

At a variable signature: every membership of the core is found (the cells of the model and of
the trace layer, the heap, the thread map, the invariants, the saved propositions), a user's
memberships are lifted to the whole, and the propositions, the level and the theory have what
the rules ask (affinity, handles, connectives, the live calls against no call specification,
the stored updates, fitting). The words unfold by `rfl` to the level's, and a rule of the
theory applies to them as they are. At `heapSig`, at a signature with two algebras and a ghost
constructor of the user's, and at one with resources over layers and over fuel: the same,
closed, and invariants opened with `iinv`. The weakest precondition at a knowledge that fits
fits at the rank of the bound. See `Lantana/HeapLang/Sig/Basic.lean`. -/

@[expose] public noncomputable section

namespace LantanaTest.HeapLang.Sig.Basic
open Iris Iris.BI Iris.ProofMode ORA NoStepIndex NoStepIndex.Formula
open Lantana Lantana.Model Lantana.Formula Lantana.HeapLang Lantana.HeapLangNotation
open Ordinals Ordinals.Ordinal
open Iris.ProgramLogic.ToVal (ofVal)

/-! ## The core at a variable signature -/

section Variable
variable {S : Sig}

example : ModelIn S.Idx S.Base := inferInstance
example : TraceIn Exp State Empty S.Base := inferInstance
example : HeapLangIn S.Base := inferInstance
example : ThreadMapIn S.Base := inferInstance
example : InvIn S.GF (Form S.nodes S.asks) := inferInstance
example : GhostIn (GNamed (Over (Form S.nodes S.asks) SavedF)) S.GF := inferInstance
example : LProgramG S.Base S.GF Exp State Empty Val := inferInstance
example : LProgramRank S.Base S.GF Exp State Empty Val Rank.zero := inferInstance
example : Fairness.Assumptions S.Idx Exp State := inferInstance
example : BIAffine S.iProp := inferInstance
example : Handles S.level := inferInstance
example : Connectives S.level Lantana.Standard.El := inferInstance
example : LiveCalls S.theory (∅ : LCallSpec S.Base S.GF Exp Val) := inferInstance
example : Updates S.theory := inferInstance
example : S.theory.PreservesFits := inferInstance
example : RankIn ω S.bound := inferInstance
example : RankIn 3 S.bound := inferInstance
example : S.Generated S.known := inferInstance

/-! ## A user's memberships, lifted -/

example {A : Type} [UCMRA A] [Component A S.ExtRes] : Component A S.Base := inferInstance
example {A : Type 1} [UCMRA A] [Component A S.ExtRes] : Component A S.Base := inferInstance
example [GhostMapIn Nat Layer NatMap S.ExtRes] : GhostMapIn Nat Layer NatMap S.Base :=
  inferInstance
example {F : Type 3 → Type 3} [∀ X, UCMRA (F X)] [GhostIn F S.ExtGF] : GhostIn F S.GF :=
  inferInstance

/-! ## The words unfold to the level's -/

variable (G : S.Know) (r g : LConf S.Base S.GF Exp Val → S.iProp) (i : ThreadId)
  (E E₁ E₂ : NSet Name) (e : Exp) (Φ : Val → S.iProp) (P : S.iProp)

example : S.glwpAt G r g i E e Φ = glwp S.bound (S.level.dec G) (S.callsAt G) r g i E e Φ :=
  rfl
example : S.callsAt G = callsRelative S.level ∅ G := rfl
example : S.lwpAt G i E e Φ = glwp S.bound (S.level.dec G) (S.callsAt G) noHyp noHyp i E e Φ :=
  rfl
example : S.lwp i E e Φ = S.lwpAt S.known i E e Φ := rfl
example : S.fupdAt G E₁ E₂ P = fupd S.bound (S.level.dec G) E₁ E₂ P := rfl
example : S.fupd E₁ E₂ P = S.fupdAt S.known E₁ E₂ P := rfl
example : S.mupdAt G E₁ E₂ P = mupd S.bound (S.level.dec G) E₁ E₂ P := rfl
example : S.mupd E₁ E₂ P = S.mupdAt S.known E₁ E₂ P := rfl
example (s : Ordinal.{0}) (T : TrProp (EventCfg Exp State Empty)) :
    S.guarAt G s P T = guarAt S.bound (S.level.dec G) s P T :=
  rfl
example : S.bound = .rank (Rank.succ S.rank) := rfl
example : S.known = S.theory.known := rfl
example : S.iProp = iProp S.Base S.GF := rfl

/-- A rule of the theory applies at the words as they are: the weakest precondition at what is
known, against its licence, closes to the theory's, against no call specification. -/
example : S.lwp i E e Φ ⊢ Theory.lwp S.theory i E e Φ :=
  Theory.plwp_close S.theory

/-- A law of the judgment applies at the words as they are, by a term, `apply` or `iapply`. -/
example (v : Val) : Φ v ⊢ S.lwpAt G i E (ofVal v : Exp) Φ := glwp_value

example (v : Val) : Φ v ⊢ S.lwp i E (ofVal v : Exp) Φ := by
  iintro H
  iapply glwp_value
  iexact H

example (Ψ : Val → S.iProp) (h : ∀ v, Φ v ⊢ Ψ v) : S.lwp i E e Φ ⊢ S.lwp i E e Ψ :=
  glwp_mono h

/-- A known live call claim is its plain weakest precondition. -/
example (a : S.level.Local (liveCalls Exp Val)) :
    S.known (Claim.inject a) ⊢ Theory.plain S.theory a :=
  Theory.known_plain S.theory a

/-! ## Fitting -/

/-- The weakest precondition at a knowledge that fits at the rank of the bound fits there, when
its postcondition does: the decoder at the knowledge is below the bound, HeapLang's program
parameters fit there, and so does the licence of the knowledge. -/
theorem fits_lwpAt (hG : FitsAll (Rank.succ S.rank) G)
    (hΦ : ∀ v, Fits (Rank.succ S.rank) (Φ v)) : Fits (Rank.succ S.rank) (S.lwpAt G i E e Φ) :=
  haveI := S.level.stratified hG
  fits_plwp (Rank.lt_succ_iff.2 (Rank.zero_le _)) S.lProgramRank
    (callsRelative_preservesFits S.level ∅ hG) hΦ

/-- At what is known. -/
example (hΦ : ∀ v, Fits (Rank.succ S.rank) (Φ v)) : Fits (Rank.succ S.rank) (S.lwp i E e Φ) :=
  fits_lwpAt S.known i E e Φ S.theory.fits_known hΦ

end Variable

/-! ## Invariants opened with `iinv` -/

section Inv
variable {S : Sig}

/-- A points-to in an invariant: opened, closed, and framed. -/
theorem pointsTo_inv (N : Namespace) (l : Loc) (v : Val) (P : S.iProp) :
    invP ↑N (l ↦ v : S.iProp) ∗ P ⊢ S.fupd ⊤ ⊤ iprop(P ∗ invP ↑N (l ↦ v : S.iProp)) := by
  iintro ⟨#Hinv, HP⟩
  iinv Hinv with Hl Hclose
  imod Hclose $$ Hl
  imodintro
  iframe HP Hinv

/-- A token of the user's in an invariant, at any knowledge. -/
theorem token_inv [Component (GenMap TokenR) S.Base] (G : S.Know) (N : Namespace) (γ : GName)
    (P : S.iProp) :
    invP ↑N (token γ : S.iProp) ∗ P ⊢ S.fupdAt G ⊤ ⊤ iprop(P ∗ invP ↑N (token γ : S.iProp)) := by
  iintro ⟨#Hinv, HP⟩
  iinv Hinv with Ht Hclose
  imod Hclose $$ Ht
  imodintro
  iframe HP Hinv

end Inv

/-! ## Closed signatures -/

/-- The signature that adds nothing. -/
abbrev sig₀ : Sig := heapSig

/-- The user's resources: tokens and ghost variables of booleans. A definition with one instance
per algebra, as `HeapLang.Core`. -/
def ExtR : Type := GenMap TokenR × GenMap (GhostVarR Bool)

/-- Found in one step. -/
instance ExtR.instUCMRA : UCMRA ExtR := by unfold ExtR; infer_instance

/-- The tokens. -/
instance ExtR.token : Component (GenMap TokenR) ExtR := by unfold ExtR; infer_instance

/-- The ghost variables. -/
instance ExtR.ghostVar : Component (GenMap (GhostVarR Bool)) ExtR := by
  unfold ExtR; infer_instance

/-- The user's ghost constructor: saved propositions of their own. A definition, as `ExtR`. -/
def ExtF : Type 3 → Type 3 := GNamed SavedF

/-- Found in one step. -/
instance ExtF.instUCMRA (X : Type 3) : UCMRA (ExtF X) := by unfold ExtF; infer_instance

/-- The saved propositions. -/
instance ExtF.saved : GhostIn (GNamed SavedF) ExtF := fun _ => by unfold ExtF; infer_instance

/-- A signature with two algebras and a ghost constructor of the user's. -/
abbrev extSig : Sig := heapSig (ExtRes := ExtR) (ExtGF := ExtF)

/-- The same, written out: found too, a few times slower. -/
abbrev prodSig : Sig :=
  heapSig (ExtRes := GenMap TokenR × GenMap (GhostVarR Bool)) (ExtGF := GNamed SavedF)

/-- A signature with resources over layers, in `Type 1` (a ghost map onto layers), and over fuel,
in `Type 2` (a monotone list of fuel), given with no lift. -/
abbrev univSig : Sig :=
  heapSig (ExtRes₁ := GenMap (GhostMapR Nat Layer NatMap))
    (ExtRes₂ := GenMap (MonoList (DiscreteO Fuel)))

example : sig₀.Idx = Empty := rfl
example : sig₀.rank = ω := rfl

example : ModelIn Empty sig₀.Base := inferInstance
example : TraceIn Exp State Empty sig₀.Base := inferInstance
example : HeapLangIn sig₀.Base := inferInstance
example : ThreadMapIn sig₀.Base := inferInstance
example : InvIn sig₀.GF (Form sig₀.nodes sig₀.asks) := inferInstance
example : BIAffine sig₀.iProp := inferInstance
example : LiveCalls sig₀.theory (∅ : LCallSpec sig₀.Base sig₀.GF Exp Val) := inferInstance
example : Updates sig₀.theory := inferInstance
example : sig₀.theory.PreservesFits := inferInstance

example : Component (GenMap TokenR) extSig.Base := inferInstance
example : Component (GenMap (GhostVarR Bool)) extSig.Base := inferInstance
example : GhostIn (GNamed SavedF) extSig.GF := inferInstance
example : ModelIn Empty extSig.Base := inferInstance
example : HeapLangIn extSig.Base := inferInstance
example : BIAffine extSig.iProp := inferInstance
example : LiveCalls extSig.theory (∅ : LCallSpec extSig.Base extSig.GF Exp Val) := inferInstance
example : Updates extSig.theory := inferInstance
example : extSig.theory.PreservesFits := inferInstance

example : Component (GenMap TokenR) prodSig.Base := inferInstance
example : Component (GenMap (GhostVarR Bool)) prodSig.Base := inferInstance
example : GhostIn (GNamed SavedF) prodSig.GF := inferInstance
example : BIAffine prodSig.iProp := inferInstance

example : GhostMapIn Nat Layer NatMap univSig.Base := inferInstance
example : Component (GenMap (MonoList (DiscreteO Fuel))) univSig.Base := inferInstance
example : BIAffine univSig.iProp := inferInstance

/-- At the signature that adds nothing. -/
example (N : Namespace) (l : Loc) (v : Val) (P : sig₀.iProp) :
    invP ↑N (l ↦ v : sig₀.iProp) ∗ P ⊢ sig₀.fupd ⊤ ⊤ iprop(P ∗ invP ↑N (l ↦ v : sig₀.iProp)) := by
  iintro ⟨#Hinv, HP⟩
  iinv Hinv with Hl Hclose
  imod Hclose $$ Hl
  imodintro
  iframe HP Hinv

/-- At the extended signature, a token of the user's. -/
example (N : Namespace) (γ : GName) (P : extSig.iProp) :
    invP ↑N (token γ : extSig.iProp) ∗ P ⊢
      extSig.fupd ⊤ ⊤ iprop(P ∗ invP ↑N (token γ : extSig.iProp)) := by
  iintro ⟨#Hinv, HP⟩
  iinv Hinv with Ht Hclose
  imod Hclose $$ Ht
  imodintro
  iframe HP Hinv

/-- The rules at a variable signature apply at a closed one. -/
example (N : Namespace) (γ : GName) (P : extSig.iProp) :
    invP ↑N (token γ : extSig.iProp) ∗ P ⊢
      extSig.fupd ⊤ ⊤ iprop(P ∗ invP ↑N (token γ : extSig.iProp)) :=
  token_inv extSig.known N γ P

/-- Fitting at a closed signature. -/
example (i : ThreadId) (E : NSet Name) (e : Exp) (Φ : Val → extSig.iProp)
    (hΦ : ∀ v, Fits (Rank.succ ω) (Φ v)) : Fits (Rank.succ ω) (extSig.lwp i E e Φ) :=
  fits_lwpAt extSig.known i E e Φ extSig.theory.fits_known hΦ

end LantanaTest.HeapLang.Sig.Basic

end
