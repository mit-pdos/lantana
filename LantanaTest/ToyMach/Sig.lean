/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ToyMach.Sig
public import Lantana.ToyMach.Rules
public import Lantana.Extensions.CrashRegistry.Basic
public import NoStepIndex.ProofMode.Invariants
public import NoStepIndex.ProofMode.Codes

/-! # Tests of the signature of a ToyMach user

At a variable signature: every membership of the core is found (the toy's ghost state, the cells
of the model and of the trace layer, the invariants), a user's memberships (the four cells of a
crash registry) are lifted to the whole, and the propositions, the level and the theory have
what the rules ask (affinity, handles, connectives, the live calls against no call
specification, the stored updates, fitting). The words and the toy's judgments at a knowledge
unfold by `rfl` to the level's and the toy's, and the toy's rules apply to the judgments as they
are: a rule at every thread id (`wpHart_store`), a rule at a count and a bill (`wpHartAt_jump`)
and a coinduction lemma (`wpPower_coind`). At `toySig` with the cells of a crash registry: the
same, closed, and invariants opened with `iinv`. The power thread at a knowledge that fits fits at
the rank of the bound. See `Lantana/ToyMach/Sig.lean`. -/

@[expose] public noncomputable section

namespace LantanaTest.ToyMach.Sig
open Iris Iris.BI Iris.ProofMode ORA NoStepIndex NoStepIndex.Formula
open Lantana Lantana.Model Lantana.Formula Lantana.ToyMach
open Ordinals Ordinals.Ordinal

/-! ## The core at a variable signature -/

section Variable
variable {S : ToyMach.Sig}

example : ToyIn S.Base := inferInstance
example : ModelIn Idx S.Base := inferInstance
example : TraceIn Expr State Event S.Base := inferInstance
example : InvIn S.GF (Form S.nodes S.asks) := inferInstance
example : GhostIn (GNamed (Over (Form S.nodes S.asks) SavedF)) S.GF := inferInstance
example : LProgramG S.Base S.GF Expr State Event Val := inferInstance
example : LProgramRank S.Base S.GF Expr State Event Val Rank.zero := inferInstance
example : Fairness.Assumptions Idx Expr State := inferInstance
example : BIAffine S.iProp := inferInstance
example : Handles S.level := inferInstance
example : Connectives S.level Lantana.Sig.El := inferInstance
example : LiveCalls S.theory (∅ : LCallSpec S.Base S.GF Expr Val) := inferInstance
example : Updates S.theory := inferInstance
example : S.theory.PreservesFits := inferInstance
example : RankIn ω S.bound := inferInstance
example : RankIn 3 S.bound := inferInstance

/-! ## A user's memberships, lifted -/

example [Component (GenMap (GhostVarR (List CrashRegistry.Member))) S.ExtRes] :
    Component (GenMap (GhostVarR (List CrashRegistry.Member))) S.Base := inferInstance
example [GhostMapIn Parent OblIds ParentMap S.ExtRes] :
    GhostMapIn Parent OblIds ParentMap S.Base := inferInstance
example [GhostMapIn OblId (Promise × Parent) OblMap S.ExtRes] :
    GhostMapIn OblId (Promise × Parent) OblMap S.Base := inferInstance
example {F : Type 3 → Type 3} [∀ X, UCMRA (F X)] [GhostIn F S.ExtGF] : GhostIn F S.GF :=
  inferInstance

/-! ## The words and the judgments unfold to the level's and the toy's -/

variable (G : S.Know) (rh gh : LConf S.Base S.GF Expr Val → S.iProp) (i : ThreadId)
  (E₁ E₂ : NSet Name) (P : S.iProp) (γs : EraNames) (g : Nat) (h : HartId) (c : Idx → Nat)
  (D : OblIds)

example : S.fupdAt G E₁ E₂ P = fupd S.bound (S.level.dec G) E₁ E₂ P := rfl
example : S.mupdAt G E₁ E₂ P = mupd S.bound (S.level.dec G) E₁ E₂ P := rfl
example : S.callsAt G = callsRelative S.level ∅ G := rfl
example (s : Ordinal.{0}) (T : TrProp (EventCfg Expr State Event)) :
    S.guarAt G s P T = guarAt S.bound (S.level.dec G) s P T :=
  rfl
example : S.bound = .rank (Rank.succ S.rank) := rfl
example : S.known = S.theory.known := rfl
example : S.iProp = iProp S.Base S.GF := rfl
example (m : Prog) :
    S.wpHartAt G γs g h i c D m rh gh =
      ToyMach.wpHartAt S.bound (S.level.dec G) (S.callsAt G) γs g h i c D m rh gh :=
  rfl
example (m : DevProg) :
    S.wpDev G γs g m = ToyMach.wpDev S.bound (S.level.dec G) (S.callsAt G) γs g m :=
  rfl
example :
    S.wpPower G i rh gh = glwp S.bound (S.level.dec G) (S.callsAt G) rh gh i ⊤ .power Empty.elim :=
  rfl

/-! ## The toy's rules at the judgments -/

/-- A rule at every thread id and count, by a term and by `iapply`. -/
example {v : Nat} {k : Prog} {l : List Nat} :
    storesHalf γs l ⊢ (storesHalf γs (l ++ [v]) -∗ S.wpHart G γs g h k gh gh) -∗
      S.wpHart G γs g h (.store v k) rh gh :=
  wpHart_store

example {v : Nat} {k : Prog} {l : List Nat} :
    storesHalf γs l ⊢ (storesHalf γs (l ++ [v]) -∗ S.wpHart G γs g h k gh gh) -∗
      S.wpHart G γs g h (.store v k) rh gh := by
  iintro Hl K
  iapply wpHart_store $$ Hl K

/-- A rule at a count and a bill. -/
example {l : Label} :
    Obl.fuels D hartLarge ⊢ S.wpHartAt G γs g h i c D (code l) gh gh -∗
      S.wpHartAt G γs g h i c D (.jump l) rh gh := by
  iintro Hf K
  iapply wpHartAt_jump $$ Hf K

/-- A coinduction lemma: the power thread runs for ever from an invariant of its loop. -/
example {A : Type} {I : A → S.iProp} :
    □ (∀ gh' : LConf S.Base S.GF Expr Val → S.iProp, ⌜∀ a, gh a ⊢ gh' a⌝ -∗
        □ (∀ x, I x -∗ S.wpPower G i gh' gh') -∗ ∀ x, I x -∗ S.wpPower G i rh gh') ⊢
      ∀ x, I x -∗ S.wpPower G i rh gh :=
  wpPower_coind

/-- A law of the judgment of the program logic applies to the power thread's judgment. -/
example : S.fupdAt G ⊤ ⊤ (S.wpPower G i rh gh) ⊢ S.wpPower G i rh gh :=
  fupd_glwp

/-! ## Fitting -/

/-- The power thread at a knowledge that fits at the rank of the bound fits there: the decoder at
the knowledge is below the bound, the toy's program parameters fit there, and so does the licence
of the knowledge. -/
theorem fits_wpPower (hG : FitsAll (Rank.succ S.rank) G) :
    Fits (Rank.succ S.rank) (S.wpPower G i) :=
  haveI := S.level.stratified hG
  fits_plwp (Rank.lt_succ_iff.2 (Rank.zero_le _)) S.lProgramRank
    (callsRelative_preservesFits S.level ∅ hG) (fun v => nomatch v)

end Variable

/-! ## Invariants opened with `iinv` -/

section Inv
variable {S : ToyMach.Sig}

/-- A mirror of the toy in the invariant of its native code, at any knowledge: opened, closed,
and framed. -/
theorem powerVar_inv (G : S.Know) (N : Namespace) (g : Nat) (b : Bool) (P : S.iProp) :
    (Code.ofProp (L := S.level) (powerVar g b)).handle ↑N ∗ P ⊢
      S.fupdAt G ⊤ ⊤ iprop(P ∗ (Code.ofProp (L := S.level) (powerVar g b)).handle ↑N) := by
  iintro ⟨#Hinv, HP⟩
  iinv Hinv with Hp Hclose
  imod Hclose $$ Hp
  imodintro
  iframe HP Hinv

/-- A cell of a crash registry, a user's resource, in an invariant. -/
theorem members_inv [Component (GenMap (GhostVarR (List CrashRegistry.Member))) S.Base]
    (G : S.Know) (N : Namespace) (γ : CrashRegistry.Names) (js : List ThreadId) (P : S.iProp) :
    (Code.ofProp (L := S.level) (CrashRegistry.members γ js)).handle ↑N ∗ P ⊢
      S.fupdAt G ⊤ ⊤
        iprop(P ∗ (Code.ofProp (L := S.level) (CrashRegistry.members γ js)).handle ↑N) := by
  iintro ⟨#Hinv, HP⟩
  iinv Hinv with Hm Hclose
  imod Hclose $$ Hm
  imodintro
  iframe HP Hinv

end Inv

/-! ## A closed signature -/

/-- The four cells of a crash registry with the tags `Promise`, the user's resources. -/
def RegR : Type :=
  GenMap (GhostVarR (List CrashRegistry.Member)) × GenMap (GhostMapR Parent OblIds ParentMap) ×
    GenMap (GhostMapR OblId (Promise × Parent) OblMap) ×
    GenMap (MonoList (DiscreteO (OblId × Promise)))

/-- Found in one step. -/
instance RegR.instUCMRA : UCMRA RegR := by unfold RegR; infer_instance

/-- The record of the members. -/
instance RegR.members : Component (GenMap (GhostVarR (List CrashRegistry.Member))) RegR := by
  unfold RegR; infer_instance

/-- The children's records. -/
instance RegR.kids : GhostMapIn Parent OblIds ParentMap RegR := by
  unfold RegR; infer_instance

/-- The promises' records. -/
instance RegR.records : GhostMapIn OblId (Promise × Parent) OblMap RegR := by
  unfold RegR; infer_instance

/-- The log of the registered promises. -/
instance RegR.log : Component (GenMap (MonoList (DiscreteO (OblId × Promise)))) RegR := by
  unfold RegR; infer_instance

/-- The signature that adds nothing. -/
abbrev sig₀ : ToyMach.Sig := toySig

/-- The signature with the cells of a crash registry. -/
abbrev regSig : ToyMach.Sig := toySig (ExtRes := RegR)

example : sig₀.rank = ω := rfl

example : ToyIn sig₀.Base := inferInstance
example : ModelIn Idx sig₀.Base := inferInstance
example : TraceIn Expr State Event sig₀.Base := inferInstance
example : InvIn sig₀.GF (Form sig₀.nodes sig₀.asks) := inferInstance
example : BIAffine sig₀.iProp := inferInstance
example : LiveCalls sig₀.theory (∅ : LCallSpec sig₀.Base sig₀.GF Expr Val) := inferInstance
example : sig₀.theory.PreservesFits := inferInstance

example : Component (GenMap (GhostVarR (List CrashRegistry.Member))) regSig.Base :=
  inferInstance
example : GhostMapIn Parent OblIds ParentMap regSig.Base := inferInstance
example : GhostMapIn OblId (Promise × Parent) OblMap regSig.Base := inferInstance
example : Component (GenMap (MonoList (DiscreteO (OblId × Promise)))) regSig.Base :=
  inferInstance
example : ToyIn regSig.Base := inferInstance
example : LProgramG regSig.Base regSig.GF Expr State Event Val := inferInstance
example : BIAffine regSig.iProp := inferInstance
example : regSig.theory.PreservesFits := inferInstance

/-- The rules at a variable signature apply at a closed one. -/
example (N : Namespace) (γ : CrashRegistry.Names) (js : List ThreadId) (P : regSig.iProp) :
    (Code.ofProp (L := regSig.level) (CrashRegistry.members γ js)).handle ↑N ∗ P ⊢
      regSig.fupdAt regSig.known ⊤ ⊤
        iprop(P ∗ (Code.ofProp (L := regSig.level) (CrashRegistry.members γ js)).handle ↑N) :=
  members_inv regSig.known N γ js P

/-- A rule of the toy at a closed signature. -/
example (γs : EraNames) (g : Nat) (h : HartId) {v : Nat} {k : Prog} {l : List Nat} :
    storesHalf γs l ⊢@{regSig.iProp}
      (storesHalf γs (l ++ [v]) -∗ regSig.wpHart regSig.known γs g h k) -∗
        regSig.wpHart regSig.known γs g h (.store v k) :=
  wpHart_store

/-- Fitting at a closed signature. -/
example (i : ThreadId) : Fits (Rank.succ ω) (regSig.wpPower regSig.known i) :=
  fits_wpPower regSig.known i regSig.theory.fits_known

end LantanaTest.ToyMach.Sig

end
