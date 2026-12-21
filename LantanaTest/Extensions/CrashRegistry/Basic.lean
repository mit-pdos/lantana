/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Extensions.CrashRegistry

/-! # Tests of the crash registry's foundation

At a level of Lantana's universes with handles and the standard connectives, given as a
variable, with the registry's cells as memberships of the base: a small group allocated,
registered, opened and closed at a knowledge; the guarantees of the registry and of its content;
the layer lookup; a member's bill resynchronised with the children the registry lends; the nodes
split into the shape of the forest rule and discharged; an until registered with chosen
properties taken apart into its share and its persistent part, discharged and read.
See `docs/crash-registry.md`, §3. -/

@[expose] public noncomputable section

namespace LantanaTest.Extensions.CrashRegistry
open Iris Iris.BI Iris.ProofMode Iris.Std ORA NoStepIndex Formula Lantana Lantana.CrashRegistry
open Iris.ProgramLogic (Language)
open Lantana.Model
open Ordinals (Ordinal)
open scoped Lantana.TrProp

variable {S A : Signature.{3}} {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3}
  [∀ X, UCMRA (GF X)] [InvIn GF (Form S A)] {r : Ordinal.{2}} {L : Level S A B GF r}
  [Connectives L (Ty.El (Ops := TyOps.none.{2}))] [FragmentIn handles.{3} S] [Handles L]
  {Idx : Type} [ModelIn Idx B] {Expr State Event Val : Type} [TraceIn Expr State Event B]
  [LProgramG B GF Expr State Event Val] [Language Expr State Event Val]
  [Crash Expr State Event Val] [Fairness.Assumptions Idx Expr State]

variable (L) in
/-- A small group: tags `Bool`, trivial readings, layer `0`, the link and the dead state
`True`. -/
abbrev smallSpec (N : Namespace) (s : Ordinal.{0}) : Spec L Bool s where
  N := N
  left _ := ⌜True⌝ₜ
  goal _ := ⌜True⌝ₜ
  linkSpec _ := ⌜True⌝ₜ
  deadSpec := ⌜True⌝ₜ
  layer _ := 0
  link _ := code(True)
  guar_link _ _ := guarAt_true
  dead := code(True)
  guar_dead _ := guarAt_true
  dead_persistent _ := inferInstanceAs (Persistent iprop(⌜True⌝))

variable [Component (GenMap (GhostVarR (List Member))) B] [GhostMapIn Parent OblIds ParentMap B]
  [GhostMapIn OblId (Bool × Parent) OblMap B]
  [Component (GenMap (MonoList (DiscreteO (OblId × Bool)))) B]
  (N : Namespace) (s : Ordinal.{0}) (G : L.Know) (E : NSet Name)

/-- A group allocated and registered, its registry opened and closed again. -/
example (hN : ↑N ⊆ E) (js : List ThreadId) :
    ([∗list] j ∈ js, thActive j ∗ thKids j ∅) ⊢
      L.mupdAt G E E iprop(∃ γ, registry (smallSpec L N s) γ ∗ members γ js ∗
        [∗list] j ∈ js, kids γ (.thread j) ∅) := by
  iintro Hjs
  imod alloc (Y := smallSpec L N s) js $$ Hjs with ⟨%γ, Ho, Hm, Hrec⟩
  imod register (G := G) (E := E) $$ Ho [] with #R
  · exact true_intro
  imod registry_acc (G := G) ((smallSpec L N s).regN_subset hN) $$ R with ⟨H, Hclose⟩
  imod Hclose $$ H with -
  imodintro
  iexists γ
  iframe R Hm Hrec

/-- The registry, at the level above its content's, guarantees the always of its reading. -/
example (γ : Names) :
    ⊢ L.guarAt G (Ordinal.succ (Ordinal.succ s)) (registry (smallSpec L N s) γ)
      (□ₜ spec (smallSpec L N s)) :=
  guar_registry (Ordinal.lt_succ _)

/-- The content guarantees its reading at the level above the promises'. -/
example (γ : Names) :
    ⊢ L.guarAt G (Ordinal.succ s) (content (smallSpec L N s) γ G) (spec (smallSpec L N s)) :=
  guarAt_content

/-- The layer of a registered promise, looked up by its tag, with the registry kept open. -/
example (γ : Names) (tags : OblMap Bool) (k : OblId) (hk : get? tags k = some true) :
    live (smallSpec L N s) γ tags ⊢ live (smallSpec L N s) γ tags ∗ Wit.layer k 0 :=
  layer_lookup hk

/-- A member's bill resynchronised with the children that the registry lends by the record. -/
example (Y : Spec L Bool s) (γ : Names) (tags : OblMap Bool) (j : ThreadId) (K D : OblIds) :
    live Y γ tags ∗ kids γ (.thread j) K ∗ thCarriers j D ⊢
      L.mupdAt G E E iprop(live Y γ tags ∗ kids γ (.thread j) K ∗ thCarriers j K) := by
  iintro ⟨Ho, Hk, HD⟩
  icases kids_lend $$ Ho Hk with ⟨Kj, Hback⟩
  imod Th.carriers_resync E j D K $$ HD Kj with ⟨HD, Kj⟩
  imodintro
  iframe HD
  iapply Hback $$ Kj

/-- The nodes split into the shape of the forest rule, whose side conditions come from the
bookkeeping: with the whole assignments, the forest is discharged and the nodes are empty. -/
example {js : List ThreadId} {R : OblMap (Bool × Parent)} {C : ParentMap OblIds}
    {l : List (OblId × Bool)} (hwf : Wf js R C l) :
    ([∗map] p ↦ K ∈ C, Par.kids p K ∗ nodeHandle p) ∗
      ([∗set] k ∈ promises R, Obl.assigned k 1) ⊢
      L.mupdAt G E E iprop(([∗list] j ∈ nodeThreads C, thActive j ∗ thKids j ∅) ∗
        [∗set] k ∈ promises R, Obl.discharged k) := by
  iintro ⟨HN, HA⟩
  icases nodes_split hwf $$ HN with ⟨Hth, HK⟩
  icases BigSepL.bigSepL_sep_eqv.1 $$ Hth with ⟨Ha, Hk⟩
  ihave HK : [∗set] k ∈ promises R, oblKids k (kidsOf C (.obl k)) $$ [HK]
  · unfold promises
    iapply (BigSepM.bigSepM_dom (Φ := fun k => oblKids k (kidsOf C (.obl k)))).1 $$ HK
  imod Obl.discharge_forest_threads E (nodeThreads C) (fun j => kidsOf C (.thread j))
    (promises R) (fun k => kidsOf C (.obl k)) hwf.thread_kids_subset hwf.obl_kids_subset
    hwf.covered $$ Hk [HK HA] with ⟨Hk, HD⟩
  · iapply BigSepS.bigSepS_sep.2
    iframe HK HA
  imodintro
  iframe HD
  iapply BigSepL.bigSepL_sep_eqv.2
  iframe Ha Hk

/-- An until registered with chosen properties, taken apart into its share and its persistent
part, and discharged at once with the left side dropped, by a resource that guarantees the right
property. -/
example (k : OblId) (p : Code L) (T₁ : TrProp (EventCfg Expr State Event)) (Q : iProp B GF)
    (par : Parent) (K : OblIds) (hk : k ∈ K) (hN : ↑N ⊆ E) :
    L.untilIAs s N k 1 p T₁ ⌜True⌝ₜ ∗ Par.kids par K ∗ oblKids k ∅ ∗ Q ⊢
      L.mupdAt G E E iprop(Q ∗ Par.kids par (K.erase k) ∗ Obl.discharged k) := by
  rw [Level.untilIAs_unfold]
  iintro ⟨⟨Oa, #U⟩, Kp, Kk, HQ⟩
  iapply Level.untilIPersAs_discharge_drop par K hk hN $$ U Oa Kp Kk [] HQ
  iapply guarAt_true

/-- The left meaning of an until registered with chosen properties read from its persistent part
and the share, which comes back at once. -/
example (k : OblId) (P : iProp B GF) [HasRank P Rank.zero]
    (T₁ T₂ : TrProp (EventCfg Expr State Event)) (hN : ↑N ⊆ E) :
    L.untilIAs s N k 1 (Code.ofProp P) T₁ T₂ ⊢
      L.fupdAt G E (E \ ↑N) iprop(L.untilIAs s N k 1 (Code.ofProp P) T₁ T₂ ∗
        (P ∗ (P -∗ L.fupdAt G (E \ ↑N) E emp))) := by
  rw [Level.untilIAs_unfold]
  iintro ⟨Oa, #U⟩
  imod Level.untilIPersAs_acc hN $$ U Oa with ⟨Oa, H⟩
  imodintro
  iframe Oa U H

end LantanaTest.Extensions.CrashRegistry
