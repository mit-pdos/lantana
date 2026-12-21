/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Extensions.CrashRegistry.Bookkeeping
public import Lantana.Extensions.CrashRegistry.Readings
public import Lantana.ProgramLogic.Formula.TemporalRules
public import Lantana.ProofMode.CodeBinders
public import Lantana.Lib.GhostVar
public import Lantana.Lib.GhostMap
public import Lantana.Lib.MonoList

/-! # The crash registry: definitions, opening, starting and the guarantee

A crash registry is one always per group of threads that one step can crash together, at a
level `L` of the formula layer. A group's specification (`Spec`) adds to its `Readings` the
namespace, the layers of its promises, and its link and dead state as codes of `L`, each with the
guarantee of its reading at the level `s` of the promises at every knowledge. A promise is an
until with the readings of its tag as chosen trace properties (`Level.untilIAs`), whose left
content is a proposition that fits at the rank of `L`; the registry binds it by the carrier
binder, so that its content is a code (`contentCode`) and the registry is the always of that code
registered with the group's reading (`registry`). The records of the promises, the children and
the members are ghost state beside the registry, in named cells of the base. See
`docs/crash-registry.md`, §1 to §5.

## Main statements
`Level.untilIAs`, `Level.untilIPersAs`, `Level.untilIPersAs_init`, `Level.untilIPersAs_acc`,
`Level.untilIPersAs_discharge`, `Level.guar_untilIAs`, `HasCode.existsCarrier`, `Spec`,
`leftCode`, `promisePers`, `live`, `live_hasCode`, `content`, `contentCode`, `registry`,
`registry_acc`, `guarAt_content`, `alloc`, `register`, `guar_registry` -/

@[expose] public noncomputable section

/-! ## An until registered with chosen trace properties -/

namespace NoStepIndex
namespace Formula

open Iris Iris.BI Iris.ProofMode Lantana
open Iris.ProgramLogic (Language)
open Lantana.Model
open Ordinals (Ordinal)
open scoped Lantana.TrProp

variable {S A : Signature.{3}} {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3}
  [∀ X, UCMRA (GF X)] [InvIn GF (Form S A)] {r : Ordinal.{2}} {Idx : Type} [ModelIn Idx B]
  {Expr State Event Val : Type} [TraceIn Expr State Event B]
  [LProgramG B GF Expr State Event Val] [Language Expr State Event Val]
  [Crash Expr State Event Val] [Fairness.Assumptions Idx Expr State]

section UntilAs
variable (L : Level S A B GF r) {TyCode : Type 3} {El : Type 3 → TyCode → Type 3}
  [Connectives L El]

/-- The code of the content of the invariant of an until on the obligation `k` at the level `s`,
with left code `p`, registered with the right property `T₂`: `p` while `k` is assigned; once it
is discharged, the registration at the discharge of the record of `T₂`. -/
abbrev Level.untilContentAs (s : Ordinal.{0}) (k : OblId) (p : Code L)
    (T₂ : TrProp (EventCfg Expr State Event)) : Code L :=
  Obl.contentCode k p (Code.ofProp (untilDischarged s k T₂))

/-- The until on the obligation `k` at the level `s`, in the namespace `N`, with the fraction `q`
of the user's half of `k`: `p` until a right side, registered with the trace properties `T₁`
and `T₂` in place of canonical ones; its invariant is at the label of the formula of
`L.untilContentAs s k p T₂`. -/
@[irreducible]
def Level.untilIAs (s : Ordinal.{0}) (N : Namespace) (k : OblId) (q : Qp) (p : Code L)
    (T₁ T₂ : TrProp (EventCfg Expr State Event)) : iProp B GF :=
  untilIGuar s N k q ⟨r, (L.untilContentAs s k p T₂).form⟩ T₁ T₂

/-- The persistent part of `L.untilIAs s N k q p T₁ T₂`: what is left without the share of the
assignment. -/
@[irreducible]
def Level.untilIPersAs (s : Ordinal.{0}) (N : Namespace) (k : OblId) (p : Code L)
    (T₁ T₂ : TrProp (EventCfg Expr State Event)) : iProp B GF :=
  untilIGuarPers s N k ⟨r, (L.untilContentAs s k p T₂).form⟩ T₁ T₂

omit [Fairness.Assumptions Idx Expr State] in
/-- An until registered with `T₁` and `T₂` is the token of an until at the label of its content
code. -/
theorem Level.untilIAs_eq (s : Ordinal.{0}) (N : Namespace) (k : OblId) (q : Qp) (p : Code L)
    (T₁ T₂ : TrProp (EventCfg Expr State Event)) :
    L.untilIAs s N k q p T₁ T₂ = untilIGuar s N k q ⟨r, (L.untilContentAs s k p T₂).form⟩ T₁ T₂ :=
  by unfold Level.untilIAs; rfl

omit [Fairness.Assumptions Idx Expr State] in
/-- The persistent part of an until registered with `T₁` and `T₂` is the token's persistent part
at the label of its content code. -/
theorem Level.untilIPersAs_eq (s : Ordinal.{0}) (N : Namespace) (k : OblId) (p : Code L)
    (T₁ T₂ : TrProp (EventCfg Expr State Event)) :
    L.untilIPersAs s N k p T₁ T₂ =
      untilIGuarPers s N k ⟨r, (L.untilContentAs s k p T₂).form⟩ T₁ T₂ := by
  unfold Level.untilIPersAs; rfl

omit [Fairness.Assumptions Idx Expr State] in
/-- An until registered with `T₁` and `T₂` is its share of the assignment and its persistent
part. -/
theorem Level.untilIAs_unfold (s : Ordinal.{0}) (N : Namespace) (k : OblId) (q : Qp) (p : Code L)
    (T₁ T₂ : TrProp (EventCfg Expr State Event)) :
    L.untilIAs s N k q p T₁ T₂ = iprop(Obl.assigned k q.half ∗ L.untilIPersAs s N k p T₁ T₂) := by
  rw [Level.untilIAs_eq, Level.untilIPersAs_eq, untilIGuar_unfold]

omit [InvIn GF (Form S A)] [Fairness.Assumptions Idx Expr State] in
/-- The decoder reads the label of the content of an until registered with `T₂` as the content
of its obligation. -/
theorem Level.untilContentAs_dec (s : Ordinal.{0}) (k : OblId) (p : Code L)
    (T₂ : TrProp (EventCfg Expr State Event)) {P : L.PredK} [h : p.Means P] (G : L.Know) :
    L.dec G ⟨r, (L.untilContentAs s k p T₂).form⟩ =
      Obl.content k (P G) (untilDischarged s k T₂) := by
  obtain rfl := h.pred_eq
  exact (L.untilContentAs s k p T₂).dec_form G

end UntilAs

section UntilAsStructure
variable {L : Level S A B GF r} {TyCode : Type 3} {El : Type 3 → TyCode → Type 3}
  [Connectives L El] {s : Ordinal.{0}} {N : Namespace} {k : OblId} {p : Code L}
  {T₁ T₂ : TrProp (EventCfg Expr State Event)}

/-- The persistent part of an until registered with chosen properties is persistent. -/
instance Level.untilIPersAs_persistent : Persistent (L.untilIPersAs s N k p T₁ T₂) := by
  rw [Level.untilIPersAs_eq]; infer_instance

/-- The persistent part of an until registered with chosen properties has the rank of a handle. -/
instance Level.untilIPersAs_hasRank {t : Ordinal.{2}} [RankEq (Rank.succ r) t] :
    HasRank (L.untilIPersAs s N k p T₁ T₂) t := by
  rw [Level.untilIPersAs_eq]; infer_instance

/-- An until registered with chosen properties has the rank of a handle. -/
instance Level.untilIAs_hasRank {q : Qp} {t : Ordinal.{2}} [RankEq (Rank.succ r) t] :
    HasRank (L.untilIAs s N k q p T₁ T₂) t := by
  rw [Level.untilIAs_eq]; infer_instance

end UntilAsStructure

section UntilAsCodes
variable {L : Level S A B GF r} {Ops : TyOps.{2}} [Connectives L (Ty.El (Ops := Ops))]
  [FragmentIn handles.{3} S] [Handles L]

/-- The persistent part of an until registered with chosen properties has a code, as an
always. -/
instance Level.untilIPersAs_hasCode (s : Ordinal.{0}) (N : Namespace) (k : OblId) (p : Code L)
    (T₁ T₂ : TrProp (EventCfg Expr State Event)) : HasCode L (L.untilIPersAs s N k p T₁ T₂) := by
  rw [Level.untilIPersAs_eq]; unfold untilIGuarPers; rw [Code.invAt_form]
  -- The body first: the search through the eight binders at once exceeds the default size.
  have (j j' q v : Nat) (st : HistEntry Expr State Event) (Ω : Obligations) (fu : Fuel)
      (o : ThreadId) : HasCode L iprop(regIdx j q (.until s N k T₁ T₂) ∗
        regIdx j' q (.record s T₁) ∗ histEvent q st ∗ OSat.elem k ∗
        (L.untilContentAs s k p T₂).handle ↑N ∗ eventObl v (q, Ω) k (.assigned fu o)) :=
    inferInstance
  infer_instance

/-- An until registered with chosen properties has a code: its share and its persistent part. -/
instance Level.untilIAs_hasCode (s : Ordinal.{0}) (N : Namespace) (k : OblId) (q : Qp)
    (p : Code L) (T₁ T₂ : TrProp (EventCfg Expr State Event)) :
    HasCode L (L.untilIAs s N k q p T₁ T₂) := by
  rw [Level.untilIAs_unfold]; infer_instance

end UntilAsCodes

section UntilAsRules
variable {L : Level S A B GF r} {TyCode : Type 3} {El : Type 3 → TyCode → Type 3}
  [Connectives L El] {G : L.Know} {E : NSet Name} {s : Ordinal.{0}} {N : Namespace} {k : OblId}
  {p : Code L} {P : L.PredK} {R : iProp B GF} {T₁ T₂ : TrProp (EventCfg Expr State Event)}

/-- The persistent part of an until registered with `T₁` and `T₂` on the obligation `k`, with the
user's half of `k`, from the whole assignment of `k`, the meaning of its left code and the
guarantee of `T₁` by that meaning, registered at the level `s`. -/
theorem Level.untilIPersAs_init (s : Ordinal.{0}) (N : Namespace) (p : Code L) [p.Means P]
    (T₁ T₂ : TrProp (EventCfg Expr State Event)) :
    Obl.assigned k 1 ⊢ L.guarAt G s (P G) T₁ -∗ P G -∗
      L.mupdAt G E E iprop(Obl.assigned k (Qp.half 1) ∗ L.untilIPersAs s N k p T₁ T₂) := by
  rw [Level.untilIPersAs_eq]
  exact untilIGuarPers_init (p.dec_means G) (L.untilContentAs_dec s k p T₂ G)

omit [Fairness.Assumptions Idx Expr State] in
/-- Reading the left meaning of an until registered with chosen properties from its persistent
part and a share, which is given back at once, with the closing. -/
theorem Level.untilIPersAs_acc {q : Qp} [p.Means P] (hNE : ↑N ⊆ E := by solve_ndisj) :
    L.untilIPersAs s N k p T₁ T₂ ⊢ Obl.assigned k q -∗
      L.fupdAt G E (E \ ↑N)
        iprop(Obl.assigned k q ∗ (P G ∗ (P G -∗ L.fupdAt G (E \ ↑N) E emp))) := by
  rw [Level.untilIPersAs_eq]
  exact untilIGuarPers_acc (L.untilContentAs_dec s k p T₂ G) hNE

/-- The discharge of an until registered with chosen properties from its persistent part, the
user's half and the children, at once, with a resource `R` that guarantees `T₂`, which is given
back; the left meaning is dropped. -/
theorem Level.untilIPersAs_discharge_drop (par : Parent) (K : OblIds) (hk : k ∈ K)
    (hNE : ↑N ⊆ E := by solve_ndisj) :
    L.untilIPersAs s N k p T₁ T₂ ⊢ Obl.assigned k (Qp.half 1) -∗ Par.kids par K -∗
      oblKids k ∅ -∗ L.guarAt G s R T₂ -∗ R -∗
      L.mupdAt G E E iprop(R ∗ Par.kids par (K.erase k) ∗ Obl.discharged k) := by
  rw [Level.untilIPersAs_eq]
  exact untilIGuarPers_discharge_drop (L.untilContentAs_dec s k p T₂ G (P := p.pred)) par K hNE hk

/-- The discharge of an until registered with chosen properties from its persistent part and the
user's half, in the shape of a step: the left meaning is returned, then the obligation is
discharged with a resource `R` that guarantees `T₂`, which is given back. -/
theorem Level.untilIPersAs_discharge [p.Means P] (hNE : ↑N ⊆ E := by solve_ndisj) :
    L.untilIPersAs s N k p T₁ T₂ ⊢ Obl.assigned k (Qp.half 1) -∗ L.guarAt G s R T₂ -∗
      L.fupdAt G E (E \ ↑N) iprop(P G ∗ ∀ (par : Parent) (K : OblIds), ⌜k ∈ K⌝ →
        Par.kids par K -∗ oblKids k ∅ -∗ R -∗ ∀ E' : NSet Name, L.mupdAt G E' E'
          (L.fupdAt G (E \ ↑N) E iprop(R ∗ Par.kids par (K.erase k) ∗ Obl.discharged k))) := by
  rw [Level.untilIPersAs_eq]
  exact untilIGuarPers_discharge (L.untilContentAs_dec s k p T₂ G) hNE

/-- An until registered with `T₁` and `T₂` at the level `s` guarantees `T₁ Uₜ T₂` at every
level above. -/
theorem Level.guar_untilIAs {t : Ordinal.{0}} {q : Qp} (hst : s < t) :
    ⊢ L.guarAt G t (L.untilIAs s N k q p T₁ T₂) (T₁ Uₜ T₂) := by
  rw [Level.untilIAs_eq]
  exact guarAt_untilIGuar (L.untilContentAs_dec s k p T₂ G (P := p.pred)) hst

end UntilAsRules

/-! ## The existential over the carrier -/

section Carrier
variable {L : Level S A B GF r} {Ops : TyOps.{2}} [Connectives L (Ty.El (Ops := Ops))]

/-- An existential over the propositions that fit at the rank of the level, the elements of the
carrier, has a code when its body has one: the quantifier of the connectives over the type code
`.carrier`. -/
instance HasCode.existsCarrier {P : Carrier B GF r → iProp B GF} [∀ x, HasCode L (P x)] :
    HasCode L iprop(∃ x, P x) :=
  ⟨Code.exists .carrier fun x => Code.ofHasCode (P x), rfl⟩

end Carrier

end Formula
end NoStepIndex

/-! ## The crash registry -/

namespace Lantana
namespace CrashRegistry

open Iris Iris.BI Iris.ProofMode Iris.Std LawfulPartialMap NoStepIndex Formula
open Iris.ProgramLogic (Language)
open Lantana.Model
open Ordinals (Ordinal)
open scoped Lantana.TrProp

/-- A member of a crash registry: a thread, in a type of its own so that the record of the
members is a ghost variable of its own algebra. -/
structure Member where
  /-- The member's thread. -/
  thread : ThreadId

variable {S A : Signature.{3}} {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3}
  [∀ X, UCMRA (GF X)] [InvIn GF (Form S A)] {r : Ordinal.{2}} {Idx : Type} [ModelIn Idx B]
  {Expr State Event Val : Type} [TraceIn Expr State Event B]
  [LProgramG B GF Expr State Event Val] [Language Expr State Event Val]
  [Crash Expr State Event Val] [Fairness.Assumptions Idx Expr State]

/-! ### What a group fixes -/

variable (L : Level S A B GF r) in
/-- What a group whose promises are at the level `s` fixes, at the level `L` of the formula
layer: its readings, its namespace, the layer of a promise with each tag, and the link between
the registered tags and the state and the dead state as codes of `L`, each with the guarantee of
its reading at `s` at every knowledge. -/
structure Spec (Tag : Type) (s : Ordinal.{0}) extends Readings Expr State Event Tag where
  /-- The namespace of the group: the registry's invariant and the promises' are below it. -/
  N : Namespace
  /-- The layer of a promise with tag `t`. -/
  layer : Tag → Layer
  /-- The code of what ties the registered tags to the state. -/
  link : OblMap Tag → Code L
  /-- The link guarantees its reading at `s`. -/
  guar_link : ∀ tags G, ⊢ L.guarAt G s ((link tags).pred G) (linkSpec tags)
  /-- The code of what is left once the group has crashed. -/
  dead : Code L
  /-- The dead state guarantees its reading at `s`. -/
  guar_dead : ∀ G, ⊢ L.guarAt G s (dead.pred G) deadSpec
  /-- The dead state is persistent. -/
  [dead_persistent : ∀ G, Persistent (dead.pred G)]

attribute [instance] Spec.dead_persistent

variable {L : Level S A B GF r} {Tag : Type} {s : Ordinal.{0}}

/-- The namespace of the registry's invariant. -/
abbrev Spec.regN (Y : Spec L Tag s) : Namespace := Y.N.@"reg"

/-- The namespace below which the promises' invariants lie, `Y.oblN.@k` for the promise `k`. -/
abbrev Spec.oblN (Y : Spec L Tag s) : Namespace := Y.N.@"obl"

/-- The registry's namespace is in every mask that holds the group's. -/
theorem Spec.regN_subset (Y : Spec L Tag s) {E : NSet Name} (hN : ↑Y.N ⊆ E) :
    ↑Y.regN ⊆ E :=
  fun i hi => hN i (nclose_subset Y.N "reg" i hi)

/-- The promises' namespace is in every mask that holds the group's, outside the registry's. -/
theorem Spec.oblN_subset_diff (Y : Spec L Tag s) {E : NSet Name} (hN : ↑Y.N ⊆ E) :
    ↑Y.oblN ⊆ E \ ↑Y.regN := fun i hi =>
  LawfulSet.mem_diff.2 ⟨hN i (nclose_subset Y.N "obl" i hi),
    fun hr => ndot_ne_disjoint Y.N (by decide : "obl" ≠ "reg") i ⟨hi, hr⟩⟩

/-- The namespace of a promise is in every mask that holds the group's, outside the
registry's. -/
theorem Spec.oblN_ndot_subset_diff (Y : Spec L Tag s) {E : NSet Name} (hN : ↑Y.N ⊆ E)
    (k : OblId) : ↑(Y.oblN.@k) ⊆ E \ ↑Y.regN := fun i hi =>
  Y.oblN_subset_diff hN i (nclose_subset Y.oblN k i hi)

/-! ### Ghost state

The records are in named cells of the base: a development adds to its base the algebras of the
four memberships below beside its own. -/

/-- The ghost names of a registry. -/
structure Names where
  /-- The record of the members. -/
  memberName : GName
  /-- The ghost map of the promises' records: their tags and parents. -/
  recordName : GName
  /-- The ghost map of the nodes' children's records. -/
  kidsName : GName
  /-- The monotone log of the registered promises with their tags. -/
  logName : GName

section Members
variable [Component (GenMap (GhostVarR (List Member))) B]

/-- Half of the record of the members, the threads whose nodes the registry holds. The registry
holds the other half: the holder of this one knows the members exactly, and with it a member is
added, a member ends, or the group is crashed. -/
def members (γ : Names) (js : List ThreadId) : iProp B GF :=
  γ.memberName ↪VAR{.own (Qp.half 1)} (js.map Member.mk)

/-- The record of the members has the rank zero. -/
instance members_hasRank (γ : Names) (js : List ThreadId) :
    HasRank (members γ js : iProp B GF) Rank.zero := by
  unfold members; infer_instance

/-- Two halves of the record of the members agree. -/
theorem members_agree (γ : Names) (js js' : List ThreadId) :
    members γ js ⊢ (members γ js' -∗ ⌜js = js'⌝ : iProp B GF) := by
  unfold members
  refine wand_intro (ghostVar_agree.trans (pure_mono fun h => ?_))
  simpa [List.map_map, Function.comp_def] using congrArg (List.map Member.thread) h

/-- The two halves of the record of the members, updated together. -/
theorem members_update (γ : Names) (js js' : List ThreadId) :
    members γ js ⊢ (members γ js ==∗ members γ js' ∗ members γ js' : iProp B GF) := by
  unfold members
  exact wand_intro (ghostVar_update_halves _)

end Members

section Kids
variable [GhostMapIn Parent OblIds ParentMap B]

/-- The record of the children of the node `p`, a member thread or a promise, as `K`: exclusive,
and distinct from the model's `Par.kids p K` that the registry holds. -/
def kids (γ : Names) (p : Parent) (K : OblIds) : iProp B GF :=
  γ.kidsName ↪◯MAP[p] K

/-- The authoritative map of the children's records. -/
def kidsAuth (γ : Names) (C : ParentMap OblIds) : iProp B GF :=
  γ.kidsName ↪●MAP C

/-- A children's record has the rank zero. -/
instance kids_hasRank (γ : Names) (p : Parent) (K : OblIds) :
    HasRank (kids γ p K : iProp B GF) Rank.zero := by
  unfold kids; infer_instance

/-- The authoritative map of the children's records has the rank zero. -/
instance kidsAuth_hasRank (γ : Names) (C : ParentMap OblIds) :
    HasRank (kidsAuth γ C : iProp B GF) Rank.zero := by
  unfold kidsAuth; infer_instance

variable {γ : Names} {C : ParentMap OblIds} {p p' : Parent} {K K' : OblIds}

/-- A children's record is in the authoritative map. -/
theorem kids_lookup : ⊢@{iProp B GF} kidsAuth γ C -∗ kids γ p K -∗ ⌜get? C p = some K⌝ :=
  entails_wand (wand_intro ghostMap_lookup)

/-- Two children's records are of distinct nodes. -/
theorem kids_ne : ⊢@{iProp B GF} kids γ p K -∗ kids γ p' K' -∗ ⌜p ≠ p'⌝ :=
  entails_wand (wand_intro ghostMapElem_ne)

/-- A children's record for a node without one. -/
theorem kids_insert (p : Parent) (K : OblIds) (h : get? C p = none) :
    ⊢@{iProp B GF} kidsAuth γ C ==∗ kidsAuth γ (insert C p K) ∗ kids γ p K :=
  entails_wand (ghostMap_insert p K h)

/-- A children's record changed. -/
theorem kids_update (K' : OblIds) :
    ⊢@{iProp B GF} kidsAuth γ C -∗ kids γ p K ==∗ kidsAuth γ (insert C p K') ∗ kids γ p K' :=
  entails_wand (wand_intro (ghostMap_update K'))

/-- A children's record removed. -/
theorem kids_delete : ⊢@{iProp B GF} kidsAuth γ C -∗ kids γ p K ==∗ kidsAuth γ (delete C p) :=
  entails_wand (wand_intro ghostMap_delete)

end Kids

section Records
variable [GhostMapIn OblId (Tag × Parent) OblMap B]

/-- The record of the promise `k`: its tag `t` and its parent `p` (exclusive). -/
def own (γ : Names) (k : OblId) (t : Tag) (p : Parent) : iProp B GF :=
  γ.recordName ↪◯MAP[k] (t, p)

/-- The authoritative map of the promises' records. -/
def recordAuth (γ : Names) (R : OblMap (Tag × Parent)) : iProp B GF :=
  γ.recordName ↪●MAP R

/-- The record of a promise has the rank zero. -/
instance own_hasRank (γ : Names) (k : OblId) (t : Tag) (p : Parent) :
    HasRank (own γ k t p : iProp B GF) Rank.zero := by
  unfold own; infer_instance

/-- The authoritative map of the promises' records has the rank zero. -/
instance recordAuth_hasRank (γ : Names) (R : OblMap (Tag × Parent)) :
    HasRank (recordAuth γ R : iProp B GF) Rank.zero := by
  unfold recordAuth; infer_instance

variable {γ : Names} {R : OblMap (Tag × Parent)} {k : OblId} {t : Tag} {p : Parent}

/-- The record of a promise is in the authoritative map. -/
theorem own_lookup : ⊢@{iProp B GF} recordAuth γ R -∗ own γ k t p -∗ ⌜get? R k = some (t, p)⌝ :=
  entails_wand (wand_intro ghostMap_lookup)

/-- The record of a new promise. -/
theorem own_insert (k : OblId) (t : Tag) (p : Parent) (h : get? R k = none) :
    ⊢@{iProp B GF} recordAuth γ R ==∗ recordAuth γ (insert R k (t, p)) ∗ own γ k t p :=
  entails_wand (ghostMap_insert k (t, p) h)

/-- The record of a promise changed. -/
theorem own_update {t' : Tag} (p' : Parent) :
    ⊢@{iProp B GF} recordAuth γ R -∗ own γ k t p ==∗
      recordAuth γ (insert R k (t', p')) ∗ own γ k t' p' :=
  entails_wand (wand_intro (ghostMap_update (t', p')))

/-- The record of a promise removed. -/
theorem own_delete : ⊢@{iProp B GF} recordAuth γ R -∗ own γ k t p ==∗ recordAuth γ (delete R k) :=
  entails_wand (wand_intro ghostMap_delete)

end Records

section Log
variable [Component (GenMap (MonoList (DiscreteO (OblId × Tag)))) B]

/-- The authoritative log of every promise registered, with its tag. -/
def logAuth (γ : Names) (l : List (OblId × Tag)) : iProp B GF :=
  γ.logName ↪●ML l

/-- The log has the rank zero. -/
instance logAuth_hasRank (γ : Names) (l : List (OblId × Tag)) :
    HasRank (logAuth γ l : iProp B GF) Rank.zero := by
  unfold logAuth; infer_instance

/-- The log extended. -/
theorem logAuth_app {γ : Names} {l : List (OblId × Tag)} (l' : List (OblId × Tag)) :
    ⊢@{iProp B GF} logAuth γ l ==∗ logAuth γ (l ++ l') := by
  unfold logAuth
  iintro Hl
  imod monoList_auth_update_app l' $$ Hl with ⟨Hl, -⟩
  iexact Hl

end Log

/-! ### Promises -/

variable (L) in
/-- The code of the left side `P` of a promise: `P` as a native code through the carrier, a code
for every `P` that means `P` when `P` fits at the rank of `L`. -/
abbrev leftCode (P : iProp B GF) : Code L :=
  Code.native (lift r (repr r P)) (fits_lift r _)

omit [InvIn GF (Form S A)] in
/-- The left code of a promise means its left side, when it fits at the rank of the level. -/
theorem leftCode_means {P : iProp B GF} (hP : Fits r P) : (leftCode L P).Means fun _ => P :=
  ⟨funext fun _ => lift_repr hP⟩

section Promises
variable {TyCode : Type 3} {El : Type 3 → TyCode → Type 3} [Connectives L El]

/-- The persistent part of the promise `k` with tag `t` and left side `P`, a proposition that
fits at the rank of the level: its until at the level `s`, registered with the tag's readings, in
the namespace `Y.oblN.@k`. -/
def promisePers (Y : Spec L Tag s) (k : OblId) (t : Tag) (P : iProp B GF) : iProp B GF :=
  iprop(⌜Fits r P⌝ ∗ L.untilIPersAs s (Y.oblN.@k) k (leftCode L P) (Y.left t) (Y.goal t))

variable (Y : Spec L Tag s) (k : OblId) (t : Tag) (P : iProp B GF)

/-- The persistent part of a promise is persistent. -/
instance promisePers_persistent : Persistent (promisePers Y k t P) := by
  unfold promisePers; infer_instance

/-- The persistent part of a promise has the rank of a handle. -/
instance promisePers_hasRank : HasRank (promisePers Y k t P) (Rank.succ r) := by
  unfold promisePers; infer_instance

/-- A promise over the carrier is a promise over its left side. -/
theorem exists_promisePers :
    (∃ x : Carrier B GF r, promisePers Y k t (lift r x)) ⊣⊢ ∃ P, promisePers Y k t P := by
  constructor
  · iintro ⟨%x, H⟩
    iexists lift r x
    iexact H
  · iintro ⟨%P, H⟩
    unfold promisePers
    icases H with ⟨%hP, H⟩
    iexists repr r P
    rw [lift_repr hP]
    iframe H
    ipureintro
    exact hP

end Promises

/-! ### The registry -/

/-- What the registry holds of a node besides its children: a member thread's running handle. -/
def nodeHandle : Parent → iProp B GF
  | .thread j => thActive j
  | .obl _ => iprop(emp)

/-- What the registry holds of a node besides its children has the rank zero. -/
instance nodeHandle_hasRank (p : Parent) : HasRank (nodeHandle p : iProp B GF) Rank.zero := by
  cases p <;> unfold nodeHandle <;> infer_instance

/-! ### The nodes in the shape of the forest rule -/

/-- The nodes as the forest rule takes them: the thread nodes as a list, with their handles, and
the children of the registered promises. -/
theorem nodes_split {js : List ThreadId} {R : OblMap (Tag × Parent)} {C : ParentMap OblIds}
    {l : List (OblId × Tag)} (hwf : Wf js R C l) :
    ([∗map] p ↦ K ∈ C, Par.kids p K ∗ nodeHandle p) ⊢@{iProp B GF}
      ([∗list] j ∈ nodeThreads C, thActive j ∗ thKids j (kidsOf C (.thread j))) ∗
      [∗map] k ↦ _x ∈ R, oblKids k (kidsOf C (.obl k)) := by
  let Ψt : ThreadId → iProp B GF := fun j => iprop(thActive j ∗ thKids j (kidsOf C (.thread j)))
  let Ψo : OblId → iProp B GF := fun k => oblKids k (kidsOf C (.obl k))
  let ks := (FiniteMap.toList C).map Prod.fst
  have hsplit : ([∗map] p ↦ K ∈ C, iprop(Par.kids p K ∗ nodeHandle p)) ⊢
      ([∗list] p ∈ ks, (threadOf p).elim iprop(emp) Ψt) ∗
      [∗list] p ∈ ks, (oblOf p).elim iprop(emp) Ψo := by
    rw [BigSepL.bigSepL_map, BigSepL.bigSepL_map]
    refine .trans ?_ BigSepL.bigSepL_sep_eqv.1
    refine BigSepL.bigSepL_mono fun {_ pK} hpK => ?_
    obtain ⟨p, K⟩ := pK
    have hK : get? C p = some K := toList_get.1 (List.mem_of_getElem? hpK)
    cases p with
    | thread j =>
      simp only [threadOf, oblOf, Option.elim, nodeHandle, Ψt, kidsOf_of_get? hK]
      exact sep_comm.1.trans sep_emp.2
    | obl k =>
      simp only [threadOf, oblOf, Option.elim, nodeHandle, Ψo, kidsOf_of_get? hK]
      exact sep_emp.1.trans emp_sep.2
  have hperm : (ks.filterMap oblOf).Perm ((FiniteMap.toList R).map Prod.fst) := by
    refine (List.perm_ext_iff_of_nodup ?_ (toList_noDupKeys (m := R))).2 fun k => ?_
    · refine List.Nodup.filterMap ?_ (toList_noDupKeys (m := C))
      intro p p' k h h'
      cases p <;> cases p' <;> simp only [oblOf, Option.some.injEq, reduceCtorEq] at h h'
      subst h h'
      rfl
    · rw [List.mem_filterMap, List.mem_map]
      constructor
      · rintro ⟨p, hp, hk⟩
        obtain ⟨⟨p', K⟩, hpK, rfl⟩ := List.mem_map.1 hp
        cases p' with
        | thread _ => cases hk
        | obl k' =>
          obtain rfl : k' = k := Option.some.inj hk
          obtain ⟨x, hx⟩ := (hwf.obl_iff k').1 ⟨K, toList_get.1 hpK⟩
          exact ⟨(k', x), toList_get.2 hx, rfl⟩
      · rintro ⟨⟨k', x⟩, hkx, rfl⟩
        obtain ⟨K, hK⟩ := (hwf.obl_iff k').2 ⟨x, toList_get.1 hkx⟩
        exact ⟨.obl k', List.mem_map.2 ⟨(.obl k', K), toList_get.2 hK, rfl⟩, rfl⟩
  refine hsplit.trans (sep_mono ?_ ?_)
  · exact (BiEntails.of_eq (BigSepL.bigSepL_filterMap threadOf (Φ := Ψt) (l := ks))).2
  · refine (BiEntails.of_eq (BigSepL.bigSepL_filterMap oblOf (Φ := Ψo) (l := ks))).2.trans ?_
    refine (BigSepL.bigSepL_perm hperm).1.trans ?_
    rw [BigSepL.bigSepL_map]
    exact .rfl

/-- The nodes of distinct threads: their list has no duplicate. -/
theorem nodup_of_nodes (js : List ThreadId) :
    ([∗list] j ∈ js, thActive j ∗ thKids j ∅) ⊢@{iProp B GF} ⌜js.Nodup⌝ := by
  induction js with
  | nil => exact pure_intro List.nodup_nil
  | cons j js ih =>
    iintro ⟨⟨-, Hk⟩, Hjs⟩
    by_cases hj : j ∈ js
    · icases BigSepL.bigSepL_mem (Φ := fun j => iprop(thActive j ∗ thKids j ∅)) hj $$ Hjs
        with ⟨-, Hk'⟩
      iexfalso
      iapply Par.kids_excl (.thread j) _ _ $$ Hk Hk'
    · icases ih $$ Hjs with %hjs
      ipureintro
      exact List.nodup_cons.2 ⟨hj, hjs⟩

/-- A big separating conjunction over the first members' children's records. -/
theorem bigSepM_initKids {PROP : Type _} [BI PROP] {js : List ThreadId} (hjs : js.Nodup)
    (Φ : Parent → OblIds → PROP) :
    ([∗map] p ↦ K ∈ initKids js, Φ p K) ⊣⊢ [∗list] j ∈ js, Φ (.thread j) ∅ := by
  induction js with
  | nil => exact BigSepM.bigSepM_empty
  | cons j js ih =>
    obtain ⟨hj, hjs⟩ := List.nodup_cons.1 hjs
    have hfresh : get? (initKids js) (.thread j) = none :=
      get?_initKids_eq_none fun j' hj' h => hj (Parent.thread.inj h ▸ hj')
    exact (BigSepM.bigSepM_insert hfresh).trans (sep_congr .rfl (ih hjs))

section Registry
variable [Component (GenMap (GhostVarR (List Member))) B] [GhostMapIn Parent OblIds ParentMap B]
  [GhostMapIn OblId (Tag × Parent) OblMap B]
  [Component (GenMap (MonoList (DiscreteO (OblId × Tag)))) B]

section Live
variable {TyCode : Type 3} {El : Type 3 → TyCode → Type 3} [Connectives L El]

/-- The first-order part of a live registry at the tags `tags`, for the log `l`: half of the
record of the members, the authoritative records, the nodes and, for each registered promise, the
registry's half of its assignment and its layer. -/
def core (Y : Spec L Tag s) (γ : Names) (tags : OblMap Tag) (l : List (OblId × Tag)) :
    iProp B GF :=
  iprop(∃ (js : List ThreadId) (R : OblMap (Tag × Parent)) (C : ParentMap OblIds),
    ⌜Wf js R C l ∧ tagsOf R = tags⌝ ∗ members γ js ∗ recordAuth γ R ∗ kidsAuth γ C ∗
    ([∗map] p ↦ K ∈ C, Par.kids p K ∗ nodeHandle p) ∗
    ([∗map] k ↦ x ∈ R, Obl.assigned k (Qp.half 1) ∗ Wit.layer k (Y.layer x.1)))

/-- The first-order part of a live registry has the rank zero. -/
instance core_hasRank (Y : Spec L Tag s) (γ : Names) (tags : OblMap Tag)
    (l : List (OblId × Tag)) : HasRank (core Y γ tags l) Rank.zero := by
  unfold core; infer_instance

/-- The registry of a live group at the registered tags `tags`: the log, the first-order part,
and the persistent part of every promise of the log, its left side bound by the carrier. -/
def live (Y : Spec L Tag s) (γ : Names) (tags : OblMap Tag) : iProp B GF :=
  iprop(∃ l, logAuth γ l ∗ core Y γ tags l ∗
    [∗list] x ∈ l, ∃ y : Carrier B GF r, promisePers Y x.1 x.2 (lift r y))

/-- The live registry has the rank of a handle. -/
instance live_hasRank (Y : Spec L Tag s) (γ : Names) (tags : OblMap Tag) :
    HasRank (live Y γ tags) (Rank.succ r) := by
  unfold live; infer_instance

/-- The content of the registry's invariant at the knowledge `G`: the live registry with the
link at its tags, or the dead state. -/
def content (Y : Spec L Tag s) (γ : Names) : L.PredK := fun G =>
  iprop((∃ tags, live Y γ tags ∗ (Y.link tags).pred G) ∨ Y.dead.pred G)

/-- The reading of the content: the reading of the group's readings. -/
def spec (Y : Spec L Tag s) : TrProp (EventCfg Expr State Event) :=
  Y.toReadings.spec

end Live

section Codes
variable {Ops : TyOps.{2}} [Connectives L (Ty.El (Ops := Ops))] [FragmentIn handles.{3} S]
  [Handles L]

/-- The persistent part of a promise has a code. -/
instance promisePers_hasCode (Y : Spec L Tag s) (k : OblId) (t : Tag) (P : iProp B GF) :
    HasCode L (promisePers Y k t P) := by
  unfold promisePers; infer_instance

/-- The live registry has a code: its left sides are bound by the quantifier over the carrier. -/
instance live_hasCode (Y : Spec L Tag s) (γ : Names) (tags : OblMap Tag) :
    HasCode L (live Y γ tags) := by
  unfold live; infer_instance

/-- The code of the content of the registry's invariant. -/
def contentCode (Y : Spec L Tag s) (γ : Names) : Code L :=
  code((∃ tags : OblMap Tag, ↑(live Y γ tags) ∗ Y.link tags) ∨ Y.dead)

/-- The code of the content means the content. -/
instance contentCode_means (Y : Spec L Tag s) (γ : Names) :
    (contentCode Y γ).Means (content Y γ) :=
  ⟨rfl⟩

/-- The registry: the always of its content at the level above the promises', registered with
the reading `spec Y`. -/
def registry (Y : Spec L Tag s) (γ : Names) : iProp B GF :=
  L.alwaysIAs (Ordinal.succ s) Y.regN (contentCode Y γ) (spec Y)

/-- The registry is persistent. -/
instance registry_persistent (Y : Spec L Tag s) (γ : Names) : Persistent (registry Y γ) := by
  unfold registry; infer_instance

/-- The registry has the rank of a handle. -/
instance registry_hasRank (Y : Spec L Tag s) (γ : Names) :
    HasRank (registry Y γ) (Rank.succ r) := by
  unfold registry; infer_instance

/-- The registry has a code, as an always. -/
instance registry_hasCode (Y : Spec L Tag s) (γ : Names) : HasCode L (registry Y γ) := by
  unfold registry; infer_instance

end Codes

/-! ### Opening and closing -/

section Opening
variable {Ops : TyOps.{2}} [Connectives L (Ty.El (Ops := Ops))] [FragmentIn handles.{3} S]
  [Handles L] {Y : Spec L Tag s} {γ : Names} {G : L.Know} {E : NSet Name}

/-- The registry opened: the live registry with the link at its tags, or the dead state; the
closing takes either. -/
theorem registry_acc (hN : ↑Y.regN ⊆ E) :
    registry Y γ ⊢ L.fupdAt G E (E \ ↑Y.regN)
      iprop(((∃ tags, live Y γ tags ∗ (Y.link tags).pred G) ∨ Y.dead.pred G) ∗
        (((∃ tags, live Y γ tags ∗ (Y.link tags).pred G) ∨ Y.dead.pred G) -∗
          L.fupdAt G (E \ ↑Y.regN) E emp)) := by
  unfold registry
  exact Level.alwaysIAs_acc (P := content Y γ) hN

end Opening

/-! ### The guarantee -/

section Guarantee
variable {TyCode : Type 3} {El : Type 3 → TyCode → Type 3} [Connectives L El] {Y : Spec L Tag s}
  {γ : Names} {G : L.Know}

/-- The live registry gives, for each registered tag, the whole until of the promise, registered
with the tag's readings, with a left side that fits at the rank of the level. -/
theorem live_untils {tags : OblMap Tag} :
    live Y γ tags ⊢ ∀ k t, ⌜get? tags k = some t⌝ →
      ∃ P, L.untilIAs s (Y.oblN.@k) k 1 (leftCode L P) (Y.left t) (Y.goal t) := by
  unfold live core
  iintro ⟨%l, -, ⟨%js, %R, %C, %⟨hwf, htags⟩, -, -, -, -, HR⟩, #HB⟩
  iintro %k %t %hk
  subst htags
  rw [get?_tagsOf] at hk
  obtain ⟨⟨t', p⟩, hkR, ht⟩ := Option.map_eq_some_iff.1 hk
  cases ht
  icases BigSepM.bigSepM_lookup (Φ := fun k x => iprop(Obl.assigned k (Qp.half 1) ∗
    Wit.layer k (Y.layer x.1))) hkR $$ HR with ⟨Oa, -⟩
  ihave #U := BigSepL.bigSepL_mem (Φ := fun x : OblId × Tag => iprop(∃ y : Carrier B GF r,
    promisePers Y x.1 x.2 (lift r y))) (hwf.mem_log k _ p hkR) $$ HB
  unfold promisePers
  icases U with ⟨%y, %-, #U⟩
  iexists lift r y
  rw [Level.untilIAs_unfold]
  iframe Oa U

/-- The content of the registry guarantees its reading at the level above the promises'. -/
theorem guarAt_content : ⊢ L.guarAt G (Ordinal.succ s) (content Y γ G) (spec Y) := by
  unfold content spec Readings.spec
  iapply guarAt_or $$ [] []
  · iapply guarAt_exists
    iintro %tags
    iapply guarAt_mono (P := iprop((Y.link tags).pred G ∗ live Y γ tags)) $$ []
    · imodintro
      iintro ⟨Hl, Hk⟩
      iframe Hl Hk
    iapply guarAt_sep $$ [] []
    · iapply guarAt_mono_level (Ordinal.le_succ s)
      iapply Y.guar_link tags G
    iapply guarAt_mono (P := iprop(∀ k t, ⌜get? tags k = some t⌝ →
        ∃ P, L.untilIAs s (Y.oblN.@k) k 1 (leftCode L P) (Y.left t) (Y.goal t))) $$ []
    · imodintro
      iapply live_untils
    iapply guarAt_forall
    iintro %k
    iapply guarAt_forall
    iintro %t
    iapply guarAt_imp
    iapply guarAt_exists_ghost
    iintro %P
    iapply Level.guar_untilIAs (Ordinal.lt_succ s)
  · iapply guarAt_mono_level (Ordinal.le_succ s)
    iapply Y.guar_dead G

end Guarantee

/-! ### Starting a group -/

section Start
variable {TyCode : Type 3} {El : Type 3 → TyCode → Type 3} [Connectives L El] {Y : Spec L Tag s}

/-- A registry in hand, not yet registered: no promise, the members `js` with their nodes, the
caller's half of the record of the members, and each member's children's record. -/
theorem alloc (js : List ThreadId) :
    ([∗list] j ∈ js, thActive j ∗ thKids j ∅) ⊢@{iProp B GF} |==> ∃ γ, live Y γ ∅ ∗
      members γ js ∗ [∗list] j ∈ js, kids γ (.thread j) ∅ := by
  iintro Hjs
  icases persistent_entails_left (nodup_of_nodes js) $$ Hjs with ⟨Hjs, %hjs⟩
  imod ghostVar_alloc_halves (B := B) (GF := GF) (js.map Member.mk) with ⟨%γm, Hm₁, Hm₂⟩
  imod ghostMap_alloc_empty (B := B) (GF := GF) (K := OblId) (V := Tag × Parent) with ⟨%γr, Hr⟩
  imod ghostMap_alloc (B := B) (GF := GF) (initKids js) with ⟨%γc, Hc, Hks⟩
  imod monoList_alloc (B := B) (GF := GF) ([] : List (OblId × Tag)) with ⟨%γl, Hl, -⟩
  imodintro
  iexists ⟨γm, γr, γc, γl⟩
  isplitr [Hm₂ Hks]
  · unfold live core
    iexists []
    unfold logAuth
    iframe Hl
    isplitl
    · iexists js, ∅, initKids js
      isplitr
      · ipureintro
        exact ⟨Wf.init, tagsOf_empty⟩
      unfold members recordAuth kidsAuth
      iframe Hm₁ Hr Hc
      isplitl [Hjs]
      · iapply (bigSepM_initKids hjs (fun p K => iprop(Par.kids p K ∗ nodeHandle p))).2
        iapply BigSepL.bigSepL_mono ?_ $$ Hjs
        intro _ j _
        exact sep_comm.1
      · iapply BigSepM.bigSepM_empty.2
        iempintro
    · iapply BigSepL.bigSepL_nil.2
      iempintro
  · unfold members
    iframe Hm₂
    unfold kids
    iapply (bigSepM_initKids hjs (fun p K => ghostMapElem (B := B) (GF := GF) γc (DFrac.own 1)
      p K)).1 $$ Hks

end Start

section Register
variable {Ops : TyOps.{2}} [Connectives L (Ty.El (Ops := Ops))] [FragmentIn handles.{3} S]
  [Handles L] {Y : Spec L Tag s} {γ : Names} {G : L.Know} {E : NSet Name}

/-- Registering a live registry with the link at its tags. -/
theorem register {tags : OblMap Tag} :
    live Y γ tags ⊢ (Y.link tags).pred G -∗ L.mupdAt G E E (registry Y γ) := by
  iintro Ho Hl
  unfold registry
  iapply Level.alwaysIAs_alloc $$ [] [Ho Hl]
  · iapply guarAt_content
  · unfold content
    ileft
    iexists tags
    iframe Ho Hl

/-- The registry guarantees the always of its reading at every level above its own. -/
theorem guar_registry {t : Ordinal.{0}} (hst : Ordinal.succ s < t) :
    ⊢ L.guarAt G t (registry Y γ) (□ₜ spec Y) := by
  unfold registry
  exact Level.guar_alwaysIAs hst

end Register

/-! ### Two operations without bookkeeping -/

section Operations
variable {TyCode : Type 3} {El : Type 3 → TyCode → Type 3} [Connectives L El] {Y : Spec L Tag s}
  {γ : Names} {tags : OblMap Tag}

/-- The layer of a registered promise, read from the live registry. -/
theorem layer_lookup {k : OblId} {t : Tag} (hk : get? tags k = some t) :
    live Y γ tags ⊢ live Y γ tags ∗ Wit.layer k (Y.layer t) := by
  refine persistent_entails_left ?_
  unfold live core
  iintro ⟨%l, -, ⟨%js, %R, %C, %⟨hwf, htags⟩, -, -, -, -, HR⟩, -⟩
  subst htags
  rw [get?_tagsOf] at hk
  obtain ⟨⟨t', p⟩, hkR, ht⟩ := Option.map_eq_some_iff.1 hk
  cases ht
  icases BigSepM.bigSepM_lookup (Φ := fun k x => iprop(Obl.assigned k (Qp.half 1) ∗
    Wit.layer k (Y.layer x.1))) hkR $$ HR with ⟨-, H⟩
  iexact H

/-- Lending the children of a node by its children's record, which stays with the caller: the
model's children predicate out, and back unchanged. -/
theorem kids_lend {p : Parent} {K : OblIds} :
    live Y γ tags ⊢ kids γ p K -∗
      Par.kids p K ∗ (Par.kids p K -∗ live Y γ tags ∗ kids γ p K) := by
  unfold live core
  iintro ⟨%l, Hlog, ⟨%js, %R, %C, %hwf, Hm, HR, HC, HN, HP⟩, HB⟩ Hk
  icases kids_lookup $$ HC Hk with %hK
  icases (BigSepM.bigSepM_lookup_acc (Φ := fun p K => iprop(Par.kids p K ∗ nodeHandle p))
    hK).1 $$ HN with ⟨⟨Kp, Hh⟩, HN⟩
  iframe Kp
  iintro Kp
  iframe Hk
  iexists l
  iframe Hlog HB
  iexists js, R, C
  iframe %hwf Hm HR HC HP
  iapply HN
  iframe Kp Hh

end Operations

end Registry

end CrashRegistry
end Lantana
