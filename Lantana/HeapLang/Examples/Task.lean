/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Examples.Lib

/-! # Stored tasks, and classes of tasks

**A stored task** is the floor of its judgment over a family `X` of judgments (client code
against the library that stores it, or the plain judgment `lwpFamily`): `taskAt X ℓt μ f a K`,
the run of `f a` that discharges `K` with fuel at the layer `ℓt`, and `isTask r X ℓ f a K`, the
floor at the rank `r` of `taskAt` below the layer `ℓ`; both are monotone in `X`.

**Classes of tasks** (used by the task queue with units). A class `TaskPred GF ι` relates an
index, a resource, a function, an argument and the obligations the task discharges.
`TaskClass F` is the greatest fixed point of a monotone operator `F` on classes
(`TaskClass.contract`, `taskClass_of_contract`, `taskClass_coind`). For the index `Layer`: the
triple of a task with its resource `taskAtRes`, the operator `TaskContract r Perm` (the resource
fits at `r`, the triple holds from the permission `Perm`), and a task of a class with its
resource, `isTaskOf`, whose rank is `r` by `fits_isTaskOf`.
-/

@[expose] public noncomputable section

namespace Lantana.HeapLang.Examples.Task

open Iris Iris.BI NoStepIndex Lantana Lantana.HeapLang Lantana.Language
open scoped Lantana.Measure Ordinals.Ordinal NoStepIndex.Lattice

/-! ## Stored tasks -/

section Stored
variable {GF : WorldSig} {Idx : Type} [InvGS GF] [InvDomain GF] [ModelGS Idx GF] [HeapGS GF]
  [FairChoices Idx]

/-- The family of the plain judgment. -/
abbrev lwpFamily : lwp.Hyp Exp Val GF := fun (i, E, e, Φ) => lWP e @ i; E {{ Φ }}

/-- The judgment of a task `f a` that discharges `K`, in the family `X`: with the node and the
bill `G` of its thread and `μ` units of fuel at the layer `ℓt` for each of `G`, `f a` runs at
`⊤` and gives the node and the bill back. -/
def taskAt (X : lwp.Hyp Exp Val GF) (ℓt : Layer) (μ : Measure) (f a : Val) (K : OblIds) :
    IProp GF :=
  iprop(∀ (i : ThreadId) (G : OblIds) (p : Parent) (K' : OblIds) (C : List ECtxItem),
    threadExpr i C hl(v(&f) v(&a)) ∗ thKids i G ∗ thCarriers i G ∗
        ([∗set] g ∈ G, Obl.fuel g ℓt μ) ∗ Par.kids p K' ∗ ⌜K ⊆ K'⌝ -∗
      X (i, ⊤, hl(v(&f) v(&a)), fun rv => iprop(threadExpr i C hl(v(&rv)) ∗ thKids i G ∗
        thCarriers i G ∗ Par.kids p (K' \ K))))

omit [InvGS GF] [InvDomain GF] [FairChoices Idx] in
theorem taskAt_mono {X Y : lwp.Hyp Exp Val GF} (h : X ≤ Y) (ℓt : Layer) (μ : Measure)
    (f a : Val) (K : OblIds) : taskAt X ℓt μ f a K ⊢ taskAt Y ℓt μ f a K :=
  forall_mono fun _ => forall_mono fun _ => forall_mono fun _ => forall_mono fun _ =>
    forall_mono fun _ => wand_mono_right (Lattice.pi_le_iff_entails.1 h _)

/-- A task `f a` below the layer `ℓ`: its fuel is at a layer `ℓt < ℓ`, and it is stored as the
floor at `r` of its judgment in `X`. -/
def isTask (r : GF.I) (X : lwp.Hyp Exp Val GF) (ℓ : Layer) (f a : Val) (K : OblIds) :
    IProp GF :=
  iprop(∃ ℓt : Layer, ⌜ℓt < ℓ⌝ ∗ ∃ μ : Measure, floor r (taskAt X ℓt μ f a K))

instance isTask_hasRank (r : GF.I) (X : lwp.Hyp Exp Val GF) (ℓ : Layer) (f a : Val)
    (K : OblIds) : HasRank (isTask r X ℓ f a K) r := by
  unfold isTask; infer_instance

omit [InvGS GF] [InvDomain GF] [FairChoices Idx] in
theorem isTask_mono (r : GF.I) {X Y : lwp.Hyp Exp Val GF} (h : X ≤ Y) (ℓ : Layer) (f a : Val)
    (K : OblIds) : isTask r X ℓ f a K ⊢ isTask r Y ℓ f a K :=
  exists_mono fun _ => sep_mono_right <| exists_mono fun _ =>
    floor_mono (taskAt_mono h _ _ f a K)

end Stored

/-! ## Greatest fixed points of classes of tasks -/

section Class
variable {GF : WorldSig} {ι : Type _}

/-- A class of tasks over the index `ι`: the index, the resource, the function, the argument
and the obligations of a task. -/
abbrev TaskPred (GF : WorldSig) (ι : Type _) := ι → IProp GF → Val → Val → OblIds → Prop

/-- Every task of `J` is in `J'`. -/
def TaskPred.Subset (J J' : TaskPred GF ι) : Prop :=
  ∀ x P f a K, J x P f a K → J' x P f a K

/-- The operator `F` on classes of tasks is monotone. -/
def TaskPred.Mono (F : TaskPred GF ι → TaskPred GF ι) : Prop :=
  ∀ J J', TaskPred.Subset J J' → TaskPred.Subset (F J) (F J')

/-- The greatest fixed point of `F`: the union of its post-fixed points. -/
def TaskClass (F : TaskPred GF ι → TaskPred GF ι) (x : ι) (P : IProp GF) (f a : Val)
    (K : OblIds) : Prop :=
  ∃ J : TaskPred GF ι, TaskPred.Subset J (F J) ∧ J x P f a K

variable {F : TaskPred GF ι → TaskPred GF ι}

theorem subset_taskClass {J : TaskPred GF ι} (hJ : TaskPred.Subset J (F J)) :
    TaskPred.Subset J (TaskClass F) :=
  fun _ _ _ _ _ h => ⟨J, hJ, h⟩

/-- A task of the class satisfies the operator at the class. -/
theorem TaskClass.contract (hF : TaskPred.Mono F) {x : ι} {P : IProp GF} {f a : Val}
    {K : OblIds} (h : TaskClass F x P f a K) : F (TaskClass F) x P f a K :=
  let ⟨J, hJ, hx⟩ := h
  hF J (TaskClass F) (subset_taskClass hJ) _ _ _ _ _ (hJ _ _ _ _ _ hx)

/-- A task that satisfies the operator at the class is in the class. -/
theorem taskClass_of_contract (hF : TaskPred.Mono F) {x : ι} {P : IProp GF} {f a : Val}
    {K : OblIds} (h : F (TaskClass F) x P f a K) : TaskClass F x P f a K :=
  subset_taskClass (J := F (TaskClass F))
    (hF _ _ fun _ _ _ _ _ h' => TaskClass.contract hF h') _ _ _ _ _ h

/-- Coinduction: a class whose tasks satisfy the operator at the union of the class and
`TaskClass F` is contained in `TaskClass F`. -/
theorem taskClass_coind (hF : TaskPred.Mono F) {J : TaskPred GF ι}
    (hJ : TaskPred.Subset J (F fun x P f a K => J x P f a K ∨ TaskClass F x P f a K)) :
    TaskPred.Subset J (TaskClass F) :=
  fun _ _ _ _ _ h =>
    subset_taskClass (J := fun x P f a K => J x P f a K ∨ TaskClass F x P f a K)
      (fun x P f a K h' => h'.elim (hJ x P f a K) fun h'' =>
        hF _ _ (fun _ _ _ _ _ => .inr) _ _ _ _ _ (TaskClass.contract hF h''))
      _ _ _ _ _ (.inl h)

/-- The resource of a task of the class fits where the operator says it does. -/
theorem TaskClass.fits {r : GF.I} (hF : ∀ J x P f a K, F J x P f a K → Fits r P) {x : ι}
    {P : IProp GF} {f a : Val} {K : OblIds} (h : TaskClass F x P f a K) : Fits r P :=
  let ⟨J, hJ, hx⟩ := h
  hF J x P f a K (hJ _ _ _ _ _ hx)

/-- A task `f a` of the class `J` below the layer `ℓ`, with its resource. -/
def isTaskOf (J : TaskPred GF Layer) (ℓ : Layer) (f a : Val) (K : OblIds) : IProp GF :=
  iprop(∃ (ℓt : Layer) (P : IProp GF), ⌜ℓt < ℓ⌝ ∗ ⌜J ℓt P f a K⌝ ∗ P)

theorem isTaskOf_mono {J J' : TaskPred GF Layer} (h : TaskPred.Subset J J') (ℓ : Layer)
    (f a : Val) (K : OblIds) : isTaskOf J ℓ f a K ⊢ isTaskOf J' ℓ f a K := by
  unfold isTaskOf
  iintro ⟨%ℓt, %P, %hlt, %hJ, HP⟩
  iexists ℓt, P
  iframe HP
  ipureintro
  exact ⟨hlt, h _ _ _ _ _ hJ⟩

theorem fits_isTaskOf {r : GF.I} {J : TaskPred GF Layer}
    (h : ∀ ℓt P f a K, J ℓt P f a K → Fits r P) (ℓ : Layer) (f a : Val) (K : OblIds) :
    Fits r (isTaskOf J ℓ f a K) :=
  Fits.exists fun _ => Fits.exists fun _ =>
    fits_pure_sep fun _ => fits_pure_sep fun hJ => h _ _ _ _ _ hJ

end Class

/-! ## The triple of a task, and the contract relative to a permission -/

section Contract
variable {GF : WorldSig} {Idx : Type} [InvGS GF] [InvDomain GF] [ModelGS Idx GF] [HeapGS GF]
  [FairChoices Idx]

/-- The triple of a task `f a` that discharges `K`: with the node and the bill `G` of its
thread, `μ` units of fuel at the layer `ℓt` for each of `G` and the resource `P`, it gives the
node and the bill back. -/
def taskAtRes (ℓt : Layer) (μ : Measure) (P : IProp GF) (f a : Val) (K : OblIds) : IProp GF :=
  iprop(∀ (i : ThreadId) (G : OblIds) (p : Parent) (K' : OblIds) (C : List ECtxItem),
    l{{{ threadExpr i C hl(v(&f) v(&a)) ∗ thKids i G ∗ thCarriers i G ∗
          ([∗set] g ∈ G, Obl.fuel g ℓt μ) ∗ Par.kids p K' ∗ ⌜K ⊆ K'⌝ ∗ P }}}
        hl(v(&f) v(&a)) @ i
      l{{{ (rv : Val), RET rv; threadExpr i C hl(&rv) ∗ thKids i G ∗ thCarriers i G ∗
        Par.kids p (K' \ K) }}})

instance taskAtRes_persistent (ℓt : Layer) (μ : Measure) (P : IProp GF) (f a : Val)
    (K : OblIds) : Persistent (taskAtRes ℓt μ P f a K) := by
  unfold taskAtRes; infer_instance

/-- The contract of the tasks of a class `J`, relative to the permission `Perm μp J` of a
measure `μp`: the resource fits at `r`, and for every `μp` the triple holds from the permission
at some measure. -/
def TaskContract (r : GF.I) (Perm : Measure → TaskPred GF Layer → IProp GF)
    (J : TaskPred GF Layer) (ℓt : Layer) (P : IProp GF) (f a : Val) (K : OblIds) : Prop :=
  Fits r P ∧ ∀ μp : Measure, ∃ μ : Measure, ⊢ Perm μp J -∗ taskAtRes ℓt μ P f a K

/-- The contract is monotone in the class if the permission is antitone. -/
theorem taskContract_mono {r : GF.I} {Perm : Measure → TaskPred GF Layer → IProp GF}
    (hPerm : ∀ μp J J', TaskPred.Subset J J' → Perm μp J' ⊢ Perm μp J) :
    TaskPred.Mono (TaskContract r Perm) := by
  intro J J' hJJ' ℓt P f a K ⟨hP, h⟩
  refine ⟨hP, fun μp => ?_⟩
  obtain ⟨μ, hμ⟩ := h μp
  refine ⟨μ, ?_⟩
  iintro HP
  iapply hμ
  iapply hPerm μp J J' hJJ'
  iexact HP

theorem TaskContract.fits {r : GF.I} {Perm : Measure → TaskPred GF Layer → IProp GF}
    {J : TaskPred GF Layer} {ℓt : Layer} {P : IProp GF} {f a : Val} {K : OblIds}
    (h : TaskContract r Perm J ℓt P f a K) : Fits r P :=
  h.1

/-- A task whose triple is valid with no permission is in the class, for every permission. -/
theorem taskClass_of_closed {r : GF.I} (Perm : Measure → TaskPred GF Layer → IProp GF)
    {ℓt : Layer} {P : IProp GF} {f a : Val} {K : OblIds} (hP : Fits r P)
    (h : ∃ μ : Measure, ⊢ taskAtRes ℓt μ P f a K) :
    TaskClass (TaskContract r Perm) ℓt P f a K := by
  obtain ⟨μ, hμ⟩ := h
  refine ⟨fun ℓt' P' f' a' K' => ℓt' = ℓt ∧ P' = P ∧ f' = f ∧ a' = a ∧ K' = K, ?_,
    rfl, rfl, rfl, rfl, rfl⟩
  rintro _ _ _ _ _ ⟨rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨hP, fun _ => ⟨μ, ?_⟩⟩
  iintro -
  iapply hμ

end Contract

end Lantana.HeapLang.Examples.Task
