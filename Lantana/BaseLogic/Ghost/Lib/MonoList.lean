/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.BaseLogic.Ghost.Own
public import Iris.Algebra.Lib.MonoList
public import Iris.BI.Lib.Fractional

/-! # Ghost state for append-only lists

The authority `γ ↪●ML{dq} l` over a list that only grows, the persistent prefixes `γ ↪◯ML l`
and the persistent entries `γ ↪◯ML[i] a`, through `iOwn` at the camera
`MonoList (DiscreteO α)` of a `MonoListG G α` signature. Names and statements are those of
Iris-Lean's `Iris/BI/Lib/MonoList.lean`, over `IProp I (GRes G) F`. -/

@[expose] public noncomputable section

namespace Lantana

open Iris BI MonoList NoStepIndex Ghost

universe u

/-- The camera of append-only lists of `α` is in the signature `G`. -/
class MonoListG (G : GSig.{u}) (α : Type _) where
  elem : ElemG G (MonoList (DiscreteO α))

attribute [reducible, instance] MonoListG.elem

namespace MonoList

variable {I : Type u} [Rank I] {F : Type u → Type u} [∀ X, UCMRA (F X)] {G : GSig.{u}} {α : Type _}
  [MonoListG G α]

/-! ## Helper functions -/

theorem map_mk_inj : ∀ {l1 l2 : List α}, l1.map DiscreteO.mk = l2.map DiscreteO.mk → l1 = l2
  | [], [], _ => rfl
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | _ :: _, _ :: _, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [DiscreteO.eqv_inj h.1, map_mk_inj h.2]

theorem map_mk_prefix {l1 l2 : List α} (h : l1.map DiscreteO.mk <+: l2.map DiscreteO.mk) :
    l1 <+: l2 := by
  obtain ⟨t, ht⟩ := h
  obtain ⟨a, b, rfl, ha, _⟩ := List.map_eq_append_iff.mp ht.symm
  exact ⟨b, by rw [map_mk_inj ha]⟩

theorem prefix_getElem? {l1 l2 : List α} {i : Nat} {a : α} (h : l1 <+: l2)
    (hi : l1[i]? = some a) : l2[i]? = some a := by
  obtain ⟨t, rfl⟩ := h
  grind

/-! ## Definitions -/

/-- The fraction `dq` of the authority of `γ`, at `l`. -/
def auth_own (γ : GName) (dq : DFrac) (l : List α) : IProp I (GRes G) F :=
  iOwn (E := MonoListG.elem) γ (auth dq (l.map DiscreteO.mk))

/-- The list of `γ` extends `l`. -/
def lb_own (γ : GName) (l : List α) : IProp I (GRes G) F :=
  iOwn (E := MonoListG.elem) γ (lb (l.map DiscreteO.mk))

notation γ " ↪●ML{" dq "} " l => auth_own γ dq l
notation γ " ↪●ML " l => auth_own γ (DFrac.own 1) l
notation γ " ↪●ML□ " l => auth_own γ DFrac.discard l
notation γ " ↪◯ML " l => lb_own γ l

/-- The entry `i` of the list of `γ` is `a`. -/
def idx_own (γ : GName) (i : Nat) (a : α) : IProp I (GRes G) F := iprop%
  ∃ l, ⌜l[i]? = some a⌝ ∗ lb_own γ l

notation γ " ↪◯ML[" i "] " a => idx_own γ i a

/-! ## Instances -/

instance {γ : GName} {l : List α} : Persistent (PROP := IProp I (GRes G) F) (γ ↪●ML□ l) := by
  unfold auth_own
  infer_instance

instance {γ : GName} {l : List α} : Persistent (PROP := IProp I (GRes G) F) (γ ↪◯ML l) := by
  unfold lb_own
  infer_instance

instance {γ : GName} {i : Nat} {a : α} :
    Persistent (PROP := IProp I (GRes G) F) (γ ↪◯ML[i] a) := by
  unfold idx_own
  infer_instance

instance {γ : GName} {l : List α} :
    Fractional (PROP := IProp I (GRes G) F) (fun q : Qp => γ ↪●ML{.own q} l) where
  fractional p q := by
    unfold auth_own
    rw [← iOwn_op.to_eq]
    exact (congrArg (iOwn _) (auth_dfrac_op (.own p) (.own q) _)).to_bi

instance {γ : GName} {l : List α} {ioΦ ioq : ProofMode.InOut} (q : Qp) :
    AsFractional (PROP := IProp I (GRes G) F) (γ ↪●ML{.own q} l) ioΦ (γ ↪●ML{.own ·} l) ioq q
    where
  as_fractional := .rfl
  as_fractional_fractional := inferInstance

/-! ## Agreement -/

theorem auth_own_agree (γ : GName) (dq1 dq2 : DFrac) (l1 l2 : List α) :
    ⊢@{IProp I (GRes G) F} (γ ↪●ML{dq1} l1) -∗ (γ ↪●ML{dq2} l2) -∗
      ⌜✓ (dq1 • dq2) ∧ l1 = l2⌝ := by
  unfold auth_own
  iintro H1 H2
  icases iOwn_valid_op $$ [$H1 $H2] with %Hvalid
  ipureintro
  obtain ⟨hdq, hl⟩ := (auth_dfrac_op_valid ..).mp Hvalid
  exact ⟨hdq, map_mk_inj hl⟩

theorem auth_own_exclusive (γ : GName) (l1 l2 : List α) :
    ⊢@{IProp I (GRes G) F} (γ ↪●ML l1) -∗ (γ ↪●ML l2) -∗ False := by
  unfold auth_own
  iintro H1 H2
  icases iOwn_valid_op $$ [$H1 $H2] with %Hvalid
  ipureintro
  exact (auth_op_valid ..).mp Hvalid

theorem auth_lb_own_valid (γ : GName) (dq : DFrac) (l1 l2 : List α) :
    ⊢@{IProp I (GRes G) F} (γ ↪●ML{dq} l1) -∗ (γ ↪◯ML l2) -∗ ⌜✓ dq ∧ l2 <+: l1⌝ := by
  unfold auth_own lb_own
  iintro H1 H2
  icases iOwn_valid_op $$ [$H1 $H2] with %Hvalid
  ipureintro
  obtain ⟨hdq, hpre⟩ := (both_dfrac_valid ..).mp Hvalid
  exact ⟨hdq, map_mk_prefix hpre⟩

theorem lb_own_valid (γ : GName) (l1 l2 : List α) :
    ⊢@{IProp I (GRes G) F} (γ ↪◯ML l1) -∗ (γ ↪◯ML l2) -∗ ⌜l1 <+: l2 ∨ l2 <+: l1⌝ := by
  unfold lb_own
  iintro H1 H2
  icases iOwn_valid_op $$ [$H1 $H2] with %Hvalid
  ipureintro
  exact (lb_op_valid ..).mp Hvalid |>.imp map_mk_prefix map_mk_prefix

theorem idx_agree (γ : GName) (i : Nat) (a1 a2 : α) :
    ⊢@{IProp I (GRes G) F} (γ ↪◯ML[i] a1) -∗ (γ ↪◯ML[i] a2) -∗ ⌜a1 = a2⌝ := by
  unfold idx_own
  iintro H1 H2
  icases H1 with ⟨%l1, %Hl1, H1⟩
  icases H2 with ⟨%l2, %Hl2, H2⟩
  icases lb_own_valid γ l1 l2 $$ H1 H2 with %Hpre
  ipureintro
  grind [prefix_getElem?]

theorem auth_idx_lookup (γ : GName) (dq : DFrac) (l : List α) (i : Nat) (a : α) :
    ⊢@{IProp I (GRes G) F} (γ ↪●ML{dq} l) -∗ (γ ↪◯ML[i] a) -∗ ⌜l[i]? = some a⌝ := by
  unfold idx_own
  iintro H1 H2
  icases H2 with ⟨%l1, %Hl1, H2⟩
  icases auth_lb_own_valid γ dq l l1 $$ H1 H2 with %Hpre
  ipureintro
  exact prefix_getElem? Hpre.2 Hl1

/-! ## Snapshots -/

theorem lb_own_get (γ : GName) (dq : DFrac) (l : List α) :
    ⊢@{IProp I (GRes G) F} (γ ↪●ML{dq} l) -∗ (γ ↪◯ML l) := by
  unfold auth_own lb_own
  iintro H
  iapply iOwn_ord_mono $$ H
  exact MonoList.ord ..

theorem lb_own_le (γ : GName) {l : List α} (l' : List α) (h : l' <+: l) :
    ⊢@{IProp I (GRes G) F} (γ ↪◯ML l) -∗ (γ ↪◯ML l') := by
  unfold lb_own
  iintro H
  iapply iOwn_ord_mono $$ H
  exact MonoList.lb_mono_ord (h.map _)

theorem lb_own_nil (γ : GName) : ⊢@{IProp I (GRes G) F} |==> (γ ↪◯ML ([] : List α)) := by
  unfold lb_own
  rw [List.map_nil]
  iapply iOwn_unit

theorem idx_own_get (γ : GName) {l : List α} (i : Nat) (a : α) (h : l[i]? = some a) :
    ⊢@{IProp I (GRes G) F} (γ ↪◯ML l) -∗ (γ ↪◯ML[i] a) := by
  unfold idx_own
  iintro H
  iexists l
  iframe H %h

/-! ## Allocation and updates -/

theorem own_alloc (l : List α) :
    ⊢@{IProp I (GRes G) F} |==> ∃ γ, (γ ↪●ML l) ∗ (γ ↪◯ML l) := by
  unfold auth_own lb_own
  imod iOwn_alloc (A := MonoList (DiscreteO α))
      (●ML (l.map DiscreteO.mk) • ◯ML (l.map DiscreteO.mk)) with ⟨%γ, H⟩
  · exact (both_valid ..).mpr List.prefix_rfl
  imodintro
  iexists γ
  icases iOwn_op $$ H with ⟨$, $⟩

theorem auth_own_update (γ : GName) {l : List α} (l' : List α) (h : l <+: l') :
    ⊢@{IProp I (GRes G) F} (γ ↪●ML l) ==∗ (γ ↪●ML l') ∗ (γ ↪◯ML l') := by
  iintro H
  ihave >Hauth : |==> (γ ↪●ML l') $$ [H]
  · unfold auth_own
    iapply iOwn_update $$ H
    exact update _ (h.map _)
  · ihave #$ := lb_own_get $$ Hauth
    iframe

theorem auth_own_update_app (γ : GName) {l : List α} (l' : List α) :
    ⊢@{IProp I (GRes G) F} (γ ↪●ML l) ==∗ (γ ↪●ML (l ++ l')) ∗ (γ ↪◯ML (l ++ l')) :=
  auth_own_update γ (l ++ l') (List.prefix_append ..)

theorem auth_own_persist (γ : GName) (dq : DFrac) (l : List α) :
    ⊢@{IProp I (GRes G) F} (γ ↪●ML{dq} l) ==∗ (γ ↪●ML□ l) := by
  unfold auth_own
  iintro H
  iapply iOwn_update $$ H
  exact auth_persist dq (l.map DiscreteO.mk)

theorem auth_own_unpersist (γ : GName) (l : List α) :
    ⊢@{IProp I (GRes G) F} (γ ↪●ML□ l) ==∗ ∃ q, γ ↪●ML{DFrac.own q} l := by
  unfold auth_own
  iintro H
  imod iOwn_updateP (auth_unpersist _) $$ H with ⟨%a, %⟨q, rfl⟩, H⟩
  iexists q
  iframe

/-! ## Ranks -/

/-- The authority has the least rank. -/
instance auth_own_hasRank (γ : GName) (dq : DFrac) (l : List α) :
    HasRank (MonoList.auth_own γ dq l : IProp I (GRes G) F) Rank.zero := by
  unfold MonoList.auth_own; infer_instance

/-- A prefix has the least rank. -/
instance lb_own_hasRank (γ : GName) (l : List α) :
    HasRank (MonoList.lb_own γ l : IProp I (GRes G) F) Rank.zero := by
  unfold MonoList.lb_own; infer_instance

/-- An entry has the least rank. -/
instance idx_own_hasRank (γ : GName) (i : Nat) (a : α) :
    HasRank (MonoList.idx_own γ i a : IProp I (GRes G) F) Rank.zero := by
  unfold MonoList.idx_own; infer_instance

end MonoList

end Lantana

end
