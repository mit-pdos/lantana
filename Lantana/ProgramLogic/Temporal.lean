/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NoStepIndex.ProofMode.Namespaces
public import Lantana.ProgramLogic.Obligations.Defs
public import Lantana.ProgramLogic.Record

/-! # The temporal interpretation and the temporal tokens

The registry state under the bound `β` at the decoder `d` (`regState β d`), with the whole of its
base (`regStateFull β d`), is the interpretation of the temporal layer; with the history
interpretation it is what the program logic threads between steps (`historyTInterp`). Its entries
hold invariants at labels under the bound, the guarantees at their levels of the contents the
decoder reads at those labels, and records. The temporal tokens are the first-order handles of
registered entries: `alwaysIGuarAt` of an `always` entry, `untilIGuar` and its persistent part
`untilIGuarPers` of an `until` entry, `untilIDoneGuar` of a fulfilled until. They take the labels
of their contents and no decoder, so that a token means the same at every decoder; a rule that
reads a content takes the equation of the decoder at its label.
See `docs/adequacy.md`, §1.

## Main statements
`regEntryInterp`, `regStateFull`, `historyTInterp`, `historyTInterp_step`,
`regStateFull_register`, `alwaysIGuarAt`, `untilIGuar`, `untilIDoneGuar` -/

@[expose] public noncomputable section

namespace Lantana

open Iris Iris.BI Iris.ProofMode NoStepIndex
open Iris.ProgramLogic (Language)
open Lantana.Model
open Ordinals (Ordinal)

variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)]
  {U : Type 3 → Type 3} [InvIn GF U]
  {Expr State Event Val : Type} {Idx : Type} [ModelIn Idx B] [TraceIn Expr State Event B]

/-! ## The registry and its interpretation -/

/-- What the obligation invariant of an until at level `s` holds once discharged: the
registration of the record of its right property at the discharge. -/
def untilDischarged (s : Ordinal.{0}) (k : OblId) (G₂ : TrProp (EventCfg Expr State Event)) :
    iProp B GF :=
  iprop(∃ (n' i' j : Nat) (Ω' : Obligations), eventObl i' (n', Ω') k .discharged ∗
    regIdx j n' (.record s G₂))

instance untilDischarged_persistent (s : Ordinal.{0}) (k : OblId)
    (G₂ : TrProp (EventCfg Expr State Event)) :
    Persistent (untilDischarged s k G₂ : iProp B GF) := by
  unfold untilDischarged; infer_instance

/-- The discharge of an until has the rank zero. -/
instance untilDischarged_hasRank (s : Ordinal.{0}) (k : OblId)
    (G₂ : TrProp (EventCfg Expr State Event)) :
    HasRank (untilDischarged s k G₂ : iProp B GF) Rank.zero := by
  unfold untilDischarged; infer_instance

section Interp

variable [LProgramG B GF Expr State Event Val] [Language Expr State Event Val]
  [Crash Expr State Event Val] [Fairness.Assumptions Idx Expr State]

/-- The interpretation of a registry entry registered at `p`, under the bound `β` at the decoder
`d`: for `always`, an invariant at a label under the bound and the guarantee at `s` of what `d`
reads there; for `until`, an invariant at a label under the bound whose content is the obligation
variant of what `d` reads at a second label, and the guarantee at `s` of the latter; for
`record`, the record itself. -/
def regEntryInterp (β : Bound Ordinal.{2}) (d : Label Ordinal.{2} B GF U → iProp B GF) :
    Nat → RegEntry (EventCfg Expr State Event) → iProp B GF
  | _, .mark => iprop(True)
  | _, .always s N G => iprop(∃ c : Label Ordinal.{2} B GF U, ⌜RankIn c.1 β⌝ ∗
      invAt ↑N c.1 c.2 ∗ guarAt β d s (d c) G)
  | _, .until s N k G₁ G₂ => iprop(∃ c c₁ : Label Ordinal.{2} B GF U,
      ⌜RankIn c.1 β ∧ RankIn c₁.1 β ∧ d c = Obl.content k (d c₁) (untilDischarged s k G₂)⌝ ∗
      invAt ↑N c.1 c.2 ∗ guarAt β d s (d c₁) G₁)
  | p, .record s G => record β d s G p

/-- The registry state under `β` at `d`, whose entries are interpreted by `regEntryInterp`. -/
def regState (β : Bound Ordinal.{2}) (d : Label Ordinal.{2} B GF U → iProp B GF) : iProp B GF :=
  regStateWith (regEntryInterp β d)

/-- The interpretation of the temporal layer: the registry state and the whole of its base. -/
def regStateFull (β : Bound Ordinal.{2}) (d : Label Ordinal.{2} B GF U → iProp B GF) :
    iProp B GF :=
  iprop(regState β d ∗ ∃ m, regBase 1 m)

/-- What the program logic threads between steps and through model updates: the history
interpretation and the interpretation of the temporal layer. -/
def historyTInterp (β : Bound Ordinal.{2}) (d : Label Ordinal.{2} B GF U → iProp B GF)
    (h : List (HistEntry Expr State Event)) (n : Nat) (σ : State) (tp : ThreadPool Expr) :
    iProp B GF :=
  iprop(historyInterp h n σ tp ∗ regStateFull β d)

variable {β : Bound Ordinal.{2}} {d : Label Ordinal.{2} B GF U → iProp B GF}

theorem regEntryInterp_always_intro (p : Nat) (s : Ordinal.{0}) (N : Namespace)
    (c : Label Ordinal.{2} B GF U) [RankIn c.1 β] (G : TrProp (EventCfg Expr State Event)) :
    invAt ↑N c.1 c.2 ∗ guarAt β d s (d c) G ⊢ regEntryInterp β d p (.always s N G) := by
  unfold regEntryInterp
  iintro ⟨HI, HG⟩
  iexists c
  iframe HI HG
  ipureintro
  infer_instance

theorem regEntryInterp_until_intro (p : Nat) (s : Ordinal.{0}) (N : Namespace) (k : OblId)
    (c c₁ : Label Ordinal.{2} B GF U) [RankIn c.1 β] [RankIn c₁.1 β]
    (G₁ G₂ : TrProp (EventCfg Expr State Event))
    (hc : d c = Obl.content k (d c₁) (untilDischarged s k G₂)) :
    invAt ↑N c.1 c.2 ∗ guarAt β d s (d c₁) G₁ ⊢ regEntryInterp β d p (.until s N k G₁ G₂) := by
  unfold regEntryInterp
  iintro ⟨HI, HG⟩
  iexists c, c₁
  iframe HI HG
  ipureintro
  exact ⟨inferInstance, inferInstance, hc⟩

instance regEntryInterp_persistent (p : Nat) (e : RegEntry (EventCfg Expr State Event)) :
    Persistent (regEntryInterp β d p e) := by
  rcases e with _ | ⟨s, N, G⟩ | ⟨s, N, k, G₁, G₂⟩ | ⟨s, G⟩ <;> unfold regEntryInterp <;>
    infer_instance

instance regEntries_persistent (l : List (Nat × RegEntry (EventCfg Expr State Event))) :
    Persistent (regEntries (regEntryInterp β d) l) := by
  unfold regEntries; infer_instance

/-- Registering the entry `e` at the current position `n`, given its interpretation there. -/
theorem regStateFull_register (e : RegEntry (EventCfg Expr State Event))
    (h : List (HistEntry Expr State Event)) (n : Nat) (σ : State) (tp : ThreadPool Expr) :
    regStateFull β d ⊢
      (∀ st : HistEntry Expr State Event, histEvent n st -∗ regEntryInterp β d n e) -∗
      historyInterp h n σ tp ==∗
      historyInterp h n σ tp ∗ regStateFull β d ∗ ∃ j, regIdx j n e := by
  unfold regStateFull regState
  iintro ⟨TI, HB⟩ He HI
  imod regStateWith_register _ e h n σ tp $$ TI He HI with ⟨HI, TI, Hj⟩
  imodintro
  iframe HI TI HB Hj

/-- The state interpretation, handed out and given back unchanged. -/
theorem historyTInterp_acc (h : List (HistEntry Expr State Event)) (n : Nat) (σ : State)
    (tp : ThreadPool Expr) :
    historyTInterp β d h n σ tp ⊢ stateInterp σ (histEvents h) tp ∗
      (stateInterp σ (histEvents h) tp -∗ historyTInterp β d h n σ tp) := by
  unfold historyTInterp historyInterp
  iintro ⟨⟨%hh, Ha, Hs⟩, HT⟩
  iframe Hs
  iintro Hs
  iframe Ha Hs HT
  ipureintro
  exact hh

/-- A step from the current configuration: the state interpretation is handed out, and given back
after the step, the history grows by the entry of the step. -/
theorem historyTInterp_step (h : List (HistEntry Expr State Event)) (n : Nat) (σ : State)
    (tp : ThreadPool Expr) :
    historyTInterp β d h n σ tp ⊢ stateInterp σ (histEvents h) tp ∗
      ∀ (σ₂ : State) (tp₂ : ThreadPool Expr) (es : List Event),
        stateInterp σ₂ (histEvents h ++ es) tp₂ ==∗
          historyTInterp β d (h ++ [(σ₂, tp₂, es)]) (n + 1) σ₂ tp₂ := by
  unfold historyTInterp historyInterp
  iintro ⟨⟨%hh, Ha, Hs⟩, HT⟩
  have hne : h ≠ [] := fun he => by simp [he] at hh
  iframe Hs
  iintro %σ₂ %tp₂ %es Hs
  imod histAuth_append h [(σ₂, tp₂, es)] $$ Ha with Ha
  rw [histEvents_append_singleton hne]
  iframe Ha Hs HT
  ipureintro
  simp [hh.1]

end Interp

/-! ## The tokens -/

/-! ### `alwaysIGuarAt` -/

/-- The invariant at the label `c`, registered at a position `p` at the level `s` with the trace
property `G` of its content, beside the registration of the record of `G` at `p`. -/
@[irreducible]
def alwaysIGuarAt (s : Ordinal.{0}) (N : Namespace) (c : Label Ordinal.{2} B GF U)
    (G : TrProp (EventCfg Expr State Event)) : iProp B GF :=
  iprop(∃ (j j' p : Nat) (st : HistEntry Expr State Event),
    regIdx j p (.always s N G) ∗ regIdx j' p (.record s G) ∗ histEvent p st ∗
    invAt ↑N c.1 c.2)

theorem alwaysIGuarAt_unfold (s : Ordinal.{0}) (N : Namespace) (c : Label Ordinal.{2} B GF U)
    (G : TrProp (EventCfg Expr State Event)) :
    alwaysIGuarAt s N c G = iprop(∃ (j j' p : Nat) (st : HistEntry Expr State Event),
      regIdx j p (.always s N G) ∗ regIdx j' p (.record s G) ∗ histEvent p st ∗
      invAt ↑N c.1 c.2) := by
  unfold alwaysIGuarAt; rfl

instance alwaysIGuarAt_persistent (s : Ordinal.{0}) (N : Namespace)
    (c : Label Ordinal.{2} B GF U) (G : TrProp (EventCfg Expr State Event)) :
    Persistent (alwaysIGuarAt s N c G) := by
  rw [alwaysIGuarAt_unfold]; infer_instance

/-- The token has the rank of its invariant, above that of its label. -/
instance alwaysIGuarAt_hasRank (s : Ordinal.{0}) (N : Namespace) (c : Label Ordinal.{2} B GF U)
    (G : TrProp (EventCfg Expr State Event)) {t : Ordinal.{2}} [RankEq (Rank.succ c.1) t] :
    HasRank (alwaysIGuarAt s N c G) t := by
  rw [alwaysIGuarAt_unfold]; infer_instance

theorem alwaysIGuarAt_inv (s : Ordinal.{0}) (N : Namespace) (c : Label Ordinal.{2} B GF U)
    (G : TrProp (EventCfg Expr State Event)) : alwaysIGuarAt s N c G ⊢ invAt ↑N c.1 c.2 := by
  rw [alwaysIGuarAt_unfold]
  iintro ⟨%j, %j', %p, %st, -, -, -, HI⟩
  iexact HI

/-! ### `untilIGuar` -/

/-- The persistent part of an until on `k` with its invariant at the label `c`, read as `G₁`
until `G₂` at the level `s`: the registered entry, the invariant and the existence of `k`, the
state of `k` and the registration of the record of `G₁`, all at the registration position. -/
def untilIGuarPers (s : Ordinal.{0}) (N : Namespace) (k : OblId) (c : Label Ordinal.{2} B GF U)
    (G₁ G₂ : TrProp (EventCfg Expr State Event)) : iProp B GF :=
  iprop(∃ (j j' p : Nat) (st : HistEntry Expr State Event) (v : Nat) (Ω : Obligations)
      (fu : Fuel) (o : ThreadId),
    regIdx j p (.until s N k G₁ G₂) ∗ regIdx j' p (.record s G₁) ∗ histEvent p st ∗
    OSat.elem k ∗ invAt ↑N c.1 c.2 ∗ eventObl v (p, Ω) k (.assigned fu o))

instance untilIGuarPers_persistent (s : Ordinal.{0}) (N : Namespace) (k : OblId)
    (c : Label Ordinal.{2} B GF U) (G₁ G₂ : TrProp (EventCfg Expr State Event)) :
    Persistent (untilIGuarPers s N k c G₁ G₂) := by
  unfold untilIGuarPers; infer_instance

/-- The persistent part has the rank of its invariant, above that of its label. -/
instance untilIGuarPers_hasRank (s : Ordinal.{0}) (N : Namespace) (k : OblId)
    (c : Label Ordinal.{2} B GF U) (G₁ G₂ : TrProp (EventCfg Expr State Event)) {t : Ordinal.{2}}
    [RankEq (Rank.succ c.1) t] : HasRank (untilIGuarPers s N k c G₁ G₂) t := by
  unfold untilIGuarPers; infer_instance

theorem untilIGuarPers_inv (s : Ordinal.{0}) (N : Namespace) (k : OblId)
    (c : Label Ordinal.{2} B GF U) (G₁ G₂ : TrProp (EventCfg Expr State Event)) :
    untilIGuarPers s N k c G₁ G₂ ⊢ OSat.elem k ∗ invAt ↑N c.1 c.2 := by
  unfold untilIGuarPers
  iintro ⟨%j, %j', %p, %st, %v, %Ω, %fu, %o, -, -, -, He, HI, -⟩
  iframe He HI

/-- An until on `k` with its invariant at the label `c`, read as `G₁` until `G₂` at the level
`s`: the fraction `q` of the user's half of `k` and the persistent part. -/
@[irreducible]
def untilIGuar (s : Ordinal.{0}) (N : Namespace) (k : OblId) (q : Qp)
    (c : Label Ordinal.{2} B GF U) (G₁ G₂ : TrProp (EventCfg Expr State Event)) : iProp B GF :=
  iprop(Obl.assigned k q.half ∗ untilIGuarPers s N k c G₁ G₂)

theorem untilIGuar_unfold (s : Ordinal.{0}) (N : Namespace) (k : OblId) (q : Qp)
    (c : Label Ordinal.{2} B GF U) (G₁ G₂ : TrProp (EventCfg Expr State Event)) :
    untilIGuar s N k q c G₁ G₂ = iprop(Obl.assigned k q.half ∗ untilIGuarPers s N k c G₁ G₂) := by
  unfold untilIGuar; rfl

/-- The token has the rank of its invariant, above that of its label. -/
instance untilIGuar_hasRank (s : Ordinal.{0}) (N : Namespace) (k : OblId) (q : Qp)
    (c : Label Ordinal.{2} B GF U) (G₁ G₂ : TrProp (EventCfg Expr State Event)) {t : Ordinal.{2}}
    [RankEq (Rank.succ c.1) t] : HasRank (untilIGuar s N k q c G₁ G₂) t := by
  rw [untilIGuar_unfold]; infer_instance

instance untilIGuar_fractional (s : Ordinal.{0}) (N : Namespace) (k : OblId)
    (c : Label Ordinal.{2} B GF U) (G₁ G₂ : TrProp (EventCfg Expr State Event)) :
    Fractional (fun q => untilIGuar s N k q c G₁ G₂) where
  fractional p q := by
    simp only [untilIGuar_unfold]
    rw [Qp.half_add, ((Obl.assigned_fractional k).fractional p.half q.half).to_eq]
    constructor
    · iintro ⟨⟨A₁, A₂⟩, #U⟩
      isplitl [A₁]
      · iframe A₁ U
      · iframe A₂ U
    · iintro ⟨⟨A₁, #U⟩, ⟨A₂, -⟩⟩
      iframe A₁ A₂ U

instance untilIGuar_asFractional (s : Ordinal.{0}) (N : Namespace) (k : OblId) (q : Qp)
    (c : Label Ordinal.{2} B GF U) (G₁ G₂ : TrProp (EventCfg Expr State Event)) {ioΦ ioq} :
    AsFractional (untilIGuar s N k q c G₁ G₂) ioΦ (fun q => untilIGuar s N k q c G₁ G₂) ioq
      q where
  as_fractional := .rfl
  as_fractional_fractional := untilIGuar_fractional s N k c G₁ G₂

/-! ### `untilIDoneGuar` -/

/-- A fulfilled until on `k` with right formula `Q`; nothing is registered. -/
@[irreducible]
def untilIDoneGuar (k : OblId) (Q : iProp B GF) : iProp B GF :=
  iprop(Q ∗ Obl.discharged k)

theorem untilIDoneGuar_unfold (k : OblId) (Q : iProp B GF) :
    untilIDoneGuar k Q = iprop(Q ∗ Obl.discharged k) := by
  unfold untilIDoneGuar; rfl

instance untilIDoneGuar_persistent (k : OblId) (Q : iProp B GF) [Persistent Q] :
    Persistent (untilIDoneGuar k Q) := by
  rw [untilIDoneGuar_unfold]; infer_instance

/-- A fulfilled until has the rank of its right formula. -/
instance untilIDoneGuar_hasRank (k : OblId) (Q : iProp B GF) {r : Ordinal.{2}} [HasRank Q r] :
    HasRank (untilIDoneGuar k Q) r := by
  rw [untilIDoneGuar_unfold]; infer_instance

end Lantana
