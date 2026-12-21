/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ProgramLogic.GuaranteeRules
public import Lantana.ProgramLogic.Temporal
public import Lantana.ProgramLogic.ModelUpdate.Laws
public import Lantana.ProgramLogic.Obligations.Predicates

/-! # The rules of the temporal tokens

The rules of `alwaysIGuarAt`, of `untilIGuar` and its persistent part `untilIGuarPers`, and of
`untilIDoneGuar` (`Lantana/ProgramLogic/Temporal.lean`), under any bound `β` at any decoder `d`:
the opening of the invariant of a token; the registration of an invariant as an always, and the
allocation of an always or an until, which register at the current position the record of the
guarantee of the content; the fractions of an until, its discharge, and the rules on an until
taken apart into its share of the assignment and its persistent part. A token holds the label
`c` of its content and no decoder, so that a rule that reads the content takes the equation of
the decoder at `c` (`d c = P`; for an until, `d c = Obl.content k P (untilDischarged s k G₂)`) and
the rank of `c` in the bound (`RankIn c.1 β`); the other side conditions are on levels and masks.
The rules over sets and forests of untils are in `Lantana/ProgramLogic/TemporalRulesSet.lean`.
See `docs/adequacy.md`, §4.

## Main statements
`invAt_acc_label`, `alwaysIGuarAt_acc`, `alwaysIGuarAt_register`, `alwaysIGuarAt_alloc`,
`untilIGuar_init`, `untilIGuar_alloc`, `untilIGuar_acc_assigned`, `untilIGuar_discharge`,
`untilIGuarPers_acc_assigned`, `untilIGuarPers_discharge`, `untilIDoneGuar_init` -/

@[expose] public noncomputable section

/-! ## Invariants at a label, at any decoder

The package states the rules of `invAt` at the decoder `dec D` of an interpretation `D` of the
labels of each rank. Every decoder is one (`dec_eta`), so that the rules hold at any decoder `d`,
with what `d` reads at the label as the body. -/

namespace NoStepIndex
open Iris Iris.BI

universe u v

variable {I : Type u} [Rank I] {B : Type v} [UCMRA B] {GF : Type (max u v) → Type (max u v)}
  [∀ X, UCMRA (GF X)] {U : Type (max u v) → Type (max u v)}

/-- A decoder is the decoder of its reading of the labels of each rank. -/
theorem dec_eta (d : Label I B GF U → IProp I B GF) : dec (fun r x => d ⟨r, x⟩) = d :=
  funext fun _ => rfl

variable [InvIn GF U] {d : Label I B GF U → IProp I B GF} {β : Bound I} {E : NSet Name}

/-- `invAt_acc` at any decoder: the invariant at the label `c`, opened from a mask that contains
`N`, yields what the decoder reads at `c`. -/
theorem invAt_acc_label {N : NSet Name} (c : Label I B GF U) [RankIn c.1 β] (hNE : N ⊆ E) :
    invAt N c.1 c.2 ⊢ fupd β d E (E \ N) iprop(d c ∗ (d c -∗ fupd β d (E \ N) E emp)) := by
  have h := invAt_acc (D := fun r x => d ⟨r, x⟩) (β := β) c.2 hNE
  rwa [dec_eta] at h

/-- `invAt_alloc_self` at any decoder. -/
theorem invAt_alloc_self_label (c : Label I B GF U) [RankIn c.1 β] (N : NSet Name)
    [InfiniteNames N] : (invAt N c.1 c.2 -∗ d c) ⊢ fupd β d E E (invAt N c.1 c.2) := by
  have h := invAt_alloc_self (D := fun r x => d ⟨r, x⟩) (β := β) (E := E) c.2 N
  rwa [dec_eta] at h

/-- `invAt_alloc` at any decoder. -/
theorem invAt_alloc_label (c : Label I B GF U) [RankIn c.1 β] (N : NSet Name) [InfiniteNames N] :
    d c ⊢ fupd β d E E (invAt N c.1 c.2) := by
  have h := invAt_alloc (D := fun r x => d ⟨r, x⟩) (β := β) (E := E) c.2 N
  rwa [dec_eta] at h

end NoStepIndex

namespace Lantana

open Iris Iris.BI Iris.ProofMode NoStepIndex
open Iris.ProgramLogic (Language)
open Lantana.Model
open Ordinals (Ordinal)

variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)]
  {U : Type 3 → Type 3} [InvIn GF U] {Idx : Type} [ModelIn Idx B]
  {Expr State Event Val : Type} [TraceIn Expr State Event B]
  {β : Bound Ordinal.{2}} {d : Label Ordinal.{2} B GF U → iProp B GF}

/-! ## The content of the invariant of an until

An until holds the existence of its obligation `k` beside the invariant at the label of its
content, `Obl.content k P R`: together they are the variant that the user sees. -/

/-- The variant of `k` is the existence of `k` with the content of an invariant over `k`. -/
theorem Obl.variant_iff_content (k : OblId) (P R : iProp B GF) :
    Obl.variant k P R ⊣⊢ OSat.elem k ∗ Obl.content k P R := by
  unfold Obl.variant
  rw [Obl.assigned_unfold, Obl.discharged_unfold]
  refine ⟨?_, OPreds.oblVariant_of_variant k P R⟩
  unfold OPreds.oblAssigned OPreds.oblDischarged
  iintro (⟨⟨#He, Ha⟩, HP⟩ | ⟨⟨#He, #Hd⟩, HR⟩)
  · iframe He
    iapply (OSat.variant_unfold k _ P R).2
    ileft
    iframe Ha HP
  · iframe He
    iapply (OSat.variant_unfold k _ P R).2
    iright
    iframe Hd HR

section Rules

variable {E : NSet Name} {N : Namespace} {k : OblId} {q : Qp} {P Q : iProp B GF}

/-! ## Always -/

/-- Opening an always: its content, with the update that closes it. -/
theorem alwaysIGuarAt_acc {s : Ordinal.{0}} {c : Label Ordinal.{2} B GF U} [RankIn c.1 β]
    (hc : d c = P) {G : TrProp (EventCfg Expr State Event)} (hN : ↑N ⊆ E) :
    alwaysIGuarAt s N c G ⊢ fupd β d E (E \ ↑N) iprop(P ∗ (P -∗ fupd β d (E \ ↑N) E emp)) := by
  subst hc
  exact (alwaysIGuarAt_inv s N c G).trans (invAt_acc_label c hN)

/-! ### Registration and allocation -/

section Register

variable [LProgramG B GF Expr State Event Val] [Language Expr State Event Val]
  [Crash Expr State Event Val] [Fairness.Assumptions Idx Expr State]

/-- Registering an existing invariant at the label `c`, with the guarantee of its content: the
always and the record of the guarantee are registered at the current position. -/
theorem alwaysIGuarAt_register {s : Ordinal.{0}} {c : Label Ordinal.{2} B GF U} [RankIn c.1 β]
    (hc : d c = P) {G : TrProp (EventCfg Expr State Event)} (hN : ↑N ⊆ E) :
    invAt ↑N c.1 c.2 ⊢ guarAt β d s P G -∗ mupd β d E E (alwaysIGuarAt s N c G) := by
  subst hc
  rw [alwaysIGuarAt_unfold]
  iintro #Hinv #HG
  iapply mupd_read_fupd
  iintro %h %n %σ %tp HI TI
  imod invAt_acc_label c hN $$ Hinv with ⟨HP, Hclose⟩
  iapply fupd_mask_intro Iris.Std.LawfulSet.empty_subset
  iintro Hcl %g %i %Ω %W %FW %tc %crashed MI
  ihave #C := guarAt_elim s (d c) G h n σ tp g i Ω W FW tc crashed $$ HG [HP HI MI]
  · iframe HP HI MI
  ihave ⟨%es, #HE⟩ := historyInterp_histEvent_now h n σ tp $$ HI
  iframe MI
  imod Hcl with -
  imod Hclose $$ HP with -
  imod regStateFull_register (.always s N G) h n σ tp $$ TI [] HI with ⟨HI, TI, %j, #Hj⟩
  · iintro %st -
    iapply regEntryInterp_always_intro n s N c G
    iframe Hinv HG
  imod regStateFull_register (.record s G) h n σ tp $$ TI [] HI with ⟨HI, TI, %j', #Hj'⟩
  · iintro %st -
    unfold regEntryInterp
    iexact C
  imodintro
  iframe HI TI
  iexists j, j', n, (σ, tp, es)
  iframe Hj Hj' HE Hinv

/-- Allocating an always at the label `c` from its content and the guarantee of the content. -/
theorem alwaysIGuarAt_alloc {s : Ordinal.{0}} {c : Label Ordinal.{2} B GF U} [RankIn c.1 β]
    (hc : d c = P) {G : TrProp (EventCfg Expr State Event)} :
    guarAt β d s P G ⊢ P -∗ mupd β d E E (alwaysIGuarAt s N c G) := by
  subst hc
  rw [alwaysIGuarAt_unfold]
  iintro #HG HP
  iapply mupd_read
  iintro %h %n %σ %tp %g %i %Ω %W %FW %tc %crashed HI TI MI
  ihave #C := guarAt_elim s (d c) G h n σ tp g i Ω W FW tc crashed $$ HG [HP HI MI]
  · iframe HP HI MI
  ihave ⟨%es, #HE⟩ := historyInterp_histEvent_now h n σ tp $$ HI
  iframe MI
  imod invAt_alloc_label c ↑N $$ HP with #Hinv
  imod regStateFull_register (.always s N G) h n σ tp $$ TI [] HI with ⟨HI, TI, %j, #Hj⟩
  · iintro %st -
    iapply regEntryInterp_always_intro n s N c G
    iframe Hinv HG
  imod regStateFull_register (.record s G) h n σ tp $$ TI [] HI with ⟨HI, TI, %j', #Hj'⟩
  · iintro %st -
    unfold regEntryInterp
    iexact C
  imodintro
  iframe HI TI
  iexists j, j', n, (σ, tp, es)
  iframe Hj Hj' HE Hinv

/-- Allocating an always whose content may hold its own invariant: the content, given the
invariant, and its guarantee. The invariant is opened to register the record, so that `N` is in
the mask. -/
theorem alwaysIGuarAt_alloc_self {s : Ordinal.{0}} {c : Label Ordinal.{2} B GF U} [RankIn c.1 β]
    (hc : d c = P) {G : TrProp (EventCfg Expr State Event)} (hN : ↑N ⊆ E) :
    guarAt β d s P G ⊢ (invAt ↑N c.1 c.2 -∗ P) -∗ mupd β d E E (alwaysIGuarAt s N c G) := by
  iintro #HG HP
  imod invAt_alloc_self_label c ↑N $$ [HP] with #Hinv
  · iintro #Hinv
    rw [hc]
    iapply HP $$ Hinv
  iapply alwaysIGuarAt_register hc hN $$ Hinv HG

end Register

/-! ## Until -/

/-! ### Fractions -/

theorem untilIGuar_frac_split {s : Ordinal.{0}} {c : Label Ordinal.{2} B GF U}
    {G₁ G₂ : TrProp (EventCfg Expr State Event)} {q₁ q₂ : Qp} (h : q = q₁ + q₂) :
    untilIGuar s N k q c G₁ G₂ ⊢ untilIGuar s N k q₁ c G₁ G₂ ∗ untilIGuar s N k q₂ c G₁ G₂ := by
  subst h
  exact ((untilIGuar_fractional s N k c G₁ G₂).fractional q₁ q₂).mp

/-- Two shares of untils on the same obligation join, whatever the rest of the second. -/
theorem untilIGuar_frac_add {s s' : Ordinal.{0}} {c c' : Label Ordinal.{2} B GF U}
    {G₁ G₂ G₁' G₂' : TrProp (EventCfg Expr State Event)} {q₁ q₂ : Qp} (h : q = q₁ + q₂) :
    untilIGuar s N k q₁ c G₁ G₂ ⊢ untilIGuar s' N k q₂ c' G₁' G₂' -∗
      untilIGuar s N k q c G₁ G₂ := by
  subst h
  simp only [untilIGuar_unfold]
  rw [Qp.half_add, ((Obl.assigned_fractional k).fractional q₁.half q₂.half).to_eq]
  iintro ⟨A₁, #U⟩ ⟨A₂, -⟩
  iframe A₁ A₂ U

/-! ### Opening -/

/-- Opening the invariant of an until, as `untilIGuarPers_inv` gives it: the variant of `k`, with
the update that closes it. -/
theorem untilIGuarPers_inv_acc {s : Ordinal.{0}} {c : Label Ordinal.{2} B GF U} [RankIn c.1 β]
    {G₂ : TrProp (EventCfg Expr State Event)}
    (hc : d c = Obl.content k P (untilDischarged s k G₂)) (hN : ↑N ⊆ E) :
    OSat.elem k ∗ invAt ↑N c.1 c.2 ⊢ fupd β d E (E \ ↑N)
      iprop(Obl.variant k P (untilDischarged s k G₂) ∗
        (Obl.variant k P (untilDischarged s k G₂) -∗ fupd β d (E \ ↑N) E emp)) := by
  iintro ⟨#He, #I⟩
  imod invAt_acc_label c hN $$ I with ⟨HV, Hclose⟩
  rw [hc]
  imodintro
  isplitl [HV]
  · iapply (Obl.variant_iff_content k P _).2
    iframe He HV
  · iintro HV
    iapply Hclose
    icases (Obl.variant_iff_content k P _).1 $$ HV with ⟨-, HV⟩
    iexact HV

/-- Opening the invariant of an until from its persistent part and a share of the assignment,
which is given back: the invariant is pending, with its half of the assignment and the left
formula. -/
theorem untilIGuarPers_acc_assigned {s : Ordinal.{0}} {c : Label Ordinal.{2} B GF U}
    [RankIn c.1 β] {G₁ G₂ : TrProp (EventCfg Expr State Event)}
    (hc : d c = Obl.content k P (untilDischarged s k G₂)) (hN : ↑N ⊆ E) :
    untilIGuarPers s N k c G₁ G₂ ⊢ Obl.assigned k q -∗ fupd β d E (E \ ↑N)
      iprop((Obl.assigned k (Qp.half 1) ∗ P) ∗ Obl.assigned k q ∗
        (Obl.variant k P (untilDischarged s k G₂) -∗ fupd β d (E \ ↑N) E emp)) := by
  iintro #U Oa
  imod (untilIGuarPers_inv s N k c G₁ G₂).trans (untilIGuarPers_inv_acc hc hN) $$ U
    with ⟨V, Hclose⟩
  icases (Obl.variant_unfold k P _).1 $$ V with (⟨Oa₂, HP⟩ | ⟨#D, -⟩)
  · imodintro
    iframe Oa Oa₂ HP Hclose
  · iexfalso
    iapply Obl.assigned_discharged_false k q $$ Oa D

/-- Reading the left formula of an until from its persistent part and a share, which is given
back at once, with the closing. -/
theorem untilIGuarPers_acc {s : Ordinal.{0}} {c : Label Ordinal.{2} B GF U} [RankIn c.1 β]
    {G₁ G₂ : TrProp (EventCfg Expr State Event)}
    (hc : d c = Obl.content k P (untilDischarged s k G₂)) (hN : ↑N ⊆ E) :
    untilIGuarPers s N k c G₁ G₂ ⊢ Obl.assigned k q -∗
      fupd β d E (E \ ↑N) iprop(Obl.assigned k q ∗ (P ∗ (P -∗ fupd β d (E \ ↑N) E emp))) := by
  iintro #U Oa
  imod untilIGuarPers_acc_assigned hc hN $$ U Oa with ⟨⟨Oa₂, HP⟩, Oa, Hclose⟩
  imodintro
  iframe Oa HP
  iintro HP
  iapply Hclose
  iapply (Obl.variant_unfold k P _).2
  ileft
  iframe HP Oa₂

/-- Opening the invariant of an until held in full: its content with the whole assignment of
`k`; after the closing, the half of the assignment kept rebuilds the until. -/
theorem untilIGuar_acc_assigned {s : Ordinal.{0}} {c : Label Ordinal.{2} B GF U} [RankIn c.1 β]
    {G₁ G₂ : TrProp (EventCfg Expr State Event)}
    (hc : d c = Obl.content k P (untilDischarged s k G₂)) (hN : ↑N ⊆ E) :
    untilIGuar s N k 1 c G₁ G₂ ⊢ fupd β d E (E \ ↑N) iprop((Obl.assigned k 1 ∗ P) ∗
      (Obl.variant k P (untilDischarged s k G₂) -∗ fupd β d (E \ ↑N) E
        iprop(Obl.assigned k (Qp.half 1) -∗ untilIGuar s N k 1 c G₁ G₂))) := by
  rw [untilIGuar_unfold]
  iintro ⟨Oa, #U⟩
  imod untilIGuarPers_acc_assigned hc hN $$ U Oa with ⟨⟨Oa₁, HP⟩, Oa₂, Hclose⟩
  imodintro
  isplitl [Oa₁ Oa₂ HP]
  · iframe HP
    iapply (Obl.assigned_halves k).mpr
    iframe Oa₁ Oa₂
  · iintro V
    imod Hclose $$ V with -
    imodintro
    iintro Oa
    iframe Oa U

/-- Opening an until: its left formula, with the update that closes it and gives the until
back. -/
theorem untilIGuar_acc {s : Ordinal.{0}} {c : Label Ordinal.{2} B GF U} [RankIn c.1 β]
    {G₁ G₂ : TrProp (EventCfg Expr State Event)}
    (hc : d c = Obl.content k P (untilDischarged s k G₂)) (hN : ↑N ⊆ E) :
    untilIGuar s N k q c G₁ G₂ ⊢
      fupd β d E (E \ ↑N) iprop(P ∗ (P -∗ fupd β d (E \ ↑N) E (untilIGuar s N k q c G₁ G₂))) := by
  rw [untilIGuar_unfold]
  iintro ⟨Oa, #U⟩
  imod untilIGuarPers_acc hc hN $$ U Oa with ⟨Oa, HP, Hclose⟩
  imodintro
  iframe HP
  iintro HP
  imod Hclose $$ HP with -
  imodintro
  iframe Oa U

theorem untilIGuar_discharged_false {s : Ordinal.{0}} {c : Label Ordinal.{2} B GF U}
    {G₁ G₂ : TrProp (EventCfg Expr State Event)} :
    untilIGuar s N k q c G₁ G₂ ⊢ Obl.discharged k -∗ False := by
  rw [untilIGuar_unfold]
  iintro ⟨Oa, -⟩ D
  iapply Obl.assigned_discharged_false k _ $$ Oa D

/-! ### The share and the persistent part

See `docs/adequacy.md`, §4.4. -/

theorem untilIGuar_split {s : Ordinal.{0}} {c : Label Ordinal.{2} B GF U}
    {G₁ G₂ : TrProp (EventCfg Expr State Event)} :
    untilIGuar s N k q c G₁ G₂ ⊢ Obl.assigned k q.half ∗ untilIGuarPers s N k c G₁ G₂ := by
  rw [untilIGuar_unfold]

/-- A share and the persistent part give the until. -/
theorem untilIGuar_join {s : Ordinal.{0}} {c : Label Ordinal.{2} B GF U}
    {G₁ G₂ : TrProp (EventCfg Expr State Event)} :
    Obl.assigned k q.half ⊢ untilIGuarPers s N k c G₁ G₂ -∗ untilIGuar s N k q c G₁ G₂ := by
  rw [untilIGuar_unfold]
  iintro Oa U
  iframe Oa U

theorem untilIDoneGuar_elim : untilIDoneGuar k Q ⊢ Q ∗ Obl.discharged k := by
  rw [untilIDoneGuar_unfold]

section Update

variable [LProgramG B GF Expr State Event Val] [Language Expr State Event Val]
  [Crash Expr State Event Val] [Fairness.Assumptions Idx Expr State]

/-! ### Allocation -/

/-- The persistent part of an until on the obligation `k`, held in full, with its invariant at
the label `c` and its left formula `P`, read by the decoder at the label `c₁`: registered at the
level `s` with the guarantee of `P`; half of the assignment is kept. -/
theorem untilIGuarPers_init {s : Ordinal.{0}} {c c₁ : Label Ordinal.{2} B GF U} [RankIn c.1 β]
    [RankIn c₁.1 β] {G₁ G₂ : TrProp (EventCfg Expr State Event)} (hc₁ : d c₁ = P)
    (hc : d c = Obl.content k P (untilDischarged s k G₂)) :
    Obl.assigned k 1 ⊢ guarAt β d s P G₁ -∗ P -∗
      mupd β d E E iprop(Obl.assigned k (Qp.half 1) ∗ untilIGuarPers s N k c G₁ G₂) := by
  subst hc₁
  unfold untilIGuarPers
  iintro Oa #HG₁ HP
  icases (Obl.assigned_halves k).mp $$ Oa with ⟨Oa, Oa'⟩
  iapply mupd_read
  iintro %h %n %σ %tp %g %i %Ω %W %FW %tc %crashed HI TI MI
  ihave #C := guarAt_elim s (d c₁) G₁ h n σ tp g i Ω W FW tc crashed $$ HG₁ [HP HI MI]
  · iframe HP HI MI
  icases Obl.assigned_modelInterp_lookup k _ g i Ω W FW n tc crashed $$ [Oa MI] with %hk
  · iframe Oa MI
  obtain ⟨fu, o, hk⟩ := hk
  ihave #EA := modelInterp_eventObl hk $$ MI
  ihave ⟨%es, #HE⟩ := historyInterp_histEvent_now h n σ tp $$ HI
  iframe MI
  icases (Obl.variant_iff_content k (d c₁) (untilDischarged s k G₂)).1 $$ [Oa' HP]
    with ⟨#He, HV⟩
  · iapply (Obl.variant_unfold k _ _).2
    ileft
    iframe Oa' HP
  imod invAt_alloc_label c ↑N $$ [HV] with #Hinv
  · rw [hc]
    iexact HV
  imod regStateFull_register (.until s N k G₁ G₂) h n σ tp $$ TI [] HI
    with ⟨HI, TI, %j, #Hj⟩
  · iintro %st -
    iapply regEntryInterp_until_intro n s N k c c₁ G₁ G₂ hc
    iframe Hinv HG₁
  imod regStateFull_register (.record s G₁) h n σ tp $$ TI [] HI with ⟨HI, TI, %j', #Hj'⟩
  · iintro %st -
    unfold regEntryInterp
    iexact C
  imodintro
  iframe HI TI Oa
  iexists j, j', n, (σ, tp, es), i, Ω, fu, o
  iframe Hj Hj' HE He Hinv EA

/-- An until on the obligation `k`, held in full, as `untilIGuarPers_init`. -/
theorem untilIGuar_init {s : Ordinal.{0}} {c c₁ : Label Ordinal.{2} B GF U} [RankIn c.1 β]
    [RankIn c₁.1 β] {G₁ G₂ : TrProp (EventCfg Expr State Event)} (hc₁ : d c₁ = P)
    (hc : d c = Obl.content k P (untilDischarged s k G₂)) :
    Obl.assigned k 1 ⊢ guarAt β d s P G₁ -∗ P -∗ mupd β d E E (untilIGuar s N k 1 c G₁ G₂) := by
  rw [untilIGuar_unfold]
  iintro Oa #HG₁ HP
  imod untilIGuarPers_init hc₁ hc $$ Oa HG₁ HP with ⟨Oa, #U⟩
  imodintro
  iframe Oa U

/-- The obligation and the until at once: `k` is a new child of `p`, added to the bill of `p`,
and the formulas, their level and the labels of the content are chosen once `k` is known. -/
theorem untilIGuar_alloc (p : Parent) (K D : OblIds) (ℓ : Layer) (μ : Measure) :
    Par.le p ℓ ⊢@{iProp B GF} Par.kids p K -∗ Par.bill p D -∗
      mupd β d E E iprop(∃ k : OblId, ⌜k ∉ K⌝ ∗ Par.kids p (K.insert k) ∗
        Par.bill p (D.insert k) ∗ oblKids k ∅ ∗ Obl.fuel k ℓ μ ∗ Wit.layer k ℓ ∗
        ∀ (E' : NSet Name) (N : Namespace) (s : Ordinal.{0}) (P : iProp B GF)
          (G₁ G₂ : TrProp (EventCfg Expr State Event)) (c c₁ : Label Ordinal.{2} B GF U)
          (_ : RankIn c.1 β) (_ : RankIn c₁.1 β) (_ : d c₁ = P)
          (_ : d c = Obl.content k P (untilDischarged s k G₂)),
          guarAt β d s P G₁ -∗ P -∗ mupd β d E' E' (untilIGuar s N k 1 c G₁ G₂)) := by
  iintro Hl Kp HD
  imod Obl.new E p K D ℓ μ $$ Hl Kp HD with ⟨%k, %hk, Kp, HD, Kk, Oa, F, #W⟩
  imodintro
  iexists k
  isplitr
  · ipureintro
    exact hk
  iframe Kp HD Kk F
  isplitr
  · iexact W
  iintro %E' %N' %s %P' %G₁ %G₂ %c %c₁ %_ %_ %hc₁ %hc HG₁ HP
  iapply untilIGuar_init hc₁ hc $$ Oa HG₁ HP

/-! ### Done untils -/

/-- A done until from a fresh obligation: `k`, a childless child of `p`, is discharged at once
with `Q` at hand. -/
theorem untilIDoneGuar_init (p : Parent) (K : OblIds) (hk : k ∈ K) :
    Obl.assigned k 1 ⊢ Par.kids p K -∗ oblKids k ∅ -∗ Q -∗
      mupd β d E E iprop(untilIDoneGuar k Q ∗ Par.kids p (K.erase k)) := by
  rw [untilIDoneGuar_unfold]
  iintro Oa Kp Kk HQ
  imod Obl.discharge_leaf E p K k hk $$ Kp Kk Oa with ⟨Kp, #D⟩
  imodintro
  iframe HQ Kp D

/-! ### Discharge -/

/-- The record of the right formula of a discharged obligation at the current position,
registered from `Q`, which is given back. -/
theorem untilIGuar_record_discharged {s : Ordinal.{0}} {G₂ : TrProp (EventCfg Expr State Event)}
    (E : NSet Name) :
    guarAt β d s Q G₂ ⊢ Obl.discharged k -∗ Q -∗
      mupd β d E E iprop(Q ∗ untilDischarged s k G₂) := by
  iintro #HG₂ #D HQ
  iapply mupd_read
  iintro %h %n %σ %tp %g %i %Ω %W %FW %tc %crashed HI TI MI
  ihave #TQ := guarAt_elim s Q G₂ h n σ tp g i Ω W FW tc crashed $$ HG₂ [HI MI HQ]
  · iframe HI MI HQ
  icases Obl.discharged_modelInterp_lookup k g i Ω W FW n tc crashed $$ [D MI] with %hkd
  · iframe D MI
  ihave #EF := modelInterp_eventObl hkd $$ MI
  iframe MI
  imod regStateFull_register (.record s G₂) h n σ tp $$ TI [] HI with ⟨HI, TI, %j, #Hj⟩
  · iintro %st -
    unfold regEntryInterp
    iexact TQ
  imodintro
  iframe HI TI HQ
  unfold untilDischarged
  iexists n, i, j, Ω
  iframe EF Hj

/-- The discharge of an until whose invariant is open, at any mask, with `Q`, which is given back
with the content that closes the invariant. -/
theorem untilIGuar_discharge_opened {s : Ordinal.{0}} {G₂ : TrProp (EventCfg Expr State Event)}
    (E : NSet Name) (p : Parent) (K : OblIds) (hk : k ∈ K) :
    guarAt β d s Q G₂ ⊢ Obl.assigned k 1 -∗ Par.kids p K -∗ oblKids k ∅ -∗ Q -∗
      mupd β d E E iprop(Q ∗ Par.kids p (K.erase k) ∗ Obl.discharged k ∗
        Obl.variant k P (untilDischarged s k G₂)) := by
  iintro #HG₂ Oa Kp Kk HQ
  imod Obl.discharge_leaf E p K k hk $$ Kp Kk Oa with ⟨Kp, #D⟩
  imod untilIGuar_record_discharged E $$ HG₂ D HQ with ⟨HQ, #R⟩
  imodintro
  iframe HQ Kp D
  iapply (Obl.variant_unfold k P _).2
  iright
  iframe D R

/-- Discharge, given the guarantee of the right formula `Q`: `P` is taken out, and once `Q`
holds the until becomes a done until. -/
theorem untilIGuar_discharge_done {s : Ordinal.{0}} {c : Label Ordinal.{2} B GF U}
    [RankIn c.1 β] {G₁ G₂ : TrProp (EventCfg Expr State Event)}
    (hc : d c = Obl.content k P (untilDischarged s k G₂)) (hN : ↑N ⊆ E) :
    untilIGuar s N k 1 c G₁ G₂ ⊢ guarAt β d s Q G₂ -∗ fupd β d E (E \ ↑N) iprop(P ∗
      ∀ (p : Parent) (Kp : OblIds), ⌜k ∈ Kp⌝ → Par.kids p Kp -∗ oblKids k ∅ -∗ Q -∗
        ∀ E' : NSet Name, mupd β d E' E' (fupd β d (E \ ↑N) E
          iprop(untilIDoneGuar k Q ∗ Par.kids p (Kp.erase k)))) := by
  iintro U #HG₂
  imod untilIGuar_acc_assigned hc hN $$ U with ⟨⟨Oa, HP⟩, ACC⟩
  imodintro
  iframe HP
  iintro %p %Kp %hk Kp Kk HQ %E'
  imod untilIGuar_discharge_opened (P := P) E' p Kp hk $$ HG₂ Oa Kp Kk HQ
    with ⟨HQ, Kp, #D, V⟩
  imodintro
  imod ACC $$ V with -
  imodintro
  iframe Kp
  rw [untilIDoneGuar_unfold]
  iframe HQ D

/-- Discharge, given the guarantee of the right formula `Q`: `P` is taken out, and once `Q`
holds `k` is discharged and `Q` is given back. -/
theorem untilIGuar_discharge {s : Ordinal.{0}} {c : Label Ordinal.{2} B GF U} [RankIn c.1 β]
    {G₁ G₂ : TrProp (EventCfg Expr State Event)}
    (hc : d c = Obl.content k P (untilDischarged s k G₂)) (hN : ↑N ⊆ E) :
    untilIGuar s N k 1 c G₁ G₂ ⊢ guarAt β d s Q G₂ -∗ fupd β d E (E \ ↑N) iprop(P ∗
      ∀ (p : Parent) (K : OblIds), ⌜k ∈ K⌝ → Par.kids p K -∗ oblKids k ∅ -∗ Q -∗
        ∀ E' : NSet Name, mupd β d E' E' (fupd β d (E \ ↑N) E
          iprop(Q ∗ Par.kids p (K.erase k) ∗ Obl.discharged k))) := by
  iintro U #HG₂
  imod untilIGuar_discharge_done hc hN $$ U HG₂ with ⟨HP, H⟩
  imodintro
  iframe HP
  iintro %p %K %hk Kp Kk HQ %E'
  imod H $$ %p %K %hk Kp Kk HQ %E' with H
  imodintro
  imod H with ⟨D, Kp⟩
  imodintro
  icases untilIDoneGuar_elim $$ D with ⟨HQ, Dk⟩
  iframe HQ Kp Dk

/-- Discharge with the right formula at hand and its guarantee, in one model update; the left
formula, which the until held, is given back with the right one. -/
theorem untilIGuar_discharge_mupd {s : Ordinal.{0}} {c : Label Ordinal.{2} B GF U} [RankIn c.1 β]
    {G₁ G₂ : TrProp (EventCfg Expr State Event)}
    (hc : d c = Obl.content k P (untilDischarged s k G₂)) (p : Parent) (Kp : OblIds)
    (hN : ↑N ⊆ E) (hk : k ∈ Kp) :
    Par.kids p Kp ⊢ oblKids k ∅ -∗ untilIGuar s N k 1 c G₁ G₂ -∗ guarAt β d s Q G₂ -∗ Q -∗
      mupd β d E E iprop(P ∗ Q ∗ Par.kids p (Kp.erase k) ∗ Obl.discharged k) := by
  iintro Kp Kk HU #HG₂ HQ
  imod untilIGuar_discharge hc hN $$ HU HG₂ with ⟨HP, HU⟩
  imod HU $$ %p %Kp %hk Kp Kk HQ %(E \ ↑N) with HU
  imod HU with ⟨HQ, Kp, D⟩
  imodintro
  iframe HP HQ Kp D

/-- The discharge of an until from its persistent part, the user's half and the children, at
once, with a resource `R` that guarantees the right reading at the until's level and is given
back; the left formula is dropped. -/
theorem untilIGuarPers_discharge_drop {s : Ordinal.{0}} {c : Label Ordinal.{2} B GF U}
    [RankIn c.1 β] {G₁ G₂ : TrProp (EventCfg Expr State Event)}
    (hc : d c = Obl.content k P (untilDischarged s k G₂)) {R : iProp B GF} (p : Parent)
    (Kp : OblIds) (hN : ↑N ⊆ E) (hk : k ∈ Kp) :
    untilIGuarPers s N k c G₁ G₂ ⊢ Obl.assigned k (Qp.half 1) -∗ Par.kids p Kp -∗
      oblKids k ∅ -∗ guarAt β d s R G₂ -∗ R -∗
      mupd β d E E iprop(R ∗ Par.kids p (Kp.erase k) ∗ Obl.discharged k) := by
  iintro #U Oa Kp Kk #HG₂ HR
  imod untilIGuarPers_acc_assigned hc hN $$ U Oa with ⟨⟨Oa₂, -⟩, Oa, Hclose⟩
  ihave Oa := (Obl.assigned_halves k).2 $$ [Oa Oa₂]
  · iframe Oa Oa₂
  imod Obl.discharge_leaf (E \ ↑N) p Kp k hk $$ Kp Kk Oa with ⟨Kp, #D⟩
  imod untilIGuar_record_discharged (E \ ↑N) $$ HG₂ D HR with ⟨HR, #Rd⟩
  imod Hclose $$ [] with -
  · iapply (Obl.variant_unfold k P _).2
    iright
    iframe D Rd
  imodintro
  iframe HR Kp D

/-- The discharge of an until from its persistent part and the user's half, in the shape of a
step: the left formula is returned, then the obligation is discharged with a resource `R` that
guarantees the right reading at the until's level, which is given back. -/
theorem untilIGuarPers_discharge {s : Ordinal.{0}} {c : Label Ordinal.{2} B GF U} [RankIn c.1 β]
    {G₁ G₂ : TrProp (EventCfg Expr State Event)}
    (hc : d c = Obl.content k P (untilDischarged s k G₂)) {R : iProp B GF} (hN : ↑N ⊆ E) :
    untilIGuarPers s N k c G₁ G₂ ⊢ Obl.assigned k (Qp.half 1) -∗ guarAt β d s R G₂ -∗
      fupd β d E (E \ ↑N) iprop(P ∗ ∀ (p : Parent) (K : OblIds), ⌜k ∈ K⌝ → Par.kids p K -∗
        oblKids k ∅ -∗ R -∗ ∀ E' : NSet Name, mupd β d E' E' (fupd β d (E \ ↑N) E
          iprop(R ∗ Par.kids p (K.erase k) ∗ Obl.discharged k))) := by
  iintro #U Oa #HG₂
  imod untilIGuarPers_acc_assigned hc hN $$ U Oa with ⟨⟨Oa₂, HP⟩, Oa, Hclose⟩
  imodintro
  iframe HP
  iintro %p %K %hk Kp Kk HR %E'
  ihave Oa := (Obl.assigned_halves k).2 $$ [Oa Oa₂]
  · iframe Oa Oa₂
  imod untilIGuar_discharge_opened (P := P) E' p K hk $$ HG₂ Oa Kp Kk HR with ⟨HR, Kp, #D, V⟩
  imodintro
  imod Hclose $$ V with -
  imodintro
  iframe HR Kp D

end Update

end Rules

end Lantana
