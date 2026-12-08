/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NoStepIndex.Pilot.Trace

/-! # Records, bundles and guarantees by rank

The check at `n` at rank `s` (`bundle s l n τf`) certifies, as pure facts about the run, the
trace properties of the `always` entries of rank below `s`. The one-step property `sysStep s Sys`
gives the bundle and the system after the step; it mentions no record. A record
`record s G n` reads `⌜G ⟨n, τf⟩⌝` off every system with the one-step property at rank `s`, from
the system at `n`; it is no fixed point. Its floor `recordAt s G n` fits at `s`; guarantees
`P ⊨ₜ G` conclude it at the rank of `P`. See `docs/trace-without-step-indexing.md`, §3–§4. -/

@[expose] public noncomputable section

namespace NoStepIndex
open Iris Iris.BI Iris.ProofMode

universe u v

variable {I : Type u} [Rank I] {B : Type u} [UCMRA B] {U : Type u → Type u} {C : Type v}
  [TraceG I B U C] [RunSpec C]

/-! ## Bundles and the one-step property -/

/-- The fact that the check at `n`, at rank `s`, certifies for an entry. -/
def Cert (s : I) (n : Nat) (τf : Nat → C) : RegEntry I C → Prop
  | .mark => True
  | .always s' _ G => s' < s → G ⟨n, τf⟩

omit [RunSpec C] in
theorem Cert.mono {s t : I} {n : Nat} {τf : Nat → C} {e : RegEntry I C} (h : s ≤ t)
    (hc : Cert t n τf e) : Cert s n τf e := by
  cases e with
  | mark => trivial
  | always s' N G => exact fun hs => hc (Rank.lt_of_lt_of_le hs h)

/-- The bundle of the check at `n`, at rank `s`: a registry prefix ending with the marker of `n`
and the certified facts of its entries. -/
def bundle (s : I) (l : List (Nat × RegEntry I C)) (n : Nat) (τf : Nat → C) : IProp I B U :=
  iprop(regLb l ∗ ⌜l.getLast? = some (n, .mark) ∧ RegWf l ∧ ∀ pe ∈ l, Cert s n τf pe.2⌝)

instance bundle_persistent (s : I) (l : List (Nat × RegEntry I C)) (n : Nat) (τf : Nat → C) :
    Persistent (bundle (B := B) (U := U) s l n τf) := by
  unfold bundle; infer_instance

omit [RunSpec C] in
theorem bundle_mono {s t : I} {l : List (Nat × RegEntry I C)} {n : Nat} {τf : Nat → C}
    (h : s ≤ t) : bundle t l n τf ⊢ (bundle s l n τf : IProp I B U) := by
  unfold bundle
  iintro ⟨#Hl, %⟨hlast, hwf, hc⟩⟩
  isplitl
  · iexact Hl
  · ipureintro; exact ⟨hlast, hwf, fun pe hpe => (hc pe hpe).mono h⟩

/-- The history `h` matches the run `τf` at position `n`, and `τf` is a run. -/
def RunAt (h : List C) (n : Nat) (τf : Nat → C) : Prop :=
  Run τf ∧ HistTrace h τf ∧ h.length = n + 1

theorem RunAt.snoc {h : List C} {n : Nat} {τf : Nat → C} (hr : RunAt h n τf) :
    RunAt (h ++ [τf (n + 1)]) (n + 1) τf := by
  obtain ⟨hrun, hh, hlen⟩ := hr
  refine ⟨hrun, ?_, by simp [hlen]⟩
  have := hh.snoc
  rwa [hlen] at this

/-- The one-step property of the system `Sys` at rank `s`: from the history and the system at
`n`, the bundle of the check at `n`, then the history and the system after the step. -/
def sysStep (s : I) (Sys : Nat → IProp I B U) : IProp I B U :=
  iprop(□ ∀ (h : List C) (n : Nat) (τf : Nat → C), ⌜RunAt h n τf⌝ -∗ hist h ∗ Sys n -∗
    upd iprop(∃ l, bundle s l n τf ∗ hist (h ++ [τf (n + 1)]) ∗ Sys (n + 1)))

instance sysStep_persistent (s : I) (Sys : Nat → IProp I B U) :
    Persistent (sysStep (C := C) s Sys) := by
  unfold sysStep; infer_instance

theorem sysStep_elim {s : I} {Sys : Nat → IProp I B U} {h : List C} {n : Nat} {τf : Nat → C}
    (hr : RunAt h n τf) :
    sysStep s Sys ∗ hist h ∗ Sys n ⊢
      upd iprop(∃ l, bundle s l n τf ∗ hist (h ++ [τf (n + 1)]) ∗ Sys (n + 1)) := by
  unfold sysStep
  iintro ⟨#H, HS⟩
  iapply H $$ %h %n %τf %hr HS

theorem sysStep_mono {s t : I} {Sys : Nat → IProp I B U} (h : s ≤ t) :
    sysStep (C := C) t Sys ⊢ sysStep s Sys := by
  unfold sysStep
  iintro #H !> %hh %n %τf %hr HS
  imod H $$ %hh %n %τf %hr HS with ⟨%l, #Hb, Hh, HS⟩
  imodintro
  iexists l
  isplitr
  · iapply bundle_mono h $$ Hb
  isplitl [Hh]
  · iexact Hh
  · iexact HS

/-! ## Records -/

/-- The record of `G` at `n`, at rank `s`: for every system with the one-step property at rank
`s`, from the history and the system at `n`, the masked update of `⌜G ⟨n, τf⟩⌝`. -/
def record (s : I) (G : TrProp C) (n : Nat) : IProp I B U :=
  iprop(□ ∀ (Sys : Nat → IProp I B U) (h : List C) (τf : Nat → C), sysStep s Sys -∗
    ⌜RunAt h n τf⌝ -∗ hist h ∗ Sys n -∗ upd iprop(⌜G ⟨n, τf⟩⌝))

instance record_persistent (s : I) (G : TrProp C) (n : Nat) :
    Persistent (record (B := B) (U := U) s G n) := by
  unfold record; infer_instance

theorem record_elim {s : I} {G : TrProp C} {n : Nat} {Sys : Nat → IProp I B U} {h : List C}
    {τf : Nat → C} (hr : RunAt h n τf) :
    record s G n ∗ sysStep s Sys ∗ hist h ∗ Sys n ⊢ upd iprop(⌜G ⟨n, τf⟩⌝) := by
  unfold record
  iintro ⟨#H, #ST, HS⟩
  iapply H $$ %Sys %h %τf ST %hr HS

/-- Records are monotone in the trace property. -/
theorem record_mono {s : I} {G G' : TrProp C} {n : Nat} (hG : ∀ t, G t → G' t) :
    record s G n ⊢ (record s G' n : IProp I B U) := by
  unfold record
  iintro #H !> %Sys %h %τf #ST %hr HS
  ihave H' := H $$ %Sys %h %τf ST %hr HS
  iapply fupd_mono (pure_mono (hG _)) $$ H'

/-- Records are monotone in the rank: a higher rank assumes more of the system. -/
theorem record_mono_rank {s t : I} {G : TrProp C} {n : Nat} (hst : s ≤ t) :
    record s G n ⊢ (record t G n : IProp I B U) := by
  unfold record
  iintro #H !> %Sys %h %τf #ST %hr HS
  iapply H $$ %Sys %h %τf [] %hr HS
  iapply sysStep_mono hst $$ ST

/-- The record of a conjunction of trace properties. -/
theorem record_forall {α : Sort _} {s : I} {G : α → TrProp C} {n : Nat} :
    (iprop(∀ a, record s (G a) n) : IProp I B U) ⊢ record s (fun t => ∀ a, G a t) n := by
  unfold record
  iintro #H !> %Sys %h %τf #ST %hr HS
  iapply fupd_pure_forall
  iintro %a
  iapply H $$ %a %Sys %h %τf ST %hr HS

theorem record_and {s : I} {G₁ G₂ : TrProp C} {n : Nat} :
    record s G₁ n ∗ record s G₂ n ⊢ (record s (TrProp.and G₁ G₂) n : IProp I B U) := by
  unfold record
  iintro ⟨#H₁, #H₂⟩ !> %Sys %h %τf #ST %hr HS
  imod fupd_pure_keep (R := iprop(hist h ∗ Sys n)) $$ [HS] with ⟨%h₁, HS⟩
  · isplitl []
    · iintro HS
      iapply H₁ $$ %Sys %h %τf ST %hr HS
    · iexact HS
  imod H₂ $$ %Sys %h %τf ST %hr HS with %h₂
  imodintro
  ipureintro
  exact ⟨h₁, h₂⟩

/-- A record of a fact that every run matching a snapshot of the history satisfies. -/
theorem histLb_record {s : I} {G : TrProp C} {h : List C} {n : Nat}
    (hG : ∀ τf, HistTrace h τf → G ⟨n, τf⟩) : histLb h ⊢ (record s G n : IProp I B U) := by
  unfold record
  iintro #Hlb !> %Sys %h' %τf - %⟨-, hh', hlen'⟩ ⟨Hh, -⟩
  icases TraceG.hist_lb_prefix h' h $$ [Hh Hlb] with %hpre
  · isplitl [Hh]
    · iexact Hh
    · iexact Hlb
  imodintro
  ipureintro
  exact hG τf (hh'.of_prefix hpre)

/-! ## The floor of a record, and guarantees -/

/-- The record of `G` at `n`, cut down to rank `s` so that it can be stored there. -/
def recordAt (s : I) (G : TrProp C) (n : Nat) : IProp I B U := floor s (record s G n)

instance recordAt_persistent (s : I) (G : TrProp C) (n : Nat) :
    Persistent (recordAt (B := B) (U := U) s G n) := by
  unfold recordAt; infer_instance

instance HasRank.recordAt (s : I) (G : TrProp C) (n : Nat) :
    HasRank (NoStepIndex.recordAt (B := B) (U := U) s G n) s := by
  unfold NoStepIndex.recordAt; exact inferInstance

theorem recordAt_elim {s : I} {G : TrProp C} {n : Nat} :
    recordAt s G n ⊢ (record s G n : IProp I B U) := floor_elim

theorem recordAt_intro {s : I} {G : TrProp C} {n : Nat} {Γ : IProp I B U} (hΓ : Fits s Γ)
    (h : Γ ⊢ record s G n) : Γ ⊢ recordAt s G n := floor_intro hΓ h

theorem recordAt_mono {s : I} {G G' : TrProp C} {n : Nat} (hG : ∀ t, G t → G' t) :
    recordAt s G n ⊢ (recordAt s G' n : IProp I B U) := floor_mono (record_mono hG)

theorem recordAt_mono_rank {s t : I} {G : TrProp C} {n : Nat} (hst : s ≤ t) :
    recordAt s G n ⊢ (recordAt t G n : IProp I B U) :=
  recordAt_intro (fits_floor.mono hst) (floor_elim.trans (record_mono_rank hst))

/-- `P ⊨ₜ G`: from the history at any position `n` and `P`, the record of `G` at `n`, at the rank
`s` found for `P`. -/
def guar (P : IProp I B U) {s : I} [HasRank P s] (G : TrProp C) : IProp I B U :=
  iprop(□ ∀ (h : List C) (n : Nat), ⌜h.length = n + 1⌝ -∗ hist h ∗ P -∗ recordAt s G n)

@[inherit_doc] scoped infix:25 " ⊨ₜ " => guar

instance guar_persistent (P : IProp I B U) {s : I} [HasRank P s] (G : TrProp C) :
    Persistent (P ⊨ₜ G) := by
  unfold guar; infer_instance

instance HasRank.guar (P : IProp I B U) {s : I} [HasRank P s] (G : TrProp C) :
    HasRank (P ⊨ₜ G) s := by
  unfold NoStepIndex.guar; exact inferInstance

theorem guar_elim {P : IProp I B U} {s : I} [HasRank P s] {G : TrProp C} {h : List C} {n : Nat}
    (hlen : h.length = n + 1) : (P ⊨ₜ G) ∗ hist h ∗ P ⊢ recordAt s G n := by
  unfold guar
  iintro ⟨#H, HP⟩
  iapply H $$ %h %n %hlen HP

/-- Weakening of the content and raising of the rank. -/
theorem guar_mono {P Q : IProp I B U} {s t : I} [HasRank P s] [HasRank Q t] {G : TrProp C}
    (hst : s ≤ t) : □ (Q -∗ P) ∗ (P ⊨ₜ G) ⊢ Q ⊨ₜ G := by
  unfold guar
  iintro ⟨#HQP, #H⟩ !> %h %n %hlen ⟨Hh, HQ⟩
  ihave HP := HQP $$ HQ
  ihave #R := H $$ %h %n %hlen [Hh HP]
  · isplitl [Hh]
    · iexact Hh
    · iexact HP
  iapply recordAt_mono_rank hst $$ R

theorem guar_weaken {P : IProp I B U} {s : I} [HasRank P s] {G G' : TrProp C}
    (hG : ∀ t, G t → G' t) : (P ⊨ₜ G) ⊢ P ⊨ₜ G' := by
  unfold guar
  iintro #H !> %h %n %hlen HP
  ihave #R := H $$ %h %n %hlen HP
  iapply recordAt_mono hG $$ R

/-- A separating conjunction guarantees the conjunction, at any rank above both ranks. -/
theorem guar_sep {P Q : IProp I B U} {r r' t : I} [HasRank P r] [HasRank Q r']
    [HasRank iprop(P ∗ Q) t] {G₁ G₂ : TrProp C} (h₁ : r ≤ t) (h₂ : r' ≤ t) :
    (P ⊨ₜ G₁) ∗ (Q ⊨ₜ G₂) ⊢ iprop(P ∗ Q) ⊨ₜ TrProp.and G₁ G₂ := by
  unfold guar
  iintro ⟨#H₁, #H₂⟩ !> %h %n %hlen ⟨Hh, HP, HQ⟩
  ihave #R₁ := H₁ $$ %h %n %hlen [Hh HP]
  · isplitl [Hh]
    · iexact Hh
    · iexact HP
  ihave #R₂ := H₂ $$ %h %n %hlen [Hh HQ]
  · isplitl [Hh]
    · iexact Hh
    · iexact HQ
  iapply recordAt_intro (Γ := iprop(recordAt t G₁ n ∗ recordAt t G₂ n)) HasRank.fits
    ((sep_mono recordAt_elim recordAt_elim).trans record_and)
  isplitl
  · iapply recordAt_mono_rank h₁ $$ R₁
  · iapply recordAt_mono_rank h₂ $$ R₂

/-! ## The canonical trace property -/

/-- The canonical trace property of `Q`: the meet of the trace properties that `Q` validly
guarantees, at the rank found for `Q`. -/
def TrProp.canon (Q : IProp I B U) {s : I} [HasRank Q s] : TrProp C :=
  fun t => ∀ G : {G : TrProp C // ⊢ Q ⊨ₜ G}, G.1 t

theorem guar_canon (Q : IProp I B U) {s : I} [HasRank Q s] : ⊢ Q ⊨ₜ TrProp.canon (C := C) Q := by
  unfold guar
  iintro !> %h %n %hlen HQ
  ihave #R : ∀ G : {G : TrProp C // ⊢ Q ⊨ₜ G}, recordAt s G.1 n $$ [HQ]
  · iintro %G
    iapply guar_elim hlen
    isplitl []
    · iapply G.2
    · iexact HQ
  iapply recordAt_intro (Γ := iprop(∀ G : {G : TrProp C // ⊢ Q ⊨ₜ G}, recordAt s G.1 n))
    HasRank.fits ((forall_mono fun _ => recordAt_elim).trans
      (record_forall.trans (record_mono (G' := TrProp.canon Q) fun _ ht => ht)))
  iexact R

theorem canon_le {Q : IProp I B U} {s : I} [HasRank Q s] {G : TrProp C} (h : ⊢ Q ⊨ₜ G)
    (t : Trace C) (ht : TrProp.canon (C := C) Q t) : G t :=
  ht ⟨G, h⟩

/-! ## State facts -/

/-- `StateFact P φ`: the history and `P` determine the predicate `φ` of the current
configuration. -/
class StateFact (P : IProp I B U) (φ : outParam (C → Prop)) : Prop where
  state_fact (h : List C) (c : C) : h.getLast? = some c → hist h ∗ P ⊢ ⌜φ c⌝

theorem guar_now (P : IProp I B U) {s : I} [HasRank P s] (φ : C → Prop) [StateFact P φ] :
    ⊢ P ⊨ₜ TrProp.now φ := by
  unfold guar
  iintro !> %h %n %hlen ⟨Hh, HP⟩
  have hn : n < h.length := by omega
  have hlast : h.getLast? = some h[n] := by
    rw [List.getLast?_eq_getElem?, hlen]
    exact List.getElem?_eq_getElem hn
  ihave %hφ := StateFact.state_fact (P := P) h h[n] hlast $$ [Hh HP]
  · isplitl [Hh]
    · iexact Hh
    · iexact HP
  have key : ∀ τf, HistTrace h τf → TrProp.now φ ⟨n, τf⟩ := fun τf hh => by
    change φ (τf n)
    rw [← hh n hn]
    exact hφ
  ihave #Hlb := TraceG.hist_lb h $$ Hh
  iapply recordAt_intro (Γ := histLb h) ((TraceG.fits_histLb h).mono (Rank.zero_le s))
    (histLb_record key)
  iexact Hlb

end NoStepIndex

end
