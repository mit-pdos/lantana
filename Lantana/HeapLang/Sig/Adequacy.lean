/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Sig.Temporal
public import Lantana.ProgramLogic.Adequacy.Safety
public import NoStepIndex.ProofMode.CodeNotation

/-! # Adequacy at a signature

The adequacy theorems of HeapLang at a signature `S : Sig`, for the judgment at what is known
(`S.lwp`) at the full mask, on the fair runs from a configuration `(tp, σ)` (`FairFrom`). Their
premise starts from the initial resources of the run (`Sig.initRes`): for each thread its token,
its running handle, its empty children and its empty bill; the counts of the fair choices of the
signature, each at zero; and the heap of `σ` as points-to.
The ghost state of the run, its state interpretation and the decoder are built inside. What the
general theorems (`Lantana/ProgramLogic/Adequacy/`) ask of the bound is met at the signature: its
program parameters at rank zero (`Sig.lProgramRank`), the decoder of what is known below the
bound, and a positive bound; of the postconditions, a temporal theorem asks that they fit at the
rank of the bound, which a postcondition with a rank does on its own. The forms for one main
thread (`tp = [e]`) take the premise of the main thread alone: from its token, its handles, the
counts and the points-to, the commitments and then the judgment of the main thread.

## Main statements
`Sig.plwp_adequacy_safety`, `Sig.plwp_adequacy_temporal`, `Sig.plwp_adequacy_temporal_safety`,
`Sig.plwp_adequacy_temporal_notStuck`, and for one main thread `Sig.plwp_adequacy_safety_main`,
`Sig.plwp_adequacy_temporal_main`, `Sig.plwp_adequacy_temporal_safety_main`,
`Sig.plwp_adequacy_temporal_notStuck_main`; `Sig.terminate_finally` for the last step of a thread
that commits to return -/

@[expose] public noncomputable section

namespace Lantana
open Iris Iris.BI Iris.ProofMode Iris.Algebra ORA NoStepIndex NoStepIndex.Formula
open Lantana.Formula Lantana.Model Lantana.HeapLang
open Ordinals (Ordinal)
open scoped Lantana.TrProp

namespace Sig
variable {S : Sig}

/-! ## The initial resources -/

/-- The initial element of the base of the signature `S` at the start of a run from the pool `tp`
at the state `σ`, whose first configuration has the events `es`: the authority of the empty heap,
the initial thread map of `tp`, the model of no obligation, the history of the one entry
`(σ, tp, es)`, and the unit of the user's resources. The heap of `σ` is allocated from it by an
update. -/
private def baseInit (S : Sig) (σ : State) (tp : ThreadPool Exp) (es : List Empty) : S.Base :=
  ((heapInit (∅ : HeapF (Option Val)) [] (threadMapInit tp, modelInit S.Idx 0,
    traceInit (σ, tp, es)) : HeapLang.Core S.Idx), (unit : S.ExtRes))

/-- The initial element is valid. -/
private theorem baseInit_valid (σ : State) (tp : ThreadPool Exp) (es : List Empty) :
    ✓ S.baseInit σ tp es :=
  ⟨heapInit_valid _ _ ⟨threadMapInit_valid tp, modelInit_valid _ 0, traceInit_valid _⟩,
    unit_valid⟩

/-- The initial element gives the initial elements of the cells of the model and of the trace
layer, which the general theorems take, the authority of the empty heap, the authority of the
thread map of `tp` and the token of each thread. -/
private theorem ownBase_baseInit (σ : State) (tp : ThreadPool Exp) (es : List Empty) :
    (ownBase (S.baseInit σ tp es) : S.iProp) ⊢
      ownBaseIn (modelInit S.Idx 0) ∗ ownBaseIn (traceInit (σ, tp, es)) ∗
        (heapInterp (∅ : HeapF (Option Val)) ∗ threadMapAuth tp ∗
          [∗list] j ↦ e ∈ tp, threadExpr j [] e) := by
  unfold baseInit heapInit
  refine (ownOf_pair (c := Component.base) _ _).1.trans ?_
  refine (sep_mono_left (ownOf_pair _ _).1).trans ?_
  refine (sep_mono_left (sep_mono_right (ownOf_pair _ _).1)).trans ?_
  refine (sep_mono_left (sep_mono_right (sep_mono_right (ownOf_pair _ _).1))).trans ?_
  have hheap : (ownBaseIn ((HeapView.Auth (DFrac.own 1)
      (Std.PartialMap.map (fun v => toAgree (⟨v⟩ : DiscreteO (Option Val)))
        (∅ : HeapF (Option Val))) •
        ◯V heapFrags (∅ : HeapF (Option Val)) [] : HeapR Loc (Option Val) HeapF)) : S.iProp) ⊢
      heapInterp (∅ : HeapF (Option Val)) :=
    ownOf_op.1.trans sep_elim_left
  refine sep_elim_left.trans ((sep_mono hheap
    (sep_mono (ownBaseIn_threadMapInit (B := S.Base) (GF := S.GF) tp) (sep_mono
      (.rfl : ownBaseIn (modelInit S.Idx 0) ⊢ (ownBaseIn (modelInit S.Idx 0) : S.iProp))
      (.rfl : ownBaseIn (traceInit (σ, tp, es)) ⊢
        (ownBaseIn (traceInit (σ, tp, es)) : S.iProp))))).trans ?_)
  iintro ⟨Hh, ⟨Ha, HT⟩, Hm, Htr⟩
  iframe

/-- The heap of the state `σ` as points-to: the whole points-to of each location of the heap, at
its content. -/
abbrev heapPointsTo (S : Sig) (σ : State) : S.iProp :=
  bigSepM (M := HeapF) (fun l v => pointsTo l (.own 1) v) σ.heap

/-- The initial resources of a run of HeapLang from the pool `tp` at the state `σ`, which the
adequacy theorems hand to their premise: for each thread of the pool, its token, its running
handle, its empty children and its empty bill; the counts of the fair choices of the signature,
each at zero; and the heap of `σ` as points-to (`S.heapPointsTo σ`). Reducible, so that the
proof mode sees the parts. -/
abbrev initRes (S : Sig) (σ : State) (tp : ThreadPool Exp) : S.iProp :=
  iprop(([∗list] j ↦ e ∈ tp, threadExpr j [] e ∗ thActive j ∗ thKids j ∅ ∗ thCarriers j ∅) ∗
    Fair.counts (fun _ : S.Idx => some 0) ∗ S.heapPointsTo σ)

variable {σ : State} {tp : ThreadPool Exp}

/-- The start of every adequacy theorem: the initial resources of the threads and of the counts,
as the general theorems hand them, with those of the initial element and the heap of `σ`
allocated, are the initial resources of the run; from a model update of what is known, the
general premise follows. -/
private theorem start_mupd {X : S.iProp} (h : S.initRes σ tp ⊢ S.mupd ⊤ ⊤ X) :
    (heapInterp (∅ : HeapF (Option Val)) ∗ threadMapAuth tp ∗
        [∗list] j ↦ e ∈ tp, threadExpr j [] e : S.iProp) ⊢
      initPieces σ tp -∗ Fair.counts (fun _ : S.Idx => some 0) -∗
        |==> S.fupd ⊤ ⊤ iprop(stateInterp σ [] tp ∗ S.mupd ⊤ ⊤ X) := by
  iintro ⟨Hh, Ha, HT⟩ Hk Hc
  imod heap_alloc_big σ.heap ∅ (Std.LawfulPartialMap.disjoint_empty_right _) $$ Hh with ⟨Hh, Hl⟩
  rw [Std.LawfulPartialMap.union_empty_right (M := HeapF)]
  ihave Hk := init_threads σ tp $$ Hk
  ihave Hk := (bigSepL_range_length tp _).1 $$ Hk
  ihave HX := h $$ [HT Hk Hc Hl]
  · unfold initRes
    iframe Hc Hl
    iapply BigSepL.bigSepL_sep_eqv.2
    iframe
  imodintro
  iapply NoStepIndex.fupd_intro
  rw [stateInterp_eq]
  iframe

/-- The initial element is initial under the bound of the signature. -/
private theorem initial_baseInit (es : List Empty) :
    Initial S.bound (iprop(ownBaseIn (modelInit S.Idx 0) ∗ ownBaseIn (traceInit (σ, tp, es)) ∗
      (heapInterp (∅ : HeapF (Option Val)) ∗ threadMapAuth tp ∗
        [∗list] j ↦ e ∈ tp, threadExpr j [] e)) : S.iProp) :=
  let ⟨w, hw⟩ := initial_ownBase (β := S.bound) (U := Form S.nodes S.asks)
    (S.baseInit_valid σ tp es)
  ⟨w, sep_mono_left (S.ownBase_baseInit σ tp es) w hw⟩

/-- The judgments at what is known of the threads of a pool, under the model update of what is
known, are those of the general theorems: what is known closes its calls. -/
private theorem mupd_lwps_plwps {Ψ : ThreadId → Val → S.iProp} :
    S.mupd ⊤ ⊤ ([∗list] j ↦ e ∈ tp, S.lwp j ⊤ e (lwp.liftTerm j Ψ)) ⊢
      Lantana.mupd S.bound (S.level.dec S.known) ⊤ ⊤
        ([∗list] j ↦ e ∈ tp, plwp S.bound (S.level.dec S.known) ∅ ⊥ j ⊤ e (lwp.liftTerm j Ψ)) :=
  mupd_mono (BigSepL.bigSepL_mono fun _ => Theory.plwp_close S.theory)

/-! ## Safety -/

/-- **Safety adequacy at a signature.** On every fair run from `(tp, σ)` (`FairFrom`: a behavior,
fairly scheduled, on which the fair choices of the signature are strongly fair, from `(tp, σ)`),
no thread of the pool is ever stuck, and the thread `j` of the pool, once terminated with `v`,
satisfies `φ j v` (`safetyIris j φ`), when the initial resources of the run (`S.initRes`) give,
under the model update of what is known, the judgment at what is known of each thread with the
pure postcondition `φ`. -/
theorem plwp_adequacy_safety (j : ThreadId) (φ : ThreadId → Val → Prop)
    (h : S.initRes σ tp ⊢ S.mupd ⊤ ⊤
      ([∗list] i ↦ e ∈ tp, S.lwp i ⊤ e (lwp.liftTerm i fun i v => iprop(⌜φ i v⌝))))
    (hj : j < tp.length) {τ : Trace (EventCfg Exp State Empty)} (hτ : FairFrom S.Idx σ tp τ) :
    safetyIris j φ τ := by
  refine Lantana.plwp_adequacy_safety (β := S.bound) j φ initial_baseInit ?_ hj hτ
  iintro HQ Hk Hc
  ihave H := start_mupd h $$ HQ Hk Hc
  imod H
  imodintro
  iexists S.level.dec S.known
  imod H with ⟨Hs, H⟩
  imodintro
  iframe Hs
  iapply mupd_lwps_plwps $$ H

/-! ## Temporal adequacy -/

/-- **Temporal adequacy at a signature.** Every fair run from `(tp, σ)` (`FairFrom`: a behavior,
fairly scheduled, on which the fair choices of the signature are strongly fair, from `(tp, σ)`)
satisfies `T`, when the initial resources of the run (`S.initRes`) give, under the model update
of what is known, a resource `P` that guarantees `T` at some level at what is known, and from
`P`, under the model update, the judgment at what is known of each thread, with postconditions
`Ψ` that fit at the rank of the bound (automatic for a postcondition with a rank, a pure one
included). -/
theorem plwp_adequacy_temporal {T : TrProp (EventCfg Exp State Empty)}
    {Ψ : ThreadId → Val → S.iProp}
    (h : S.initRes σ tp ⊢ S.mupd ⊤ ⊤ iprop(∃ (s : Ordinal.{0}) (P : S.iProp),
      S.guar s P T ∗ P ∗ (P -∗ S.mupd ⊤ ⊤ ([∗list] j ↦ e ∈ tp, S.lwp j ⊤ e (lwp.liftTerm j Ψ)))))
    {τ : Trace (EventCfg Exp State Empty)} (hτ : FairFrom S.Idx σ tp τ)
    (hΨ : ∀ j v, Fits (Rank.succ S.rank) (Ψ j v) :=
      by exact fun _ _ => HasRank.fits_of_le RankLe.le) :
    T τ := by
  refine Lantana.plwp_adequacy_temporal (Rank.lt_succ_iff.2 (Rank.zero_le _)) S.lProgramRank
    initial_baseInit ?_ hτ
  iintro HQ Hk Hc
  ihave H := start_mupd h $$ HQ Hk Hc
  imod H
  imodintro
  iexists S.level.dec S.known, Ψ
  isplitr
  · ipureintro
    exact ⟨inferInstance, hΨ⟩
  imod H with ⟨Hs, H⟩
  imodintro
  iframe Hs
  iapply mupd_mono $$ H
  iintro ⟨%s, %P, #HG, HP, HW⟩
  iexists s, P
  iframe HG HP
  iintro HP
  iapply mupd_lwps_plwps $$ [HW HP]
  iapply HW $$ HP

/-- The premise of temporal adequacy gives that of safety: the guarantee is dropped. -/
private theorem mupd_drop_guar {T : TrProp (EventCfg Exp State Empty)} {X : S.iProp} :
    S.mupd ⊤ ⊤ iprop(∃ (s : Ordinal.{0}) (P : S.iProp), S.guar s P T ∗ P ∗ (P -∗ S.mupd ⊤ ⊤ X)) ⊢
      S.mupd ⊤ ⊤ X := by
  iintro H
  iapply mupd_trans
  iapply mupd_mono $$ H
  iintro ⟨%s, %P, -, HP, HW⟩
  iapply HW $$ HP

/-- **Temporal adequacy and safety on the same runs at a signature**, from the premise of temporal
adequacy with the pure postconditions `φ`: every fair run from `(tp, σ)` (`FairFrom`) satisfies
`T`, no thread of the pool is ever stuck, and the thread `j` of the pool, once terminated with
`v`, satisfies `φ j v`. -/
theorem plwp_adequacy_temporal_safety {T : TrProp (EventCfg Exp State Empty)} (j : ThreadId)
    (φ : ThreadId → Val → Prop)
    (h : S.initRes σ tp ⊢ S.mupd ⊤ ⊤ iprop(∃ (s : Ordinal.{0}) (P : S.iProp),
      S.guar s P T ∗ P ∗ (P -∗ S.mupd ⊤ ⊤
        ([∗list] i ↦ e ∈ tp, S.lwp i ⊤ e (lwp.liftTerm i fun i v => iprop(⌜φ i v⌝))))))
    (hj : j < tp.length) {τ : Trace (EventCfg Exp State Empty)} (hτ : FairFrom S.Idx σ tp τ) :
    T τ ∧ safetyIris j φ τ :=
  ⟨plwp_adequacy_temporal h hτ, plwp_adequacy_safety j φ (h.trans mupd_drop_guar) hj hτ⟩

/-- **No thread is ever stuck**, beside the temporal property, at a signature, from the premise of
temporal adequacy, for a pool with a thread: every fair run from `(tp, σ)` (`FairFrom`)
satisfies `T`, and at every position no thread of the pool is stuck. -/
theorem plwp_adequacy_temporal_notStuck {T : TrProp (EventCfg Exp State Empty)}
    {Ψ : ThreadId → Val → S.iProp}
    (h : S.initRes σ tp ⊢ S.mupd ⊤ ⊤ iprop(∃ (s : Ordinal.{0}) (P : S.iProp),
      S.guar s P T ∗ P ∗ (P -∗ S.mupd ⊤ ⊤ ([∗list] j ↦ e ∈ tp, S.lwp j ⊤ e (lwp.liftTerm j Ψ)))))
    (htp : tp ≠ []) {τ : Trace (EventCfg Exp State Empty)} (hτ : FairFrom S.Idx σ tp τ)
    (hΨ : ∀ j v, Fits (Rank.succ S.rank) (Ψ j v) :=
      by exact fun _ _ => HasRank.fits_of_le RankLe.le) :
    T τ ∧ (□ₜ TrProp.atomic fun c : EventCfg Exp State Empty => c.cfg.NotStuck) τ := by
  refine ⟨plwp_adequacy_temporal h hτ hΨ, TrProp.always_mono (fun _ h => h.1) τ
    (plwp_adequacy_safety 0 (fun _ _ => True) ((h.trans mupd_drop_guar).trans ?_)
      (List.length_pos_iff.mpr htp) hτ)⟩
  exact mupd_mono (BigSepL.bigSepL_mono fun _ =>
    glwp_mono fun _ => sep_mono_right (pure_intro trivial))

/-! ## One main thread -/

/-- A model update of a guarantee, a resource and the update of `X` from it gives that of `Y`,
when `X` gives `Y`. -/
private theorem mupd_guar_mono {T : TrProp (EventCfg Exp State Empty)} {X Y : S.iProp}
    (h : X ⊢ Y) :
    S.mupd ⊤ ⊤ iprop(∃ (s : Ordinal.{0}) (P : S.iProp), S.guar s P T ∗ P ∗ (P -∗ S.mupd ⊤ ⊤ X)) ⊢
      S.mupd ⊤ ⊤ iprop(∃ (s : Ordinal.{0}) (P : S.iProp),
        S.guar s P T ∗ P ∗ (P -∗ S.mupd ⊤ ⊤ Y)) :=
  mupd_mono (exists_mono fun _ => exists_mono fun _ => sep_mono_right (sep_mono_right
    (wand_mono_right (mupd_mono h))))

section Main
variable {e : Exp}

/-- The judgment of the main thread is that of the pool of the main thread alone. -/
private theorem lwp_singleton {Ψ : ThreadId → Val → S.iProp} :
    S.lwp 0 ⊤ e (lwp.liftTerm 0 Ψ) ⊢ [∗list] j ↦ e ∈ [e], S.lwp j ⊤ e (lwp.liftTerm j Ψ) :=
  (BigSepL.bigSepL_singleton (Φ := fun j e => S.lwp j ⊤ e (lwp.liftTerm j Ψ))).2

/-- The premise of a main thread gives the premise of the pool of the main thread alone. -/
private theorem initRes_main {X : S.iProp}
    (h : threadExpr 0 [] e ⊢ thActive 0 -∗ thKids 0 ∅ -∗ thCarriers 0 ∅ -∗
      Fair.counts (fun _ : S.Idx => some 0) -∗ S.heapPointsTo σ -∗ S.mupd ⊤ ⊤ X) :
    S.initRes σ [e] ⊢ S.mupd ⊤ ⊤ X := by
  iintro ⟨HT, Hc, Hl⟩
  icases BigSepL.bigSepL_singleton.1 $$ HT with ⟨HT, HA, HK, HB⟩
  iapply h $$ HT HA HK HB Hc Hl

/-- **Safety adequacy for one main thread.** On every fair run from `([e], σ)` (`FairFrom`: a
behavior, fairly scheduled, on which the fair choices of the signature are strongly fair, from
`([e], σ)`), no thread is ever stuck, and the main thread, once terminated with `v`, satisfies
`φ v`, when the token of the main thread gives, from its running handle (`thActive 0`), its
empty children (`thKids 0 ∅`), its empty bill (`thCarriers 0 ∅`), the counts of the fair choices
of the signature, each at zero, and the heap of `σ` as points-to, under the model update of what
is known, the judgment at what is known of the main thread with the pure postcondition `φ`. -/
theorem plwp_adequacy_safety_main (φ : Val → Prop)
    (h : threadExpr 0 [] e ⊢ thActive 0 -∗ thKids 0 ∅ -∗ thCarriers 0 ∅ -∗
      Fair.counts (fun _ : S.Idx => some 0) -∗ S.heapPointsTo σ -∗
      S.mupd ⊤ ⊤ (S.lwp 0 ⊤ e (lwp.liftTerm 0 fun _ v => iprop(⌜φ v⌝))))
    {τ : Trace (EventCfg Exp State Empty)} (hτ : FairFrom S.Idx σ [e] τ) :
    safetyIris 0 (fun _ v => φ v) τ :=
  plwp_adequacy_safety (tp := [e]) 0 (fun _ v => φ v)
    ((initRes_main h).trans (mupd_mono lwp_singleton)) Nat.zero_lt_one hτ

/-- **Temporal adequacy for one main thread.** Every fair run from `([e], σ)` (`FairFrom`: a
behavior, fairly scheduled, on which the fair choices of the signature are strongly fair, from
`([e], σ)`) satisfies `T`, when the token of the main thread gives, from its running handle
(`thActive 0`), its empty children (`thKids 0 ∅`), its empty bill (`thCarriers 0 ∅`), the counts
of the fair choices of the signature, each at zero, and the heap of `σ` as points-to, under the
model update of what is known, a resource `P` that guarantees `T` at
some level at what is known, and from `P`, under the model update, the judgment at what is known
of the main thread, with a postcondition `Ψ` that fits at the rank of the bound (automatic for a
postcondition with a rank, a pure one included). -/
theorem plwp_adequacy_temporal_main {T : TrProp (EventCfg Exp State Empty)}
    {Ψ : ThreadId → Val → S.iProp}
    (h : threadExpr 0 [] e ⊢ thActive 0 -∗ thKids 0 ∅ -∗ thCarriers 0 ∅ -∗
      Fair.counts (fun _ : S.Idx => some 0) -∗ S.heapPointsTo σ -∗
      S.mupd ⊤ ⊤ iprop(∃ (s : Ordinal.{0}) (P : S.iProp),
        S.guar s P T ∗ P ∗ (P -∗ S.mupd ⊤ ⊤ (S.lwp 0 ⊤ e (lwp.liftTerm 0 Ψ)))))
    {τ : Trace (EventCfg Exp State Empty)} (hτ : FairFrom S.Idx σ [e] τ)
    (hΨ : ∀ j v, Fits (Rank.succ S.rank) (Ψ j v) :=
      by exact fun _ _ => HasRank.fits_of_le RankLe.le) :
    T τ :=
  plwp_adequacy_temporal (tp := [e]) ((initRes_main h).trans (mupd_guar_mono lwp_singleton)) hτ hΨ

/-- **Temporal adequacy and safety on the same runs for one main thread**, from the premise of
temporal adequacy with the pure postcondition `φ`: every fair run from `([e], σ)` (`FairFrom`)
satisfies `T`, no thread is ever stuck, and the main thread, once terminated with `v`, satisfies
`φ v`. -/
theorem plwp_adequacy_temporal_safety_main {T : TrProp (EventCfg Exp State Empty)}
    (φ : Val → Prop)
    (h : threadExpr 0 [] e ⊢ thActive 0 -∗ thKids 0 ∅ -∗ thCarriers 0 ∅ -∗
      Fair.counts (fun _ : S.Idx => some 0) -∗ S.heapPointsTo σ -∗
      S.mupd ⊤ ⊤ iprop(∃ (s : Ordinal.{0}) (P : S.iProp), S.guar s P T ∗ P ∗
        (P -∗ S.mupd ⊤ ⊤ (S.lwp 0 ⊤ e (lwp.liftTerm 0 fun _ v => iprop(⌜φ v⌝))))))
    {τ : Trace (EventCfg Exp State Empty)} (hτ : FairFrom S.Idx σ [e] τ) :
    T τ ∧ safetyIris 0 (fun _ v => φ v) τ :=
  plwp_adequacy_temporal_safety (tp := [e]) 0 (fun _ v => φ v)
    ((initRes_main h).trans (mupd_guar_mono lwp_singleton)) Nat.zero_lt_one hτ

/-- **No thread is ever stuck**, beside the temporal property, for one main thread, from the
premise of temporal adequacy: every fair run from `([e], σ)` (`FairFrom`) satisfies `T`, and at
every position no thread is stuck. -/
theorem plwp_adequacy_temporal_notStuck_main {T : TrProp (EventCfg Exp State Empty)}
    {Ψ : ThreadId → Val → S.iProp}
    (h : threadExpr 0 [] e ⊢ thActive 0 -∗ thKids 0 ∅ -∗ thCarriers 0 ∅ -∗
      Fair.counts (fun _ : S.Idx => some 0) -∗ S.heapPointsTo σ -∗
      S.mupd ⊤ ⊤ iprop(∃ (s : Ordinal.{0}) (P : S.iProp),
        S.guar s P T ∗ P ∗ (P -∗ S.mupd ⊤ ⊤ (S.lwp 0 ⊤ e (lwp.liftTerm 0 Ψ)))))
    {τ : Trace (EventCfg Exp State Empty)} (hτ : FairFrom S.Idx σ [e] τ)
    (hΨ : ∀ j v, Fits (Rank.succ S.rank) (Ψ j v) :=
      by exact fun _ _ => HasRank.fits_of_le RankLe.le) :
    T τ ∧ (□ₜ TrProp.atomic fun c : EventCfg Exp State Empty => c.cfg.NotStuck) τ :=
  plwp_adequacy_temporal_notStuck (tp := [e])
    ((initRes_main h).trans (mupd_guar_mono lwp_singleton)) (List.cons_ne_nil _ _) hτ hΨ

end Main

/-! ## The end of a thread -/

/-- A thread `i` that has returned `v`, whose only child is its commitment `k` to return `v`,
stored as a finally, discharges `k` and terminates: the last step of the premise of a thread
that commits to return. -/
theorem terminate_finally {G : S.Know} (i : ThreadId) (E : NSet Name) (v : Val) (k : OblId)
    (s : Ordinal.{0}) (N : Namespace) (hN : ↑N ⊆ E := by solve_ndisj) :
    threadExpr i [] (Exp.ofVal v) ⊢ thActive i -∗ thKids i {k} -∗ oblKids k ∅ -∗
      S.finallyI s N k 1 code(threadExpr i [] (Exp.ofVal v)) -∗
      S.mupdAt G E E iprop(threadExpr i [] (Exp.ofVal v) ∗ Th.done i) := by
  iintro HT HA HK Hk HF
  imod Level.finallyI_discharge_mupd (E := E) (.thread i) {k} (OblIds.mem_insert.2 (.inl rfl)) hN
    $$ HK Hk HF [HT] with ⟨HT, HK, -⟩
  · iexact HT
  rw [OblIds.erase_singleton]
  imod Th.terminate E i $$ HA HK with Hdone
  imodintro
  iframe HT Hdone

end Sig

end Lantana

end
