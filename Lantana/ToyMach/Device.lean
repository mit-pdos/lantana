/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ToyMach.EraCut
public import Lantana.ToyMach.Wait

/-! # ToyMach: the device with its standing promise

The device of an era owes one promise at all times of its era, `devPops m` in the era's crash
registry (`Lantana.ToyMach.EraRegistry`): the era emits more than `m` bytes, `m` the bytes it had
emitted when the promise was made, or its queue is empty.  It is discharged and made anew at
every pop.

The invariant on what was sent (`sendQuarterInv`): the queue, a quarter of the bytes the era has
emitted and what the primary has sent, the emitted bytes followed by the queue being what was
sent; the registry's link holds the other quarter, the state interpretation the other half.

The pop arm with a model update after the step (`wpDevAt_pop_acc_mupd`): as `wpDevAt_pop_acc`,
and the caller's update may find the era over, which a live step refutes against the state
interpretation; after the step the caller, given the half of the record of its bill, proves the
loop head at a bill of its choice in a model update, where the registry's operations run.

The loop (`dev_loop`).  Each round splits the promise's reserve (`deviceReserve`): one unit pays
the first attempt of the loop head, one the pop, and the rest fills the package of a fairness
witness of `arm i`, from which the credit of a refused attempt buys back the unit of the next one
(`dev_top_wit`, by induction on the witness's budget).  At the pop arm, with the invariant on what
was sent, the registry and the global formula open around the step, the two quarters of the bytes
emitted make the half the step updates.  After the step the device discharges `devPops m`, with a
snapshot of the bytes emitted if the step emitted one and with half of the queue at the empty
queue, borrowed from the invariant, if it did not; it makes `devPops m'` for the new count, closes
the registry with the link at the new count and the invariant, and starts the next round.  If the
registry is dead, the era is over and the step is not live.  The device's specification from the
fork (`dev_spec_era`) starts the loop with a snapshot of no byte.

The lemmas that open the registry are at the registry's interpretation of the temporal layer,
`regTemporalInterp`, as the registry's operations are.
-/

@[expose] public noncomputable section

namespace Lantana.ToyMach

open Iris Iris.BI Iris.ProofMode Iris.Std
open scoped Lantana.Measure Lantana.TrSpec
open Iris.ProgramLogic (toVal Language PrimStep EvContext)
open Iris.ProgramLogic.PrimStep (primStep)

variable {GF : BundledGFunctors} [ModelGS Idx GF] [TemporalGS Expr State Event GF] [ToyGS GF]

/-! ## The invariant on what was sent -/

/-- The content of an era's invariant on what was sent: the queue, a quarter of the bytes the era
has emitted and what the primary has sent; the emitted bytes followed by the queue are what was
sent, a prefix of `1, 2`. -/
def sendQuarterContent (γs : EraNames) (γ : GName) : IProp GF :=
  iprop(∃ q bs sent, queueVar γs q ∗ outShare γs (1 : Qp).half.half bs ∗ sentVar γ sent ∗
    ⌜bs ++ q = sent ∧ sent <+: [1, 2]⌝)

/-- The invariant of era `g` on what was sent, with a quarter of the bytes emitted. -/
def sendQuarterInv (g : Nat) (γs : EraNames) (γ : GName) : IProp GF :=
  inv (sendN.@g) (sendQuarterContent γs γ)

instance sendQuarterInv_persistent (g : Nat) (γs : EraNames) (γ : GName) :
    Persistent (sendQuarterInv (GF := GF) g γs γ) := by
  unfold sendQuarterInv
  infer_instance

/-- A pop keeps the events well formed: the bytes emitted followed by the queue are what was
sent, a prefix of `1, 2`. -/
private theorem EraBytes.pop {es : List Event} {g : Nat} {bs q sent : List Nat}
    (h : EraBytes es g (some bs)) (hq : bs ++ q = sent) (hs : sent <+: [1, 2]) :
    EraBytes (es ++ popEvents q) g (some (bs ++ q.take 1)) := by
  cases q with
  | nil => simpa [popEvents] using h
  | cons b q =>
    simp only [popEvents, List.take_succ_cons, List.take_zero]
    refine .byteOut b ?_ h
    rw [← hq] at hs
    exact (List.prefix_append_right_inj bs |>.mpr (List.prefix_cons_inj b |>.mpr
      List.nil_prefix)).trans hs

/-- The global invariant on the events is apart from the invariant on what was sent and from the
era's registry. -/
theorem eventsN_subset_diff_sendN_regN (g : Nat) :
    (↑eventsN : CoPset) ⊆ (⊤ \ ↑(sendN.@g)) \ ↑(eraSpec (GF := GF) g).regN := by
  intro p hp
  refine LawfulSet.mem_diff.mpr ⟨LawfulSet.mem_diff.mpr ⟨CoPset.mem_full, fun h' => ?_⟩,
    fun h' => ?_⟩
  · exact ndot_ne_disjoint toyN (by decide : "events" ≠ "send") p
      ⟨hp, nclose_subseteq sendN g p h'⟩
  · exact (LawfulSet.mem_diff.mp (eraRegN_subset_diff_eventsN g p
      (nclose_subseteq (eraRegN.@g) "reg" p h'))).2 hp

omit [ModelGS Idx GF] [TemporalGS Expr State Event GF] in
/-- Two records of the names of an era agree. -/
theorem eraName_agree (g : Nat) (γs γs' : EraNames) :
    eraName (GF := GF) g γs ⊢ eraName g γs' -∗ ⌜γs = γs'⌝ := by
  unfold eraName
  iintro #H₁ #H₂
  iapply MonoList.idx_agree _ _ _ _ $$ H₁ H₂

section Rules

variable [TemporalInterp Expr State Event GF]

variable {γs : EraNames} {g : Nat} {i : ThreadId} {c : Idx → Nat} {B : OblIds}

/-! ## The device's rules -/

/-- The era's certificate, for the weakest precondition of its device. -/
theorem wpDevAt_isEra {d : DevProg} :
    (isEra g γs -∗ wpDevAt γs g i c B d) ⊢@{IProp GF} wpDevAt γs g i c B d := by
  iintro H
  iunfold wpDevAt
  iintro #Hera Hc Hb
  ihave Hwp := H $$ Hera
  iunfold wpDevAt at Hwp
  iapply Hwp $$ Hera Hc Hb

/-- **The device's pop arm, with a model update after the step**, at exact counts and the bill
`B`, paid by one unit of each obligation of `B`: the caller's update supplies the queue, the
era's bytes and the events, as `wpDevAt_pop_acc`, or finds the era over, which a live step
refutes; after the step the caller, given the half of the record of the bill, proves the loop head
at a bill of its choice in a model update.  The step keeps the counts. -/
theorem wpDevAt_pop_acc_mupd :
    Obl.fuels B 1 ⊢@{IProp GF}
      (|={⊤,∅}=> eraOver g ∨ ▷ ∃ q bs es, queueVar γs q ∗ outVar γs bs ∗ eventsVar es ∗
        (⌜Eras es g true ∧ bs = openBytes es⌝ -∗ £ 1 -∗ queueVar γs q.tail -∗
          outVar γs (bs ++ q.take 1) -∗ eventsVar (es ++ popEvents q) -∗ billIs i B -∗
          |={∅,⊤}=>m ∃ B', billIs i B' ∗ wpDevAt γs g i c B' .top)) -∗
      wpDevAt γs g i c B .pop := by
  iintro Hf H
  iunfold wpDevAt
  iintro #Hera Hc Hb
  iapply lwp_lift_step_gen_si_late_owned rfl
  iintro %K %σ %es₀ %tp %hK %hi Hs
  rw [fill_eq] at hi
  rw [stateInterp_eq]
  icases Hs with ⟨%hS, Hm, Hl, Hh⟩
  icases ledger_acc hi $$ Hl Hb with ⟨Hent, Hl⟩
  rw [ledgerEntry_dev]
  by_cases hl : σ.Live g
  · imod H with (#Ho | H)
    · icases stateMirrors_eraOver $$ Hm Ho with ⟨%hlt, -⟩
      exact absurd (hl.2 ▸ hlt) (Nat.lt_irrefl g)
    ihave #Hn : eraName g γs $$ [Hera]
    · iunfold isEra at Hera
      iexact Hera
    icases stateMirrors_live hl $$ Hn Hm with ⟨Hμ, He', Hb', Hm⟩
    iunfold eraMirror at Hμ
    icases Hμ with ⟨Hs, Hr, Hq'⟩
    have heras : Eras es₀ g true := by
      have h := hS.eras
      rw [hl.1, hl.2] at h
      exact h
    imodintro
    isplitr
    · ipureintro
      exact reducible_of_viewOk hS.viewOk _
    iintro %es' %e₂ %σ₂ %efs %hstep
    have hstep' := hstep
    obtain ⟨rfl, d', μ', hst, rfl, rfl⟩ := (primStep_dev_iff_of_live hl).1 hstep
    obtain ⟨rfl, hpop⟩ := DevStep.pop_iff.1 hst
    imodintro
    iexists B, B
    iframe Hent
    isplitl [Hf]
    · ileft
      iframe Hf
      ipureintro
      rfl
    iexists ∅, ∅, (fun f : Idx => f.owner = i), c
    iframe Hc
    isplitr
    · ipureintro
      exact fun _ h _ => h
    isplitr
    · iapply Wit.layers_empty
    isplitr
    · iapply Fair.witnesses_empty
    iintro HG - Hc - -
    have hu := ungranted_dev_pop (σ₁ := σ) hi { σ with m := μ' } (Expr.dev g .top) []
    simp only [fill_eq] at hu ⊢
    rw [counts_eq_of_grantsOnly_false hu c]
    iapply (alc_credits (Ordinals.Ordinal.ofNat 1)).mpr
    iapply alc_later.mpr
    iapply alc_intro
    inext
    iintro Hcr
    icases H with ⟨%q, %bs, %es, Hq, Hb, He, K⟩
    ihave HG : ledgerEntry i (Expr.dev g .top) B $$ [HG]
    · rw [ledgerEntry_dev]
      iexact HG
    imod Hl $$ %(Expr.dev g .top) %B HG with ⟨Hl, Hb₀⟩
    have hH : haltedMirror (GF := GF) tp ⊢ haltedMirror (tp.set i (Expr.dev g .top)) := by
      simpa using haltedMirror_step (GF := GF) hi hstep'
    have hok := hS.step hi hstep'
    have hc := keepsCrashed_dev i g .pop K tp _ _ _ _ _ hK hi hstep'
    simp only [fill_eq, List.append_nil] at hok hc ⊢
    rcases hpop with ⟨b, q₀, hq₀, rfl, rfl⟩ | ⟨hq₀, rfl, rfl⟩
    · imod queueVar_update _ _ _ q₀ $$ Hq Hq' with ⟨%hq, Hq, Hq'⟩
      imod eventsVar_update _ _ (es₀ ++ [.byteOut b]) $$ He He' with ⟨%he, He, He'⟩
      imod outVar_update _ _ _ [b] $$ Hb Hb' with ⟨%hb, Hb, Hb'⟩
      subst he hb
      obtain rfl : q = b :: q₀ := hq.trans hq₀
      simp only [popEvents, List.tail_cons, List.take_succ_cons, List.take_zero] at K ⊢
      imodintro
      rw [stateInterp_eq]
      isplitl [Hm Hl Hh Hs Hr Hq' He' Hb']
      · iframe Hl
        isplitr
        · ipureintro
          exact hok
        isplitl [Hm Hs Hr Hq' He' Hb']
        · iapply Hm $$ [Hs Hr Hq'] He' [Hb']
          · iunfold eraMirror
            iframe Hs Hr Hq'
          · rw [openBytes_append_byteOut]
            iexact Hb'
        · iapply hH $$ Hh
      iapply mupd_intro
      iapply Th.nodes_unchanged _ hc
      imod K $$ %⟨heras, trivial⟩ Hcr Hq Hb He Hb₀ with ⟨%B', Hb, Hw⟩
      imodintro
      iunfold wpDevAt at Hw
      isplitl [Hw Hc Hb]
      · iapply Hw $$ Hera Hc Hb
      · iapply BigSepL.bigSepL_nil.mpr
        iempintro
    · imod queueVar_update _ _ _ [] $$ Hq Hq' with ⟨%hq, Hq, Hq'⟩
      imod eventsVar_update _ _ es₀ $$ He He' with ⟨%he, He, He'⟩
      imod outVar_update _ _ _ [] $$ Hb Hb' with ⟨%hb, Hb, Hb'⟩
      subst he hb
      obtain rfl : q = [] := hq.trans hq₀
      simp only [popEvents, List.tail_nil, List.take_nil, List.append_nil] at K ⊢
      imodintro
      rw [stateInterp_eq]
      isplitl [Hm Hl Hh Hs Hr Hq' He' Hb']
      · iframe Hl
        isplitr
        · ipureintro
          simpa using hok
        isplitl [Hm Hs Hr Hq' He' Hb']
        · iapply Hm $$ [Hs Hr Hq'] He' Hb'
          iunfold eraMirror
          rw [hq₀]
          iframe Hs Hr Hq'
        · iapply hH $$ Hh
      iapply mupd_intro
      iapply Th.nodes_unchanged _ hc
      imod K $$ %⟨heras, trivial⟩ Hcr Hq Hb He Hb₀ with ⟨%B', Hb, Hw⟩
      imodintro
      iunfold wpDevAt at Hw
      isplitl [Hw Hc Hb]
      · iapply Hw $$ Hera Hc Hb
      · iapply BigSepL.bigSepL_nil.mpr
        iempintro
  · have hlt := lt_gen_of_not_live (hS.shape.gen_lt_eras_of_dev hi) hl
    icases stateMirrors_eraOver_of_lt hlt $$ Hm with ⟨Hm, #Ho⟩
    iapply fupd_mask_intro Std.LawfulSet.empty_subset
    iintro Hclose
    isplitr
    · ipureintro
      exact reducible_of_viewOk hS.viewOk _
    iintro %es' %e₂ %σ₂ %efs %hstep
    have hstep' := hstep
    obtain ⟨rfl, rfl, rfl, rfl⟩ := (primStep_dev_iff_of_not_live hl).1 hstep
    imodintro
    iexists B, ∅
    iframe Hent
    isplitr
    · iright
      ipureintro
      exact ⟨⟨_, hi, crashed_dev_iff.2 hl⟩, rfl⟩
    iexists ∅, ∅, (fun f : Idx => f.owner = i), c
    iframe Hc
    isplitr
    · ipureintro
      exact fun _ h _ => h
    isplitr
    · iapply Wit.layers_empty
    isplitr
    · iapply Fair.witnesses_empty
    iintro HG - Hc - -
    iapply (alc_credits (Ordinals.Ordinal.ofNat 1)).mpr
    iapply alc_later.mpr
    iapply alc_intro
    inext
    iintro -
    imod Hl $$ %(Expr.dev g .pop) %∅ [HG] with ⟨Hl, Hb⟩
    · iapply ledgerEntry_empty i (.dev g .pop) nofun $$ HG
    have hH : haltedMirror (GF := GF) tp ⊢ haltedMirror (tp.set i (Expr.dev g .pop)) := by
      simpa using haltedMirror_step (GF := GF) hi hstep'
    have hok := hS.step hi hstep'
    have hc := keepsCrashed_dev i g .pop K tp _ _ _ _ _ hK hi hstep'
    simp only [fill_eq, List.append_nil] at hok hc ⊢
    imodintro
    rw [stateInterp_eq]
    isplitl [Hm Hl Hh]
    · iframe Hm Hl
      isplitr
      · ipureintro
        exact hok
      · iapply hH $$ Hh
    iapply mupd_intro
    iapply Th.nodes_unchanged _ hc
    imod Hclose
    imodintro
    isplitl [Hc Hb]
    · ihave Hw := wpDevAt_of_eraOver γs g .pop $$ Ho
      ispecialize Hw $$ %i %_ %∅
      iunfold wpDevAt at Hw
      iapply Hw $$ Hera Hc Hb
    · iapply BigSepL.bigSepL_nil.mpr
      iempintro

/-! ## The loop -/

/-- The reserve of the device's promise for one round: the payment of the first attempt of the
loop head and of the pop, a unit each, and the fuel of the witness's package, a unit for each
credit. -/
def deviceReserve : Measure := 1 + 1 + 1 * ▽

omit [TemporalGS Expr State Event GF] [ToyGS GF] [TemporalInterp Expr State Event GF] in
/-- The reserve of the device's promise is a unit, a unit and the fuel of a package. -/
theorem fuel_deviceReserve (k : OblId) (ℓ : Layer) :
    Obl.fuel (GF := GF) k ℓ deviceReserve ⊢
      Obl.fuel k ℓ 1 ∗ Obl.fuel k ℓ 1 ∗ Obl.fuel k ℓ (1 * ▽) :=
  (Obl.fuel_add k ℓ (1 + 1) (1 * ▽)).1.trans
    ((sep_mono_left (Obl.fuel_add k ℓ 1 1).1).trans sep_assoc.1)

/-- The device that owes `k`, at its loop head with a fairness witness `kw` of `arm i` at its
count `e` whose package carries a unit of `k`, and a unit of `k` that pays the attempt: it reaches
its pop arm; a refused attempt's credit buys the unit back from the package, by induction on the
budget `α`. -/
theorem dev_top_wit {kw : FairWitId} {e : Nat} {k : OblId} (α : Fuel) :
    ∀ c : Idx → Nat, c (.arm i) = e →
      (∀ c', wpDevAt γs g i c' {k} .pop) ⊢@{IProp GF} Fair.wit kw (.arm i) e -∗
        Fair.fuels kw α ((∅ : OblMap (Layer × Measure)).insert k (0, 1)) -∗ Obl.fuels {k} 1 -∗
        wpDevAt γs g i c {k} .top := by
  induction α using WellFounded.induction Ordinals.Ordinal.lt_wf with
  | h α IH =>
    intro c he
    iintro Hd #Hw Hfu Hf
    iapply wpDevAt_top_wit_acc he $$ Hw Hf
    iapply fupd_mask_intro Std.LawfulSet.empty_subset
    iintro Hclose
    inext
    isplit
    · iintro -
      imod Hclose
      imodintro
      iapply Hd
    · iintro - Hcr
      imod Hclose
      imod Fair.fuels_decr kw α _ $$ Hfu Hcr with ⟨%α₀, %hlt, Hfu, HP⟩
      ihave Hf := fuels_singleton_of_package k 0 1 rfl $$ HP
      imodintro
      iapply IH α₀ hlt c he $$ Hd Hw Hfu Hf

end Rules

/-- **The device's loop** at thread `i` of era `g`, with its promise `k`, `devPops m`, in its
bill and `m` at most the length of a snapshot `bs₀` of the bytes emitted: each round reaches the
pop arm on a fairness witness of `arm i`; at the pop arm, with the invariant on what was sent, the
registry and the global formula open around the step, the device discharges `k`, with a snapshot
of the bytes emitted if the step emitted one and with half of the queue at the empty queue if it
did not, makes `devPops` of the new count, and closes the registry with the link at that count;
by Löb induction over the rounds. -/
theorem dev_loop (g : Nat) (γs : EraNames) (γ : GName) (γr : CrashRegistry.Names)
    (i : ThreadId) :
    CrashRegistry.registry (eraSpec g) γr ⊢@{IProp GF} sendQuarterInv g γs γ -∗ toyAlways -∗
      eraName g γs -∗
      ∀ c m bs₀ k, outSnap γs bs₀ -∗ ⌜m ≤ bs₀.length⌝ -∗
        eraPromise γr g i k (.devPops m) deviceReserve -∗ wpDevAt γs g i c {k} .top := by
  have hN : (↑(eraSpec (GF := GF) g).N : CoPset) ⊆ ⊤ \ ↑(sendN.@g) :=
    eraRegN_subset_diff_sendN g g
  have hS : (↑(sendN.@g) : CoPset) ⊆ ⊤ := fun _ _ => CoPset.mem_full
  have hE := eventsN_subset_diff_sendN_regN (GF := GF) g
  iintro #Hr #Hs #Ht #Hn
  iunfold sendQuarterInv at Hs
  iunfold toyAlways at Ht
  iloeb as IH
  iintro %c %m %bs₀ %k #Hsn %hm Hp
  iunfold eraPromise at Hp
  rw [eraSpec_layer_devPops]
  icases Hp with ⟨Hk, Hown, Hkk, ⟨%P, %Q, #HP⟩, -, Hf⟩
  icases fuel_deviceReserve k 0 $$ Hf with ⟨Hf₁, Hf₂, Hpk⟩
  iapply wpDevAt_wit_alloc (i := i) (f := .arm i) rfl
  iintro %kw #Hw
  icases Fair.fuels_init kw _ _ $$ Hw with ⟨%α, Hfu⟩
  iapply wpDevAt_fupd
  imod Fair.fuels_add kw α ∅ k 0 1 $$ Hfu Hpk with Hfu
  imodintro
  iapply dev_top_wit α c rfl $$ [Hk Hown Hkk Hf₂] Hw Hfu [Hf₁]
  rotate_left
  · iapply Obl.fuels_singleton $$ Hf₁
  iintro %c'
  iapply wpDevAt_pop_acc_mupd $$ [Hf₂]
  · iapply Obl.fuels_singleton $$ Hf₂
  iinv Hs with HS Hclose₁
  imod CrashRegistry.registry_acc ((eraSpec g).regN_subset hN) $$ Hr with ⟨H, Hclose⟩
  icases H with (⟨%tags, Ho, HL⟩ | #HD)
  rotate_left
  · iapply fupd_mask_intro Std.LawfulSet.empty_subset
    iintro -
    ileft
    rw [eraSpec_dead]
    iexact HD
  iinv Ht with HT Hclose₂
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose₃
  iright
  inext
  iunfold sendQuarterContent at HS
  icases HS with ⟨%q, %bs, %sent, Hq, Hbq, Hsent, %⟨hsent, hpre⟩⟩
  rw [eraSpec_link_eq g tags]
  iunfold devLink at HL
  icases HL with ⟨HLs, %γs', %bs', #Hn', Hbl, %⟨k', hk'⟩⟩
  ihave %hγ := eraName_agree _ _ _ $$ Hn Hn'
  subst hγ
  ihave %hb := outShare_agree _ _ _ _ _ $$ Hbq Hbl
  subst hb
  ihave %hpre₀ := outShare_snap_prefix _ _ _ _ $$ Hbq Hsn
  ihave Hb := (outVar_quarters γs bs).2 $$ [Hbq Hbl]
  · iframe Hbq Hbl
  iunfold toyContent at HT
  icases HT with ⟨%es, %g', He, Hev⟩
  iexists q, bs, es
  iframe Hq Hb He
  iintro %⟨heras, hbs⟩ Hcr Hq Hb He Hbill
  icases (outVar_quarters γs _).1 $$ Hb with ⟨Hbq, Hbl⟩
  ihave #Hsn' := outShare_snap _ _ _ $$ Hbq
  icases Hev with (%ho | ⟨%bsx, %γsx, %ho, #Hres⟩)
  · cases (ho.of_eras_true heras).2
  obtain ⟨hg, hbsx⟩ := ho.of_eras_true heras
  subst g'
  obtain rfl : bsx = bs := by
    rw [hbs]
    exact Option.some.inj hbsx
  imod Hclose₃
  imod Hclose₂ $$ [He] with -
  · inext
    iunfold toyContent
    iexists es ++ popEvents q, g
    iframe He
    iright
    iexists bsx ++ q.take 1, γsx
    iframe Hres
    ipureintro
    exact EraBytes.pop ho hsent hpre
  icases CrashRegistry.get?_of_own $$ Ho Hown with ⟨%ht, Ho, Hown⟩
  have hobl := (eraSpec (GF := GF) g).oblN_ndot_subset_diff hN k
  ihave Hdis : |={(⊤ \ ↑(sendN.@g)) \ ↑(eraSpec (GF := GF) g).regN}=>m
      (CrashRegistry.opened (eraSpec g) γr (delete tags k) ∗
        CrashRegistry.kids γr (.thread i) (({k} : OblIds).erase k) ∗ queueVar γs q.tail ∗
        Obl.discharged k) $$ [Ho Hown Hkk Hk Hq]
  · rcases q with _ | ⟨b, q₀⟩
    · simp only [List.tail_nil]
      imod CrashRegistry.promise_discharge_drop hobl
        (R := iprop(eraName g γs ∗ queueVar γs [])) $$ Ho Hown Hkk Hk HP [] [Hq]
        with ⟨Ho, Hk, ⟨-, Hq⟩, #Hd⟩
      · inext
        iapply guar_queueVar_devPops
      · iframe Hn Hq
      imodintro
      iframe Ho Hk Hq Hd
    · imod CrashRegistry.promise_discharge_drop hobl
        (R := iprop(eraName g γs ∗ outSnap γs (bsx ++ (b :: q₀).take 1))) $$
        Ho Hown Hkk Hk HP [] []
        with ⟨Ho, Hk, -, #Hd⟩
      · inext
        iapply guar_outSnap_devPops
        simp only [List.take_succ_cons, List.take_zero, List.length_append,
          List.length_singleton]
        exact Nat.lt_succ_of_le (Nat.le_trans hm hpre₀.length_le)
      · iframe Hn Hsn'
      imodintro
      iframe Ho Hk Hq Hd
  imod Hdis with ⟨Ho, Hk, Hq, #Hd⟩
  imod bill_erase_discharged $$ Hbill Hd with Hbill
  rw [OblIds.erase_singleton]
  imod eraPromise_create (.devPops (bsx ++ q.take 1).length) deviceReserve $$ Ho Hk Hbill
    with ⟨%k₂, %hk₂, Ho, Hp₂, Hbill⟩
  imod Hclose $$ [Ho HLs Hbl] with -
  · ileft
    iexists _
    iframe Ho
    iapply eraSpec_link_insert_devPops hk₂ $$ [HLs] Hn Hbl
    iapply secLink_delete ht (fun h => nomatch h) $$ HLs
  imod Hclose₁ $$ [Hq Hbq Hsent] with -
  · inext
    iunfold sendQuarterContent
    iexists q.tail, bsx ++ q.take 1, sent
    iframe Hq Hbq Hsent
    ipureintro
    refine ⟨?_, hpre⟩
    rw [List.append_assoc, ← List.drop_one, List.take_append_drop, hsent]
  imodintro
  iexists {k₂}
  iframe Hbill
  iapply IH $$ %c' %_ %(bsx ++ q.take 1) %k₂ Hsn' [] Hp₂
  ipureintro
  exact Nat.le_refl _

/-- **The device** at its thread `3 * g + 3`, from the fork, at the counts zero and with its
promise `k`, `devPops 0`, in its bill: it runs its loop from a snapshot of no byte
(`dev_loop`). -/
theorem dev_spec_era (g : Nat) (γs : EraNames) (γ : GName) (γr : CrashRegistry.Names)
    (k : OblId) :
    CrashRegistry.registry (eraSpec g) γr ⊢@{IProp GF} sendQuarterInv g γs γ -∗ toyAlways -∗
      eraPromise γr g (3 * g + 3) k (.devPops 0) deviceReserve -∗
      wpDevAt γs g (3 * g + 3) (fun _ => 0) {k} .top := by
  iintro #Hr #Hs #Ht Hp
  iapply wpDevAt_isEra
  iintro #Hera
  iapply wpDevAt_fupd
  imod MonoList.lb_own_nil (GF := GF) (α := Nat) γs.out with #Hsn
  imodintro
  iunfold isEra at Hera
  iapply dev_loop g γs γ γr (3 * g + 3) $$ Hr Hs Ht Hera %(fun _ => 0) %0 %([] : List Nat) %k
    [Hsn] [] Hp
  · iunfold outSnap
    iexact Hsn
  · ipureintro
    exact Nat.le_refl 0


end Lantana.ToyMach
