# The trace layer without step-indexing

*The design of records, guarantees and registered temporal formulas in the logic of
`no-step-index/`, as piloted on an abstract running system, with an instance of its ghost state, in
the package's pilot.  The pilot is not in the tree; it is in the tree of commit `7ac9ebc^`, in the
directory `no-step-index/NoStepIndex/Pilot/`
(`7ac9ebc^:no-step-index/NoStepIndex/Pilot/{Trace,Record,Always,OneStep,Until}.lean`,
`7ac9ebc^:no-step-index/NoStepIndex/Pilot/{Adequacy,Instance}.lean`).  §2–§7 describe the pilot, and
every statement they cite by a Lean name is proved there.  §1 is in
`NoStepIndex/Model/Inv/Plain.lean`; §8 says how Lantana's trace layer differs from the pilot.*

Lantana's trace layer (`docs/adequacy.md`) keeps from this design the pure trace properties
(`TrProp C := Trace C → Prop`), the records taken after the step, the bundles of pure
certificates, the one-step property by a well-founded induction on the index of the registered
entries, and the reading of `until` off one run by a well-founded induction on the measure of its
obligation.  It differs in where the evidence is kept (§8): the index of records and guarantees is
a level, and a record is registered in the registry state rather than stored as a floor in a
guarantee or in an invariant.  The records, the one-step property and the guarantees are in
`Lantana/Trace/Guarantee.lean` (`record`, `recordBody`, `reads`, `sysStep`, `guarAt`,
`record_elim_le`, `record_elim_step`, `guarAt_elim_keep`), their rules in
`Lantana/Trace/GuaranteeRules.lean` (`guarAt_mono`, `guarAt_weaken`, `guarAt_sep`,
`guarAt_canon`), the registry's entries in `Lantana/ProgramLogic/TemporalRegistry.lean`
(`RegEntry`, `regIdx`), the formulas in `Lantana/Trace/TemporalFormula.lean` (`regEntryInterp`,
`untilDischarged`), and the one-step property and the loops in
`Lantana/Trace/TemporalFormulaRun.lean` (`reg_check`, `sysStep_sysOf`, `bundle_always_cert`,
`always_record`, `until_record`, `always_run`, `until_run`).

## 1. Pure facts under updates

Every proposition of `Pred M` is evaluated at a valid element, so a basic update of a pure fact is
the fact (`bupd_pure`, from the class `BUpdPure`, `NoStepIndex/Model/Inv/Plain.lean`). For a masked
update with the same mask on both sides, the world satisfaction and the mask are held before and
after, so a pure conclusion can be read while the resources are kept:
`fupd_pure_keep : (R -∗ |={E}=> ⌜φ⌝) ∗ R ⊢ |={E}=> ⌜φ⌝ ∗ R`. This is a *hypothetical run*: the
resources are used to compute a fact and come back. Hypothetical runs combine pointwise
(`fupd_pure_forall`, and `fupd_pure_forall_keep` with a context). Independent hypothetical runs give
facts about the same run `τf`, never ghost state: the ghost states they reach need not agree.

## 2. Traces, obligations and the trace interface

A trace is a position and a run (`Trace C`: `pos`, `run : Nat → C`); `TrProp.now`, `always`,
`and` are the usual pure operators, and `until G₁ G₂` is the strong until (`TrProp.until_iff`:
`G₂` at some `m ≥ n` and `G₁` at every position from `n` below `m`).

A model state `Ω : Obls W` gives each obligation `k` a state: unallocated (`none`), assigned with
a measure `w : W` (`.assigned w`), or discharged at a position (`.discharged n'`). The measures
are ordered by a well-founded relation (`MeasureOrder W`; `Nat` with `<` is an instance).
`OblStep n Ω Ω'` is what a step at `n` says of the model states before and after it: every
discharge of `Ω'` happened at or before `n` (`le`), discharged obligations stay discharged at the
same position (`stay`), and an obligation assigned in `Ω` is discharged in `Ω'` or has a smaller
measure there (`drop`).

The ghost state is an interface class, `TraceG I B U C W`, in the style of `HeapG`: the decoder
of the application labels; a history authority `hist h` with persistent lower bounds `histLb h`
and an extension law `hist_snoc`; a registry `regAuth l` with persistent prefixes `regLb l`
that agree and an extension law; and the obligations: an authority `oblAuth n Ω` of the model
state at position `n`, two halves `assigned k` of the token of an assigned obligation, and the
persistent snapshots `dischargedAt k n'` and `assignedAt k m` (`k` was assigned at `m`, so it is
discharged at `m` or later if at all). Their laws are agreement with the authority, the bound
of the discharges by the position (`oblAuth_discharged_le`), the snapshot of the current
position (`assignedAt_intro`), discharge at the current position by the two halves
(`oblAuth_discharge`), allocation (`oblAuth_alloc`) and a change of position and measures that
keeps the kind of every state (`oblAuth_update`). All of them fit at `Rank.zero`.

`regIdx j pe` is the persistent knowledge that entry `j` of the registry is `pe`. Entries are
first-order (`RegEntry`: `.mark`, `.always s N G`, or `.until s N k G₁ G₂`, with the rank `s` of
the content, the namespace `N`, the obligation `k` and the trace properties), and each is tagged
with the position at which it was registered. The runs are a class of their own, `RunSpec C`
(`Run τf`); `RunAt h n τf` says that `h` is the history of `τf` up to `n`. `upd P` is the masked
update over the full mask.

## 3. Records and the floor

A system is indexed by the position and the model state (`Sys : Nat → Obls W → IProp`): it can
state facts of the model state, as Lantana's model interpretation does. The one-step property
at rank `s` (`sysStep s Sys`) says, persistently: from `hist h`, `oblAuth n Ω` and `Sys n Ω`
with `RunAt h n τf`, an update gives a model state `Ω'` with `OblStep n Ω Ω'`, `hist (h ++ [τf
(n+1)])`, `oblAuth (n+1) Ω'`, `Sys (n+1) Ω'` and a `bundle s l n τf Ω`. The bundle is a
registry prefix `l` ending with the marker of `n`, and the pure certificate (`Cert`) of every
entry of `l` of rank below `s`: `G ⟨n, τf⟩` for `.always s' N G`, and `G₁ ⟨n, τf⟩` if `k` is
not discharged in `Ω` for `.until s' N k G₁ G₂`. `sysStep` does not mention records.

`record s G n` is persistently: for every system with `sysStep s Sys`, from the bundle of `n`,
a model step `OblStep n Ω Ω'`, and `hist h`, `oblAuth (n+1) Ω'` and `Sys (n+1) Ω'` with
`RunAt h (n+1) τf`, an update gives `⌜G ⟨n, τf⟩⌝`. It is taken *after the step from `n`*:
`until` stores the record of `G₂` at the discharge position `m` and reads it in a run that has
just stepped from `m` to learn whether `k` was discharged, so the system at `m` is gone and the
bundle of `m` and the system at `m + 1` are held (`record_elim_le`). With the system at `n`, a
record is eliminated by stepping first (`record_elim_step`). It is monotone in `G` and in `s`
(`record_mono`, `record_mono_rank`), closed under conjunctions and arbitrary meets
(`record_and`, `record_forall`, by §1), and a history bound gives one (`histLb_record`).

A record fits at no rank: it quantifies over all systems and runs an update over the world
satisfaction of every rank. A guarantee must fit at the rank of its content, since formulas that
hold guarantees are stored in invariants; so the stored form is the floor of the record.
`floor s P := lift s (repr s P)` (`NoStepIndex/Model/Tower/Floor.lean`) is an interior operator: it
fits at `s` (`fits_floor`), entails `P` (`floor_elim`), is monotone, persistent when `P` is, and it
is the largest proposition that fits at `s` below `P`:
`floor_intro : Fits s Γ → (Γ ⊢ P) → Γ ⊢ floor s P`. `recordAt s G n := floor s (record s G n)` has
rank `s`. The contexts in which a floored record is introduced are all persistent and fit at `s`:
`histLb h` (a state fact), the persistent parts of the formulas (an entry, its invariant, the record
of the registration and a snapshot of rank zero), a conjunction of floored records (`guar_sep`) and
a meet of them (`guar_canon`).

## 4. Guarantees and `alwaysI`

`P ⊨ₜ G` (`guar`, for `P` with the rank `s` found by `HasRank P s`) is persistently: from
`hist h`, `oblAuth n Ω` and `P` at position `n`, `recordAt s G n`. It has rank `s`
(`HasRank.guar`); its conclusion is persistent, so it is applied with the resources kept
(`guar_elim_keep`). Rules: `guar_mono` (weaken the content, raise the rank), `guar_weaken`,
`guar_sep`, and the base case `guar_now : ⊢ P ⊨ₜ now φ` for a `StateFact P φ`. The canonical
property `TrProp.canon Q` is the meet of the `G` with `⊢ Q ⊨ₜ G` at the rank found for `Q`; it
is a plain meet in `Prop`, and `guar_canon : ⊢ Q ⊨ₜ canon Q` holds by `record_forall` and the
floor. It depends on the rank: at a higher rank the records are weaker, more properties are
guaranteed, and the meet is smaller.

The registry interpretation (`regInterp n`) holds the authority of a well-formed list `l` whose
entries were registered up to `n`, and persistently, for each entry, its interpretation
(`entryInterp`): for `.always s N G`, some `P` that fits at `s` with `invP N P ∗ (P ⊨ₜ G)`; for
`.until s N k G₁ G₂`, some `P` that fits at `s` with the obligation invariant `invP N (untilBody
k P G₂)` and `P ⊨ₜ G₁` (§6). It is one existential over all the entries, not split by rank; it
is never stored, so it needs no rank. `regInterp_register` adds an entry.

`alwaysI N P G` (for `P` of rank `s`) is: an entry `regIdx j (p, .always s N G)` registered at
`p`, `histLb` of the history at `p`, `invP N P`, `P ⊨ₜ G` and `recordAt s G p`. It is
persistent and has rank `Rank.succ s`, the rank of the invariant's handle (`HasRank.alwaysI`).
`guar_alwaysI : ⊢ alwaysI N P G ⊨ₜ always G` at any rank `t > s`. Its record at `n ≥ p` (the
history bound gives `p ≤ n`) needs `G` at every `n + k`, each read off one hypothetical run
(`always_record`): at `p` from the record of the registration, after `p` by `always_run`, an
induction on `k` that steps the system by `sysStep t` and reads the certificate of the entry
off the bundle of the position reached, which certifies it because `s < t` and the entry
precedes the marker (`bundle_always_cert`). `alwaysI_alloc` registers it: from `hist h`,
`oblAuth n Ω`, `regInterp n`, `P` and `P ⊨ₜ G`, the invariant, a new entry at `n` and the record
at `n` (from the guarantee).

Nesting: `alwaysI N₁ (alwaysI N₂ P G ∗ R) (always G)` has rank `succ (max (succ s) r)` (`4`
for `P` of rank `2` and `R` of rank `3`, found by instance search), its content guarantees
`always G` (`guar_alwaysI_sep`), and it guarantees `always (always G)`.

## 5. The one-step property, by induction on ranks

The system is `sys Rest n Ω := Rest n Ω ∗ regInterp n`, with a persistent physical step
`physStep (sys Rest)` (from `hist h`, `oblAuth n Ω` and the system at `n`, a model state `Ω'`
with `OblStep n Ω Ω'` and the history, the authority and the system at `n + 1`; a step of
`Rest` alone gives one, `physStep_sys`). `sysStep_sys : ⊢ sysStep s (sys Rest)` for every `s`,
by `Rank.lt_wf.induction` on `s`, with the hypothesis `∀ s' < s, ⊢ sysStep s' (sys Rest)`:

1. From `hist h`, `oblAuth n Ω` and `sys Rest n Ω`, open the registry and certify each entry,
   keeping the resources (`certify`, by `fupd_pure_forall_keep`). An entry `.always s' N G`
   with `s' < s` (`cert_entry`): open `invP N P`, apply `P ⊨ₜ G` (the conclusion is
   persistent, the resources stay), close the invariant, and eliminate `record s' G n` with the
   system at `n` and the hypothesis at `s'` (`record_elim_step`). An entry `.until s' N k G₁
   G₂` with `s' < s`: open the obligation invariant; in its first branch apply `P ⊨ₜ G₁` and
   eliminate the record as for `always`; in its second branch `k` is discharged in `Ω`
   (`oblAuth_dischargedAt`), and the certificate holds vacuously. Entries of rank `≥ s` and
   markers certify nothing.
2. Append the marker of `n` to the registry, take the physical step, and return the bundle with
   the model step.

The mutual dependency of bundles and records (a bundle needs records, a record needs `sysStep`)
is here between `sysStep s` and records of rank `s' < s`, and the hypothesis is a closed
entailment, used in any context because `sysStep` is persistent. A record of rank `s` assumes
`sysStep s`, hence the certificates of the entries of rank below `s`; a formula at rank
`succ s` assumes `sysStep (succ s)`, which certifies its own entry of rank `s`.

Adequacy (`7ac9ebc^:no-step-index/NoStepIndex/Pilot/Adequacy.lean`) evaluates one update by
`fupd_soundness`: from `hist [τf 0]`, `oblAuth 0 Ω`, `Q` with `⊢ Q ⊨ₜ G` and the system at `0` given
`Q`, `G ⟨0, τf⟩` holds for every run (`guar_adequacy`). From the ghost state of the start of a run
(`hist [τf 0]`, `oblAuth 0 Obls.empty`, `regAuth []`, the premise `hstart`, `start_upd`):
registering a state fact gives `∀ n, φ (τf n)` (`alwaysI_adequacy`); the nested formula gives
`∀ n k, G ⟨n + k, τf⟩` (`alwaysI_nest_adequacy`); registering `untilI` for a system that steps gives
`until G₁ G₂ ⟨0, τf⟩` (`untilI_adequacy`, §6).

## 6. `until`

`untilI N k P Q G₁ G₂` (for `P` of rank `r` and `Q` of rank `r'`; the content has rank
`Rank.max r r'`, `untilContent`) is a half of the token of `k` and the persistent part
`untilIPers`: an entry `regIdx j (p, .until (max r r') N k G₁ G₂)` registered at `p`, `histLb`
of the history at `p`, the obligation invariant `invP N (untilBody k P G₂)` with `untilBody k P
G₂ := (assigned k ∗ P) ∨ ∃ n', dischargedAt k n' ∗ recordAt (max r r') G₂ n'`, the guarantees
`P ⊨ₜ G₁` and `Q ⊨ₜ G₂`, and `recordAt r G₁ p`. It has rank `succ (max r r')`, the rank of the
handle, by instance search (`HasRank.untilI`; `5` for ranks `2` and `4`).

- `untilI_alloc` registers it at `n` for a fresh `k` and a measure `w`: the two halves of the
  token, the invariant in its first branch with the other half and `P`, a new entry and the
  record of `G₁` at `n`.
- `untilI_discharge`: the owner of `untilI` with `Q` at `n` takes the half and `P` out of the
  invariant, discharges `k` at `n` with both halves, and closes the invariant in its second
  branch with the record of `G₂` at `n` (from `Q ⊨ₜ G₂`); it gets back `P` and `Q`.
- `guar_untilI : ⊢ untilI N k P Q G₁ G₂ ⊨ₜ until G₁ G₂` at any rank above `max r r'`. At `n`,
  the half shows that `k` is assigned in `Ω`, so `assignedAt_intro` gives the snapshot
  `assignedAt k n`, and the record is introduced from the entry, the invariant, the record of
  the registration and the snapshot, which fit at the rank of the formula (`until_record`).

The record is read off one real run, by a well-founded induction on the measure
(`until_run`, by `MeasureOrder.lt_wf.induction`): at a position `m > p` where `k` is assigned
with measure `w`, take the snapshot `assignedAt k m`, step the system by `sysStep t`, and read
the model step `OblStep m Ω Ω'`. If `k` is discharged in `Ω'` at `n'`, then `n' ≤ m` (`le`) and
`m ≤ n'` (the snapshot), so the invariant holds the record of `G₂` at `m`, eliminated with the
bundle of `m` and the system at `m + 1`. Otherwise its measure is smaller (`drop`), the bundle of
`m` certifies `G₁` at `m` (`bundle_until_cert`, since `k` is undischarged in `Ω`), and the
induction hypothesis at `m + 1` gives the rest (`TrProp.until_next`). No hypothetical run is
combined with another: the run is sequential, and only pure facts leave each update. The record
at `n` (`until_record`) reads the model state after the step from `n`: if `k` was discharged it
was at `n`, and the record of `G₂` gives `until` at `n`; otherwise `G₁` at `n` comes from the
certificate if `p < n` or from the record of the registration if `p = n`, and `until_run` at
`n + 1` gives the rest.

Pure certificates suffice: the bundle carries the model state of its position, so the
certificate of an `until` entry depends on whether `k` is undischarged there, and the decrease
of the measure is a pure fact of the step about the model states, not ghost state of a
hypothetical run. The pieces that make `until_run` provable are the after-step form of records
(§3), the model state in the conclusion of the step, the positions of the discharges in the
model state with their bound `OblStep.le`, and the snapshot `assignedAt`, which excludes a
discharge before the position of a guarantee.

`countdown N k P Q G₁ G₂` is a system that holds `untilI` and `Q` while the measure of `k`
(`W := Nat`) counts down, and discharges `k` when it reaches zero; it pins the model state to
its one obligation, so it proves `OblStep` for every step (`countdown_step`). Then the until
property holds on every run with no premise on the steps (`countdown_adequacy`), and an `always`
formula nested in the content gives `until (always G) G₂` (`countdown_nest_adequacy`;
`untilI N₁ k (alwaysI N₂ P G ∗ R) Q (always G) G₂` has rank `4` for `P`, `R`, `Q` of ranks
`2`, `3`, `1`).

## 7. An instance of the interface

`7ac9ebc^:no-step-index/NoStepIndex/Pilot/Instance.lean` gives `TraceG` an instance on the base
`GRes (TraceSig I C W)`, with no application labels (`NoLabel`), at the name `0` of four indices:
the history, the registry and the model history as append-only lists (`MonoList (DiscreteO _)`,
wrapped as `mlAuth`, `mlLb`), and the token cells of the obligations as an exclusive heap
(`HeapCam (Nat × Bool) Bool`).

- The model history is a list of model states with their positions; its authority
  (`modelAuth n Ω`) holds that the list ends at `(n, Ω)`, that every state of it is below `(n,
  Ω)` in the order `SnapLe` (positions increase; an assigned obligation stays assigned or is
  discharged at its position or later; a discharged one keeps its position), and that the
  discharges of `Ω` are at or before `n` (`OblInv`). `dischargedAt` and `assignedAt` are
  snapshots of it with a state of the obligation.
- The cells `(k, false)` and `(k, true)` of an assigned obligation hold `true` (`tokSt`); a half
  of the token (`assignedI k`) is one of them, exclusive, so two halves are both cells. The
  discharge writes `false` into both, so no half agrees with the authority afterwards.
- `traceStart c` owns the start of a run from `c`, is valid (`traceStart_valid`), and gives the
  premise `hstart` of §5 (`traceStart_own`).

The adequacy theorems with the instance assume nothing of the ghost state:
`alwaysI_adequacy_closed` (premises: the physical step of the system and its resources at the
start), `countdown_adequacy_closed` and `countdown_nest_adequacy_closed` (premise: the
resources at the start). The remaining class parameters are the rank order, the runs and the
order of the measures.

## 8. Lantana's trace layer: levels and registered evidence

Lantana keeps the shape of §3–§6 and changes where the evidence lives
(`docs/history/lantana/port-redesign.md`, R4).

- *A level, not a rank.*  The index of `cert`, `bundle`, `sysStep`, `record` and `⊨ₜ[s]` is a
  level `s` of a level order `Lv` (`Level`, `Lantana/Prelude/Level.lean`): a well-founded linear
  order with a least element and successors, which restricts no resource.  The rules at one level
  have no side condition.  In the tower the levels are the ranks of the world, the ordinals
  (`Level.ofRank`), and `P ⊨ₜ G` is the guarantee at the rank found for `P`
  (`Lantana/Trace/Ranks/Guarantee.lean`).
- *Records are registered.*  A record is the interpretation of a registry entry `.record s G`
  registered at its position (`regEntryInterp`), and a formula and an obligation invariant hold
  the index of that entry: `alwaysIGuarAt s N P G` holds `regIdx j' p (.record s G)` where the
  pilot's `alwaysI` held the floor of the record at `p`, and `untilDischarged s k G₂` holds
  `regIdx j n' (.record s G₂)` where the pilot's `untilBody` held the floor of the record of `G₂`
  at the discharge.  The registry state is never the body of an invariant, so no record and no
  guarantee is stored as a floor, and a guarantee needs no rank.
- *A record reads the records below it.*  A record at `s` is about a system that gives the
  records registered below `s` (`reads s Sys`), so records are defined by well-founded recursion
  on the level (`recordBody`, `record_eq`, `record_unfold`).  The running system `sysOf Rest` gives
  the registered records (`reads_sysOf`), and the check takes the record of an entry from the
  registry (`regIdx_record_elim_sysOf`).  The records are the stratified knowledge of their body
  (`record_eq_knownStrat`, `Lantana/Trace/Knowledge/Record.lean`).
- *Contents are labels.*  The registry state interprets an always entry by the invariant of a
  label and the guarantee of what the decoder reads it as, and an until entry by the obligation
  invariant of a content stored under a label, with the guarantee of its left side.
- *The guarantees of the formulas are valid.*  `guarAt_alwaysIGuarAt` proves
  `⊢ alwaysIGuarAt s N P G ⊨ₜ[t] □ₜ G` for `s < t` with no hypothesis on `P`, since the guarantee
  of the content is in the registry state.

## 9. Open points

- **Lantana's obligation model** provides, for the interface of §2, the model state at every
  position and the pure fact `OblStep` of each step (`Lantana/Trace/Adequacy/Step.lean`).  Its
  `drop` asks every obligation undischarged before a step to be discharged by it or to have a
  smaller measure after it; the measure is `fairMeasure` at the counters of the scheduler, which
  are a parameter of `OblStep` beside the model states.
- **Ghost names are fixed** in the pilot's instance, and the start of a run is the initial
  resource `traceStart c`.  Lantana allocates the names inside the derivation, and the premises
  of its adequacy theorems quantify over the instances (`docs/adequacy.md`, §5.2); their forms
  `_dec_late` choose the decoder after the names are allocated (`docs/adequacy.md`, §5.1).
- **A formula registered inside the invariant of another and discharged through it** (an
  `alwaysI` whose content is `untilI … ∨ (dischargedAt k n' ∗ …)`, as Lantana's examples nest
  them) is not piloted; it needs a guarantee of a disjunction, which Lantana has (`guarAt_or`,
  and the test `LantanaTest/TraceRules.lean`).
- **Formulas that contain themselves** fit at no rank as fixed points of `alwaysI`: the body of an
  invariant is stored strictly below the rank at which its handle fits, so such a formula would
  fit strictly below every rank at which it fits, which `Rank.lt_wf` excludes.  Lantana has none
  (`docs/history/lantana/port-without-step-indexing.md`, §6).  What one would need is a reference to its own
  entry or to its successor through registry data instead of the formula: the body of the link
  holds `Q` and a `regIdx` of the next link (or the obligation to register it), so every link has
  the rank `succ q` of `Q`'s handle.  The readings `G ∧ ν X. □ (G ∧ X)` and `G ∧ ν X. ◇ (G ∧ X)`
  are then greatest fixed points in `Prop`, proved by a coinduction on positions over the chain
  of entries, each certified by `sysStep` at the common level.  An entry kind for links (`.nest`,
  `.renew`) and the matching certificate would be added to `RegEntry` and `cert`.
