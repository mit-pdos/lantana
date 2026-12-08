# The trace layer without step-indexing

*The design of records, guarantees and registered temporal formulas in the logic of
`no-step-index/`, as piloted on an abstract running system in `NoStepIndex/Pilot/` and
`NoStepIndex/Inv/Plain.lean`. Every statement cited by a Lean name is proved there.*

In Lantana a record concludes an internal reading of a trace, a bundle holds later-guarded
records, and `sysStep` and records refer to each other: the record is a guarded fixed point and
`always` is read off the run by a Löb loop. Here trace properties are pure (`TrProp C := Trace C
→ Prop`), records are not fixed points, and the circularity between records and the one-step
property is resolved by a well-founded induction on the ranks of the registered entries.

## 1. Pure facts under updates

Every proposition of `Pred M` is evaluated at a valid element, so a basic update of a pure fact
is the fact (`bupd_pure`, from the class `BUpdPure`). For a masked update with the same mask on
both sides, the world satisfaction and the mask are held before and after, so a pure conclusion
can be read while the resources are kept: `fupd_pure_keep : (R -∗ |={E}=> ⌜φ⌝) ∗ R ⊢ |={E}=>
⌜φ⌝ ∗ R`. This is a *hypothetical run*: the resources are used to compute a fact and come back.
Hypothetical runs combine pointwise (`fupd_pure_forall`, and `fupd_pure_forall_keep` with a
context). Independent hypothetical runs give facts about the same run `τf`, never ghost state:
the ghost states they reach need not agree.

## 2. Traces and the trace interface

A trace is a position and a run (`Trace C`: `pos`, `run : Nat → C`); `TrProp.now`,
`always`, `until`, `and` are the usual pure operators. The ghost state is an interface class,
`TraceG I B U C`, in the style of `HeapG`: the decoder of the application labels, a history
authority `hist h` with persistent lower bounds `histLb h`, and a registry `regAuth l` with
persistent prefixes `regLb l` that agree and an extension law. All of them fit at
`Rank.zero`. `regIdx j pe` is the persistent knowledge that entry `j` of the registry is `pe`.
Entries are first-order (`RegEntry`: `.mark` or `.always s N G`, with the rank `s` of the body,
the namespace `N` and the trace property `G`), and each is tagged with the position at which it
was registered. The runs are a class of their own, `RunSpec C` (`Run τf`); `RunAt h n τf` says
that `h` is the history of `τf` up to `n`. `upd P` is the masked update over the full mask.

## 3. Records and the floor

The one-step property at rank `s` (`sysStep s Sys`) says, persistently: from `hist h` and
`Sys n` with `RunAt h n τf`, an update gives `hist (h ++ [τf (n+1)])`, `Sys (n+1)` and a
`bundle s l n τf`. The bundle is a registry prefix `l` ending with the marker of `n`, and the
pure certificate `G ⟨n, τf⟩` of every `always` entry of `l` of rank below `s` (`Cert`).
`sysStep` does not mention records.

`record s G n` is persistently: for every system with `sysStep s Sys`, from `hist h` and
`Sys n` with `RunAt h n τf`, an update gives `⌜G ⟨n, τf⟩⌝`. It is taken *from the system at
`n`*: the record may run the system itself, as there is no later to strip, and every
elimination happens with the system at `n` (`record_elim`). It is monotone in `G` and in `s`
(`record_mono`, `record_mono_rank`), closed under conjunctions and arbitrary meets
(`record_and`, `record_forall`, by §1), and a history bound gives one (`histLb_record`).

A record fits at no rank: it quantifies over all systems and runs an update over the world
satisfaction of every rank. A guarantee must fit at the rank of its content, since formulas
that hold guarantees are stored in invariants; so the stored form is the floor of the record.
`floor s P := lift s (repr s P)` (`Tower/Floor.lean`) is an interior operator: it fits at `s`
(`fits_floor`), entails `P` (`floor_elim`), is monotone, persistent when `P` is, and it is the
largest proposition that fits at `s` below `P`: `floor_intro : Fits s Γ → (Γ ⊢ P) → Γ ⊢ floor s
P`. `recordAt s G n := floor s (record s G n)` has rank `s`. The contexts in which a floored
record is introduced are all persistent and fit at `s`: `histLb h` (a state fact), the formula
`alwaysI` itself, a conjunction of floored records (`guar_sep`) and a meet of them
(`guar_canon`).

## 4. Guarantees and `alwaysI`

`P ⊨ₜ G` (`guar`, for `P` with the rank `s` found by `HasRank P s`) is persistently: from
`hist h` and `P` at position `n`, `recordAt s G n`. It has rank `s` (`HasRank.guar`). Rules:
`guar_mono` (weaken the content, raise the rank), `guar_weaken`, `guar_sep`, and the base case
`guar_now : ⊢ P ⊨ₜ now φ` for a `StateFact P φ`. The canonical property `TrProp.canon Q` is the
meet of the `G` with `⊢ Q ⊨ₜ G` at the rank found for `Q`; it is a plain meet in `Prop`, and
`guar_canon : ⊢ Q ⊨ₜ canon Q` holds by `record_forall` and the floor. It depends on the rank:
at a higher rank the records are weaker, more properties are guaranteed, and the meet is
smaller.

The registry interpretation (`regInterp n`) holds the authority of a well-formed list `l` whose
entries were registered up to `n`, and persistently, for each entry `.always s N G`, some `P`
that fits at `s` with `invP N P ∗ (P ⊨ₜ G)` (`entryInterp`). It is one existential over all
the entries, not split by rank; it is never stored, so it needs no rank.

`alwaysI N P G` (for `P` of rank `s`) is: an entry `regIdx j (p, .always s N G)` registered at
`p`, `histLb` of the history at `p`, `invP N P`, `P ⊨ₜ G` and `recordAt s G p`. It is
persistent and has rank `Rank.succ s`, the rank of the invariant's handle (`HasRank.alwaysI`).
`guar_alwaysI : ⊢ alwaysI N P G ⊨ₜ always G` at any rank `t > s`. Its record at `n` (and
`n ≥ p` by the history bound) needs `G` at every `n + k`, each read off one hypothetical run
(`alwaysI_record`): at `p` from the record of the registration, after `p` by `always_run`, an
induction on `k` that steps the system by `sysStep t` and reads the certificate of the entry
off the bundle of the position reached, which certifies it because `s < t` and the entry
precedes the marker (`bundle_always_cert`).
`alwaysI_alloc` registers it: from `hist h`, `regInterp n`, `P` and `P ⊨ₜ G`, the invariant,
a new entry at `n` and the record at `n` (from the guarantee).

Nesting: `alwaysI N₁ (alwaysI N₂ P G ∗ R) (always G)` has rank `succ (max (succ s) r)` (`4`
for `P` of rank `2` and `R` of rank `3`, found by instance search), its content guarantees
`always G` (`guar_alwaysI_sep`), and it guarantees `always (always G)`.

## 5. The one-step property, by induction on ranks

The system is `sys Rest n := Rest n ∗ regInterp n`, with a persistent physical step
`physStep (sys Rest)` (a step of `Rest` alone gives one, `physStep_sys`; a step that registers
formulas is a step of the whole system). `sysStep_sys : ⊢ sysStep s (sys Rest)` for every `s`,
by `Rank.lt_wf.induction` on `s`, with the hypothesis `∀ s' < s, ⊢ sysStep s' (sys Rest)`:

1. From `hist h` and `sys Rest n`, open the registry and certify each entry, keeping the
   resources (`certify`, by `fupd_pure_forall_keep`). An entry `.always s' N G` with `s' < s`
   (`cert_entry`): open `invP N P`, apply `P ⊨ₜ G` to `hist h ∗ P` (the conclusion is
   persistent, the resources stay), close the invariant, and eliminate `record s' G n`
   against `hist h`, `sys Rest n` and the hypothesis at `s'`. Entries of rank `≥ s` and
   markers certify nothing.
2. Append the marker of `n` to the registry, take the physical step, and return the bundle.

The circularity of the step-indexed version (a bundle needs records, a record needs `sysStep`)
is here between `sysStep s` and records of rank `s' < s`, and the hypothesis is a closed
entailment, used in any context because `sysStep` is persistent. A record of rank `s` assumes
`sysStep s`, hence the certificates of the entries of rank below `s`; `alwaysI` at rank
`succ s` assumes `sysStep (succ s)`, which certifies its own entry of rank `s`.

Adequacy (`Pilot/Adequacy.lean`) evaluates one update by `fupd_soundness`: from `hist [τf 0]`,
`sys Rest 0` and `Q` with `⊢ Q ⊨ₜ G`, `G ⟨0, τf⟩` holds for every run (`guar_adequacy`);
registering a state fact at the start gives `∀ n, φ (τf n)` (`alwaysI_adequacy`); the nested
formula gives `∀ n k, G ⟨n + k, τf⟩` (`alwaysI_nest_adequacy`).

## 6. Open points

- **`until`** is not piloted. A decreasing measure is ghost state, so it cannot be combined
  across independent hypothetical runs (§1); it must be followed in one sequential run. The
  expected shape: the certificate of an `until` entry in the bundle is `G₂` now, or `G₁` now
  and a persistent rank-zero witness that the measure decreased, so `Cert` becomes a persistent
  proposition of rank zero; `until_run` is then a well-founded induction on the measure inside
  one run, applying the hypothesis after `sysStep` under the update, with no resources kept.
- **Formulas that contain themselves** (`GuaranteeRec.nest`, `renew`) fit at no rank as fixed
  points of `alwaysI`: the body of an invariant is stored strictly below the rank at which its
  handle fits, so such a formula would fit strictly below every rank at which it fits, which
  `Rank.lt_wf` excludes. What it would need is a reference to its own entry or to its successor
  through rank-zero registry data instead of the formula: the body of the link holds `Q` and a
  `regIdx` of the next link (or the obligation to register it), so every link has the rank
  `succ q` of `Q`'s handle. The readings `G ∧ ν X. □ (G ∧ X)` and `G ∧ ν X. ◇ (G ∧ X)` are then
  greatest fixed points in `Prop`, proved by a coinduction on positions over the chain of
  entries, each certified by `sysStep` at the common rank. An entry kind for links (`.nest`,
  `.renew`) and the matching certificate would be added to `RegEntry` and `Cert`.
- **The interface `TraceG`** has no instance: it needs a camera with a history authority and a
  registry authority at the base. The pilot's statements are conditional on it.
- **The record is taken from the system at `n`**, where the brief took it after the step, from
  the bundle of `n` and the system at `n + 1`. The record from the system at `n` is implied by
  that form (step first), so it is weaker, has more proofs, and is eliminated wherever the system
  at `n` is held, which is every use in the pilot.
