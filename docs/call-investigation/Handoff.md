# Implementation handoff for guarded claims

**Start with a stored callback.** Let its author prove an ordinary WP, use
the provisional token to put the callback back in its invariant, and run
another callback after a step. The finished token must still be the
existing `known` claim. The first end-to-end test is the swapping callback
in [Stored.lean](CallStudy/Stored.lean). It calls the old occupant in a
non-tail position, returns 7, and its client returns 42 on termination.

The [agreed decision](README.md#accepted-interface-decision) is to make
guarded WP hypotheses the default proof interface, hide the ambient
library `J = ∅` on that path, and keep explicit `CallSpec` available.
**Preserve the existing semantics of WP, validity, knowledge and the
first guard.** The names, file boundaries and implementation order below
are suggestions. Changing canonical knowledge, rewriting the physical
WP and porting xv6 are separate decisions.

**Revised on 2026-12-22** after the [evaluation](Evaluation.md): step 2 of the
first implementation no longer adds judgments to `Sig`, the acceptance tests gain
a client that calls library triples, and the package modules go under
`Extensions/`. The [plan](Alternatives.md#plan-and-milestones) schedules this as
milestone M3.

[First implementation](#first-implementation) · [Tests](#acceptance-tests) ·
[Research map](#research-map) · [Checked Lean starting point](#checked-lean-starting-point)

## Which tree to use

This handoff follows research commit `8a738931` on `agent/call-investigation`.
Its four reports and 44 study modules are under `docs/call-investigation/`.
The branch forked at `db320d1b`. The `no-step-index/` tree is identical at that
commit and `agent/no-step-index-theory` at `2d95a1e6` (tree `953296bb`).
All study files are outside the package. No production interface has
been installed by the study.

For an independent implementation based on the study, read the current
agent instructions and use your own worktree. In this container, pick
an unused task name and run

```bash
name=guarded-claims
/work/bin/wt-new lantana "$name" agent/call-investigation
cd "/work/wt/lantana-$name"
git status --short --branch
export LEAN_NUM_THREADS=8
no-step-index/scripts/check-all.sh
docs/call-investigation/check.sh
```

If assigned a different landing branch, start from that branch. Read
the study with `git show agent/call-investigation:docs/call-investigation/Handoff.md`.
Keep implementation commits separate so they can travel without the
research history. Use the package under `no-step-index/` for prototype
builds. The repository root has a different Lake package. The two checks above run sequentially.

The [original publication review](../publication-review/README.md) is in
this tree. The later review is separate. Read its decisions with
`git show 2d95a1e6:docs/publication-review-2/README.md`. D1 suggests
deflationary knowledge and D3 suggests consolidating the program interfaces.
These are review recommendations. Keeping the new soundness lemma below
the formula layer lets both interfaces share it without committing to D1
or duplicating the API in D3.

## First implementation

### 1. Add the proof rule for a family of claims

Start from [Claims.lean](../../no-step-index/NoStepIndex/ProgramLogic/Knowledge/Claims.lean)
and [WeakestPre.lean](../../no-step-index/NoStepIndex/ProgramLogic/WeakestPre/WeakestPre.lean).
The first [checked Lean block](#checked-lean-starting-point) needs only
the production claims import. It bypasses the alternate physical WP
used in parts of the experiment.

For a family `A` and a proposed interpretation `G`, put one obligation
per runnable claim in a family `O` indexed by WP configurations. Use
`Lattice.image` so claims sharing a configuration remain alternatives.

```text
O (A.mask c, A.expr c, A.post G c)  receives  ⌜toVal (A.expr c) = none⌝ ∗ G c ∗ A.pre G c

entry       initialWP  = gwp β (A.dec G) ∅ ⊥ O
successor   resumeWP   = gwp β (A.dec G) ∅ O O
closed      plain WP   = gwp β (A.dec K) ∅ ⊥ ⊥       K = A.known β ∅
```

The first hypothesis of `gwp` is available immediately. The second
becomes available in the successor. Before the step, `R ⊢ G c` lets
the producer restore an invariant from `R`. Executing `G c` also needs
the precondition and the successor judgment. A ghost update cannot
supply that guard. A value still owes its postcondition.

* Prove `guarded_body_le` for arbitrary `J`. Run each obligation via
  `Claims.gwp_run_post` in `A.relative J G` and close the extra
  hypotheses with the existing coinduction lemmas. Unfold `pwp` once
  to get `valid_of_guarded`. The direction into `A.valid` suffices.
* Derive `establish` from `Claims.known_cofix` for a general first step
  and `cofix_step` as the deterministic pure-step convenience rule.
  Derive simultaneous introduction from `Claims.known_cofix_map` when
  a client needs mutually recursive claims. Keep `A` explicit so Lean
  need not infer it from `A.expr c`.
* Derive `resume` from `gwp_base`. Use existing mask, wand and bind rules
  for continuations. Use `Claims.known_plain` for closed execution and
  `Claims.AtRank.fits_known` for storage. The licence and general `J`
  remain available as independent ways of supplying operations.

### 2. Keep the public signature as it is

The first version of this handoff defined new judgments at `Sig` through
`S.level.gwpAt G ∅`. **Do not add them.** The library's triples are stated at the
licensed judgment `S.gwpAt G`, and a weakest precondition at the library `∅` embeds
in one at a larger library but not conversely, so a proof at a judgment with
`J = ∅` cannot call them. `tick_known` in
[Examples/LockedCallback.lean](../../no-step-index/NoStepIndex/Examples/LockedCallback.lean)
calls `acquire_spec` and `release_spec` inside the proof of a claim and would not
port; `StoredTask` calls no library triple and does not show the problem.

1. `valid_of_guarded` holds for every `J`. At `J = S.callsAt G` its premise is the
   existing `S.gwpAt G ⊥ O` with the claims as the guarded hypothesis `O`. The
   licence inside `S.callsAt G` already runs a token at any point, so `Sig` needs
   no new rule: `Sig.known_cofix_pure_step` and `Sig.known_wp` are the interface.
2. The formula bridge `Theory.valid_of_guarded_triple` of the
   [second Lean block](#bridgelean) stays available below `Sig`, for a client of
   the formula layer that works at `J = ∅`.
3. For a language with no return value, state the equality of the guarded form
   and validity (`tail_valid`, `empty_valid`, `empty_known`, `empty_fits` of
   [Tail.lean](CallStudy/Tail.lean)) next to the rule. That client needs neither a
   `CallSpec` nor a licence.
4. Place the modules under `Extensions/` unless `HeapLang/Sig` comes to import
   them: rule R9 of the layering asks that every file of the critical path be one
   the interface rests on.

## Acceptance tests

| Check | What must work |
|---|---|
| Raw client | Adapt [Stored](CallStudy/Stored.lean) as described below. `task_eq` is reflexive. Preserve `storable`, `swap_task`, `execute`, `client_wp` and `safe`. |
| Actual public interface | Unchanged. `Examples/StoredTask.lean` and `Examples/LockedCallback.lean` build as they are; the second calls library triples inside the proof of a claim. |
| No return value | A client over a language with `Val = Empty` proves and runs its claims with no `CallSpec` and no licence, and its knowledge equals the canonical one. |
| Guard | Exercise a state-dependent or nondeterministic first step as in [Suspension.move](CallStudy/Suspension.lean). Retain the stuck-program boundary in [UnguardedImport](../../no-step-index/NoStepIndex/Limits/ProgramLogic/UnguardedImport.lean). |
| Mixed variance | Preserve both proofs and the same-rank accessor in [Mixed](CallStudy/Mixed.lean). Preserve the failure of unrestricted replacement in [Boundary](CallStudy/Boundary.lean). |
| Compatibility | Keep a nonempty ambient library possible. Check [guarded_body_le](CallStudy/Tail.lean) and the returning-language separation [Separation.different](CallStudy/Separation.lean). |
| Dependencies | Production modules import no `CallStudy`, test or example module. Build the changed target and run both gates above. If study and package proofs share names, qualify or rename the study references. |

The verified baseline is 464 package build jobs, 5,941 audited declarations,
13 expected lint findings, and 1,127 study declarations in 44 modules.
Counts can grow with new work. Keep warnings fatal in the study and
inspect both axiom reports. [check.sh](check.sh) uses a temporary output
directory, so a bare `lake env lean` on a file importing `CallStudy` will
not find previously compiled study modules.

When adding a package module, use [the layer rules](../../no-step-index/scripts/check-layers.py).
A new file on the critical path must be reached by `HeapLang/Sig`.
Use `Extensions/` for independent results without such a client.
Update [Core.lean](../../no-step-index/NoStepIndex/Core.lean) for library
modules, [NoStepIndex.lean](../../no-step-index/NoStepIndex.lean) for
tests and examples, and the [review guide](../no-step-index-review-guide.md)
for file order and line counts. Keep the README and axiom list aligned
when adding main theorems. Leave package pins and lint settings alone.

## Research map

Use the report for the argument and the linked proofs for hypotheses.
The study namespace is `NoStepIndex.CallStudy`. File names need not be
namespace names. [check.sh](check.sh) lists all modules in build order.

| Question | Report and starting proofs |
|---|---|
| Which call rules are exact? | [Original report](README.md), [Comparison](CallStudy/Comparison.lean) and [Rules](CallStudy/Rules.lean). `close_iff` tests callbacks in the source WP. Restrict `triples_target_iff` to its stated class. [Limits](CallStudy/Limits.lean) refutes a general target-only rule. |
| What should users see? | [Expressivity](Expressivity.md), [Direct](CallStudy/Direct.lean), [Tail](CallStudy/Tail.lean), [Stored](CallStudy/Stored.lean). Read [Factor](CallStudy/Factor.lean) and [Contracts](CallStudy/Contracts.lean) only if considering a change to the physical WP. |
| When can a final WP be stored? | [Decoder report](Decoder.md) and [Exact](CallStudy/Exact.lean). For complete records see [Record](CallStudy/Record.lean), for a particular receiver see [Receiver](CallStudy/Receiver.lean), and for preserving all callers see [Cover](CallStudy/Cover.lean). |
| What could work for xv6? | [Feasibility](Feasibility.md), [Switch](CallStudy/Switch.lean), [Handoff](CallStudy/Handoff.lean) and [Service](CallStudy/Service.lean). [Nesting](CallStudy/Nesting.lean) checks initialization, adequacy and the missing-resource counterexample. |

### Keep three questions separate

1. **Which assumptions can I run?** With impossible returns, in particular
   `Val = Empty`, `tail_valid` proves pointwise agreement of guarded and
   licensed validity. For general return types they agree at consistent
   tables and have the same fixed points. Replacing validity inside
   `known` can still change the result. Preserve the existing definition.
2. **What evidence can I issue?** For a later experiment, let `F(X)`
   describe mandatory producers and `P(X)` ordinary execution in decoder
   `d(X)`. Seek `F(X) ≤ X ≤ P(X)`. Requiring `X = P(X)` also promises to
   accept arbitrary final execution proofs. [Selected](CallStudy/Selected.lean)
   shows a usable representation even when that equation has no solution.
   A larger evidence table alone supplies no WP transport across decoders.
3. **Which representation should modules share?** A closed program can
   try `μF` for monotone `F`. [Demand.switch_iff](CallStudy/Demand.lean)
   makes this a complete test at a fixed decoder with antitone contracts.
   For separate clients, [Retain.build](CallStudy/Retain.lean) and
   [Frame.group](CallStudy/Frame.lean) support monotone captured resources
   at `E = known (fun Y => Y ⊓ V Y)`. Peer inputs and the decoder may
   still vary negatively. This is the same deflationary construction
   discussed in review D1. [Revival](CallStudy/Revival.lean) separates
   it from `known V` with a WP example. Keep it opt-in during evaluation.

### If assigned the full Lantana port

At `agent/no-step-index-port` commit `a88e1793`, the root package has
`Lantana/ProgramLogic/Knowledge/Claims.lean` and
`Lantana/ProgramLogic/WeakestPre/WeakestPre.lean`. There the corresponding
objects are `LClaims`, `LCallSpec`, `glwp` and `plwp`. Index obligations by
**claim and thread**. Keep the thread in the configuration, precondition
and postcondition. Reprove the comparison for `lwpStep`. Preserve the
step token, fuel, witness and crash side conditions of
`LClaims.known_cofix_pure_step`. The snippets here target the prototype
only. Recheck the assigned revision and its own tests.

### If assigned the MachCSL pilot

Read the xv6 checkout's README and `claude-notes/LEAN.md` first. The
[source trace](Decoder.md#9-what-this-means-for-machcsl-and-xv6) uses
`xv6iris-lean` at `050cf08084dd3dd60b26459afb8bfa8604708f91`.
Two end-to-end checks remain open.

* **Preempt and resume.** Trace `MachCSL/WpSmodeCycle.lean` through
  `Xv6/ProofKernelvec.lean`, `ProofYield`, `ProofSched` and `ProofSwtch`.
  Replace the final wand deposited at `ProofSwtch.lean` 299–316 with a
  uniform producer. Test an opaque caller with a private resource, a
  handler that yields, the real joint process lock, migration, a pinned
  scheduler and resumption at the original PC with interrupts enabled.
  Check a genuine machine step on each provisional execution cycle.
* **Fork again.** Trace `Xv6/ParkCap.lean`, `ProofKfork.lean` 2519–2548
  and `ProofForkretPark.lean` 223–383. Use `Service.children` to separate
  immediate parking from the child's guarded execution. The preparation
  must return the parent's authority without recursively assuming the
  park operation. Show the paid and rekeyed child can later park a
  grandchild. Check both user return channels and rank fitting.

The small machines establish safety results under their own semantics.
They do not establish either pilot, fairness or a complete xv6 port.

## Checked Lean starting point

These two scratch files elaborate against the research snapshot without
any `CallStudy` imports. I checked the adapted raw client through
`Stored.safe`. Formula dispatch is checked. The user-facing `Sig` rules,
tactic integration and package placement still need implementation.

Run this from the repository root after building. It extracts both Lean
blocks and adapts [Stored.lean](CallStudy/Stored.lean) in a fresh, ignored
directory. It prints the directory, checks all three files and reports
the axiom dependencies of the bridge and the client. For a production
module, replace the scratch import, remove the audit commands and add
declaration documentation.

```bash
(
  set -eu
  cd no-step-index
  out=$(mktemp -d "$PWD/.lake/guarded.XXXXXXXX")
  echo "$out"
  awk -v dir="$out" '
    /^```lean$/ { file = dir "/" (++n == 1 ? "Guarded" : "Bridge") ".lean"; next }
    /^```$/ { file = ""; next }
    file { print >file }
  ' ../docs/call-investigation/Handoff.md
  sed -e 's/import CallStudy.Direct/import Guarded/' \
      -e 's/known tasks (.rank (Rank.succ r)) t/tasks.known (.rank (Rank.succ r)) ∅ t/' \
      -e 's/congrFun known_eq t/rfl/g' -e 's/:= known_eq/:= rfl/g' \
      -e 's/fits_known (tasks_atRank _) t/(tasks_atRank _).fits_known t/' \
      -e 's/cofix_step tasks/tasks.cofix_step/g' -e 's/run tasks/tasks.resume/g' \
      ../docs/call-investigation/CallStudy/Stored.lean > "$out/Client.lean"
  echo '#print axioms NoStepIndex.CallStudy.Stored.safe' >> "$out/Client.lean"
  export LEAN_PATH="$out${LEAN_PATH:+:$LEAN_PATH}"
  mapfile -t flags < <(sed -nE 's/^([a-zA-Z.]+) = true$/-D\1=true/p' lakefile.toml)
  for f in Guarded Bridge Client; do
    lake env lean -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true \
      "${flags[@]}" -R "$out" -o "$out/$f.olean" "$out/$f.lean"
  done
)
```

### Guarded.lean

```lean
module

public import NoStepIndex.ProgramLogic.Knowledge.Claims

/-! # Guarded proof rules for stored claims -/

@[expose] public noncomputable section

namespace NoStepIndex.Claims
open Iris BI Iris.Std.LawfulSet Iris.ProgramLogic Iris.ProgramLogic.Language
open Ordinals (Ordinal)
open Language.Notation PrimStep

variable {B : Type} [UCMRA B] {GF : Type 1 → Type 1} [∀ X, UCMRA (GF X)]
  {U : Type 1 → Type 1} [InvIn GF U]
  {Expr State Obs Val : Type _} [Language Expr State Obs Val] [ProgramG B GF State Val]
  {C : Type _} {A : Claims B GF U Expr Val C} {G : C → iProp B GF} {c : C}
  {β : Bound Ordinal.{0}} {J : CallSpec B GF Expr Val}

variable (A) in
def obligations (G : C → iProp B GF) : Conf B GF Expr Val → iProp B GF :=
  Lattice.image (fun i => (A.mask i, A.expr i, A.post G i))
    (fun i => iprop(⌜toVal (A.expr i) = none⌝ ∗ G i ∗ A.pre G i))

theorem guarded_body_le :
    gwpConf β (A.dec G) J (A.obligations G) (A.obligations G) ≤
      pwpConf β (A.dec G) (A.relative J G) ⊥ := by
  have h : A.obligations G ≤ pwpConf β (A.dec G) (A.relative J G) ⊥ := by
    apply Lattice.image_le_iff.2
    intro i
    exact pure_elim _ sep_elim_left fun hn =>
      sep_elim_right.trans (A.gwp_run_post CallSpec.le_union_left subset_refl hn)
  exact Std.le_trans (fun ⟨_, _, _⟩ => gwp_mono_callSpec CallSpec.le_union_right)
    (Std.le_trans (Lattice.gupaco_monotone wpStep_monotone h)
      (Lattice.gpaco_gupaco wpStep_monotone wpClo_monotone))

theorem valid_of_guarded :
    (A.pre G c -∗ pwp β (A.dec G) J (A.obligations G) (A.mask c) (A.expr c) (A.post G c))
      ⊢ A.valid β J G c :=
  wand_mono_right (pwp_unfold.1.trans (wpStep_monotone guarded_body_le _))

variable (A)

abbrev initialWP (β : Bound Ordinal.{0}) (G : C → iProp B GF) :=
  pwp β (A.dec G) ∅ (A.obligations G)

abbrev resumeWP (β : Bound Ordinal.{0}) (G : C → iProp B GF) :=
  gwp β (A.dec G) ∅ (A.obligations G) (A.obligations G)

theorem resume (hn : toVal (A.expr c) = none) :
    G c ∗ A.pre G c ⊢ A.resumeWP β G (A.mask c) (A.expr c) (A.post G c) := by
  refine Entails.trans ?_ gwp_base
  refine Entails.trans ?_ (Lattice.le_image
    (ι := fun i => (A.mask i, A.expr i, A.post G i))
    (P := fun i => iprop(⌜toVal (A.expr i) = none⌝ ∗ G i ∗ A.pre G i)) c)
  exact emp_sep.2.trans (sep_mono_left (pure_intro hn))

theorem establish {R : iProp B GF}
    (h : ∀ G, A.Generated β ∅ G → (R ⊢ G c) →
      R ∗ A.pre G c ⊢ A.initialWP β G (A.mask c) (A.expr c) (A.post G c)) :
    R ⊢ A.known β ∅ c :=
  known_cofix fun G gen ih => (wand_intro (h G gen ih)).trans valid_of_guarded

theorem cofix_step [Inhabited State] {R : iProp B GF} {e' : Expr}
    (hp : A.expr c -ᵖ-> e')
    (h : ∀ G, (R ⊢ G c) → R ⊢ A.pre G c -∗ A.resumeWP β G (A.mask c) e' (A.post G c)) :
    R ⊢ A.known β ∅ c :=
  A.known_cofix_pure_step hp fun G _ ih =>
    (h G ih).trans (wand_mono_right (guarded_body_le (A := A) (G := G) (J := ∅)
      (β := β) (A.mask c, e', A.post G c)))

end NoStepIndex.Claims

end
```

### Bridge.lean

```lean
import Guarded
import NoStepIndex.ProgramLogic.Formula.Calls

noncomputable section
namespace NoStepIndex.Formula
open Iris Iris.BI Iris.ProgramLogic
open Ordinals (Ordinal)

variable {Expr Val : Type} {S A : Signature.{1}} {B : Type} [UCMRA B] {GF : Type 1 → Type 1}
  [∀ X, UCMRA (GF X)] {r : Ordinal.{0}} {L : Level S A B GF r}
  {State Obs : Type _} [Language Expr State Obs Val] [ProgramG B GF State Val]
  [InvIn GF (Form S A)] (T : Theory L) {J : CallSpec B GF Expr Val}
  [FragmentIn (calls Expr Val) A] [Calls T J]
  {G : L.Know} {E : NSet Name} {e : Expr} {p : Code L} {q : Val → Code L}

abbrev localRuns (L : Level S A B GF r) (G : L.Know) :
    Conf B GF Expr Val → iProp B GF :=
  (callsClaims L G).obligations fun b => G (Claim.inject b)

theorem Theory.valid_of_guarded_triple :
    (p.pred G -∗ L.gwpAt G J ⊥ (localRuns L G) E e fun v => (q v).pred G) ⊢
      T.valid G (Claim.inject (Code.tripleClaim E e p q)) := by
  rw [T.valid_call, ← Code.eval_callPre_tripleClaim G E e p q,
    ← funext (Code.eval_callPost_tripleClaim G E e p q)]
  exact Claims.valid_of_guarded (A := callsClaims L G) (c := Code.tripleClaim E e p q)

#print axioms NoStepIndex.Formula.Theory.valid_of_guarded_triple
end NoStepIndex.Formula
```
