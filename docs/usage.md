# Writing a library on Lantana

This guide is for the author of a library of HeapLang on Lantana, of its clients and of a closed
example. It says how to do each thing, in the order an author meets it. What the things are (the
signature, its words, codes, triples, claims, guarantees, the adequacy theorems) is in
`docs/interface.md`, which this guide does not repeat. The model files are
`Lantana/HeapLang/Lib/Flag.lean`, its test `LantanaTest/HeapLang/Lib/Flag.lean` and the closed
example `Lantana/HeapLang/Examples/FlagFork.lean`; read them whole before writing a library.

## 1. Where things go

| What | File | Namespace |
|---|---|---|
| a library | `Lantana/HeapLang/Lib/<Name>.lean`, or a root file over a directory `Lib/<Name>/` | `Lantana.HeapLang.<Name>` |
| a closed example | `Lantana/HeapLang/Examples/<Name>.lean` | `Lantana.HeapLang.Examples.<Name>` |
| a budgeted twin | the same path under `Lantana/Budget/HeapLang/` | `Budgeted`, inside the original's |
| a test | the same path under `LantanaTest/` | `LantanaTest.` followed by the path |

- The root modules list every file: `Lantana/HeapLang/Lib.lean`,
  `Lantana/HeapLang/Examples.lean`, `Lantana/Budget/HeapLang/Lib.lean`,
  `Lantana/Budget/HeapLang/Examples.lean`, and `LantanaTest.lean` for the tests.
  `scripts/check-imports.sh` checks this and the layering: a module of HeapLang, a twin under
  `Lantana/Budget/HeapLang/` included, imports the layers and HeapLang, never ToyMach, the entry
  `Lantana.Budget` or `Lantana/Examples/`; and no module imports the parts of the package that
  Lantana states at its own universes (`NoStepIndex.HeapLang`, `NoStepIndex.ProgramLogic`, …;
  `docs/interface.md`, §10).
- Every statement is at a variable signature, `variable {S : Sig}` with the resources it uses
  (§7). A closing signature is an `abbrev`, and a closed statement is an instance of a statement
  at `{S : Sig}`: instance search does not find a library's instances at a closed signature
  (§9).
- A closed theorem enters the statement base `scripts/statements/` in the commit that adds it,
  by `scripts/check-statements.sh --update`. A main theorem is also listed in
  `scripts/Axioms.lean` and in the section "Main theorems" of `README.md`, in the same order.
- `scripts/check-all.sh` runs the checks (`README.md`, "Build and check").

## 2. A library file

The header of `Lantana/HeapLang/Lib/Flag.lean`, after its module docstring:

```lean
public import Lantana.HeapLang.Sig.Printing
public import Lantana.HeapLang.TemporalLaws
public import NoStepIndex.ProofMode.Invariants
public import NoStepIndex.ProofMode.Codes
```

```lean
@[expose] public noncomputable section

namespace Lantana.HeapLang.Flag
open Iris Iris.BI Iris.ProofMode NoStepIndex NoStepIndex.Formula
open Lantana Lantana.Model Lantana.HeapLangNotation
open Ordinals (Ordinal)
open Iris.ProgramLogic.ToVal (ofVal)
open scoped Lantana.HeapLang.Sig Lantana.TrProp Lantana.Measure
```

`Lantana.HeapLang.Sig.Printing` brings the signature, its notation, the triple, the temporal
formulas with the heap assertions as atoms of trace properties, and the printing of goals
(`docs/interface.md`, §10), and through it `Lantana.HeapLang.TemporalLaws`. The module
docstring ends with `## Main statements` and the list of the file's main declarations. The
sections follow in this order.

1. **`## The programs`**: each program a `def … : Val := hl_val(…)` with its text as docstring;
   the namespaces as `abbrev`s, so that `solve_ndisj` sees them. A value that a statement names
   (`Flag.v1`, `FlagFork.v42`) is an `abbrev`: `iapply`, `iexact` and the framing of
   `lwp_apply` do not unfold a `def`.

   ```lean
   def set : Val := hl_val(λ x, x ← #1)
   abbrev v1 : Val := hl_val(#1)
   abbrev flagN : Namespace := nroot.@"flag"
   ```

2. **`## The handle`**, under `variable {S : Sig}`. What stands in an invariant or a temporal
   formula is a code, `abbrev … : S.Code := code(…)`. What a client holds is a proposition,
   `def … : S.iProp := iprop(…)`, followed by its instances, each by `unfold`, then
   `infer_instance`: `Persistent` if it is, `HasCode S.level` so that a client can nest it, and
   its guarantee at every knowledge and every level above the handle's:

   ```lean
   abbrev flagInv (l : Loc) (k : OblId) : S.Code :=
     code(untilI 0 pointsToN k (Qp.half 1) (l ↦ hl_val(#0)) (l ↦ hl_val(#1)) ∨
       (Obl.discharged k ∗ l ↦ hl_val(#1)))

   def isFlag (l : Loc) (k : OblId) (ℓ : Layer) : S.iProp :=
     iprop(Wit.layer k ℓ ∗ alwaysI 1 alwaysN (flagInv l k))

   instance isFlag_persistent (l : Loc) (k : OblId) (ℓ : Layer) :
       Persistent (isFlag (S := S) l k ℓ) := by
     unfold isFlag; infer_instance

   instance isFlag_hasCode (l : Loc) (k : OblId) (ℓ : Layer) :
       HasCode S.level (isFlag (S := S) l k ℓ) := by
     unfold isFlag; infer_instance

   instance guarOfAt_isFlag (G : S.Know) (l : Loc) (k : OblId) (ℓ : Layer) {t : Ordinal.{0}}
       [RankLe (Rank.succ 1) t] :
       GuarOfAt S.bound (S.level.dec G) t (isFlag l k ℓ) (flagTrSpec l) := by
     unfold isFlag flagTrSpec; infer_instance

   theorem guar_isFlag (l : Loc) (k : OblId) (ℓ : Layer) : ⊢ isFlag l k ℓ ⊨ₜ[2] flagTrSpec l :=
     GuarOfAt.guar_of
   ```

   The trace properties are `def … : TrProp (EventCfg Exp State Empty)`. The allocation lemma is
   a model update at every `G` and `E` (`Flag.isFlag_init`, `… -∗ |={E}=>m[G] ∃ k : OblId, … ∗
   isFlag l k ℓ`). A handle has a code and no rank.
3. **`## The specifications`**, under `variable {S : Sig}` (§3).
4. **`## The runs`**: facts about traces, with no signature (`Flag.flagRun_goes_back`).

## 3. A specification

A specification is a triple in the signature's notation (`docs/interface.md`, §5): it names no
evaluation context and no token, and holds at every knowledge, context and pair of coinduction
hypotheses. From `Lantana/HeapLang/Lib/Flag.lean`:

```lean
theorem init_spec : ∃ μ : Measure, ∀ (i : ThreadId) (D : OblIds) (ℓ : Layer) (m : Measure)
    (p : Parent) (K D' : OblIds),
    l{{ thCarriers i D ∗ ([∗set] g ∈ D, Obl.fuel g 0 μ) ∗ Par.le p ℓ ∗ Par.kids p K ∗
        Par.bill p D' }}
      hl(v(&init) #()) @ i
    l{{ (l : Loc) (k : OblId), RET hl_val(#l); thCarriers i D ∗ ⌜k ∉ K⌝ ∗ Par.kids p (K.insert k) ∗
        Par.bill p (D'.insert k) ∗ oblKids k ∅ ∗ Obl.fuel k ℓ m ∗ flagTk l k ∗ isFlag l k ℓ }} := by
  refine ⟨2, fun i D ℓ m p K D' => ?_⟩
  lwp_start
  iintro ⟨HD, HF, #Hle, HK, HD'⟩ HΦ
  ihave HF := Obl.fuels_init D 2 0 $$ HF
  unfold init
  lwp_pures
  lwp_alloc l with Hl
  lwp_value
  imod isFlag_init l p K D' ℓ m $$ Hle Hl HK HD' with ⟨%k, %hk, HK, HD', Hkk, Hf, Htk, #Hflag⟩
  imodintro
  iapply HΦ $$ %l %k
  iframe HT HD HK HD' Hkk Hf Htk Hflag
  ipureintro
  exact hk
```

- **Binders**, in this order: `∃ μ : Measure`; the thread and its bill `(i) (D)`; the program's
  arguments and the handle's names; the parent and its children `(p) (K)`, and `D'` when the
  specification adds to the parent's bill.
- **Fuel.** The bill of the thread is `D`, paid by `[∗set] g ∈ D, Obl.fuel g ℓ μ` at the lowest
  layer the proof allows, usually `0`; a specification takes no layer for its own steps. A
  specification that waits on an obligation of the layer `ℓ` takes its fuel above it
  (`Flag.wait_spec`, at `ℓ.succ`). The measure is the least the proof needs, quantified outside.
  A caller whose fuel is at a higher layer lowers it first:
  `imod Obl.fuel_layer_mono_set _ (ℓ₁ := 0) μi (Ordinal.zero_le _) $$ Hfi with Hfi`.
- **Parents.** One specification over `p : Parent` when a law turns its postcondition at
  `.thread i` into the thread's (`Flag.set_spec`, with `Th.carriers_erase_discharged`). Two
  (`Flag.init_spec`, `Flag.init_thread_spec`) when at `p = .thread i` the parent's bill and the
  paying bill are the same handle, so that no client could meet the general precondition.
- **Knowledge.** A specification names its knowledge (`e @ G ; i ; ⊤`, with `G` bound after
  `∃ μ`) when it takes or gives what a code means at `G`, `P G` under `[R.Means P]` (§7), or runs
  a claim of `G` (§5); otherwise it is at every knowledge.
- **Masks.** Specifications are at `⊤`. A lemma used under other open invariants keeps a mask,
  `(hE : ↑invN ⊆ E := by solve_ndisj)` (`Queue.queueInv_enqueue`).
- **The proof.** `lwp_start` names the knowledge `G`, the context `C`, the postcondition `Φ` and
  the token `HT`. `Obl.fuels_init` turns the fuel into the units that the step tactics take.
  `lwp_value` leaves a model update: `imodintro` before `iapply HΦ`. Name every hypothesis that
  `iframe` must use, the persistent ones too (`iframe … Hflag`): a bare `iframe` can leave a
  persistent one unframed. A loop is proved by `lwp_cofix as IH generalizing …`; under it
  `lwp_pures` stops after the step that reaches the goal of the coinduction hypothesis
  (`lwp_pures`, then `iapply IH`), and `lwp_pure` steps past it. The tactics are in
  `docs/interface.md`, §8, and what each finds and leaves in `docs/program-logic.md`, §5.
- **Internal lemmas** of a long proof are triples that end in the specification's postcondition
  (an `abbrev … : S.iProp`), applied by `iapply`; a statement names no continuation `Φ`.

## 4. A client of a specification

A client fixes its measure from its callees' and applies each by `lwp_apply`, which binds the
call, frames the token and leaves the pure premises as goals. The token comes back first in
`with`. From `LantanaTest/HeapLang/Lib/Flag.lean`:

```lean
theorem setClient_spec : ∃ μ : Measure, ∀ (i : ThreadId) (D : OblIds) (l : Loc) (k : OblId)
    (ℓ : Layer) (p : Parent) (K : OblIds),
    l{{ thCarriers i D ∗ ([∗set] g ∈ D, Obl.fuel g 0 μ) ∗ Par.kids p K ∗ ⌜k ∈ K⌝ ∗ oblKids k ∅ ∗
        flagTk l k ∗ isFlag l k ℓ }}
      hl(v(&setClient) #l) @ i
    l{{ RET hl_val(#()); thCarriers i D ∗ Par.kids p (K.erase k) ∗ Obl.discharged k }} := by
  obtain ⟨μ, hset⟩ := Flag.set_spec (S := S)
  refine ⟨4 + μ, fun i D l k ℓ p K => ?_⟩
  lwp_start
  iintro ⟨HD, HF, HK, %hk, Hkk, HU, #Hflag⟩ HΦ
  icases (Obl.fuel_add_set _ _ _ _).1 $$ HF with ⟨HF, Hfs⟩
  ihave HF := Obl.fuels_init _ _ _ $$ HF
  unfold setClient
  lwp_pures
  lwp_apply hset i D l k ℓ p K $$ [$HD $Hfs $HK $Hkk $HU $Hflag] with ⟨HT, HD, HK, #Hd⟩
  · ipureintro
    exact hk
  lwp_pures
  lwp_value
  imodintro
  iapply HΦ
  iframe HT HD HK Hd
```

- `Obl.fuel_add_set` splits the fuel between the client's own steps and the callee's.
- `let` and `;` cost steps of their own: count them or be generous. When the fuel runs out,
  `lwp_pures` stops and the next step tactic says `no unit of fuel left in HF : … for a step of`
  with the expression; the units left at the end of the longest path say how far the measure
  can come down.
- After an `lwp_apply` in tail position the goal is the postcondition at the value: no
  `lwp_value` (`Flag.set_spec`).
- `lwp_apply` folds back the closures of a constant that the rule names, so a client may
  `unfold` a function and then apply a specification of a function it calls.

## 5. Claims

A claim is a triple claim, `known(l{{ p }} e @ j ; E l{{ v, q }})`, a datum that a code stores
(`docs/interface.md`, §6; the theory in `docs/program-logic.md`, §2.5).

**A function that may be stored bare** (`Flag.set`, which a client stores as a task) has one
specification of its body, at every knowledge (`Flag.set_body_spec`, of `#l ← #1`). The triple
of the application (`Flag.set_spec`: the first step, then `lwp_apply` of the body) and the claim
follow from it:

```lean
theorem set_known : ∃ μ : Measure, ∀ (D : OblIds) (l : Loc) (k : OblId) (ℓ : Layer) (p : Parent)
    (K : OblIds),
    ⊢@{S.iProp} known(l{{ thCarriers j D ∗ ([∗set] g ∈ D, Obl.fuel g 0 μ) ∗ Par.kids p K ∗
        ⌜k ∈ K⌝ ∗ oblKids k ∅ ∗ flagTk l k ∗ isFlag l k ℓ }}
      hl(v(&set) #l) @ j ; ⊤
    l{{ v, ⌜v = hl_val(#())⌝ ∗ thCarriers j D ∗ Par.kids p (K.erase k) ∗ Obl.discharged k }}) := by
  obtain ⟨μ, hbody⟩ := set_body_spec (S := S)
  refine ⟨1 + μ, fun D l k ℓ p K => ?_⟩
  unfold set
  refine Sig.known_intro_pure_step_triple fun G _ C i {r g} => ?_
  iintro %Φ ⟨-, HD, HF, HK, %hk, Hkk, HU, #Hflag⟩ HΦ
  icases (Obl.fuel_add_set _ _ _ _).1 $$ HF with ⟨HF, HFb⟩
  ihave HF := Obl.fuels_init D 1 0 $$ HF
  iexists D, ∅
  isplitl [HD HF]
  · iapply stepPre_nil $$ HD HF
  iintro ⟨HT, HD, -⟩
  lwp_expr_simp
  lwp_apply hbody i D l k ℓ p K $$ [$HD $HFb $HK $Hkk $HU $Hflag] with ⟨HT, HD, HK, Hd⟩
  · ipureintro
    exact hk
  iapply HΦ
  iframe HT HD HK Hd
  ipureintro
  rfl
```

`Sig.known_intro_pure_step_triple` asks for the judgment of the reduct; the precondition pays the
first step (`stepPre_nil`). A `def` program is unfolded before it, and the reduct computed by
`lwp_expr_simp` after the step. A claim holds a code, so its measure is fixed outside,
`∃ μ, ∀ …, ⊢ known(…)`. The same form makes the claim of a function a client defines
(`setFn_known` in the test).

**A client of a claim.** A hypothesis `∀ x…, known[G](…)` is applied as a triple:

```lean
  lwp_apply Hset $$ %l %D %k %ℓ %p %K [$HD $Hfs $HK $Hkk $HU $Hflag] with
    %v ⟨HT, %hv, HD, HK, #Hd⟩
```

A specification that takes a claim of `G` is at that `G` (`Handoff.send_spec` takes
`isTask G …` and is `… @ G ; i ; ⊤`), and a client that makes the claim from what is known states
its own specification at `S.known` (`HandoffClient.main_spec`), which is what its premise needs
(§6). A claim gives a triple at a generated knowledge (`setClient_spec_generated` in the test,
`[S.Generated G]`).

**A claim from a library's claim** weakens it with `Sig.known_consequence_triple`, its frame
written out: left implicit, `iapply` takes `emp` for it and loses the frame without an error.
From `Lantana/HeapLang/Examples/HandoffClient.lean`:

```lean
theorem isTask_set (x : Loc) (k : OblId) (ℓf ℓ : Layer) (h : 0 < ℓ) :
    F.flagTk x k ∗ oblKids k ∅ ∗ F.isFlag x k ℓf ⊢ isTask S.known ℓ Flag.set hl_val(#x) {k} := by
  obtain ⟨μ, hset⟩ := F.set_known
  refine Entails.trans ?_ (Task.isTask_intro (μ := μ) h)
  unfold knownRuns
  iintro H %D %p %K'
  ihave Hs := hset D x k ℓf p K'
  iapply Sig.known_consequence_triple (R := iprop(F.flagTk x k ∗ oblKids k ∅ ∗ F.isFlag x k ℓf))
    ?_ $$ H Hs
```

**A stored task** is `Lantana/HeapLang/Lib/Task.lean`: `Task.knownRuns G ℓt μ f a K`, the claims
of the runs of `f a` that discharge `K`, and `Task.isTask G ℓ f a K`, the same below the layer
`ℓ` with the layer and the measure hidden. Each is a proposition at a knowledge paired with its
code (`Task.knownRunsCode`, `Task.taskCode`) by a declared `Means` instance, so that an invariant
stores the code and opens it at the opener's knowledge. The laws are `Task.knownRuns_intro` (from
a specification of the reduct), `Task.knownRuns_run` (a triple at a named `G`),
`Task.isTask_intro`, `Task.isTask_mono`, and `Task.knownRuns_le`, `Task.isTask_le` (from what is
known to a generated knowledge).

**A family of claims by coinduction.** A task that stores itself or another task of its family
(the reentrant task of `Lantana/HeapLang/Examples/TaskQueueClient.lean`) is known by
`Task.knownRuns_cofix`: a specification of each reduct from the frame `R x` of its argument,
where the hypothesis `∀ x, R x ⊢ knownRuns G ℓt (1 + μ) (f x) (a x) (K x)` gives the runs of
the family at the knowledge of the step. Fuel that the program counts sits in the frame, since
the claim's measure is one value for every argument. A stored function whose cost depends on its
argument takes `Obl.fuels D (cost n : Measure)` in its claim and is known directly by
`Sig.known_cofix_map_pure_step_triple` over the argument and the bill, with the codes of the
family given as its arguments `p` and `q`. From `Lantana/HeapLang/Examples/Callback.lean`:

```lean
theorem task_known (l : Loc) (n : Int) (D : OblIds) :
    inv taskN (taskCell l) ⊢ known(l{{ thCarriers j D ∗ Obl.fuels D (cost n : Measure) }}
      hl(v(&(task l)) #n) @ j ; ⊤ l{{ v, ⌜v = hl_val(#())⌝ ∗ thCarriers j D }}) := by
  refine Sig.known_cofix_map_pure_step_triple (R := fun _ => S.inv taskN (taskCell l))
    (E := fun _ => ⊤) (e := fun x : Int × OblIds => hl(v(&(task l)) #(x.1)))
    (p := fun x j => code(thCarriers j x.2 ∗ Obl.fuels x.2 (cost x.1 : Measure)))
    (q := fun x j v => code(⌜v = hl_val(#())⌝ ∗ thCarriers j x.2))
    (fun G _ hself x C i {r g} => ?_) (fun _ => purePrimStep_of_pureExecCtx trivial) (n, D)
```

The hypothesis `hself` gives the claims of the family, which the proof stores back in the cell
(`iapply hself (n', D') $$ Hinv`).

## 6. A closed example

A closed example has the client's specification (`main_spec`), a premise lemma (`main_pre`) and
the closed theorems. The model is `Lantana/HeapLang/Examples/FlagFork.lean`; the theorems and
their proofs are in `docs/adequacy.md`, §5.1.

**The specification** is a triple like any other, at every context:

```lean
theorem main_spec : ∃ μ : Measure, ∀ (i : ThreadId) (kr kc : OblId),
    l{{ thCarriers i {kr, kc} ∗ ([∗set] g ∈ ({kr, kc} : OblIds), Obl.fuel g 1 μ) ∗
        thKids i {kr, kc} ∗ ⌜kr ≠ kc⌝ ∗ oblKids kc ∅ ∗ finallyI 2 flagN kc 1 someFlag }}
      hl(v(&main) #()) @ i
    l{{ RET v42; thCarriers i {kr} ∗ thKids i {kr} }}
```

What holds only at the empty context, the commitment to return (whose content is the token at
`C = []`), is discharged by the premise, not by the specification. A forked thread that holds a
commitment discharges it in its own proof (`Level.finallyI_discharge_mupd`) and ends by
`Th.terminate` and `lwp.liftTerm_of_done`.

**The premise** has the shape of the one-thread adequacy forms (`docs/interface.md`, §9):

```lean
theorem main_pre :
    threadExpr 0 [] hl(v(&main) #()) ⊢ thActive 0 -∗ thKids 0 ∅ -∗ thCarriers 0 ∅ -∗
      Fair.counts (fun _ : S.Idx => some 0) -∗ S.heapPointsTo σ0 -∗
      |={⊤}=>m ∃ (s : Ordinal.{0}) (P : S.iProp), (P ⊨ₜ[s] rMain 0) ∗ P ∗
        (P -∗ |={⊤}=>m LWP hl(v(&main) #()) @ 0
          {{ lwp.liftTerm 0 fun _ v => iprop(⌜v = v42⌝) }}) := by
```

Its proof:
1. allocates the commitments as finallys,
   `imod Level.finallyI_alloc (E := ⊤) (.thread 0) ∅ ∅ 1 μ $$ [] HK HD with …`, then gives each
   its content (`imod Akc $$ %⊤ %2 %flagN %someFlag with Hfc`);
2. gives the resource with its guarantee: `iexists 3, mainRes 0 μ`, then
   `iapply guarAt_weaken (gMain_external_subset 0)` and `iapply guar_mainRes`;
3. applies the specification at the empty context under `Sig.glwp_mupd`:
   `iapply hmain 0 kr kc [] $$ [$HT $HD $HF $HK $Hkc $Hfc]`;
4. ends the thread: `imod Sig.terminate_finally 0 ⊤ v42 kr 0 returnN $$ HT HA HK Hkr Hfr with
   ⟨-, Hdone⟩`.

The resource of the main thread binds its obligations (`∃ kr kc : OblId, …`, `FlagFork.mainRes`),
and its guarantee is a check, `unfold mainRes gMain`, then `guar_check`
(`FlagFork.guar_mainRes`; `docs/adequacy.md`, §3.1). The levels: a finally whose content holds an
always of the level `1` is at the level `2`; one whose content is the token is at `0`; the
guarantee of the resource is one above.

**A closed theorem** has the statement of the property and is one application at the closing
signature; its docstring says what holds of the fair runs and no more:

```lean
theorem main_adequacy (τ : Trace (EventCfg Exp State Empty)) (hbeh : isBehavior τ)
    (hfair : fairScheduling τ) (hpos : τ.pos = 0) (hinit : (τ.seq 0).cfg = (tp0, σ0)) :
    rMain 0 τ :=
  Sig.plwp_adequacy_temporal_main (S := heapSig) main_pre
    ⟨hbeh, hfair, Fairness.Assumptions.hold_empty _, hpos, hinit⟩
```

The safety theorem is the second component of `Sig.plwp_adequacy_temporal_safety_main`. `heapSig`
at its defaults closes a client that needs no resource of its own. The test file pins the axioms
of the closed theorems under `#guard_msgs` (`LantanaTest/HeapLang/Examples/FlagFork.lean`).

**Variants**, each with its model:

- *Several threads and an initial heap* (`Lantana/HeapLang/Examples/FlagClient.lean`). The
  premise starts from the initial resources of the run, in the shape of the many-thread forms:

  ```lean
  theorem pre (F : FlagSpec S flagTr tokenTr) :
      S.initRes σ0 tp0 ⊢ |={⊤}=>m ∃ (s : Ordinal.{0}) (P : S.iProp),
        (P ⊨ₜ[s] gClient flagTr tokenTr) ∗ P ∗
          (P -∗ |={⊤}=>m [∗list] j ↦ e ∈ tp0, LWP e @ j {{ lwp.liftTerm j clientPost }}) := by
  ```

  One pattern opens the threads' resources,
  `iintro ⟨⟨⟨HT0, HA0, HK0, HD0⟩, ⟨HT1, HA1, HK1, HD1⟩, -⟩, -, Hh⟩` for two threads, the middle
  slot the counts of the fair choices; the heap opens by
  `BigSepM.bigSepM_insert (Iris.Std.LawfulPartialMap.get?_empty _)`; the judgments over the pool
  are built by `isplitl` per thread and `iempintro`. The closed theorems apply
  `Sig.plwp_adequacy_temporal` and `Sig.plwp_adequacy_temporal_safety`; a safety statement for a
  weaker property of the value is by `safetyIris_mono` (`FlagClient.safety_of`).
- *One thread and an initial heap* (`Lantana/HeapLang/Examples/CertDischarge.lean`). The heap
  comes as `S.heapPointsTo σ0`, opened by a lemma (`CertDischarge.heap0_pointsTo`). The premise
  may state the property of the runs itself (`P ⊨ₜ[s] rMain x0 y0`), from the resource's
  guarantee by `guarAt_weaken`, so that each closed theorem is one application.
- *A fair choice* (`Lantana/HeapLang/Examples/Coin.lean`). The specification is at any signature
  and any choice `f : S.Idx`, with a hypothesis that says what the choice is
  (`Coin.IsCoin f i`) and the count of `f` in its precondition. The premise gets that count by
  `classical`, then `icases (Fair.counts_delete (f := f) rfl).1 $$ Hc with ⟨Hc, -⟩`. The closing
  signature declares the choice as a local instance, and the closed theorem gives the
  hypothesis by `Coin.isCoin_unit`:

  ```lean
  local instance coinChoices : FairChoices Unit := ⟨fun _ => ⟨0, (· = 0)⟩⟩
  abbrev coinSig : Sig := heapSig (Idx := Unit)
  ```

  A thread with no fair choice takes `∀ f : S.Idx, (FairChoices.choice f).thread ≠ i`, which is
  `nofun` at `heapSig` (`Lantana/HeapLang/Examples/Nondet.lean`).
- *A specification as a structure* (`Lantana/HeapLang/Lib/FlagSpec.lean`). What a client needs
  of a library with several implementations is a structure at a signature, passed explicitly
  (`F : FlagSpec S flagTr tokenTr`): the handle and the token as fields, their `Persistent`,
  `HasCode` and `GuarOfAt` fields made instances by `attribute [instance]`, the level of the
  handle as a field, and the specifications as fields. A client writes `F.isFlag` and
  `lwp_apply F.set_spec …`, and states the property of its runs once over any flag
  (`FlagClient.gClient_of_isBehavior`); the closed theorems of each flag are short corollaries.
- *Examples that share their commitments* (`Lantana/HeapLang/Examples/TicketLock2Client.lean`).
  The specification of the main thread is a proposition on the program
  (`TicketLock2Client.MainSpec`), and the premise is proved once for any program that has it
  (`TicketLock2Client.pre_of_spec`); each example's `main_pre` is `pre_of_spec main_spec`
  (`Lantana/HeapLang/Examples/TicketLock2Contended.lean`).

## 7. A library with its own ghost state

The models are `Lantana/HeapLang/Lib/TicketLock2/` and `Lantana/HeapLang/Lib/Queue/`.

**Resources.** No class bundles them: each declaration asks the signature for the algebras it
uses, in the forms of the ghost libraries (`Lantana/Lib/`). From
`Lantana/HeapLang/Lib/TicketLock2/Specs.lean`:

```lean
variable {S : Sig} [GhostMapIn Int OblId IntMap S.Base] [GhostMapIn Int Bool IntMap S.Base]
  [Component (GenMap LockLevelR) S.Base]
```

A closing signature gives them by universe, algebras over data in `Type` as
`heapSig (ExtRes := …)` and over data in `Type 1` (a `Layer`, a `Measure`) as
`heapSig (ExtRes₁ := …)` (`docs/interface.md`, §1):

```lean
abbrev clientSig : Sig :=
  heapSig (ExtRes := GenMap (GhostMapR Int OblId IntMap) × GenMap (GhostMapR Int Bool IntMap))
    (ExtRes₁ := GenMap LockLevelR)
```

Two libraries that need the same membership ask for it in the same form, so that a client of
both writes one closing signature.

**A client's resource is a code**, `R : S.Code`. A specification that takes or gives it binds
`{P : S.Know → S.iProp} [R.Means P]`, writes `P G`, and names its knowledge
(`TicketLock2.release_spec`). A specification that lets the client choose `R` after allocation
quantifies it in its postcondition and takes `R.pred G`, so that `R` may mention the new names:

```lean
theorem init_spec : ∃ μ : Measure, ∀ (ℓ : Layer) (i : ThreadId) (D : OblIds) (G : S.Know),
    l{{ thCarriers i D ∗ ([∗set] g ∈ D, Obl.fuel g 0 μ) }}
      hl(v(&init) #()) @ G ; i ; ⊤
    l{{ (tl : Val) (γ : TicketLockName), RET tl; thCarriers i D ∗ lockLevel γ.γc (.own 1) ℓ ∗
        ∀ (E₁ : NSet Name) (R : S.Code), R.pred G -∗ |={E₁}=>m[G] isFairLock tl γ R }} := by
```

A client that gives such a lock a resource written as an `abbrev` code applied to arguments
rewrites first: `rw [Code.Means.pred_eq]` (`TicketLock2Client.main_spec`, `Queue.init_spec`).

**Contents.** The contents of an invariant, an always or a finally are `abbrev … : S.Code`,
nested by name (`TicketLock2.lockInv`). An entry under a big separating conjunction inside a code
that holds a temporal formula is a `def … : S.iProp` with a `HasCode` instance; the big
separating conjunction over a map or a set passes the code on (`HasCode.bigSepM`,
`HasCode.bigSepS`, in `Lantana/Upstream/CodeBigSep.lean`):

```lean
def ticketEntry [GhostMapIn Int OblId IntMap S.Base] [Component (GenMap LockLevelR) S.Base]
    (γt γc : GName) (curr : Loc) (R : S.Code) (c n t : Int) (κ : OblId) : S.iProp :=
  iprop((∃ ℓ : Layer, (γt ↪◯MAP[t]{.discard} κ) ∗ Wit.layer κ (tkLayer ℓ t) ∗
      lockLevelLb γc ℓ) ∗
    ((⌜0 ≤ t ∧ t ≤ c⌝ ∗ Obl.discharged κ) ∨
      (⌜c + 1 ≤ t ∧ t ≤ n⌝ ∗ finallyI 0 eventuallyN κ (Qp.half 1) (served curr t R))))
```

An entry of ghost state alone has a rank instead, `HasRank _ Rank.zero`
(`TicketLock2.ackEntry_hasRank`). `icases` does not unfold a `def`: where a proof takes an entry
apart, a lemma states the entry as its body (`TicketLock2.ticketEntry_iff`).

**A lemma about a content is stated on its meaning**: after `iinv`, and inside a guarantee, a
content shows the meaning its code computes, not its name. The lemma binds
`{Q : S.Know → S.iProp} [(lockInv γt γa γc next curr R).Means Q]` and concludes about `Q G`
(`TicketLock2.guar_lockInv`). A join that builds a content from its parts is stated over
`(p).pred G` when no leaf of the content has a declared code, and over its meaning when one has
(`toyContent_on`, `guar_toyContent` in `Lantana/ToyMach/System/Invariants.lean`).

**A client's family of codes** (the elements of a queue) is
`(φ : Val → OblIds → S.Code) {Φ : Val → OblIds → S.Know → S.iProp} [∀ v B, (φ v B).Means (Φ v B)]`,
an element written `Φ x B G` in every specification (`Queue.enqueue_spec`). **A content by
recursion** is a function into `S.Code` by structural recursion with no `Means` instance, its
laws stated on `.pred G` (`Queue.contents`, `Queue.contents_nil`, `Queue.contents_cons`).

**The changes of an invariant are lemmas** of their own, model updates at every `G` and every
mask that contains the invariant's namespace (`Queue.queueInv_enqueue`,
`Queue.queueInv_dequeue`); a specification applies them by `imod`.

**Guarantees.** A library states `⌜True⌝ₜ` for its client's resource, so that its trace
properties name neither the signature nor the client's code. An instance whose content holds `R`
is then a check against the spelled property, after `unfold` of the library's own `def`s:

```lean
instance guarOfAt_isFairLock (G : S.Know) (tl : Val) (γ : TicketLockName) (R : S.Code)
    {s : Ordinal.{0}} [RankLe (Rank.succ 1) s] :
    GuarOfAt S.bound (S.level.dec G) s (isFairLock tl γ R) (fairLockTrSpec tl) := ⟨by
  unfold isFairLock fairLockTrSpec lockInvTrSpec
  guar_check⟩
```

A stated property may leave out parts of a `∗`: the check drops them (`Queue.guarOfAt_isQueue`).
An always registered with a property other than its content's is `alwaysIAs s N p T`. When
inference gives a part as `TrProp.unread X`, the true property named after the part `X` that no
instance read (a missing instance or import, or the size limit of §9), state the instance by a
check against the spelled property first (`Handoff.guarOfAt_isHandoff`); `TrProp.inferredAt` or
a hover shows the inferred property.

**Other forms**, each with its model:
- a library over another's handle: the handle is an `abbrev` of the other's at the library's
  family of codes, so persistence, the code and the guarantee come through (`TaskQueue` over
  `Queue`);
- a library over another's names extends them (`TicketLockMono.TicketLockName` extends
  `TicketLock.TicketLockName`);
- a structure of laws as a parameter (`TicketLock.NextCell`): its predicate with a `HasCode`
  field, its laws at every knowledge;
- a specification that makes an obligation and waits on it takes the thread's children and bill
  as one set (`TicketLock.acquire_spec`: `thCarriers i D ∗ thKids i D` before), since `Obl.new`
  gives freshness against the children;
- a client of a lock takes its fuel one layer above the lock's level (`Queue.enqueue_spec`, at
  layer `1`).

## 8. A budgeted twin

A twin states the specifications of its original with a unit of a depth in place of fuel of a
measure: specifications that name no measure. The framework and the gas tactics are in
`docs/budget.md`. The models are `Lantana/Budget/HeapLang/Lib/Flag.lean`,
`Lantana/Budget/HeapLang/Examples/FlagFork.lean`, the test client
`LantanaTest/Budget/HeapLang/Lib/Flag.lean` and the tests of the tactics
`LantanaTest/Budget/HeapLang/Tactics.lean` (`incr_spec`, `incrTwice_spec`).

**What a twin restates.** It imports its original and reuses every declaration that names no
measure: programs, codes, handles, guarantees, allocation laws, run properties, the initial pool
and state, the closing signature. It restates the specifications, the resource of the main thread
where the seed's layer differs from the original's fuel, the premise and the closed theorems
(same statements, proofs through the twin's `main_spec`).

**Depths** are global `abbrev`s, one per function, in the twin of the library that defines the
program, never fields or parameters:

```lean
abbrev setBodyDepth : Depth := Depth.above []
abbrev setDepth : Depth := Depth.above [setBodyDepth]
```

**The statement** has no `∃`: the layer of the funds `(L : Layer)` comes first, and
`Budget.unit D L setDepth` stands where the original has fuel. Where the original fixes the layer
of its fuel against another, the twin takes a hypothesis (`(h : ℓ < L)` in
`Flag.Budgeted.wait_spec`). **The proof** enters the unit as gas, takes steps with `gas_step` and
`gas_pures`, the fuel of a heap step with `gas_fuel HF`, and the unit of a call with `gas_unit`:

```lean
theorem set_spec (L : Layer) (i : ThreadId) (D : OblIds) (l : Loc) (k : OblId) (ℓ : Layer)
    (p : Parent) (K : OblIds) :
    l{{ thCarriers i D ∗ Budget.unit D L setDepth ∗ Par.kids p K ∗ ⌜k ∈ K⌝ ∗ oblKids k ∅ ∗
        flagTk l k ∗ isFlag l k ℓ }}
      hl(v(&set) #l) @ i
    l{{ RET hl_val(#()); thCarriers i D ∗ Par.kids p (K.erase k) ∗ Obl.discharged k }} := by
  lwp_start
  iintro ⟨HD, HB, HK, %hk, Hkk, HU, #Hflag⟩ HΦ
  imod Budget.enter $$ HB with HGas
  unfold set
  gas_step
  gas_unit HB : setBodyDepth
  lwp_apply set_body_spec L i D l k ℓ p K $$ [$HD $HB $HK $Hkk $HU $Hflag] with ⟨HT, HD, HK, Hd⟩
  · ipureintro
    exact hk
  iapply HΦ
  iframe HT HD HK Hd
```

- `gas_step` computes the reduct: no `lwp_expr_simp` after it. A fuel or a unit records the size
  of the code as it stands, so two takes with no step between them are refused.
- Fuel returned at a measure the caller chooses becomes a unit of a depth the caller chooses
  (`Budget.unit {k} ℓ d` in `Flag.Budgeted.init_spec`); the caller enters it as a gas of its own
  (`imod Budget.enter $$ HBk with HGk`).
- A claim paid by a unit has the unit in its code and is introduced by
  `Budget.known_intro_pure_step_triple` at the cost the unit pays (`Flag.Budgeted.set_known`:
  `.seq (.steps 1) (.call setBodyDepth)`, then `Budget.paid_seq` and `Budget.paid_steps`). The
  runs of a family of tasks paid by units are known by `Task.Budgeted.knownRuns_cofix`.
- A wait on an obligation: `imod Budget.enter_wait $$ HB with HW`, then
  `Budget.gas_wait_ind k h iprop(…) $$ HW Wk []` where the original has `Wit.layer_ind`. A wait
  on a fairness witness: `Budget.gas_fair_ind`.
- A fork: `gas_unit HU at 0`, then
  `imod Budget.unit_fork hsub (d' := setDepth) (by depth_lt) $$ HU with ⟨HF, Hmv, HUk⟩`.
- A choice: `gas_choose`, with the syntax of `lwp_choose`.
- The main thread's resource holds `Budget.seed {kr, kc} mainLayer`, and the premise pays the
  unit of `mainDepth` from it (`Budget.seed_pair`, then `Budget.seed_unit`). A seed pays a unit
  only at a layer below its own, so an obligation whose seed pays a thread's bill is at a layer
  `≥ 1`.
- One form of a fund passes for another at the same bill (`Budget.IsFund`): a fund, the fuel of
  each obligation, the fuel of one obligation as the fund of `{k}`, a unit, a paid cost, a seed,
  gas. So a seed is passed where an original asks `[∗set] g ∈ D, Obl.fuel g ℓ 1`, and a paid call
  where a specification asks a unit, by `iexact`, `iframe` or `[$H]`, with no conversion.
- A twin has no invariant, handle or guarantee of its own: where the original keeps fuel at a
  measure a caller chose, the twin passes `d.unit` for the caller's depth `d` and uses the
  original's declarations by name.
- Tests: per library, a client with a depth of its own above its callees', by `gas_unit` and
  `lwp_apply`, that names no measure; for a closed example, the axioms of its closed theorems
  under `#guard_msgs`.

## 9. Known frictions

Each is in the tree, with its workaround.

**Proof mode and tactics**
- `iexists`, `iframe` and `icases` do not unfold a `def` resource: `unfold` it first
  (`unfold mainRes` in `FlagFork.main_pre`). `iframe` does not unfold an `abbrev` of a `∗` in the
  goal either: open a side goal, unfold the abbreviation by `dsimp only`, then `iframe`
  (`dsimp only [decrRes]` in `TaskQueueClient`).
- A fact from a `⊢` lemma that a step tactic or `lwp_fork` must find among the spatial hypotheses
  is introduced by `ihave ∗H := …` (`ihave ∗HF := Obl.fuels_empty …` in `TaskQueue`): a plain
  `ihave` makes it intuitionistic.
- `BigSepS.bigSepS_singleton` and `OblIds.bigSepS_insert` need their family,
  `(Φ := fun g => Obl.fuel g 0 μs)` (`FlagFork.main_spec`, `TaskQueueClient`).
- A rule with a `[p.Means Q]` premise takes the hypothesis for `Q` as a side goal: give `[]` and
  close it (`Level.finallyI_discharge_mupd … $$ HK Hkc Hfc []`, then `iexists x, k, 0` and
  `iexact Hflag` in `FlagFork.main_spec`).
- A lemma with a mask side condition by default (`hE := by solve_ndisj`) is called with its mask
  named, `(E := ⊤)` or `(G := G) (E := …)`, so that the default runs.
- An `if` in a hypothesis after `cases b` needs `simp only [↓reduceIte]` (`TaskQueue`).
- A layer numeral against a named layer: name the layer, `(ℓ₂ := ℓf.succ)`
  (`TaskQueueClient`). A layer written as a cast of a successor does not frame against `ℓ.succ`:
  `rw [show ((m + 1 : Nat) : Layer) = (m : Layer).succ from rfl]` (`Nondet`). `h.le` on layers
  is written `Ordinal.le_of_lt h`.
- After a specification erases `k` from the bill, the fuel in the context is still over the whole
  set: restrict it (`Obl.fuels_erase`, `Obl.fuels_subset`) before the next step tactic
  (`FlagFork.main_spec`).
- Sets written `{a, b}`: `OblIds.mem_pair` with `OblIds.mem_insert`, `OblIds.mem_erase`,
  `Iris.Std.LawfulSet.mem_singleton`, then `grind`.

**Programs and steps**
- `lwp_pure` and `gas_step` leave a pure condition that `trivial` and `decide` do not prove as
  the goal `hφ`, after the goal of the proof mode: `case hφ => …`.
- `lwp_fork` leaves the inclusion of the forked thread's children, `case hK`, after both
  branches (`HandoffClient.main_spec`), and none when the inclusion is a hypothesis of the
  context.
- `lwp_apply` does not unfold an `abbrev` expression (`unfold worker` in `TaskQueue`), and the
  triple of an applied expression is written with parentheses, `(worker tl) @ j`
  (`TicketLock2Contended`).
- An invariant opened around an expression that is not atomic: `iapply Sig.fupd_glwp`, then
  `iinv` (`TicketLock.acquire_spec_with`).
- A heap step that observes another thread's obligation names the witness and what comes back:
  `lwp_load $$ Wk with HW`, where `HW` is `Wit.cred k 1 ∨ Obl.discharged k`; the same clause
  works on the other heap steps.
- A function written with a tuple pattern (`fun (D, l, …) i => …`, as in `LCallSpec.triples`)
  leaves a `match` that `iframe` and `ipureintro` do not see through: `dsimp only` first
  (`LantanaTest/HeapLang/Sig/CallSpec.lean`).

**Signatures and guarantees**
- An instance stated at `{S : Sig}` is not found at a closed signature: its keys hold projections
  of `S`, which the closed types unfold past. Prove at `{S : Sig}` and instantiate.
- The inference of a guarantee has a size limit: instance search drops an answer built from more
  than `synthInstance.maxSize` (128) instances and falls back to `TrProp.unread X` for that
  part. A check slightly past the limit under binders can show as a typeclass timeout: take the
  outer existentials by the rules (`guarAt_exists`, `iintro %x`) and check the body
  (`TicketLock.guar_lockInvAlive`). A content may also name its parts that have a guarantee
  instance.
- A pure fact checked against a weaker pure property needs a local instance,
  `⟨guarAt_pure_weaken fun h => …⟩` (`TicketLock.guar_lockInvAlive`).

**Budgeted twins**
- Two gases of one bill at once (this pass's and the next's): the gas tactics take from either.
  Keep the later one as `Budget.paid D L passCost` and turn it into gas by `Budget.paid_gas` when
  its pass starts (`TicketLock.Budgeted`).
- Two obligations (`{k₁, k₂}`) go through a pair law (`Budget.seed_pair`).
- `gas_pures` refuses at a call of a `def` (`no one-step pure redex`): `unfold f` first.
- Where the tactic `gas_step` is imported, the law is written `Budget.gas_step`.
- A `local instance` of the original (`coinChoices`) is declared again in the twin:
  `attribute [local instance] coinChoices`.
- After `lwp_cofix as IH generalizing …` the premises of `IH` follow the context's order: a
  hypothesis introduced again after `iintro` (a unit lowered by `Budget.unit_mono`) comes last in
  `iapply IH $$ …` (`Handoff.Budgeted`).
