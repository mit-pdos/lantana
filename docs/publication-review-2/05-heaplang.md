# 5. `HeapLang/`

35 files, 7,863 lines: the instance at HeapLang (`Basic`, `Array`, `Laws`, `Total`, `Adequacy`, and
the umbrella `HeapLang.lean`), its
tactics (`TacticLemmas`, `Tactics`), the user's interface `Sig/` (8 files, 2,202 lines) and the
verified libraries `Lib/` (19 files, 2,964 lines). I read the instance and the six theorem files of
`Sig/` line by line myself. `TacticLemmas.lean`, `Tactics.lean`, `Sig/Notation.lean` and
`Sig/Printing.lean` (2,724 lines of metaprogramming) and `Lib/` were read line by line by two
delegated readers; I checked their findings at the cited lines, and every prediction about
behaviour that carries a finding was run in Lean (`checks/Check3.lean`, checks C6–C12;
`checks/Check4.lean`, checks C13–C15). The verdict
on each declaration is in [`declarations/heaplang.md`](declarations/heaplang.md).

| File | Lines | Decl. | Case studies and libraries | Interface only | Tests only | Nothing |
|---|---:|---:|---:|---:|---:|---:|
| `Basic.lean` | 78 | 9 | 3 | 1 | 0 | 0 |
| `Array.lean` | 132 | 16 | 11 | 0 | 0 | 3 |
| `Laws.lean` | 526 | 42 | 23 | 12 | 1 | 6 |
| `Total.lean` | 167 | 23 | 3 | 10 | 4 | 6 |
| `Adequacy.lean` | 81 | 7 | 7 | 0 | 0 | 0 |
| `TacticLemmas.lean` | 448 | 67 | 27 | 0 | 4 | 36 |
| `Tactics.lean` | 1,245 | 97 | 0 | 50 | 0 | 10 |
| `Sig/Basic.lean` | 339 | 58 | 49 | 6 | 3 | 0 |
| `Sig/Invariants.lean` | 104 | 13 | 4 | 2 | 6 | 1 |
| `Sig/Standard.lean` | 43 | 1 | 1 | 0 | 0 | 0 |
| `Sig/Adequacy.lean` | 66 | 6 | 3 | 1 | 2 | 0 |
| `Sig/Claims.lean` | 352 | 26 | 21 | 2 | 2 | 1 |
| `Sig/Triple.lean` | 267 | 22 | 7 | 3 | 0 | 5 |
| `Sig/Notation.lean` | 376 | 31 | 5 | 5 | 0 | 9 |
| `Sig/Printing.lean` | 655 | 64 | 0 | 19 | 0 | 0 |
| `Lib/` (19 files) | 2,964 | 207 | 196 | 0 | 0 | 11 |

(Rows do not add up where a declaration is a syntax, an elaborator or a delaborator: the census
does not see such uses, and those rows carry no reach class. Of the 36 of `TacticLemmas.lean` under
"nothing", 25 are the `subst_*` lemmas of the simp set and 10 its simprocs, which are used through
their attribute; the last is `tac_twp_allocN`, see H13. The `tac_*` lemmas are counted through the
proofs that the tactics build: `tac_gwp_pure` is in 163 proofs, `tac_gwp_value` in 109.)

## 5.1 What is strong

- **The interface.** One structure `Sig` holds what a user chooses — resources, ghost state, nodes,
  claims, the rank — and `heapSig` gives it with five defaulted arguments. Every notion is then a
  word of `S`: `S.iProp`, `S.inv`, `S.known`, `S.wp`, with the pattern `X` / `XAt G` (at the
  knowledge of the signature, at a knowledge `G`) kept throughout. The owner's rule "one world for
  users, `PROP` never named, ranks the ordinals" is met.
- **The laws** are proved once, for any pre-fixed point of the step functional, and instantiated.
- **Reuse of Iris-Lean.** The whole proof mode, `iinv`, the search for evaluation contexts, the
  `PureExec` instances and the grammar of `WP`, of triples and of updates are Iris-Lean's own; only
  about 5 % of the 3,736 lines of metaprogramming is upstream text, and it is marked as such.
- **The tactics refuse precisely**, and most refusals are pinned by tests; `wp_apply` postpones
  side conditions and instances until the rule has fixed the mask and the knowledge, which is what
  makes the libraries' proofs short.
- **The docstring tables** of `Sig/Notation.lean` and `Sig/Printing.lean` are specifications of the
  notation and the printing, and they are true.
- **Adequacy at a signature** (`Sig.triple_adequacy`, `Sig.total_triple_adequacy`) is what a case
  study ends with: one line.

## 5.2 Findings: the instance and the interface

### H1 (major). The interface is HeapLang's, though little of it is about HeapLang

`Sig` and its 1,400 lines of words, rules, triples and adequacy, with 1,000 lines of notation and
printing, are in `HeapLang/Sig/`. They depend on HeapLang at three places: `BaseOf := HeapBase`,
`stdAsks := callsOnly Exp Val ⊕ₛ …`, and `stdValidities … [HeapLangIn B]`. Everything else — the
one world, the words, the claims and their rules, the triple notation, the hole `sig%` — is about
any language. As it stands, a second language gets none of it: the user's interface, which the
owner singles out as a requirement, exists for one language.

The same holds for the tactics: `parseWp?` (`Tactics.lean` l. 111) accepts only the state
interpretation `heapLangProgramG`, for every tactic. The heap tactics need it; `wp_pure`,
`wp_pures`, `wp_bind`, `wp_value`, `wp_rec`, `wp_apply`, `wp_finish` do not, and the proofs of their
lemmas use no law of the heap. Iris-Lean makes this distinction (its pure tactics take any
instance).

Parameterize `Sig` by a language package (expressions, values, state, the base resource with its
`ProgramG` and `ProgramRank`), state the generic tactic lemmas for any `ProgramG`, and keep in
`HeapLang/` the instance and the heap tactics.

### H2 (medium). Every law is stated three times

`Laws.lean` and `Total.lean` hold 17 statements `wpPre_fold_X` (any pre-fixed point; these carry the
proofs), 17 `gwp_X` and 16 `twp_X` that instantiate them, and 7 + 7 `_vec` forms: 64 statements
for 17 facts. The factoring is right; the statements can be generated (a macro or an attribute on
the `wpPre_fold_X` lemma), or stated once over a class "a weakest precondition that is a pre-fixed
point" with `gwp` and `twp` as instances. The tactic lemmas repeat the pattern (`tac_gwp_X` /
`tac_twp_X`, nine pairs), and so does every tactic body (H13).

### H3 (minor). `array`

`NoStepIndex.array` clashes with `Iris.HeapLang.array` wherever both namespaces are open — which is
every file of the package: `Array.lean` itself must write `unfold NoStepIndex.array`. Rename
(`pointsToArray`, as the notation `↦∗` suggests). Three statements of the file are unused.

### H4 (minor). Names

- `Sig` is a user's whole setting; `Signature` (`Model/Formula/`) is a list of fragments. The
  variable `S` is a `Signature` in `Model/Formula/` and a `Sig` here; `A` is the signature of asks
  there, a family of claims in `ProgramLogic/Knowledge/`, an algebra elsewhere.
- The type of propositions has four spellings: `Iris.IProp`, `NoStepIndex.IProp` (any type of
  ranks), `NoStepIndex.iProp` (the ordinals; differs by case only), `Sig.iProp` (check C5).
- `tripleClaim` exists at three layers under one name: `Formula.tripleClaim`, `Code.tripleClaim`,
  `Sig.tripleClaim`.
- `known_intro_pure_step` against `known_of_twp`: `intro` and `of` for the same role.

### H5 (medium). Nine restatements in `Sig/Triple.lean`

`gwp_of_wp`, `wp_wand`, `wp_mono`, `wp_fupd`, `fupd_wp`, `twp_wand`, `twp_mono`, `twp_fupd`,
`fupd_twp` restate rules of the program logic in one line each under Iris-Lean's names, in
`namespace Sig`. Five have no user. `Sig.twp_wand` is curried where `NoStepIndex.twp_wand` takes a
separating conjunction (check C4): inside `namespace Sig` one short name has two statements. Either
the interface's forms are the only ones a user sees — then name them apart from the model's — or
the model's rules are stated in the shape Iris-Lean's users expect and the restatements go.

### H6 (medium). Nine rules for knowing a claim, one of them needed

`Sig/Claims.lean` states `known_{intro, cofix, cofix_map}_pure_step` in three shapes each (the claim
a call; a triple with the premise as a triple; a triple with the premise as a wand). All nine are
instances of `known_cofix_map_pure_step_triple_wand`. Used by libraries and case studies:
`known_intro_pure_step` (7), `known_cofix_pure_step` (4), `known_cofix_map_pure_step` (3),
`known_intro_pure_step_triple` (2), `known_intro_pure_step_triple_wand` (2);
`known_cofix_pure_step_triple` has no user, `known_cofix_map_pure_step_triple` one test, and the
two `cofix…_triple_wand` forms are used only to derive the others. This is P2 (chapter 3) at the
interface. The three axes are independent — one claim or a family (the family at `Unit`), a call
or a triple (the triple at `True`), the premise as a wand or as a triple (`wand_of_triple`) — so
the general rule and three one-line conversions say the same as the nine; or one tactic
(`wp_known … [cofix]`) chooses the form from the goal.

### H7 (minor). General statements in `HeapLang/`, and theorems beside metaprograms

- `Sig.asEmpValid_emp_entails` is a fact about the proof mode stated at `S.iProp` with a priority;
  `entails_wand_sep_of_split` (`TacticLemmas.lean` l. 166) holds in any affine BI. Both belong
  upstream or in `Prelude/`.
- `Sig.codeLevel?` (`Sig/Notation.lean` l. 93) is `Formula.Code.levelOf?` again;
  `elabPropCode`, `elabCoeCode` (`↑P` at an expected code) and `delabUniv` mention no signature and
  belong to `ProofMode/`.
- `gwp_fork_guarded` (`TacticLemmas.lean` l. 320) is a law — the case `ctx := id` of
  `gwp_fork_ctx` — in the file of tactic lemmas; `pure_step_app2` serves one test.
- `Sig/Triple.lean` holds, after its three theorems, the tactic `wp_start` and 130 lines of
  delaborators; `Sig/Notation.lean` and `Sig/Printing.lean` exist for those.

### H17 (minor). Smaller points of the instance

- `HeapBase` has a high-priority `UCMRA` instance for performance, and `BaseOf`, `nodesOf`,
  `asksOf`, `GFOf` are definitions with instances "found in one step" for the same reason. Both are
  documented at the place. They are workarounds for the cost of instance search through the
  signature and should be measured again when the structure of `Sig` changes.
- `export Iris.HeapLang (BinOp.plus …)` (`Basic.lean` l. 70) is there because Iris-Lean's
  delaborators match short names. Fix it in the fork.
- `Sig` requires `rank ≥ ω` (`omega_le`); the docstring says so, the reason (the natural-number
  ranks of the standard nodes) should be said with it.
- `Sig.inv_acc` and `Sig.inv_alloc_open` have no user in libraries or case studies (invariants are
  opened by `iinv`); `savedProp…`, `storable`, `storedUpdate_intro/elim`, `storedUpdateClaim` are
  used by tests only (T8).
- `Sig/Adequacy.lean`: three of six forms (`…_pointsTo`) are used by tests only.

## 5.3 Findings: tactics, notation, printing

### H9 (major, defect). A step at an equality test off the integers leaves an unevaluated term

`pureExec_binop` (`TacticLemmas.lean` l. 184) is an instance of Iris-Lean's `PureExec` for any
binary operation, with result `(BinOp.eval op v₁ v₂).getD v₁`, at priority `high`. Its docstring
gives the reason for overriding the generic instance `instPureExecBinOp`. But `high` is also above
`instPureExecEqOp` (`default + 10`), Iris-Lean's instance for `=`, whose result is the literal
`#(v₁ == v₂)`. The simp set evaluates the `getD` form at two integers and at a location and an
integer only. Checked with Lean (check C6):

```
wp_pures  at  if #true = #true then #1 else #2
leaves        if v(&((BinOp.eq.eval #true #true).getD #true)) then #1 else #2
```

and the next `wp_if` is refused; the same at `#l = #l` and at `#() = #()`. At a value that is a
variable (`&v = #()`) `wp_pures` succeeds and changes nothing, and `wp_op` asks
`(BinOp.eq.eval v #()).isSome`, where Iris-Lean asks `v.compareSafe #()`, and leaves the same
unevaluated result. No program of the libraries, case studies or tests compares anything but
integer literals, so the gate does not see it. Any user who compares two booleans, two locations
(pointer equality, the usual test in a linked structure) or a value with unit is stopped. Lower the
priority below `instPureExecEqOp`, or add the evaluation lemmas for booleans, locations and
`compareSafe` literals; and add the tests.

### H10 (medium). Every step that meets an integer test runs `omega` on the whole context

`wpDecideOmega` (`TacticLemmas.lean` l. 143) is a simproc of the simp set that `wp_pure`,
`wp_pures`, `wp_finish`, `wp_apply` and through them every heap tactic run on the program. At a
test `decide p` of integers that is not of literals it calls `omega` on `p`, then on `¬ p`, with
all local hypotheses. So what a step leaves depends on every arithmetic hypothesis in scope; at a
loop test, where neither is provable, both calls fail and are repeated by each later step; each
success adds an auxiliary theorem to the environment. One test pins the feature. The usage guide
lists `omega` for `wp_alloc` only, and puts `wp_pures` under "same name and use" as Iris-Lean's. A
reader of Iris-Lean does not expect arithmetic reasoning in `wp_pures`. Document it in the guide
and in the docstrings of the step tactics; better, make it a step the user asks for.

### H11 (medium, defects). Printing

- **Nested wands are printed twice at each level.** In the scope `Sig`, `delabWandFupdAt`
  (`Sig/Printing.lean` l. 236) is tried at every wand, prints both sides, and fails unless the right
  side is an update at a knowledge; Lean then prints both sides again. Checked with Lean (check C8): a
  goal `P -∗ … -∗ Q` with ten wands prints; with eleven it prints `P -∗ ⋯ -∗ ⋯`; with twelve or
  more, `⋯ -∗ ⋯` — the whole goal elided — while the same goal prints in full when the scope is
  closed. The atoms of the check are single letters; with real propositions the limit is reached
  earlier. Iris-Lean prints the same form by a rule on the *printed* arguments, which costs nothing
  when it does not match; do the same.
- **A panic.** `delabTheoryKnown` (l. 543) reads argument 10 before it tests the number of
  arguments. Printing the bare constant `Formula.Theory.known` in the scope writes
  `PANIC at Lean.Expr.getRevArg!` to stderr (check C9). The output is right. Test the arity first, as
  every other delaborator of the file does.
- **`pp.explicit` is not honoured.** The delaborators of `Sig/Printing.lean` guard `pp.notation`
  only (33 times); those of `code(…)` guard `pp.explicit` too. With `pp.explicit true` a goal shows
  every instance except what `WP e {{ Φ }}` hides — the bound, the decoder, the knowledge — which
  is what a user who sets the option wants to see (check C12). Use one guard for both files.

### H12 (minor). The signatures of the model are written as numbers

`Sig/Printing.lean` has 66 tests of arity and 224 written argument positions; `Sig/Triple.lean`,
`ProofMode/CodeNotation.lean` (X9) and `Tactics.lean` (ll. 839–841: `pointsTo` at arity 12,
arguments 9 and 10) have more. None is checked by the compiler. When a definition of the model
gains an implicit argument, everything compiles, a printer is silently switched off or every heap
tactic reports "cannot find a points-to", and the repair is by hand in four files. The net is
`Tests/Interface/Printing.lean`, 1,407 lines of pinned output. The package has both remedies in
use: Qq patterns (most of `Tactics.lean`, `Cofix.lean`) and reading the positions from the
constant's type (`delabHeapSig`). No bare `getArg! n` on a constant of the model outside one small
module of helpers.

### H13 (minor). The tactics

- Every tactic is written twice in one body (a `gwp` arm and a `twp` arm: 18 matches on the kind),
  and the five atomic steps (`wp_store`, `wp_xchg`, `wp_faa`, `wp_free`, the success branch of
  `wp_cmpxchg`) have the same body with another redex, law and result. The lemma is generic
  (`tac_gwp_atomic` takes the law); the metaprogram is not.
- `assertRule` (ll. 600–627) extends a copy of Iris-Lean's private `iHaveCore` and edits the
  elaborator's list of pending metavariables. The behaviour is sound and tested; it is the most
  delicate metaprogram of the package and rests on internals. Give `iHave` this option in the fork.
- The refusal of `wp_apply` shows the error of its last fallback, at a goal the user did not write;
  keep the first.
- `wp_fork` is `first | wp_apply gwp_fork_guarded | wp_apply twp_fork`: at a `gwp` goal the user
  reads the refusal of the `twp` rule.
- Refusals that no test pins, among them the two commonest ("is not a weakest precondition of
  HeapLang", "no <operation> in <e>"); `wp_start`'s only refusal.
- Arms that no proof of the package runs, by the census: `tac_twp_allocN` (`wp_alloc` at a count
  under the total weakest precondition) is in no proof, not even a test's; `tac_twp_cmpXchg`
  and `tac_gwp_of_pwp` are in one test each, `tac_gwp_of_pwp_bot` in two.

### H14 (minor). The notation

- **The implicit arguments of a triple cannot be named.** The triple notation writes `G`, `r`, `g`
  in a quotation, so they are hygienic: `#check` shows `{G : S.Know} {r g : …}`, and
  `spec (G := G₀)` is refused with "Invalid argument name `G`" (check C7). Generate the names on purpose,
  or say in the docstring that they are found by unification only.
- **`inv` is a keyword** where the scope is open: `fun (inv : Nat) => inv` no longer parses (check C10).
  Say it where the form is introduced.
- **The claim forms are term syntaxes** that exist to be consumed by `known(…)`. Two of them have a
  macro that refuses them elsewhere with a good message; the third, `WP e [{ v, q }] at n`, gives
  "elaboration function for `NoStepIndex.Sig.termWP___At_` has not been implemented" (check C11). A
  syntax category for what `known(…)` takes removes the three term syntaxes and the refusals, and
  makes a user's own claim form one `syntax` and one rule.

### H8 (minor). Upstream text, and upstream's extension points

About 200 lines in five files are Iris-Lean's text, each time because the original is private or
sits in a module that loads the step-indexed weakest precondition: 26 `subst_*` lemmas and two
simprocs (`TacticLemmas.lean` ll. 39–94), `simpExp`, `findAnyPureExec`, `wp_pure`/`wp_pures`,
`recStep` and fifteen macros (`Tactics.lean`), `tripleBinders` (`Sig/Notation.lean` l. 212), and the
copies of X8. They are marked. One change set in the fork (move the simp lemmas of
`Iris/HeapLang/ProofMode.lean` to `Tactic.lean`; make three functions public) removes most of them.

The package also adds to Iris-Lean's simp set `wp_expr_simp` and to its class `PureExec`, globally,
and uses its tactic names. A file that imports the package together with Iris-Lean's HeapLang proof
mode has Iris-Lean's `wp_pure` changed and two tactics under each name. That combination is not
meant to work; nothing says so, and no rule of the layering check excludes
`Iris.HeapLang.ProofMode` or `Iris.ProgramLogic.WeakestPre` from the package's imports. For a
package whose title is "without step-index", that rule is one line and worth having.

### H15 (minor). The usage guide's table of tactics

`docs/no-step-index-usage.md` §11 lists under "Same name and use": `wp_pure`, `wp_pures`, `wp_if`
(which decide integer tests by `omega`, H10); `wp_binop`, `wp_op` (whose side condition and result
differ, H9); `wp_expr_simp` (which fails with "no progress" where Iris-Lean's does not);
`wp_smart_apply` (which shares the implementation of `wp_apply`, listed under "Differs"). Move the
four groups to "Differs".

### H16 (question for the owner). One notion, four spellings in a goal

The words of `Sig`, of `Formula.Level` and of `Formula.Theory` are layered abbreviations over the
model's constants. The tactics rebuild a goal at `gwp`/`twp` after the first step; the printing
therefore recognizes the model's constant at the parameters of a signature, the level's word, the
theory's word and the word of `S`. This works and is pinned, and it is the reason for the 655
lines of `Printing.lean` and for the numbers of H12. The alternative is one normal form of goals
(the model's constant at `S.bound`, `S.level.dec G`, `S.callsAt G`), printed by one delaborator
per constant, with the words of `S` as input notation only. I have not measured its cost on the
statements of the rules; I record it as the design question behind H11 and H12.

## 5.4 Findings: the libraries (`Lib/`)

Nineteen files, 2,964 lines. Sixteen are ports of Iris-Lean's libraries of the same name (2,451
lines for upstream's 2,705; upstream's two coin libraries need prophecy and are not ported, P8);
`TaskQueue`, `LockedQueue` and `Mailbox` are new. The reader compared each file with its original
statement by statement.

| Library | Lines | Used by another library | Used by a case study | Otherwise |
|---|---:|---|---|---|
| `Lock` (interface) | 87 | `SpinLock`, `TicketLock`, `LockedQueue` | six files | |
| `SpinLock`, `TicketLock` | 177, 261 | | five and four files | |
| `RwLock` (interface), `RwSpinLock` | 98, 385 | | `RwLockClient` | |
| `Spawn` | 118 | `Par` | `SentHandles` | |
| `Par` | 87 | | `ParClient`, `ArrayClient`, `RwLockClient` | |
| `Counter` | 261 | | `CounterClient`, `ParClient` | `read_contrib_spec` unused |
| `Array` | 259 | | `ArrayClient` | `arrayInit_spec_fmap` unused |
| `LandinsKnot` | 168 | | `LandinsKnot`, `StoredTask` | `wp_landinsKnot` unused |
| `TaskQueue` (interface), `LockedQueue`, `Mailbox` | 134, 200, 179 | | `TaskQueue/`, `SentHandles`, `RecursiveMailbox` | |
| `Quicksort` | 308 | | | closed in the file itself (`sortAndCheck_adequate`) |
| `Arith`, `Assert`, `Diverge`, `NondetBool`, `Unwrap` | 242 | | | no user, not even a test |

**What is strong.** The files have one layout (docstring with the counterpart and the main
statements; programs; codes; handle; specifications; instance) and one way of saying "the
protected resource": `(R : S.Code) {P} [R.Means P]`, the handle a function of the code, the
meaning `P G` in the triple. It composes through three layers (`SpinLock`, `LockedQueue`, the
clients of `TaskQueue`) without one lemma about meanings. No mask, fraction or shape of a
postcondition is less general than upstream's, and no proof mentions a rank or the lattice of
knowledge. The proofs are upstream's arguments, 9 % shorter, with `wp_cofix` where upstream has
Löb induction. A specification names `G` exactly when its pre- or postcondition mentions a
meaning, a claim or a weakest precondition; otherwise it holds at every knowledge. An Iris user
can read every statement of the lock family, the counters, `spawn`/`join`, the containers and
quicksort.

The libraries are weaker than their originals in three ways that the files do not state (H18,
H19, H20). Each is checked in Lean, and each has a restatement that the present proof text proves.

### H18 (major). A rule that takes a computation of the user takes it at no hypothesis of coinduction

`spawn_spec` (`Spawn.lean` ll. 61–64), `par_spec` and `wp_par` (`Par.lean` ll. 51–56, 70–75),
`wp_assert` (`Assert.lean` ll. 26–28) and the three rules of `arrayInit` (`Array.lean` ll. 148,
191, 237) take the computation that the user supplies as `WP e @ G ; E {{ … }}`, which is
`S.gwpAt G noHyp noHyp` (`Sig/Basic.lean` l. 320). The hypothesis that `wp_cofix as IH` gives is
the goal at the guarded hypotheses, `WP[g', g']`. The only bridge, `Sig.gwp_of_wp`, goes from no
hypothesis to any. So inside a loop `IH` proves none of these premises.

Check C13: a Fibonacci function whose two recursive calls are under `‖`. With the present rule the
premise is `WP hl(v(&pfib) #(n - 1)) @ G ; ⊤ {{ … }}` and `iapply IH` answers "cannot apply
`WP[g', g'] …` to `WP …`". In Iris the Löb hypothesis is an ordinary persistent proposition once
a step has removed its later, and `wp_par` under `iLöb` works. What is lost here is recursion
*through* these rules: parallel divide and conquer, a recursive call in a spawned thread, a
recursive call in the function given to `arrayInit`. The guide's sentence "The hypothesis `IH` is
the goal, usable after a step of the program, as Löb's `▷` goal is" holds for sequential
recursion (all of `Quicksort.lean`) and not for these.

The loss is not forced. The package's own law of `fork` gives the forked thread the guarded
hypotheses (`gwp_fork_guarded`, `TacticLemmas.lean` l. 320), a goal after a pure step is at
`g g`, and `Sig.wp_wand` holds at any `r g`. The proof of `par_spec` starts by throwing the
hypotheses of its goal away (`iapply Sig.gwp_of_wp`, `Par.lean` l. 59). Check C13 proves, with
the proof texts of the library minus that line:

```lean
theorem spawn_spec' … : ⊢ WP[g, g] hl(&f #()) @ G ; ⊤ {{ v, P v G }} -∗
    (∀ l : Loc, joinHandle N l Ψ -∗ Φ hl_val(#l)) -∗ WP[r, g] hl(&spawn &f) @ G ; ⊤ {{ Φ }}
theorem wp_par' … : ⊢ WP[g, g] hl(&e₁) @ G ; ⊤ {{ v, P₁ v G }} -∗
    WP[g, g] hl(&e₂) @ G ; ⊤ {{ v, Ψ₂ v }} -∗ (∀ v₁ v₂, P₁ v₁ G ∗ Ψ₂ v₂ -∗ Φ hl_val((&v₁, &v₂))) -∗
    WP[r, g] hl(&par v(λ _, &e₁) v(λ _, &e₂)) @ G ; ⊤ {{ Φ }}
```

and likewise `par_spec'`, `wp_assert'` (at `WP[r, g]` on both sides) and `arrayInitLoop_spec'`;
with `wp_par'` the parallel Fibonacci is proved by `wp_cofix`.

This is more than four statements to correct. It is a rule of the logic that the package does not
state: **a specification that takes a computation takes it at the guarded hypotheses**, and a
triple cannot say so. A triple written as a premise is at no hypothesis, and the `r g` of a
triple that is a theorem cannot be named (H14, check C7). The case studies meet the same wall
from the other side (E5, item c), and `LandinsKnot.lean` works around it with claims (H20).
**Recommendation:** restate the rules as above and keep the present forms as corollaries by
`Sig.gwp_of_wp`; give the type of coinduction hypotheses a word at the interface (`Par.lean`
ll. 52, 71 write `Conf S.Base S.GF Exp Val → S.iProp`, names of `ProgramLogic/`); add a section
to the guide, "specifications of higher-order functions", with the parallel recursion as its
example; and decide whether the triple notation should have a form at the hypotheses of the goal.

### H19 (major). The lock's delayed initialization fixes the resource before the call

Upstream: `{{ True }} newlock #() {{ v γ, RET v; ∀ R E, R ={E}=∗ isLock N γ v R }}`. Here
(`Lock.lean` ll. 52–54, `SpinLock.lean` ll. 80–82, `TicketLock.lean` ll. 121–123) `R` is an
argument of the theorem and the postcondition is `∀ E, P G ={E}=∗[G] isLock γ lk R`. The one
purpose of the lemma, to choose the protected resource after the lock exists (for instance a
resource that mentions the lock), is lost, and no file says so. Both implementations introduce the
resource after the program has run. Check C14 proves upstream's form for the spin lock,
`∀ (R : S.Code) (E : NSet Name), R.pred G ={E}=∗[G] isLock γ lk R`, by the text of the library
plus one introduction, and derives the present statement from it.

With it: Iris-Lean's `isLock_iff` and `isRwLock_iff` (change the protected resource for an
equivalent one) have no counterpart, which the guide's table says for `Lock.lean`. Their
replacement, `acquire_spec_wand` and `release_spec_wand`, is in a test
(`Tests/Interface/Lock.lean` ll. 23, 33). **Recommendation:** the quantified form in the class and
in both instances; the two derived rules in `Lock.lean` with the sentence that explains them.

### H20 (major). Landin's knot does not need the claims

`LandinsKnot.lean` (168 lines for upstream's 69) proves three statements with claims stored in the
invariant of the cell. They restrict the pre- and postcondition to meanings of codes, ask
`[S.Generated G]`, and give the total form at `S.known` only. The docstring's reason (ll. 11–13:
"an invariant stores claims and no weakest precondition") is not the operative one. Check C15
proves, with no claim, no code and no invariant, for arbitrary propositions at any knowledge:

- the total knot, by making the cell persistent (`pointsTo_persist`) and one induction on the
  measure in Lean, in 20 lines. This is the guide's own recipe for total triples;
- the partial knot, by one `wp_cofix`, when the functional is given the tied function at the
  guarded hypotheses (the premise of H18).

What the claims buy is one thing: the functional may *store* the function it is given. That is a
real strength over upstream and worth one statement, said as such. **Recommendation:** the two
plain statements as the port of upstream's; the claim-based one as the stronger form, proved once
(the same fifteen lines occur three times, ll. 63–77, 101–115, 149–163; export the unapplied
statement "the tied function is known" and derive the applied forms); remove `wp_landinsKnot`,
which has no user and whose precondition no example shows how to obtain.

### H21 (medium). Two interface classes are below their natural shape

- `RwLock.isRwLock` takes the meaning and an instance: `isRwLock γ lk Φ {P} [∀ q, (Φ q).Means (P q)]`
  (`RwLock.lean` ll. 46–47, `RwSpinLock.lean` ll. 81–83). Every other handle is a function of its
  codes. The instance is unused in the body, which is why the lint has an exception for it
  (`scripts/LintAll.lean` l. 37), and the handle is a different term at each instance found. State
  the fractional condition at `(Φ q).pred` inside the handle and keep `Means` in the
  specifications. The related cost in the client: a statement *about* a meaning writes the body
  of its code twice (`Examples/RwLockClient.lean` ll. 31–35).
- `TaskQueue` is the task instance of a specification that both implementations already prove at
  any family of codes (`LockedQueue.push_spec`/`pop_spec`, `Mailbox.send_spec`/`take_spec`). The
  class asks for it at `taskCode` only, so `LockedQueue.lean` ll. 153–180 and `Mailbox.lean`
  ll. 133–160 are the same 28 lines up to five names. A class for the container, with the
  specialization to tasks proved once, removes four theorems and lets `Examples/SentHandles.lean`
  be written against an interface. `take_spec` is the specialized statement in one file and the
  general one in the other. The specification is of safety only (`Mailbox` drops a waiting
  message, and says so).
- `Mailbox`'s specifications are stated for one code. `Examples/RecursiveMailbox.lean` needs the
  same programs at another code with the same meaning and proves the three specifications again
  (E2). A statement at any code `c` with `[c.Means fun G => …]` would serve both (proposed by the
  reader; not checked).

### H22 (minor). What a port leaves out is not said in the file

The README says each file is "a port of Iris-Lean's file of the same name", and the guide's
recipe asks the docstring for "what differs". The docstrings name the counterpart and usually one
difference. Not said in the files: H18, H19, H20; `isLock_iff`, `isRwLock_iff` and the
non-expansiveness lemmas (`spawnInv_ne`, `joinHandle_ne`, `isLock_contractive`, …), which have no
meaning here; `Stuckness`; the renamings (`wp_array_*` to `*_spec`, `sortAndCheckAdequate`,
the namespace `LandinKnot`, `RwLock` a `structure` upstream and a `class` here). One line per
file, "Not carried over: …", settles it.

Five small ports, 242 lines, have no user, not even a test: `Arith`, `Assert`, `Diverge`,
`NondetBool`, `Unwrap` (`Unwrap` imports `Assert` and uses nothing of it). They belong in a port;
each should be applied once in a test, so that the gate exercises the statement as a client
would. Ten statements have no user (the table above and `declarations/heaplang.md`).
`Quicksort.lean` ll. 278–301 is a closed case study inside a library; it is the only main theorem
of the README that lives in `HeapLang/Lib/`.

### H23 (minor). Repeated proof text, and two habits

- Three acquire loops with one proof (`SpinLock.lean` ll. 125–137, `RwSpinLock.lean` ll. 229–245
  and 320–334), spelled `wp_pure` in the first and `wp_if_false`/`wp_if_true` in the others.
- Ten lines `simp only [… ↓reduceIte]`, the residue of postconditions `if b then … else True`;
  postconditions by cases would remove them (upstream has seventeen).
- An invariant is closed by the closing hypothesis (`imod Hclose`, 21 uses in four files) and by
  the framing introduction (`iintro !> {$…}`, 8 uses in four others). Both are needed; the first
  is also used where the second would do (`Counter.lean` ll. 64–68, `TicketLock.lean` ll. 182–185).
  A showcase should show one habit.
- `locked` is an `abbrev` in `SpinLock.lean` (l. 46) and a `def` in `TicketLock.lean` (l. 87); the
  counters' handles are `@[reducible] def`s with no `…_hasCode` instance (`Counter.lean` ll. 121,
  192).
- Three private lemmas about `Loc` and `[∗list]` are copies of upstream's private lemmas
  (`Array.lean` ll. 59, 64, 218): general, and in the wrong file.

### H24 (minor). Names, notation and documents around the directory

- `Par.lean` l. 42 declares `‖` unscoped, character for character upstream's production, with a
  macro to another `par`. It is the only notation of the directory and the only one of the
  interface that is not `scoped`. A file that imports both libraries gets two parses.
- Triples named `wp_…` among `…_spec`: `wp_makeList`, `wp_checkSorted`, `wp_landinsKnot`. The
  rules that are not triples are consistently `wp_…` (`wp_assert`, `wp_diverge`, `wp_par`): a good
  convention, worth a line in `docs/naming.md`. `arrayInit_spec_fmap` says `map`;
  `own_auth_singleton_2` keeps a Rocq suffix.
- Binders for a code and its meaning: `R`/`P` (locks), `Φ`/`P` (containers), `Ψ`/`P` (spawn),
  `Ψ₁`/`P₁` beside a proposition `Ψ₂` (par), `p q`/`P Q` (the knot). `wp_par` takes a code on one
  side and a proposition on the other, and all three clients write the first postcondition twice
  (E5, item b).
- The libraries with an algebra of their own import `Model/Ghost/Named` and write
  `[Component (GenMap …) S.Base]`, `ownBaseNamed`, `ownNamed_update` (`TicketLock.lean`,
  `RwSpinLock.lean`). The guide presents these as the user's vocabulary, so "written against
  `HeapLang/Sig/`" is true of the logic of the statements and not of their ghost state (T9).
  `Counter`, `Spawn` and `SpinLock` go through `Lib/MonoNat` and `Lib/Token`, the better pattern.
- The guide's table of libraries has a "Lines" column that is out of date on all 16 rows
  (`Arith.lean` 86 for 77, `Counter.lean` 311 for 261, `RwSpinLock.lean` 484 for 385, …), and so
  are the three counts below the table (152, 223, 193 for 134, 200, 179). The column of Iris-Lean
  is right on every row. Generate the column or drop it.
- Six files open a `noncomputable section` for values and theorems only; three have no "Main
  statements" header.

