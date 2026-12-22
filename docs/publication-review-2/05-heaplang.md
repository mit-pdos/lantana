# 5. `HeapLang/`

35 files, 7,863 lines: the instance at HeapLang (`Basic`, `Array`, `Laws`, `Total`, `Adequacy`, and
the umbrella `HeapLang.lean`), its
tactics (`TacticLemmas`, `Tactics`), the user's interface `Sig/` (8 files, 2,202 lines) and the
verified libraries `Lib/` (19 files, 2,964 lines). I read the instance and the six theorem files of
`Sig/` line by line myself. `TacticLemmas.lean`, `Tactics.lean`, `Sig/Notation.lean` and
`Sig/Printing.lean` (2,724 lines of metaprogramming) and `Lib/` were read line by line by two
delegated readers; I checked their findings at the cited lines, and every prediction about
behaviour that carries a finding was run in Lean (`checks/Check3.lean`, checks C6–C12). The verdict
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
proofs that the tactics build: `tac_gwp_pure` is in 155 proofs, `tac_gwp_value` in 103.)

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
integer only. Checked with Lean (C6):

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
  side is an update at a knowledge; Lean then prints both sides again. Checked with Lean (C8): a
  goal `P -∗ … -∗ Q` with ten wands prints; with eleven it prints `P -∗ ⋯ -∗ ⋯`; with twelve or
  more, `⋯ -∗ ⋯` — the whole goal elided — while the same goal prints in full when the scope is
  closed. The atoms of the check are single letters; with real propositions the limit is reached
  earlier. Iris-Lean prints the same form by a rule on the *printed* arguments, which costs nothing
  when it does not match; do the same.
- **A panic.** `delabTheoryKnown` (l. 543) reads argument 10 before it tests the number of
  arguments. Printing the bare constant `Formula.Theory.known` in the scope writes
  `PANIC at Lean.Expr.getRevArg!` to stderr (C9). The output is right. Test the arity first, as
  every other delaborator of the file does.
- **`pp.explicit` is not honoured.** The delaborators of `Sig/Printing.lean` guard `pp.notation`
  only (33 times); those of `code(…)` guard `pp.explicit` too. With `pp.explicit true` a goal shows
  every instance except what `WP e {{ Φ }}` hides — the bound, the decoder, the knowledge — which
  is what a user who sets the option wants to see (C12). Use one guard for both files.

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
  under the total weakest precondition) is in no proof, not even a test's; `tac_twp_cmpXchg`,
  `tac_gwp_of_pwp` and `tac_gwp_of_pwp_bot` are in one test each.

### H14 (minor). The notation

- **The implicit arguments of a triple cannot be named.** The triple notation writes `G`, `r`, `g`
  in a quotation, so they are hygienic: `#check` shows `{G : S.Know} {r g : …}`, and
  `spec (G := G₀)` is refused with "Invalid argument name `G`" (C7). Generate the names on purpose,
  or say in the docstring that they are found by unification only.
- **`inv` is a keyword** where the scope is open: `fun (inv : Nat) => inv` no longer parses (C10).
  Say it where the form is introduced.
- **The claim forms are term syntaxes** that exist to be consumed by `known(…)`. Two of them have a
  macro that refuses them elsewhere with a good message; the third, `WP e [{ v, q }] at n`, gives
  "elaboration function for `NoStepIndex.Sig.termWP___At_` has not been implemented" (C11). A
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
