# 4. `Extensions/`, `Lib/`, `ProofMode/`, `Prelude/`

22 files, 3,513 lines, 372 declarations. I read `Extensions/`, `Lib/` and `Prelude/` line by line
myself; `ProofMode/` was read line by line by a delegated reader, whose findings I checked at the
cited lines and, where they predict behaviour, with Lean (`checks/Check3.lean`). The verdict on
each declaration is in
[`declarations/extensions-lib-proofmode.md`](declarations/extensions-lib-proofmode.md) (the rows of
`Prelude/Iris.lean` are in [`declarations/model.md`](declarations/model.md)).

| File | Lines | Decl. | Case studies and libraries | Interface only | `Lib/`, `Extensions/` only | Tests only | Nothing |
|---|---:|---:|---:|---:|---:|---:|---:|
| `Extensions/Model/Knowledge/Monotone.lean` | 41 | 5 | 0 | 0 | 2 | 0 | 3 |
| `Extensions/Model/Knowledge/Robust.lean` | 120 | 24 | 0 | 0 | 20 | 0 | 4 |
| `Extensions/Model/Knowledge/Strata.lean` | 65 | 6 | 0 | 0 | 4 | 1 | 1 |
| `Extensions/Model/Knowledge/Polarity.lean` | 185 | 22 | 0 | 0 | 9 | 5 | 8 |
| `Extensions/Model/Tower/Floor.lean` | 51 | 8 | 0 | 0 | 6 | 0 | 2 |
| `Extensions/Model/Formula/Above.lean` | 115 | 11 | 0 | 0 | 8 | 3 | 0 |
| `Extensions/Model/Formula/Replacement.lean` | 148 | 13 | 0 | 0 | 10 | 2 | 1 |
| `Extensions/ProgramLogic/Formula/Import.lean` | 120 | 10 | 0 | 0 | 6 | 3 | 1 |
| `Extensions/ProgramLogic/Formula/Replacement.lean` | 108 | 14 | 0 | 0 | 5 | 4 | 5 |
| `Extensions/ProgramLogic/Knowledge/Replacement.lean` | 83 | 10 | 0 | 0 | 4 | 2 | 4 |
| `Extensions/ProgramLogic/WeakestPre/Link.lean` | 260 | 14 | 0 | 0 | 9 | 2 | 3 |
| `Lib/Heap/Heap.lean` | 357 | 40 | 27 | 1 | 4 | 0 | 7 |
| `Lib/Token.lean` | 61 | 8 | 6 | 0 | 1 | 1 | 0 |
| `Lib/MonoNat.lean` | 150 | 26 | 10 | 0 | 3 | 1 | 8 |
| `Lib/GhostVar.lean` | 147 | 24 | **0** | 0 | 10 | 3 | 9 |
| `Lib/GhostMap.lean` | 350 | 53 | **0** | 0 | 22 | 6 | 21 |
| `ProofMode/Namespaces.lean` | 119 | 11 | 3 | 1 | 0 | 3 | 3 |
| `ProofMode/Invariants.lean` | 77 | 3 | 0 | 0 | 0 | 2 | 1 |
| `ProofMode/Codes.lean` | 50 | 2 | 1 | 0 | 0 | 0 | 1 |
| `ProofMode/Cofix.lean` | 253 | 9 | 5 | 2 | 0 | 0 | 2 |
| `ProofMode/CodeNotation.lean` | 513 | 43 | 0 | 16 | 0 | 0 | 13 |
| `Prelude/Iris.lean` | 140 | 16 | 11 | 0 | 4 | 1 | 0 |

("`Lib/`, `Extensions/` only": reached from another declaration of `Lib/` or `Extensions/` and from
nothing on the user's side. In `ProofMode/` the columns undercount: syntax, elaborators,
delaborators and instances found by search leave no reference that the census sees; a few rows have
no reach class for that reason. One declaration of `Heap.lean`, `exists_heap_init_one`, is reached
by `Limits/` only.)

## 4.1 `Extensions/`

Eleven files of theory beside the critical path. The only files that import an extension are the
umbrella `Core.lean`, ten test files and one file of `Limits/`: **no case study, no library and no
file of the interface uses any extension**.

### What is strong

- The extensions are kept off the path, each in a file that states its one idea, and the path does
  not depend on them (the layering check enforces it).
- `Robust.lean` answers the question a reader of the knowledge theory asks first — why not take the
  monotone envelope of the validity — by a counterexample (`exists_gfp_env_ne`), and characterizes
  `known` as the greatest robust knowledge among the generated class.
- `Link.lean` proves a real linking theorem (`CallSpec.pwp_link`: a client verified against
  `J' ∪ J`, which sees neither the handles of the library that implements `J'` nor the names of its
  invariants, is a weakest precondition against `J` at the mask enlarged by those names), by the
  simulation lemma of the order library.

### X5 (major). The status of the extensions is undecided

The owner's criterion is "only the theory and minimal examples". The extensions are 1,296 lines of
theory whose consumers are tests. They are of four different kinds, and each kind wants its own
decision:

1. **Justification of the theory** (`Monotone`, `Robust`, `Strata`; with `Model/Knowledge/Cut.lean`
   and `Measure.lean` on the path): what `known` is equal to in the classical cases, and why the
   class of knowledges is the one chosen. This is part of the theory's argument (chapter 1, T1) and
   should be presented with it — in `Model/Knowledge/`, off the path of the program logic if the
   layering is to be kept, but not under a directory whose name says "optional". Each main
   statement needs a use or a test: `known_generated_eq_gfp` — the statement that the construction
   generalizes coinduction — has neither.
2. **Moving between worlds** (`Above`, `Import`; with `Model/Inv/FUpdLe.lean` and
   `ProgramLogic/WeakestPre/Simulation.lean` on the path, findings M5 and P1): one extension, split
   over four directories, half of it on the path. Put it in one place and give it one case study
   (a library verified at a small bound used at a larger one), or cut it.
3. **Replacement of claims** (`Polarity`, the two `Replacement` files, `Model/Formula/Replacement`;
   with `ProgramLogic/Knowledge/Positions.lean` on the path, P5): X1, X2 below. No case study.
4. **Linking** (`Link`): one test (`Tests/ProgramLogic/WeakestPre/HiddenLibrary.lean`). This is the result a reader from
   the CCR line of work will look for; it deserves a case study in `Examples/` or a place in the
   theory.

`Tower/Floor.lean` (the coreflection onto the propositions of a rank) is used by one limit; the
statement the file is for, `fits_iff_floor_eq`, has no user.

### X1 (medium). `Polarity.lean` is about any BI

The file imports only `Iris.ProofMode`. It defines polarities, `replaces`, `Moves` and one rule per
connective, for an arbitrary BI: nothing in it mentions knowledge, ranks or the model. It is in
`Extensions/Model/Knowledge/`. Eight of its 22 declarations (`Moves.pure`, `or`, `and`, `imp`,
`persistently`, `bupd`, `weaken`, `comp` — the last a main statement) have no user, five more are
used by tests only. It is a candidate for Iris-Lean (a calculus of monotone positions is what
`iRewrite`-style tactics need); here it should be in a directory that says what it is.

### X2 (medium). The replacement rules are stated twice

`ProgramLogic/Knowledge/Replacement.lean` (flat family of claims) and
`ProgramLogic/Formula/Replacement.lean` (theory of a level) state the same eight rules
(`replaces_known_plain`, `replaces_plain_known`, `withdraw(_persistent)`, `deposit(_persistent)`,
`positive`, `negative`), and `Model/Formula/Replacement.lean` adds `Generated.positive/negative` at
a third place. In the flat file six of ten statements have no user or a test only. This is one
instance of T6 (two knowledge interfaces): if the flat interface is internal, its replacement file
goes.

### X6 (minor). Statements advertised and unused

Main statements of their files with no user and no test: `Lattice.known_generated_eq_gfp`,
`Lattice.exists_gfp_env_ne`, `Lattice.eq_knownStrat_of_const`, `Moves.comp`, `fits_iff_floor_eq`.
Also unused: `knownAt_lfp`, `lfp_le_knownAt`, `env_monotone`, `env_le`, `le_env_of_monotone`,
`floor_mono`, `Level.Above.known_wp_wand`, `Theory.Generated.negative`, `Frames.union`,
`Frames.family`, `Frames.sep_spec`, and the five of `Formula/Replacement.lean` listed in the
table. A theorem that is the point of a file should be exercised once, if only by an `example`
that instantiates it.

### X7 (minor). Names

- `Robust` (a property) and `robust` (a functional) differ by case only, in one file.
- `env F` is `robust (fun _ => True) F`: two definitions of one construction; define `env` as the
  special case.
- `known_generated_eq_gfp`: the statement is `known V = gfp V` for monotone `V`; nothing in it is
  "generated". `known_eq_gfp_of_monotone`.
- `Model/Formula/Replacement.lean`: `replaceLocal` is data defined by tactics (`obtain`/`subst`
  inside a `def`); the universe `x` is used for signatures; the namespace `Formula` is opened and
  closed twice.

## 4.2 `Lib/`

Five ghost-state libraries: the heap, tokens, monotone naturals, ghost variables, ghost maps.

### What is strong

Each file names the Iris-Lean file it follows, and each declaration its upstream name. This is done
consistently and is the right practice for a port.

### X3 (medium). The libraries are ports that must be kept in step by hand

All five follow Iris-Lean's libraries line for line, with `iOwn` in Iris-Lean's `IProp` replaced by
`ownBaseNamed`/`ownBaseIn` in `iProp B GF`. They exist because upstream's libraries are stated for
one logic. The general remedy is upstream: state each library over an interface of ghost ownership
(a BI with `own γ a` and its laws of allocation, composition, validity, update), so that one text
serves both logics. Until then this is about 1,000 lines whose correspondence with upstream no
check maintains.

Two consequences today:

- The notations are global and are the same as upstream's (`γ ↪VAR{dq} a` and the others): a file
  that imports both libraries has every notation overloaded.
- Two idioms say "the base has this resource": a bare `[Component (GenMap TokenR) B]` (`Token`,
  `GhostVar`, `MonoNat`) and a class with an out-parameter and three copied instances
  `refl`/`left`/`right` (`GhostMapIn`, `HeapIn`). One idiom; if the three instances are needed for
  products, derive them once from `Component`.

### X4 (medium). Two of the five libraries have no client

`GhostMap.lean` (350 lines, 53 declarations) and `GhostVar.lean` (147 lines, 24 declarations) are
used by tests only: no library of `HeapLang/Lib/` and no case study uses them. In addition
`GhostMapR K V H` and `HeapR K V H` are the same algebra by `rfl` (check C3 in
`checks/Check2.lean`): the ghost map and the heap are one library stated twice, 700 lines for one
set of laws (`ghostMap_lookup`, `ghostMap_insert`, `ghostMap_update` against the laws of `pointsTo`,
`heap_alloc`, `heap_update`).
State the heap as the ghost map at locations (as Iris does: `gen_heap` over `ghost_map`), or drop
`GhostMap`. Drop `GhostVar` or give it a case study.

Within the libraries that are used: `MonoNat` has 8 statements nothing uses, `Heap` 7
(`pointsTo_valid`, `pointsTo_ne`, `pointsTo_unpersist`, `HeapIn.right`, …). These are the upstream
API; keeping them for parity is defensible, but then say so once ("the API of Iris-Lean's
library; what the package uses is …").

### Smaller points

- `Lib/Heap/Heap.lean` is a directory of one file.
- `…_alloc_cofinite (G : List GName)` (nine statements in `Lib/` and `Model/`): the letter is
  upstream's for this argument; in this package `G` is the knowledge everywhere else.
- `heapInit` fixes the heap as the *first* component of a product; the shape is then fixed for every
  user of `heapSig`.
- `fits_heapInterp`, `fits_pointsTo` repeat the `HasRank` instances for explicit use.
- The libraries are stated at `iProp B GF` (ranks the ordinals) although `ownBaseNamed` is general
  in the type of ranks. This follows the owner's rule for the user's side and costs nothing.

## 4.3 `ProofMode/`

Five files: namespaces as sets of names and the tactic `solve_ndisj`; instances that let
Iris-Lean's `iinv` open the package's invariants; coinduction as a tactic (`wp_cofix`); the notation
`code(P)`.

### What is strong

- Nothing of the proof mode is redefined. `iinv` is Iris-Lean's tactic on five instances.
- `wp_cofix` is stated for every language; its telescope class `IntoCofix` has one instance per
  head symbol, so its search is closed and deterministic; its metaprogram is typed with Qq against
  the class, so a change of the class is a compile error.
- `solve_ndisj` refuses a goal with metavariables before any rule runs, has a closed rule set, and
  its docstring states the goal shapes and its limits. It is the standard for the other tactics.
- `code(…)`: the refusals name the connective a code has not, or the proposition, its rank and the
  bound; printing is designed to read back; the file knows nothing of HeapLang or of the interface.

### X8 (minor). Copies of private code of Iris-Lean

`Cofix.lean` l. 205–247: `wpCofixCore` is "a copy of Iris-Lean's `iLoebCore`, which is private", and
the elaborator of `wp_cofix` is "a copy of the elaborator of Iris-Lean's `iloeb`" — about 26 lines,
honestly marked. A fix to `iloeb`'s handling of `generalizing` will not reach `wp_cofix`. The
pinned Iris-Lean is the owner's fork: make `iLoebCore` public and parameterized by the rule there,
and `wp_cofix` is its syntax, `wpCofixStep` and two lines. (The same remedy applies to the copies
in the HeapLang tactics, chapter 5, H8.)

### X9 (minor). `code(…)`: decisions by failure, positions by number, closed where the theory is open

- **By failure.** `isTypeCode` (l. 286) decides that a binder's annotation is a type code when
  `elabType` *throws*, for any reason; a data type that fails to elaborate is then reported in the
  words of type codes. `elabLeaf` (l. 241) tries a leaf as a code, catches every exception, and
  tries it as a proposition; the first error is discarded whatever it was. Decide positively
  (elaborate the annotation once and look at its type); catch elaboration errors only.
- **By number.** The elaborator builds `IProp`, `HasRank`, `Level.bound`, `RankIn`, `Code.ofProp`
  with `mkAppN` at the positions `0 1 4 5 6 7` of the arguments of `Level` and reuses its universe
  list (ll. 177–196); the delaborators test arities 14, 15, 16: 17 positional tests in the file,
  none checked by the compiler. A reordered `variable` line in `Model/Formula/Syntax.lean` compiles
  and breaks the notation at its first use, or silently turns a printer off. The package has both
  remedies: Qq (as in `Cofix.lean`), and Iris-Lean's `delab_rule`, which matches explicit arguments
  only. Syntax is also taken apart by raw position (`stx.raw[2][0][1]`, ll. 130–135, 68–88) where a
  quotation pattern exists.
- **Closed.** The syntax of codes is extensible by design (fragments, algebras). In `code(…)` a
  user's node enters only as a leaf. Adding a connective needs a `macro_rules`, a delaborator and a
  change to the closed list `isCodeForm` (l. 375), without which printing no longer reads back; none
  of this is documented. Say in the module docstring how the notation is extended and where it
  cannot be; or derive the macro rule, the printer and the list from one table.
- **A global hook.** `delabIte` (l. 495) is a delaborator on every `ite` of a file that imports the
  package, for the difference between `if c then p else q` and `code(if c then p else q)`; the
  dependent `if h : c` has no twin. Remove it.
- The delayed check of the rank (`mkNative`, `code_rank%`) carries metavariables as identifier
  names on a dummy `Unit` metavariable. It works and is tested; the same device is built a second
  time in `HeapLang/Sig/Notation.lean`. One documented helper.

### X10 (minor). What a user of the tactics is not told

- **`trivial` is extended inside the namespace only.** `Namespaces.lean` l. 115 is a *scoped*
  `macro_rules` that makes `trivial` try `solve_ndisj`. Iris-Lean's solver of side conditions calls
  `trivial`; so whether `iinv N` closes `↑N ⊆ E` depends on whether the user's file has opened
  `NoStepIndex`. Checked with Lean: outside the namespace `trivial` fails on `↑(N.@"a") ⊆ ↑N`,
  after `open NoStepIndex` it closes it. Every file of the package is inside the namespace, so the
  gate cannot see the other case. The usage guide says "closed by `solve_ndisj`" without the
  condition.
- **The goal that a failed side condition of `iinv` leaves** is the conjunction
  `(↑N ⊆ E ∧ RankIn r β ∧ ReadsNative D) ∧ True`: two instance facts in words the user was never
  given. Document the shape, or split the side condition upstream.
- **`wp_cofix` has one refusal for four causes** (l. 188): no weakest precondition at the end; a
  *total* weakest precondition (which has no coinduction); a generalized variable on which the
  bound, the knowledge or the hypotheses depend; a connective other than `∀` and `-∗`. Give the
  second its own message.
- **`wp_cofix` introduces `g'` and `hg`** under generated, accessible names; the docstring mentions
  `g'` only. No proof of the libraries or case studies uses `hg`.
- Refusals that no test pins: two of `solve_ndisj`, two of `wp_cofix`.

### X11 (nit). Placement

- `Namespaces.lean` ll. 26–69 are a definition, five lemmas and an instance about sets of names:
  mathematics. `Sig.inv` (`HeapLang/Sig/Invariants.lean`) is defined with `nclose`, so the
  interface's definitions go through `ProofMode/` for one definition. Its test is under
  `Tests/Model/Inv/`, the file's former place. `nclose_root` is unused.
- `Codes.lean` imports `Invariants.lean` and uses nothing of it; `intoAcc_handle` has no docstring
  and its option no comment, unlike its two siblings.
- Two messages of `CodeNotation.lean` speak the words of the interface (`S.Code`, `S.iProp`), which
  the file does not import.
- About 115 metaprogramming helpers are public (the package's rule "every declaration is public"),
  among them two namesakes `isNoHyp`.

## 4.4 `Prelude/Iris.lean`

One file of general facts about Iris-Lean's structures. Finding M10 (chapter 2): the global
instances on `Nat` that upstream keeps scoped, and the lemmas that belong upstream. With P3
(chapter 3) and the BI-generic statements found elsewhere (`Polarity.lean`, X1;
`Limits/Model/NegativeFixpoint.lean`; `entails_wand_sep_of_split` and `asEmpValid_emp_entails` in
`HeapLang/`), the package has one list of contributions to Iris-Lean that is worth making
explicit: the fork is the owner's, and each item removed from the package is one less thing a
reviewer must read.
