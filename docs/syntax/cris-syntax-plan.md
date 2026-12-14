# Redesigning the formula language on an extensible syntax: evaluation and plan

This note evaluates `docs/syntax/lantana-cris-syntax.md` (with its archive
`lantana-cris-syntax.zip`) against the prototype on `agent/no-step-index-theory`, and plans the
redesign of `no-step-index/NoStepIndex/ProgramLogic/Formula/` that follows from it. The earlier
plan, `docs/syntax/implementation-plan.md`, describes the formula language that this one
rebuilds.

## 1. What the proposal says

The formula language of a rank becomes an *open* syntax, with the interface of CRIS for
installing a fragment of syntax together with its interpretation:

1. A *fragment* is a type of operations with, for each operation, a type of positions of its
   children. A *signature* is a family of fragments. The syntax is one inductive tree over the
   carrier of the rank, with a leaf for a proposition of the rank, a leaf that asks the
   knowledge for a claim, and a node for an operation of a fragment over its children.
2. A fragment is interpreted by a *handler* that receives the children of a node *and* their
   meanings, and that preserves fitting at the successor rank. So the reading of every tree
   fits, at every knowledge, with no proof by its author; and an operation may use its children
   as names (a handle of an invariant) or as meanings (a separating conjunction).
3. A library states which fragments it needs by two witnesses, as Iris states `inG`: the
   fragment is in the signature at a slot, and the handler at that slot is the library's. It
   reasons by a *local reduction law* and never unfolds the assembled table, so it is proved
   once and linked at several assemblies.
4. A code, its meaning and the proof that the code reads as the meaning are built together, by
   one constructor per operation.
5. *Interpretation, replacement and the right to establish a claim are separate judgments.*
   Replacing the knowledge inside a meaning is a judgment outside the syntax, proved by one
   lemma per constructor, with a policy that says which claims occur positively and negatively.
6. Binder types are open: any type of data, the types themselves, the carrier, and type
   constructors that a development adds.
7. Two codes with the same reading at every knowledge have different registry tags, so a child
   under an operation that observes it is not rewritten by its meaning.

## 2. Evaluation

**What was checked.**

- The archive's eight modules (687 lines) compile against the current tree, not only against the
  revision they were written for: 30 axiom reports, `propext`, `Classical.choice` and
  `Quot.sound` only. They compile also with their three `set_option maxHeartbeats` lines
  removed. Every module was read against §§1–5 of the note.
- The description of CRIS was compared with `CRIS/CRIS/Lib/SAT.lean` at the cited revision:
  `SAT.t` (operations and arities), `GTerm.term` (a lift and a node), `GAT.inG` and
  `GATIntp.inG` (membership by an index and an equation, for the syntax and for the
  interpreter), an interpreter that receives the subtrees and their interpretations, and the
  reduction theorem `SATRed.cur` are as the note says. The Lilo paper was not consulted.
- Three probes, compiled against the tree (scratch files, not in the repository): the design in
  the prototype's generality (§3 below: any ranks, base, ghost state and language; claims as
  syntax; levels), a concrete world assembled from two fragments, and a world at ordinal ranks
  with the open binder codes. All on the standard axioms.

**What it improves on the present formula language.**

| Present (`ProgramLogic/Formula/`) | With the proposal |
|---|---|
| `Form` has seven fixed connectives and one shape of extension, `ghost a p` (one child, taken as a name). A new operation edits the inductive type and every recursion over it. | Operations are fragments. The connectives are one fragment, the handles of invariants another; a ghost leaf is the special case of a handler that ignores the meanings of its children. |
| A level fixes one type of ghost codes and one function for them. Two libraries with their own ghost leaves have no interface to coexist. | A library asks for its fragment and its handler by two witnesses and reasons by the local reduction law. The same proof is linked at several signatures. |
| A code is `Encoded L P`: its meaning `P` is an index, found by higher-order unification under binders. Two lanes of the last round reported the elaboration failures (`Encoded.forall .val (P := …)`). | The meaning is a field, computed by the constructors: one definition gives the formula and the meaning, and a meaning stated independently is compared by computation. |
| The variance traversal (`Variance.lean`, 452 lines) is a recursion over the closed syntax (`Direction`, `Strategy`, `view`, `Obligations`). | Replacement is a property of the meaning (`Moves`), with one lemma per connective. It has to be outside the syntax once the syntax is open, and it needs no syntax at all. |
| Binder codes are a parameter, and each world writes its own closed enumeration. | The same parameter, and a library of open binder codes for it. |
| — | The counterexample to rewriting under an observing operation. |

**What the experiment does not have, and the prototype keeps.**

- *Generality.* The experiment fixes the HeapLang base, one type of ranks and one ghost state.
  The redesign is over any `[Rank I]`, base, ghost state with `InvIn`, and language, as the
  present library is.
- *Claims as syntax.* The experiment asks the knowledge at a small type of keys fixed with the
  signature. The prototype's call leaf carries the claim: a mask code, an expression and a
  postcondition formula, so a claim may return a claim and a library forms the claim of its own
  code. The redesign keeps `call E e Q` as the third constructor of the syntax. It is not made
  an operation of a fragment: handlers then never see the knowledge, so a reading depends on
  the knowledge only at its call leaves, by construction.
- *Levels.* A level keeps its mask codes and the reading of the other ranks (`rest`), and the
  level above with its import (`Import.lean`). The experiment reads every rank by the same
  handlers at one knowledge.
- *The rules of a claim by its position* (`ProgramLogic/Knowledge/Positions.lean`), the limits
  (`PlainNotKnown*`, `NoSameRankImport`) and the modules (`Examples/ProgramLogic/Modules/`).

**Verdict.** Adopt it. It replaces the syntax of the formula language and the way a level gives
its meaning; it leaves the two foundations, the claims and the knowledge rules as they are. It
is a redesign of one layer: 5 library files, 14 dependent example files.

**Points to note.**

- Replacement does not walk into the postconditions of a call leaf, as the present traversal
  does: a call leaf is replaced as a whole, and the postcondition of a claim is read at what is
  known when the claim runs. A nested claim is replaced by a second use, after the run.
- The signature is fixed when a world is instantiated. A proof is reused by instantiation at
  another signature; nothing moves an allocated name between two worlds of one rank
  (`NoSameRankImport`), and the level above stays the only relation between worlds.
- The integration with open blocks that the note sketches (root names by `LabelIn`, monotone
  decoders by `SubBlock`, next to the expressions) is not part of this plan.
- The pattern of signature, membership and reduction is CRIS's (Apache 2.0). The archive's
  `NOTICE` has a section for it; the repository's `NOTICE` gets the same section.

## 3. The design

All of it is in `ProgramLogic/Formula/` (foundation: combined), except the replacement judgment,
which needs no formula and goes to the knowledge foundation. Names follow the prototype: a
membership class is named `…In`, as `InvIn` and `HeapIn`.

### 3.1 Syntax (`Formula.lean`)

```lean
structure Fragment where            -- CRIS `SAT.t`
  Op  : Type x
  Pos : Op → Type x → Type x        -- the positions of the children, at a carrier

structure Signature where
  Slot : Type
  part : Slot → Fragment

inductive Form (Mask Expr Val) (S : Signature) (X : Type x)
  | native (p : X)                                  -- a proposition of the rank, stored natively
  | call (E : Mask) (e : Expr) (Q : Val → Form ..)  -- a claim, read at the knowledge
  | node (i : S.Slot) (o : (S.part i).Op) (kids : (S.part i).Pos o X → Form ..)

class FragmentIn (F : Fragment) (S : Signature) where
  slot : S.Slot
  atSlot : F = S.part slot

def Form.put [FragmentIn F S] (o : F.Op) (kids : F.Pos o X → Form ..) : Form ..
```

A fragment lives in the universe of the carrier; the slots are a small type (a family of
fragments over a large index is one fragment). `Claim` is as now: a mask code, an expression
and a postcondition formula.

### 3.2 A level (`Formula.lean`)

```lean
structure Algebra (..) (r : I) (F : Fragment) where   -- the meaning of a fragment at the rank r
  run  : (o : F.Op) → (F.Pos o (Carrier B GF r) → Form ..) →    -- the children
         (F.Pos o (Carrier B GF r) → IProp I B GF) → IProp I B GF  -- and their meanings
  fits : ∀ o kids vs, (∀ j, Fits (succ r) (vs j)) → Fits (succ r) (run o kids vs)

structure Level (Mask Expr Val S B GF) (r : I) where
  algebra : (i : S.Slot) → Algebra .. r (S.part i)
  mask, mask_subset, rest, fits_rest                  -- as now

def Level.eval (G) : Form .. → IProp I B GF
  | .native p      => lift r p
  | .call E e Q    => floor (succ r) (G ⟨E, e, Q⟩)
  | .node i o kids => (L.algebra i).run o kids (fun j => eval G (kids j))

class AlgebraIn (L : Level ..) [FragmentIn F S] (a : Algebra .. r F) : Prop   -- CRIS `GATIntp.inG`
theorem Level.reduce [FragmentIn F S] (a) [AlgebraIn L a] (G o kids) :
    L.eval G (Form.put o kids) = a.run o kids (fun j => L.eval G (kids j))
```

`Level.fits_eval` is by induction, with `Algebra.fits` at a node. Everything after it is as
now and keeps its name: `interp`, `stratified`, `domain`, `claims`, `Global`, `known`, `wp`,
`plain_eq_wp`, `run`, `atLevel`, `fits_global`, `read_call`, `subWorld`.

### 3.3 Codes (`Code.lean`)

```lean
structure Encoded (L : Level ..) where
  form : Form ..
  pred : (Claim .. → IProp I B GF) → IProp I B GF
  read : ∀ G, L.Global G → L.eval G form = pred G
```

Constructors: `native`, `call`, and `node a o p` for an installed fragment, whose meaning is
`fun G => a.run o (fun j => (p j).form) (fun j => (p j).pred G)`. `Encoded.stated p P` is the
same code with its meaning stated as `P` (by computation), for a library that gives the body.
`claim`, `execute` and `read_known` are as now, on the field.

### 3.4 The connectives (`Logic.lean`) and the binder codes (`Binders.lean`)

The connectives are a fragment over any binder codes `(Code, El)`: `fact φ`, `sep`, `wand`,
`disj`, `box`, `forall t`, `exists t`, with the positions `El X t` at a quantifier. Its algebra
is `bi`. One class says that they are installed at a level (`Connectives L El`, the fragment
and its algebra, with the binder codes found from the level). The constructors
`Encoded.fact`, `sep`, `wand`, `disj`, `box`, `forall`, `exists` keep their names, and their
meanings compute (`rfl`); `bigSep`, `lateChoice`, `cell`, `nested` are derived as now.

`Binders.lean` is a library of binder codes for that parameter: `Ty T` with `data V` (any type
of data, one universe below the carrier), `types` (the types of data themselves), `lower` (the
carrier), `arr`, `list`, and `ext o ts` for the type constructors `T : TyOps` that a
development adds, applied to codes of any library. `Encoded.existsData` and `forallData` hide
the lifting of a type of data.

### 3.5 Invariants (`Invariants.lean`)

The rules to open and allocate the invariant of a formula and of a code are as now, at every
level. The handles are a fragment (`handles`: a namespace and one child; its algebra reads
`invU N r kid` and ignores the meaning of the child), installed by `Handles L`, and
`Encoded.inv p N` is the code of the handle of the code `p`. `MaskAt` stays; `Level.ground`
makes a level from the algebras of a signature, with masks read as themselves and the other
ranks as `False` (it replaces `Level.inv r`).

### 3.6 The level above (`Import.lean`)

`Level.Above`, `Level.promote` and the import theorems are as now. `Level.above L H hr` makes
the level of a higher rank from the algebras `H` there (it replaces `Level.invAbove`).

### 3.7 Replacement (`ProgramLogic/Knowledge/Replacement.lean`, knowledge foundation)

For any BI and any type of claims:

```lean
structure Policy (C) where pos neg : C → Prop
def Policy.Rel (s) (Q) (G G' : C → PROP) : Prop :=          -- under the persistent Q
  (∀ c, s.pos c → Q ∗ G c ⊢ G' c) ∧ (∀ c, s.neg c → Q ∗ G' c ⊢ G c)
def Moves (s : Policy C) (P : (C → PROP) → PROP) : Prop :=
  ∀ Q (persistent) G G', s.Rel Q G G' → Q ∗ P G ⊢ P G'
```

with one rule per connective (a constant, a claim in a positive position, `∗`, `-∗` with the
policy flipped on the left, `∨`, `□`, `∀`, `∃`). For a family of claims, with `K` what is known
and `W c` the plain weakest precondition of `c` at what is known: `K` is replaced by `W` when the
negative claims have a bridge from `W` to `K` (*withdraw*), and `W` by `K` when the positive
ones do (*deposit*); a predicate with no negative claim is monotone from what is known to every
global knowledge. The rules of `Positions.lean` are the cases of one claim and of a wand
between two.

`ProgramLogic/Formula/Replacement.lean` applies it to codes: the reading of a code moves
between global knowledges when its meaning does; the handle of a code is constant in the
knowledge, so it moves along every policy whatever its child; withdraw and deposit at a level.

### 3.8 The example world

The formula examples live in one world (`Examples/ProgramLogic/Formula/World.lean`): HeapLang,
the ranks the ordinals (so that the tower is one universe above the data and a binder ranges
over any type of data), the signature of the handles and the connectives over `Ty T`, the level
`Level.ground` at the rank `0`.

## 4. Where things go

| Now | After |
|---|---|
| `Formula/Formula.lean` | rewritten: fragments, signatures, `Form`, algebras, `Level`, the reduction law; the claims of a level as now |
| `Formula/Code.lean` | rewritten: `Encoded` with the meaning as a field, `node` |
| — | `Formula/Logic.lean`: the fragment of the connectives, `Connectives`, the constructors, the derived codes |
| — | `Formula/Binders.lean`: `TyOps`, `Ty`, `Ty.El`, the quantifiers over a type of data |
| `Formula/Invariants.lean` | the rules as now; the fragment of the handles, `Handles`, `Encoded.inv`, `Level.ground` |
| `Formula/Import.lean` | as now; `Level.above` |
| `Formula/Variance.lean` | removed |
| — | `Knowledge/Replacement.lean` (knowledge); `Formula/Replacement.lean` (combined) |
| `Examples/…/Formula/World.lean` | the world of §3.8 |
| `Examples/…/Formula/Cells.lean`, `Nested`, `Positions`, `Slot`, `PlainNotKnown*`, `NoSameRankImport`, `PrivateReader`, `ImportReader` | ported |
| `Examples/…/Formula/Decorator.lean` | rewritten on replacement |
| — | `Examples/…/Formula/CellList.lean`: a structurally recursive code, its equations by computation, its replacement |
| — | `Examples/…/Formula/NoRewriteUnderHandle.lean`: equal readings, different tags; the handle is stable in the knowledge and its allocation owes the meaning of the child |
| — | `Examples/…/Formula/Link.lean`: a client proved at an abstract signature, linked at two assemblies, one with an added operation and an added type constructor |
| `Examples/…/Modules/Queue.lean`, `QueueRegistration.lean`, `QueueLink.lean` | ported |

The table of the layers keeps its row for `ProgramLogic/Formula` (library, combined).

## 5. Order of work

Lanes are handed to subagents; each is reviewed, merged into `agent/no-step-index-theory` and
built before the next phase.

**Phase 1** (two lanes in parallel).

- **A. The library.** §3.1–§3.6: the six files of `ProgramLogic/Formula/`, `Variance.lean`
  removed, `World.lean` and `Cells.lean` ported to check the interface on real proofs. The other
  dependent examples are taken out of the root import file until phase 2.
- **B. Replacement on claims.** §3.7, the file of the knowledge foundation. It does not depend
  on lane A.

**Phase 2** (three lanes in parallel).

- **C. Positions and replacement.** `Formula/Replacement.lean`; `Nested`, `Positions`, `Slot`
  ported; `Decorator` rewritten; `CellList`.
- **D. Limits and import.** `PlainNotKnown`, `PlainNotKnownCall`, `NoSameRankImport`,
  `PrivateReader`, `ImportReader` ported; `NoRewriteUnderHandle`.
- **E. Modules and linking.** The three queue modules ported; `Link`, with the callback proved
  once at an abstract signature.

**Phase 3.** Integration cleanup, then the documents: `docs/two-foundations.md` §5–§7,
`docs/consistent-knowledge.md` (§2.5, §2.6, §3, the table of §4), the review guide,
`README.md`, `scripts/Axioms.lean`, the repository's `NOTICE`. Then the naming lint and the full
gate.

## 6. What stays as it is

- The two foundations, their combination, the claims and the rules of a claim by its position.
- The examples outside `Examples/ProgramLogic/Formula/` and the three queue modules: the older
  examples keep their own signatures and decoders, and the modules that use neither foundation
  or ranks alone are untouched.
- The limits of the formula language (the plain weakest precondition at what is known is not a
  known claim; no import within one rank; registration cannot admit a body that opens its own
  invariant; partial correctness only) are results and stay.

## 7. Done when

`scripts/check-all.sh` passes on the merged tree: the build with no warning and no `sorry`, the
layering, the citations, the review guide, the lint with its five intended findings, the axioms
(`propext`, `Classical.choice`, `Quot.sound` only); and the repository's naming lint reports
only names covered by the documented conventions.

## 8. As carried out

The redesign is on `agent/no-step-index-theory`. `scripts/check-all.sh` passes (§7), and the
repository's naming lint reports the 83 names that it reported before the redesign, all of them
conventions that the README documents. There is no `sorry`, no axiom and no `maxHeartbeats`.

**Where it is.**

| File | Lines | What it has |
|---|---|---|
| `ProgramLogic/Formula/Formula.lean` | 372 | `Fragment`, `Signature`, `Form`, `Claim`, `FragmentIn`, `Form.put`, `Algebra`, `Level`, `Level.eval`, `Level.fits_eval`, `AlgebraIn`, `Level.reduce`; the claims of a level, `Level.read_call`, `Level.run`, `Level.subWorld` |
| `ProgramLogic/Formula/Code.lean` | 173 | `Encoded` (`form`, `pred`, `read`), `native`, `call`, `node`, `stated`, `claim`, `execute` |
| `ProgramLogic/Formula/Logic.lean` | 265 | `logic El`, `logicAlgebra`, `Connectives`; the constructors of the connectives with their meanings by `rfl`; `bigSep`, `nested`, `lateChoice`, `cell` |
| `ProgramLogic/Formula/Binders.lean` | 141 | `TyOps`, `Ty`, `Ty.El`, `Encoded.existsData`, `forallData` |
| `ProgramLogic/Formula/Invariants.lean` | 215 | the rules of an invariant at every level; `handles`, `handlesAlgebra`, `Handles`, `Encoded.inv`, `Encoded.eval_inv`; `MaskAt`, `Level.ground` |
| `ProgramLogic/Formula/Import.lean` | 219 | `Level.Above`, `Level.promote`, the import theorems, `Level.above` |
| `ProgramLogic/Formula/Replacement.lean` | 309 | `Encoded.moves_*`, `Encoded.move_read`, `Level.plainWp`, `Level.withdraw`, `Level.deposit`, `Level.positive`, `Level.negative` |
| `ProgramLogic/Knowledge/Replacement.lean` | 352 | `Polarity`, `Polarity.Rel`, `Moves` and its rules, `Claims.withdraw`, `Claims.deposit`, `Claims.positive`, `Claims.negative`, `Claims.Global.positive`, `Claims.Global.negative` |
| `Examples/ProgramLogic/Formula/` | 15 files, 2816 | the world at the ordinal ranks; `Client`, `Cells`, `Link`; `Nested`, `Positions`, `Slot`, `Decorator`, `CellList`; the limits, `NoRewriteUnderHandle`; `PrivateReader`, `ImportReader` |

**Where it differs from §3 to §5.**

- *Names.* The structure of the positive and negative claims is `Polarity`, not `Policy`: an
  older example has a `Switch.Policy`, and the naming lint reads a root `Policy` as its
  namespace. The algebra of the connectives is `logicAlgebra` (§3.4 says `bi`), that of the
  handles `handlesAlgebra`, and the type of the operations of the connectives is `Connective`.
- *The context of a move.* `Polarity.Rel` and `Moves` take the persistent context as `□ Q`, for
  any `Q`: it is persistent and affine in every BI, so no rule assumes an affine BI.
  `Claims.withdraw`, `Claims.deposit` and their forms at a level take their bridges with no
  context; under a context, what is known and the plain weakest preconditions are related along
  a polarity (`Claims.rel_withdraw`, `Claims.rel_deposit`), and a predicate that moves is
  applied to the relation.
- *A stated meaning is reducible.* `Encoded.stated` is an abbreviation, and a code whose meaning
  the proof mode has to see (a quantifier to open, a wand to apply) is an abbreviation built
  with it, as `makeCell` is. A meaning that is not stated is seen after a rewriting by the
  meaning lemmas of the constructors (`Encoded.sep_pred`, …).
- *The client is a file of its own.* The callback that stores itself is proved once in
  `Examples/ProgramLogic/Formula/Client.lean` (namespace `FormulaClient`), at every signature
  and level of the rank `0` of a HeapLang world at the ordinal ranks that has the connectives;
  `Cells.lean` is its instance at the world, and `Link.lean` (namespace `FormulaLink`) its
  instance at a second assembly. §4 puts the three in `Link.lean`.
- *The private reader is general in the ranks.* `PrivateReader.lean` is stated over any ranks,
  not at the ordinals; `ImportReader.lean` uses it at the ordinals.
- *The task queue is general in the universe of the ranks.* `Library/TaskQueueCode.lean`,
  `Lock.lean`, `LockedQueue.lean` and `TaskQueueKnown.lean` take ranks in any universe (their
  variables and three abbreviations), since the queue of `Modules/Queue.lean` runs at the
  ordinal ranks. §6 lists them among what stays.
- *Added while porting.* `Form.native_ne_put` (a native leaf is not a node),
  `Encoded.eval_inv` (the code of a handle reads as the handle at every knowledge),
  `Encoded.moves_lateChoice`, `Encoded.moves_cell`.

**What the examples show beyond the port.**

- `Decorator.lean`: the contract moves along its polarity by the rules of its constructors
  (`moves_contract`); withdrawn with a bridge for its input, deposited with a bridge for its
  output, withdrawn with its input kept known and no bridge. The claim that the output returns
  stays a known claim after the move and is run by a second step (`withdraw_run`).
- `CellList.lean`: one recursive definition gives the formula, the meaning and their
  correspondence; its two equations hold by `rfl`.
- `NoRewriteUnderHandle.lean`: two formulas that read alike at every knowledge have distinct
  tags, at every level with the connectives; the code of a handle reads the same at every two
  knowledges; its allocation owes the meaning of the child.
- `Link.lean`: a fragment of a third party (the conjunction) and an added type constructor
  (`Option`) in a signature of three slots; the client's closed theorem by instantiation.

**Points for the owner.**

- *Claims are syntax.* A claim is a mask code, an expression and a postcondition formula, as
  before; the experiment's small keys are not adopted (§2).
- *`call` is a constructor of `Form`, not an operation of a fragment.* So an algebra never sees
  the knowledge, and a reading depends on the knowledge only at its call leaves.
- *The meaning of a code is a field.* `Encoded L` has `pred`; a statement about a code with a
  given meaning writes `p.pred`.
- *Replacement does not go into a postcondition.* The removed traversal rewrote the call leaves
  of the postconditions too (`Strategy.sound`); a claim returned by a claim is replaced by a
  second move after the run.
- *The world of the formula examples is at the ordinal ranks.* The binder codes `Ty T` put a
  type of data one universe below the carrier, so a world at the ranks `Nat` (a tower in
  `Type`) cannot use them; it gives its own binder codes to `Connectives`.
- *`NOTICE`* has a section for CRIS-lean.
- *Not done.* A table of algebras shared by the levels of several ranks; instances or a tactic
  that find `Moves` along the shape of a code; formulas for the claims of total correctness;
  the port to `Lantana/`.
