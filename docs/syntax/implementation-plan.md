# Implementing the formula language in the prototype: plan

This is the plan for carrying out
[`lantana-two-foundations-proposal.md`](lantana-two-foundations-proposal.md) in the prototype
`no-step-index/` on the branch `agent/no-step-index-theory`. The proposal's Lean evidence
(`lantana-kwp-evidence.zip`, 42 modules) compiles against the prototype as it is and is the
starting material; this plan says what is taken, where it goes, what changes on the way, and in
which order the work is done.

## 1. What is decided

1. **Scope.** The prototype only. The proposal's §8 (xv6), Appendix A (liveness), `Bridge.lean`,
   `LiveLink.lean` and `archive/` belong to the port and are left out.
2. **The formula language is one layer above the combination.** It is not given a second,
   flat realization. The flat world (`Model/Inv/Flat.lean`, `CallbackFlat.lean`) already shows
   that knowledge needs no rank; a flat formula language would show it a second time and would
   serve no user. The language lives in a new directory `ProgramLogic/Formula/`, whose
   foundation is *combined* and which imports the combination.
3. **The meaning of the leaves is a parameter.** The syntax does not name invariants. A formula
   has three kinds of leaves, and a *level* says what they mean: a native leaf is a proposition
   of the rank, a ghost leaf is ghost state about a formula taken as a name, a call leaf is a
   claim read at the knowledge. Invariants are one choice of ghost leaves, given in a file of
   their own.
4. **Positions and variance are included.** The rules for a claim in a positive, negative or
   mixed position need no formula: they are rules of `Claims` and go to the knowledge
   foundation. The variance traversal is the theorem that walks a whole formula, turns around on
   the left of a wand, and applies those rules at every call leaf; it goes to
   `ProgramLogic/Formula/`.
5. **Accepted changes to the evidence.** General ranks, base, ghost state, language and binder
   types (the evidence fixes `Nat`, rank 0 and HeapLang). One `eval`, used at every level (the
   evidence copies it for the upper world). The existing lock is generalized over its accessor
   instead of being proved again (the evidence copies about 150 lines). No
   `set_option maxHeartbeats` (the evidence sets it in 32 places; none is needed). The
   prototype's vocabulary replaces the evidence's (`Pilot`, `KWP`, "certified call").

## 2. The design

### 2.1 Syntax

```lean
inductive Form (Mask) (Expr Val A Code) (El : Type x → Code → Type x) (X : Type x)
  | native (p : X)                      -- a proposition of the rank, stored natively
  | fact (p : Prop)
  | sep (p q) | wand (p q) | disj (p q) | box (p)
  | all (t : Code) (p : El X t → Form ..) | ex (t : Code) (p : El X t → Form ..)
  | ghost (a : A) (p : Form ..)         -- ghost state `a` about the formula `p`, as a name
  | call (E : Mask) (e : Expr) (Q : Val → Form ..)   -- a claim, read at the knowledge

structure Claim (Mask Expr Val A Code El X) where
  mask : Mask
  expr : Expr
  post : Val → Form ..
```

`Mask` and `A` are types of codes; the level reads them. `Code` and `El` are the binder types.
The signature of the world is `U X := Form Mask Expr Val A Code El X`: the names of every rank
are formulas.

### 2.2 A level

```lean
structure Level (Mask Expr Val A Code El B GF) (r : I) where
  ghost      : A → Form .. (Carrier B GF r) → IProp I B GF
  fits_ghost : ∀ a p, Fits (Rank.succ r) (ghost a p)
  mask       : Mask → NSet (IName I)
  mask_subset : ∀ E, NSet.Subset (mask E) (cut (Rank.succ r))
  rest       : (s : I) → Form .. (Carrier B GF s) → IProp I B GF   -- the names of the other ranks
  fits_rest  : ∀ s p, Fits (Rank.succ s) (rest s p)
```

For a level `L` and a knowledge `G : Claim .. → IProp I B GF`:

| Name | Statement |
|---|---|
| `L.eval G` | the meaning of a formula of rank `r`: `native p ↦ lift r p`, `ghost a p ↦ L.ghost a p`, `call E e Q ↦ floor (Rank.succ r) (G ⟨E, e, Q⟩)`, the connectives as themselves |
| `L.fits_eval` | `Fits (Rank.succ r) (L.eval G p)`, at every `G` |
| `L.interp G` | the decoder of the names: `L.eval G` at rank `r`, `L.rest` elsewhere; it is `Stratified` |
| `L.claims` | the family of claims: `dec G := dec (L.interp G)`, `mask c := L.mask c.mask`, `post G c v := L.eval G (c.post v)` |
| `L.atLevel` | `L.claims.AtLevel (Rank.succ r)`, from `ProgramRank` |
| `L.Global G`, `L.known` | a global knowledge, and what is known, over `cut (Rank.succ r)` |
| `L.read_call` | at a global `G`, `L.eval G (.call c.mask c.expr c.post) = G c`: the floor disappears |
| `L.run` | a known claim runs: `L.known c ⊢` the weakest precondition at what is known |
| `L.subWorld` | a level at a higher rank whose `rest` is the final decoder of `L` extends the world of `L`, at every knowledge |

This interface compiles against `c7d0a88` (probe, standard axioms only). `L.subWorld` is what
makes the import of a lower world a use of the library: the upper level is another `Level`,
with the same `eval`.

**Invariants** (`Formula/Invariants.lean`): the level `Level.inv r` reads a ghost leaf `N` (a
namespace) as `invU N r p`, a mask as itself, and the other ranks as `False`; opening and
allocating go through `invU_acc` and `invU_alloc`.

**Codes** (`Formula/Code.lean`, the evidence's `Encoded` and `Compiled` as one structure): a code
of `P : (Claim .. → IProp I B GF) → IProp I B GF` is a formula with the proof that it reads as
`P G` at every global knowledge `G`. One constructor per connective and per leaf, so a contract
is written once, as the proposition it means, and its formula and reading come with it.

### 2.3 Rules on claims (knowledge foundation, no formula)

In `ProgramLogic/Knowledge/`, generic over `Claims`:

| Rule | Statement |
|---|---|
| `known_of_plain` | a weakest precondition with the empty interface, at every global knowledge, gives a known claim |
| `known_of_subWorld` | so does a weakest precondition over a smaller world that every global world extends |
| `stable_call`, `fixed_call` | when decoder and postcondition are stable, the weakest precondition at what is known and the known claim are equivalent |
| positive | a known claim is introduced by checking validity at every global knowledge (`known_intro`) |
| negative | a hypothesis that takes a weakest precondition takes a known claim; one that takes a known claim takes anything that entails one |
| mixed | the two rules for a wand from a claim to a claim |

### 2.4 Variance (`Formula/Variance.lean`)

A direction (out, into), a strategy that reads a call leaf in each direction, the view of a
formula under a strategy, the obligations it leaves, and soundness: the evaluation entails the
view outward and is entailed by it inward. Instances: reading every call as its weakest
precondition (`withdraw`, `deposit`), formulas of one sign, and monotonicity of `eval` in the
knowledge for formulas of one sign.

## 3. Where things go

| Evidence | Prototype | Foundation |
|---|---|---|
| `Stable`, rules of `Polarity` | `ProgramLogic/Knowledge/` | knowledge |
| `Shared` (syntax, evaluation, claims) | `ProgramLogic/Formula/Formula.lean` | combined |
| `Shared` (handles) | `ProgramLogic/Formula/Invariants.lean` | combined |
| `Builder` | `ProgramLogic/Formula/Code.lean` | combined |
| `Variance` (traversal) | `ProgramLogic/Formula/Variance.lean` | combined |
| `WorldLink` (general part) | `ProgramLogic/Formula/` | combined |
| HeapLang instance of `Shared`/`Builder`; `CallbackCells`, `Nested`, examples of `Polarity`, `Slot`, `Variance`; `Opaque`, `OpaqueCall`, `NoShadow`; `PrivateRead`, `WorldLink`, `WorldClient` | `Examples/ProgramLogic/Formula/` | — |
| `Queue` and the lock it copies | `Examples/ProgramLogic/Library/` (lock generalized, queue added) | — |
| `Contracts`, `Registration`, `Family`, `Facade`, `Application`, the bodies and providers, the relay pair | `Examples/ProgramLogic/Modules/` | checked: neither |
| `Alternate*` (the second backend, its link, its limit) | `Examples/ProgramLogic/Modules/` | checked: ranks |
| `QueueBody`, `QueueInstance`, `FamilyInstance`, the links | `Examples/ProgramLogic/Modules/` | checked: combined |

**Gate.** `scripts/check-layers.py` gets the directory `ProgramLogic/Formula` (library,
combined) in its table, and R6 lists every module of `Examples/ProgramLogic/Modules/` with the
foundation it uses, as it does for `Foundations/`. So "a client proof and the proof of a
callback body use neither foundation" is checked by the gate (`HeapLang/Tactics.lean`, their
only import, reaches neither marker). `scripts/Axioms.lean` lists the main theorems of the
formula language. The review guide gets a row per new file.

## 4. Order of work

Three lanes at a time, each a subagent in its own worktree; the integrator reviews each branch,
merges it and runs the gate.

**Phase 1** (independent of each other):

- **A. The formula library.** `ProgramLogic/Formula/{Formula,Invariants,Code}.lean`, the table
  of the layers, the HeapLang world of the examples, and the first two examples on it
  (`CallbackCells`, `Nested`).
- **B. Rules on claims, lock, queue.** The rules of §2.3; the lock of
  `Examples/ProgramLogic/Library/Lock.lean` generalized over its accessor; the queue by
  knowledge (`Queue`), on the generalized lock.
- **C. Modules.** Contracts, registration, family, clients, bodies, providers, relay pair, the
  second backend with its link and its limit; R6 for `Modules/`.

**Phase 2** (on the merged phase 1):

- **D. The queue on the formula world.** `QueueBody`, `QueueInstance`, `FamilyInstance`, the
  links; the examples of positions (`Polarity`, `Slot`).
- **E. Limits and import.** The counterexamples (`Opaque`, `OpaqueCall`, `NoShadow`); the level
  above as library, and its examples (`PrivateRead`, `WorldLink`, `WorldClient`).
- **F. Variance.** The traversal and its examples.

**Phase 3.** Documents and gate: `docs/two-foundations.md`, `docs/consistent-knowledge.md` (its
§3 lists "not through one syntax" as a difference from Nola; the sentence is reworded),
`docs/no-step-index-review-guide.md`, `README.md`, `scripts/Axioms.lean`. Then the full gate.

## 5. What stays as it is

- The older examples (`KnotFactorial`, `StoredTask`, the callbacks of `Foundations/`) keep their
  own signatures and decoders. Rebasing them on the formula language is a separate decision.
- The claims of total correctness (`ClaimsTotal.lean`) are not given formulas: the formula
  claims are of partial correctness.
- Registration quantifies over every registry, so a registered body cannot open an invariant of
  its own; such a body is proved against the global knowledge directly, as the evidence does
  for `exchange`. The limit is documented, not removed.

## 6. Done when

`scripts/check-all.sh` passes: the build with no warning and no `sorry`, the layering with the
new rows, the citations, the guide, the lint with its five intended findings, and the axioms
(`propext`, `Classical.choice`, `Quot.sound` only).

## 7. As carried out

This section records the library as this plan made it. The library of `ProgramLogic/Formula/` and
its examples are redesigned on an extensible syntax by [`cris-syntax-plan.md`](cris-syntax-plan.md)
(its §8 says where things are): the formulas are open, the meaning of a code is a field, and the
variance traversal `Variance.lean` is replaced by a judgment of replacement outside the syntax.

The plan is carried out on `agent/no-step-index-theory`, and `scripts/check-all.sh` passes. The
result is 37 files and about 6,000 lines: `ProgramLogic/Formula/` (5 files),
`ProgramLogic/Knowledge/Positions.lean`, `Examples/ProgramLogic/Library/TaskQueueKnown.lean`,
`Examples/ProgramLogic/Formula/` (11 files) and `Examples/ProgramLogic/Modules/` (19 files);
`Examples/ProgramLogic/Library/Lock.lean` is generalized over an accessor of the lock
(`Lock.Access`), with its statements kept. Where the result differs from the sections above:

- **Codes** are `Encoded L P` (`Formula/Code.lean`), the one structure of §2.2.
- **Invariants.** The rules to open and allocate the invariant of a formula hold at every level,
  not only at `Level.inv r`, and are stated once (`Level.inv_acc`, `Level.inv_alloc`,
  `Level.inv_alloc_self`, and the same on codes): the level above needs them. `Level.inv r` is
  the choice of ghost leaves that puts the handles into the syntax.
- **The level above** is its own file, `Formula/Import.lean` (`Level.Above`, `Level.invAbove`).
- **Rules on claims** also have the rule of consequence at known claims
  (`Claims.known_consequence`), and `Level.plain_eq_wp` states that the plain weakest
  precondition of a claim of a level is the weakest precondition at what is known.
- **HeapLang.** The instance that its program parameters fit at the least rank
  (`heapLangProgramRank`) is in `HeapLang/Adequacy.lean`.
- **Files of the evidence under the prototype's names.**

  | Evidence | Prototype |
  |---|---|
  | `CallbackCells` | `Examples/ProgramLogic/Formula/Cells.lean` |
  | examples of `Polarity`; of `Variance` | `Formula/Positions.lean`; `Formula/Decorator.lean` |
  | `Opaque`, `OpaqueCall`, `NoShadow` | `Formula/PlainNotKnown.lean`, `PlainNotKnownCall.lean`, `NoSameRankImport.lean` |
  | `PrivateRead`; `WorldLink` (example part) and `WorldClient` | `Formula/PrivateReader.lean`; `Formula/ImportReader.lean` |
  | `Family` | the indexed rule of `Modules/Registration.lean` (`GroupRegistration`) |
  | `Alternate*` | `Modules/Mailbox.lean`, `MailboxRun.lean`, `MailboxLink.lean`, `MailboxLimit.lean` |
  | `QueueBody`, `QueueInstance`; `FamilyInstance`; the links | `Modules/Queue.lean`; `QueueRegistration.lean`; `QueueLink.lean` |

- **Gate.** R6 lists `Examples/ProgramLogic/Modules/` module by module: 12 use neither
  foundation (the contracts, registration, the facade, the client, the bodies, the providers,
  the relay pair), 4 use ranks (the mailbox), 3 use both (the queue on the formula world).

**Left open**, as results or as separate decisions: whether the plain weakest precondition at
what is known gives the known claim for an application of a value with the postcondition `True`
(the refutations cover a load and an application with a native postcondition); a registration
rule for a body that opens an invariant of its own; formulas for the claims of total
correctness; rebasing the older examples on the formula language.
