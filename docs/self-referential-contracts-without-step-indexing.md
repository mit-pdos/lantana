# Self-referential contracts without step-indexing

*A report on the step-index-free logic of `no-step-index/`, the theory of
`fixed-points-of-relational-tests.md`, how the two combine, and the xv6 context-switch example
of `xv6-switch-poc.md`. Every statement cited by a Lean name is proved in `no-step-index/`.*

## The question

A context switch saves the caller's continuation in a slot and resumes the continuation that
was parked there. The invariant of the slot should say that the parked continuation is safe to
resume. But "safe" means "safe against whatever valid continuation it later finds in the slot",
so the body of the invariant refers to the invariant itself. Iris resolves this circularity by
step-indexing and pays with the later modality. The logic built here has no step index. This
report says how it can still store such a contract, and what must be proved to do so.

## 1. The logic

A proposition is an upward-closed predicate on a resource world. There is no step index and no
later modality. Opening an invariant gives its body itself, recursive definitions unfold
exactly, and loops are proved by coinduction, because the partial weakest precondition is a
greatest fixed point. Soundness and adequacy are evaluation at one valid world.

What step-indexing provided was circular storage, and that is what is restricted instead. The
world is a tower: a base (the heap and first-order ghost state) and, for each rank `r` of a
well-founded order, a registry of the invariants of rank `r`. A body stored at rank `r` must be
a predicate on the world *below* `r`:

> `Fits r P`: the proposition `P` does not depend on the registries of rank `r` and above. It is
> constant on the fibres of the projection `proj r` that forgets them.

`Fits r P` holds exactly when `P` is the lift of a predicate on the lower world. There is one
type of propositions, and the rank of a body is found by instance search.

Three restricted forms of self-reference were confirmed earlier (`no-step-index/README.md`):

1. **Lower ranks.** A body may contain anything of lower rank, including invariants and weakest
   preconditions over lower invariants.
2. **Handles as data.** A body of rank `r` may contain the names of invariants of rank `r`, so
   cyclic invariant-protected structures live at one rank.
3. **Positive recursion.** The labels of one rank may be interpreted by the least or greatest
   fixed point of a monotone operator.

What was missing is *negative* self-reference. A resumption contract quantifies over the class
of valid peers to the left of an implication, so enlarging the class makes the contract harder
to satisfy. Such an operator is antitone. Knaster–Tarski says nothing about it, and it can have
no fixed point or several.

## 2. The theory

Let `C` be antitone on a partial order. Read `C(X)` as "the objects that pass every test in
`X`". We look for `d = C(d)`.

**Theorem 1** (`Anchored`, `Model/Contracts/Antitone.lean`). Suppose

| Hypothesis | Name | Meaning |
|---|---|---|
| `t ≤ d` | admissibility | the chosen tests are members |
| `d ≤ C(d)` | composition | every member passes every member |
| `C(t) ≤ d` | testing | whoever passes the chosen tests is a member |

Then `d = C(d) = C(t)`, and `d` is the only fixed point of `C` above `t`.

The proof is the chain `d ≤ C(d) ≤ C(t) ≤ d`. The work is in meeting the hypotheses.

- **The candidate `d` needs an independent description.** The usual one is positive: `d = νF`
  for a monotone `F` that only follows an object's own instructions. Testing then becomes a
  coinduction, `C(t) ≤ F(C(t))` (Corollary 2, `anchored_gfp`).
- **The anchor `t` selects the solution.** Without it the equation may have no solution (a
  directed triangle of failures) or several. In the switch example "every process and no
  scheduler" also solves the equations, and it is the pair that a greatest fixed point selects
  (`gfpPair_code`).
- **Two roles** (processes and schedulers) are one antitone map on a product. Theorem 1 then
  gives the unique exact pair above two anchors (`Anchored.pair_unique`).
- **Descent.** Let `π` forget part of the state, and let `j` lift lower predicates along it. A
  solution has a lower description exactly when it is constant on the fibres of `π`. Because
  `d = C(t)`, it is enough that passing the *whole* test family depends only on `π(u)`. A
  sufficient condition is *test reflection* (`test_reflection`): every upper test projects to a
  lower test, and every lower test is realized by some upper test.

## 3. How they combine

The logic says what can be stored: propositions that fit at the rank. The theory says when a
self-referential contract equals something storable. The dictionary is exact
(`Model/Contracts/DescentTower.lean`):

| Theory | Logic |
|---|---|
| projection `π`, lift `j` | `proj r`; `liftPred r` and `lift r` |
| constant on fibres | `Fits r` (`Fits.iff_fibreConst`) |
| positive definitions descend, `νF = j(νF₀)` | `fits_gfp`, `fits_lfp`, `gfp_eq_liftPred` |
| the selected solution is lower-level when `C(t)` is | `Anchored.fits`, `Anchored.eq_lift_repr` |
| `C(d) ≤ d`, from testing | **deposit**: the invariant accepts a caller's opaque contract |
| `d ≤ C(d)`, composition | **resumption**: the contract is recovered from the stored body |

The recipe has four steps.

1. Describe the valid class `W` at the lower level, from raw data only.
2. State the contract `C` as callers hold it: safe against every compatible valid peer.
3. Prove the three hypotheses. Conclude `W = C(W)`.
4. Register the lower-level body. There is no later, so opening the invariant returns `W`
   itself, hence `C(W)`. The mask is restored, so the resumed code can open the same invariant
   again.

Compared with step-indexing: in Iris the equation `body = ∃ k, s ↦ k ∗ ▷ WP k` has a unique
solution because it is guarded, whatever its variance, and the price is a later at every
opening. Here uniqueness comes from the tests, there is no later, and the price is the three
proofs for the contract at hand. There is no theorem that every contract can be stored, and
the fixed-handler counterexample of §4 shows there cannot be one.

The recipe is mechanized at three distances from the logic.

**(a) A machine-level contract in a logic-level invariant** (`Examples/Model/Contracts/Continuation.lean`,
`Examples/ProgramLogic/Contracts/ContinuationInvariant.lean`; §2.7 of the note). Two coroutines exchange through one
slot. `W` is the greatest fixed point of a generator that follows a packet's own instructions,
`C(X)` is safety of the linked run against every compatible peer in `X`, and the test is the
peer that hands control straight back. Then `W = C(W) = C({b})` (`anchored_valid`). In the
logic, the body `∃ k, s ↦ k ∗ ∃ h, ⌜(k, h) ∈ W⌝ ∗ own h` fits at the rank of the footprints and
is stored natively. It equals the same body with `C(W)` in place of `W` (`slotBody_iff_cwp`).
The switch is one HeapLang `xchg`: it takes the caller's contract and footprint and returns
those of the resumed packet (`pwp_switch`). Two relay loops exchange through the slot for ever,
and from the initial heap no thread is ever stuck (`relayPar_safe`).

**(b) The logic's own weakest precondition as the contract** (`Examples/ProgramLogic/Contracts/SlotContract.lean`).
Packets are HeapLang closures that take the slot as their argument: a returning peer, relays
that exchange `n` more times, a spinner, and two faulty ones. Two contracts are compared.

- `Ctx(X)`, the closed contract: `p` satisfies its `wp` with any member of `X` parked and the
  slot owned. It is antitone, and Theorem 1 applies with the returning peer as the test.
  Composition is a coinduction in the logic. Testing is adequacy against an explicit execution
  to a stuck state (`anchored_good`).
- `Rel(J)`, the contract a thread really uses: `p` satisfies its `wp` given only the handle of
  the invariant `∃ q, s ↦ q ∗ ⌜J q⌝`. It is neither monotone nor antitone in `J`
  (`not_monotone_rel`, `not_antitone_rel`), so no fixed-point theorem applies to it.

The two are tied by a **sandwich**. The valid class `D` satisfies `D ≤ Rel(D)`, by coinduction
under the invariant. And `Rel(J) ≤ Ctx(J)` for every `J`, by allocating the invariant from the
owned slot. So `Rel(D)` lies between `D` and `Ctx(D) = D`, and `Rel(D) = D`
(`rel_good_eq_good`). The body of the invariant therefore unfolds to "the stored closure
satisfies its weakest precondition under this very invariant", with no later
(`slotBody_good_unfold`). Two threads exchanging through one slot are safe from the empty heap
(`client_safe`).

**(c) Two levels and frames**: the xv6 switch, next.

## 4. The example: the xv6 process/scheduler switch

*The model* (`Examples/Model/Contracts/Switch/`, ported from the Rocq proof of concept). A
saved record is a control point with a footprint: saved cells, a stack, and the caller's
private atoms. There are two roles, process and scheduler. The lower level sees records. The
upper level also sees a registry of interrupt-handler credentials, and its machine faults on an
interrupt taken without a credential. The projection forgets the registry.

*The contract.* The upper **resumption wand** of a record says: for every admissible test — a
restoration bundle, a peer record of the opposite role, and any compatible registry frame with
a handler credential — the entry check succeeds and every finite execution of the hart is
fault-free. The class of valid process records is defined from the scheduler class and
conversely, each antitonely.

*The results.*

| Result | Lean | Role in the theory |
|---|---|---|
| The upper wand over a lifted class is the lift of the lower wand | `exact_wand`, `hart_wp_prepared` | test reflection: upper tests project; each lower test is realized under a fresh credential name |
| The records defined from the code alone form a lower exact pair | `process_record_fold`, `scheduler_record_fold` | the independent description of `d` |
| With the healthy process and the healthy scheduler as anchors, any upper solution is the lifted lower pair | `anchored_records`, `full_pair_unique_from_tests` | Theorem 1 for two roles, after descent (`Anchored.of_descent`) |
| Upper wand `⟺` lower record, for every registry frame | `process_deposit_resume`, `scheduler_deposit_resume` | deposit and resumption |
| One switch: the caller's wand goes in, the parked wand comes out, footprints unchanged | `Switch.Boundary.exchange_with_opaque_caller` | the slot protocol |

In the fourth row the right side does not mention the registry frame, so the frame may differ
between deposit and resumption. That the solution ignores the frame is a conclusion of
`full_pair_unique_from_tests`, not an assumption.

*What the tests expose.* A process that parks a faulty continuation and falls asleep is unsafe,
because a wake-up followed by a dispatch resumes the fault (`parked_fault_can_be_exposed`). The
same saved program counter is valid with its private key in the captured footprint and invalid
without it (`service_with_private_key`, `same_service_without_key`).

*The boundary.* If the forgotten world contains a fixed installed handler instead of a
credential that a test may supply, the wand is true in one world and false in another over the
same lower record. No lower predicate represents it (`fixed_handler_not_representable`). Test
reflection fails exactly at "every lower test is realized upstairs".

## 5. What is and is not established

Established, in Lean, with no `sorry` and no axiom beyond `propext`, `Classical.choice` and
`Quot.sound`:

- The general theory of the note in full, on a Mathlib-free lattice library: Theorem 1,
  Corollary 2, the relational operator and graph kernels, two roles, parameterized coinduction,
  stratification and descent, and both worked examples. The sequence-space example of §2.3 uses
  finitely supported integer sequences in place of `ℓ²`.
- The Rocq proof of concept, with its uniqueness theorems obtained from Theorem 1 instead of
  proved separately. Nothing in it needed `Classical.choice`.
- The combination with the logic, in instances (a) and (b).

Not established:

- The switch example is at the level of the Rocq model. Its two levels are predicates on
  records and credentials, not the registries of the tower, and its slot is a transition on
  records, not an invariant of the logic. It tests the theory. Instances (a) and (b) are what
  connect the theory to the logic's invariants.
- Contract (b) is proved for a five-constructor family of closures. For arbitrary closures
  composition is false: a closure that resumes its peer in non-tail position passes the test
  and still gets stuck against a valid peer (`not_pwp_nonTail_relay_zero`). A real switch needs
  a calling convention that delimits the packets, as the xv6 model has.
- Each new contract needs its own composition, testing and descent proofs. The theory organizes
  them and gives uniqueness. It does not produce them.
- Liveness is not addressed. Every contract here is safety of finite prefixes.

Corrections that the mechanization produced (the file headers list the minor ones):

- §2.7 of the note: a faulting *terminal* packet must not count as a bad state, or composition
  fails. The returning peer must also be non-terminal and non-faulting.
- §2.6: in the tower the exact lift `j` is the preimage on upward-closed lower predicates
  (`liftPred`). `lift r` on raw predicates closes upward first and does not preserve meets.
- `xv6-switch-poc.md` says a greatest fixed point "could" select the wrong solution. It does,
  at the code level and at the record level (`gfpPair_code`, `gfpPair_upperRecord_ne`).
- The sandwich of instance (b) identifies one fixed point of the mixed-variance contract `Rel`.
  That it is the only one above the test is proved for that family only
  (`eq_good_of_eq_rel`). The file sketches, without proof, a two-closure family where it fails.

## 6. Where things are

| Path under `no-step-index/NoStepIndex/` | Contents |
|---|---|
| `Model/Contracts/Antitone.lean` | Theorem 1 (`Anchored`), Corollary 2, two roles, `passes`, `preimage` |
| `Examples/Model/Contracts/RelationalTests.lean` | §1.2–§2.5 of the note: kernels, composition and testing, nested and parameterized fixed points, Galois connection, squaring |
| `Model/Contracts/Descent.lean`, `Model/Contracts/DescentTower.lean` | §2.6: stratification, descent; the tower as the instance |
| `Model/Contracts/Reflection.lean`, `Examples/Model/Contracts/Switch/ReflectionRegistry.lean` | test reflection, paired roles, descent of an anchored pair, handler certificates |
| `Examples/Model/Contracts/PositiveCone.lean` | §2.3 |
| `Examples/Model/Contracts/Continuation.lean`, `Examples/ProgramLogic/Contracts/ContinuationInvariant.lean` | §2.7 and instance (a) |
| `Examples/ProgramLogic/Contracts/SlotContract.lean` | instance (b) |
| `Examples/Model/Contracts/Switch/` | the xv6 switch: `Hart`, `Instance`, `FixedHandler` |

Build: `cd no-step-index && lake build`. Branch `agent/no-step-index-proto`.
