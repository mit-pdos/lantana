# Using NoStepIndex: a guide for Iris users

This guide is for a reader who knows Iris, and Iris-Lean's proof mode, and wants to verify a
HeapLang program here. It says what to write, what is the same as in Iris, and what stands where
Iris has the later modality, Löb induction, guarded fixpoints, `iProp Σ` and `inG`. Every
declaration it names is in the tree, and every Lean block is copied from the file named above it.
Paths are relative to `no-step-index/NoStepIndex/`; Iris-Lean's start with `Iris/`.

The theory behind each rule is in [`docs/two-foundations.md`](two-foundations.md), cited by
section; a reviewer starts at [`docs/no-step-index-review-guide.md`](no-step-index-review-guide.md).
Everything a user writes is opened by `import NoStepIndex` and `open scoped Sig`, with
`open HeapLangNotation` for the programs.

## 1. A first proof

The spin lock of `HeapLang/Lib/SpinLock.lean`, beside Iris-Lean's file of the same name.

A library is written at a signature `S`, and asks for the ghost state it uses; here the tokens of
`Lib/Token.lean`, in the base of the signature. In `HeapLang/Lib/SpinLock.lean`:

```lean
variable {S : Sig} [Component (GenMap TokenR) S.Base] {G : S.Know}
```

In `Iris/HeapLang/Lib/SpinLock.lean`:

```lean
variable {GF : BundledGFunctors} [HeapLangGS hlc GF] [SpinLockG GF]
```

The invariant of the lock. What an invariant stores is a code (`S.Code`), written as the
proposition it means inside `code(…)`; the protected resource `R` is a code too. In
`HeapLang/Lib/SpinLock.lean`:

```lean
/-- The body of the invariant of the lock of the cell `l`, which protects `R`: the cell holds
`true`, or it holds `false` with the token and `R`. -/
abbrev lockInv (γ : GName) (l : Loc) (R : S.Code) : S.Code :=
  code(l ↦ hl_val(#true) ∨ l ↦ hl_val(#false) ∗ locked γ ∗ R)

/-- The lock `lk`, of the name `γ`, protects `R`: the invariant of its cell. -/
def isLock (γ : GName) (lk : Val) (R : S.Code) : S.iProp :=
  iprop(∃ l : Loc, ⌜lk = hl_val(#l)⌝ ∧ inv spinLockN (lockInv γ l R))
```

In `Iris/HeapLang/Lib/SpinLock.lean`:

```lean
def lockInv (γ : GName) (l : Loc) (R : IProp GF) : IProp GF := iprop%
  ∃ b : Bool, (l ↦ some hl_val(#b)) ∗ (if b then True else locked γ ∗ R)

@[rocq_alias heap_lang.spin_lock.is_lock]
def isLock (γ : GName) (lk : Val) (R : IProp GF) : IProp GF := iprop%
  ∃ l : Loc, ⌜lk = Val.lit (.loc l)⌝ ∧ inv spinlockN (lockInv γ l R)
```

Opening the invariant gives the body itself, with no later. In `HeapLang/Lib/SpinLock.lean`
(`tryAcquire_spec`), each case of the body is named and the step is taken at once:

```lean
  iinv Hinv with (Hl | ⟨Hl, Hγ, HR⟩)
  · wp_cmpxchg_fail
```

In `Iris/HeapLang/Lib/SpinLock.lean` (`try_acquire_spec`), the body is under `▷`, which the step
of the compare and exchange removes:

```lean
  iinv Hinv with G1
  -- The step of `cmpXchg` removes the `▷` from the invariant (see `PrimitiveLaws`).
  iapply wp_cmpXchg_later
  inext
```

Taking the lock is a loop. In `HeapLang/Lib/SpinLock.lean`:

```lean
/-- Taking the lock gives the token and the meaning of `R`. -/
theorem acquire_spec (γ : GName) (lk : Val) (R : S.Code) {P : S.Know → S.iProp} [R.Means P] :
    {{ isLock γ lk R }} hl(&acquire &lk) @ G ; ⊤ {{ RET hl_val(#()); locked γ ∗ P G }} := by
  wp_start
  iintro %Φ #Hlock HΦ
  wp_cofix as IH
  wp_rec
  wp_apply tryAcquire_spec $$ Hlock with %b Hb
  cases b
  · wp_pure
    iapply IH $$ HΦ
  · wp_pure
    simp only [↓reduceIte]
    iapply HΦ $$ Hb
```

In `Iris/HeapLang/Lib/SpinLock.lean`:

```lean
theorem acquire_spec (γ : GName) (lk : Val) (R : IProp GF) :
    {{ isLock γ lk R }} hl(&acquire &lk) {{ RET hl_val(#()); locked γ ∗ R }} := by
  iintro %Φ #Hlock Hcont
  iloeb as IH
  wp_rec
  wp_apply try_acquire_spec $$ Hlock with %b Hpt
  cases b
  · wp_pure
    iapply IH
    iapply Hcont
  · wp_pure
    imodintro
    iapply Hcont
    simp only [ite_eq_left]
    iframe
```

What differs, line by line:

| Here | Iris-Lean | Why |
|---|---|---|
| `{S : Sig}`, `[Component (GenMap TokenR) S.Base]` | `GF`, `[SpinLockG GF]` | §3 |
| `R : S.Code`, `[R.Means P]`, `P G` | `R : IProp GF` | stored: a code (§4) |
| `@ G ; ⊤` in the triple | no knowledge | `P G` is at `G` (§6) |
| `wp_start` | none | §6 |
| `wp_cofix as IH` | `iloeb as IH` | §7 |
| `iinv` gives the body | `▷` body, `inext` | no later |
| `locked_hasRank` | `instLockedTimeless` | §4 |

A client is written against the interface of a lock (`HeapLang/Lib/Lock.lean`), at every lock.
In `Examples/LockClient.lean`:

```lean
/-- A cell protected by a lock: a forked thread stores `1` into it, the main thread reads it. -/
def counterClient (S : Sig) [L : Lock S] : Exp := hl(
  let c := ref(#0);
  let lk := &L.newlock #();
  fork(&L.acquire lk; c ← #1; &L.release lk);
  &L.acquire lk;
  let n := !c;
  &L.release lk;
  n)

/-- The client returns `0` or `1`, at every knowledge. -/
theorem counterClient_spec [L : Lock S] :
    {{ emp }} (counterClient S) {{ v, RET v; ⌜v = hl_val(#0) ∨ v = hl_val(#1)⌝ }} := by
```

It is closed at a signature that has the tokens and at the spin lock, from every state. In
`Examples/LockClient.lean`:

```lean
/-- The standard signature with the tokens of the spin lock. -/
abbrev lockSig : Sig := heapSig (ExtRes := GenMap TokenR)

/-- The lock of `lockSig`: the spin lock. -/
instance : Lock lockSig := HeapLang.SpinLock.instLock

/-- The client with the spin lock is safe from every state and returns `0` or `1`. -/
theorem counterClient_adequate (σ : State) :
    Adequate (counterClient lockSig) σ (fun v => v = hl_val(#0) ∨ v = hl_val(#1)) :=
  Sig.triple_adequacy counterClient_spec σ
```

Iris-Lean closes a proof by `heap_adequacy` at its bundle of functors (`sortAndCheckAdequate`,
`Iris/HeapLang/Lib/Quicksort.lean`); here the signature is the one choice, and
`Sig.triple_adequacy` the one theorem (§10).

## 2. The same and different

| Iris | Here | File |
|---|---|---|
| `iProp Σ` | `S.iProp`, for `S : Sig` | `HeapLang/Sig/Basic.lean` |
| `inG Σ A`, `subG` | `[Component A S.Base]`, `[GhostIn F S.GF]` | §3 |
| `Σ` built from a list | `heapSig (ExtRes := A × B)`, no slots | `HeapLang/Sig/Standard.lean` |
| `inv N P` | `inv N P`, the body a code | `HeapLang/Sig/Invariants.lean` |
| `iinv` to `▷ P` | `iinv` to what the code means | `Model/Inv/ProofMode.lean` |
| `▷`, `Timeless` | none; a rank, by instance search | `Model/Tower/HasRank.lean` |
| `iloeb` for a loop | `wp_cofix` | `ProgramLogic/WeakestPre/Cofix.lean` |
| Löb for a stored program | a claim, `known(…)` | `HeapLang/Sig/Claims.lean` |
| guarded recursive predicate | a node of the syntax | `Examples/RecursiveMailbox.lean` |
| saved propositions | `S.savedProp` | `HeapLang/Sig/Invariants.lean` |
| `l ↦{dq} v`, `l ↦ v`, `l ↦□ v` | the same | `HeapLang/Basic.lean` |
| `l ↦∗{dq} vs` | the same | `HeapLang/Array.lean` |
| later credits | not here | §12 |
| step-indexed logical relations | not here | §12 |
| `WP`, masks, `\|={E}=>` | the same, at a knowledge `G` | `HeapLang/Sig/Notation.lean` |
| Texan triples | the same, at every knowledge | `HeapLang/Sig/Triple.lean` |
| namespaces, `↑N`, `solve_ndisj` | the same | `Model/Inv/Namespaces.lean` |
| `wp_*` tactics | the same names | `HeapLang/Tactics.lean` (§11) |
| adequacy | `Sig.wp_adequacy`, `Sig.triple_adequacy` | `HeapLang/Sig/Adequacy.lean` |
| total adequacy | `Sig.total_triple_adequacy`, `Sig.twp_total` | `HeapLang/Sig/Triple.lean` |

The rest of the logic is Iris-Lean's: the algebras, the `BI` interface, `Persistent`, the proof
mode (`iintro`, `icases`, `iframe`, `imod`, `ihave`, …) and HeapLang's syntax and semantics.

## 3. A signature

A signature `S : Sig` (`HeapLang/Sig/Basic.lean`) bundles what a closed proof chooses, so that a
library takes one parameter. Its fields are the user's part; the core is added to each.

| Field | What | The core adds |
|---|---|---|
| `ExtRes` | first-order resources, a `UCMRA` | the heap (`Sig.BaseOf`, `HeapLangIn`) |
| `ExtGF` | higher-order ghost state, a constructor | invariants, saved propositions |
| `extNodes` | nodes of the syntax of codes | handles, connectives |
| `extAsks` | asks, kinds of claim | calls, total calls, stored updates |
| `rank` | the rank of the signature, at least `ω` | |

The standard signature `heapSig` (`HeapLang/Sig/Standard.lean`) takes each field as an argument
with a default, and finds the algebras of the nodes and the validities of the asks by instance
search. In `HeapLang/Sig/Standard.lean`:

```lean
abbrev heapSig (ExtRes : Type := Unit) [UCMRA ExtRes]
    (ExtGF : Type 1 → Type 1 := fun _ => ULift Unit) [∀ X, UCMRA (ExtGF X)]
    (extNodes : Signature.{1} := Signature.none) (extAsks : Signature.{1} := Signature.none)
    (rank : Ordinal.{0} := ω) [RankLe ω rank]
```

A library asks for what it uses by membership, as Iris asks `inG`; a closed proof names a
signature, and instance search proves the membership.

| A library asks | For | Proved at `heapSig` by |
|---|---|---|
| `[Component A S.Base]` | resources `A` in the base | `Sig.BaseOf.component` |
| `[GhostIn F S.GF]` | a ghost constructor `F` | `Sig.GFOf.ghostIn` |
| `[FragmentIn F S.nodes]` | a node `F` | `Sig.nodesOf_fragmentIn` |
| `[FragmentIn F S.asks]` | an ask `F` | `Sig.asksOf_fragmentIn` |
| `[AlgebraIn S.level alg]` | the algebra of a node | `Sig.levelOf_algebraIn` |
| `[ValidityIn S.theory V]` | the validity of an ask | `Sig.theoryOf_validityIn` |

Two libraries with resources in the base are used together at the product, which instance search
splits (`Component.left`, `Component.right`, `Model/Logic/Own.lean`). There is no numbering of
slots and no `subG`. The signatures of the case studies:

| Signature | Of | File |
|---|---|---|
| `lockSig` | tokens | `Examples/LockClient.lean` |
| `counterSig` | the monotone numbers | `Examples/CounterClient.lean` |
| `parSig` | tokens and contributions | `Examples/ParClient.lean` |
| `rwLockSig` | tokens and the readers' fractions | `Examples/RwLockClient.lean` |
| `ticketSig`, `twoLockSig` | tickets; tokens and tickets | `Examples/TwoLocks.lean` |
| `arraySig` | tokens | `Examples/ArrayClient.lean` |
| `queueSig` | tokens | `Examples/TaskQueue/Closed.lean` |
| `mailboxSig` | a node | `Examples/RecursiveMailbox.lean` |

A program that needs nothing of its own is closed at `heapSig` (`sortAndCheck_adequate`,
`HeapLang/Lib/Quicksort.lean`). The words of a signature are its fields' projections: `S.iProp`,
`S.Code`, `S.Claim`, `S.Know` (a knowledge), `S.known` (what is known), `S.bound`, `S.inv`,
`S.wpAt`, `S.twpAt`, `S.fupdAt`, `S.savedProp`. Why the signature is one structure:
`docs/two-foundations.md` §5.

## 4. Propositions and codes

`S.iProp` is a separation logic with Iris-Lean's `BI` interface (`IProp.lean`): `∗`, `-∗`, `□`,
`|==>`, `∃`, `∀`, `⌜φ⌝`, big operators, `Persistent`, all of Iris-Lean's proof mode. It has no
`▷`.

What an invariant, a saved proposition or a claim stores is a code, `S.Code`: a syntax of
propositions, of which each code means one proposition at each knowledge. A code is written as
the proposition it means, `code(P)` (`Model/Formula/Notation.lean`), and `inv N P` reads `P` as a
code. Inside `code(…)`:

| Written | Is |
|---|---|
| `P ∗ Q`, `P -∗ Q`, `P ∨ Q`, `□ P` | the connective of codes |
| `⌜φ⌝`, `True`, `False` | the pure code |
| `∃ x : α, P`, `∀ x : α, P` | the binder of codes |
| `[∗list] x ∈ xs, P`, `if c then P else Q`, `fun x => P` | the same, of codes |
| `inv N p` | the code of the invariant (a handle) |
| `known(c)` | the code of the claim `c` |
| a code `p` | `p` |
| a proposition `P` with a rank in `S.bound` | its native code `↑P` (`Code.ofProp`) |
| a library's handle, `isLock γ lk R` | its code, under its name (`Code.ofHasCode`, §5) |

A code has no `∧`, `→`, `↔`, `∗-∗`, `¬`, `<pers>`, `<affine>`, `<absorb>`, `▷` or `-∗?`: a form
with one of them is the native code of a proposition when it is one, and is refused with the
connective named when a code is in it. A proposition with no rank and no code is refused with a
message (`Tests/Interface/Codes.lean` pins each message). In `Tests/Interface/Codes.lean`:

```lean
/--
error: the proposition
  B
has no rank (no instance of `HasRank`) and no code (no instance of `HasCode`), so it is not a
code: a leaf of a code is a code, a proposition with a rank in the bound of the codes, or a
proposition with a code, as a library's handle
-/
#guard_msgs (whitespace := lax) in
example (B : S.iProp) : S.Code := code(B ∗ p)
```

A code means a proposition: `Code.Means p P` (`Model/Formula/Meaning.lean`), written
`[p.Means P]`, says that `p` means `P G` at each knowledge `G`. It is found by instance search
from the form of `p`, and an abbreviation of a code is unfolded for it, which is why `lockInv` is
an `abbrev`. The rules take `[p.Means P]` and give or ask `P G`: `iinv` on `inv N p` gives `P G`
(`Model/Formula/ProofMode.lean`). A variable that the code binds is named in the pattern
(`iinv H with ⟨%f, Hl, #Hf⟩`): instance search does not keep the name the code gives it.

Ranks, what a user must know. A native code `↑P` needs a rank of `P` in `S.bound`, the class
`HasRank P r` (`Model/Tower/HasRank.lean`). Instance search finds it from the form of `P`: the
heap and the ghost state of the base have the rank `0` (`HasRank.pointsTo`, `HasRank.array`,
`HasRank.ownBaseNamed`), and a
connective has the greatest rank of its parts. `S.bound` contains every finite rank and `ω`, the
rank of `heapSig`. A handle, `inv N p`, has the rank `Rank.succ S.rank`, outside the bound: it is
stored as its code, the handle `inv N p` inside `code(…)`. So a user writes a rank only for a
proposition of their own whose form instance search does not see through, as the spin lock does
for its token. In `HeapLang/Lib/SpinLock.lean`:

```lean
/-- The token has the rank `0`. -/
instance locked_hasRank (γ : GName) : HasRank (locked (S := S) γ) Rank.zero :=
  HasRank.token γ
```

The interface of a lock asks the same of every lock (`locked_hasRank`, `HeapLang/Lib/Lock.lean`),
where Iris-Lean's interface asks `locked` to be timeless (`instTimelessLockLocked`); the
counters ask it of the user's tracker, `[∀ n, HasRank (A n) Rank.zero]`
(`HeapLang/Lib/Counter.lean`), where Iris asks `Timeless`. The theory of ranks:
`docs/two-foundations.md` §2.

## 5. Invariants and masks

| Rule | Statement, in short | Iris |
|---|---|---|
| `Sig.inv_alloc` | `P G ⊢ \|={E}=>[G] inv N p` | `inv_alloc`, with `▷ P` |
| `Sig.inv_alloc_open` | allocate and open at once | `inv_alloc_open` |
| `Sig.inv_alloc_self` | `(inv N p -∗ P G) ⊢ \|={E}=>[G] inv N p` | none |
| `Sig.inv_acc` | open: `P G` and the closing update | `inv_acc`, with `▷ P` |

Each takes `[p.Means P]` (`HeapLang/Sig/Invariants.lean`). The masked update at a knowledge,
`|={E}=>[G] P` (`S.fupdAt G E E P`), is Iris's `|={E}=> P`; written with no `[G]` it is at what
is known. `Sig.inv_alloc_self` allocates a body that mentions its own invariant, such as Landin's
knot's cell (`HeapLang/Lib/LandinsKnot.lean`), where Iris uses Löb induction. There is no
`inv_iff` and no contractiveness.

`iinv H with pat` is Iris-Lean's tactic, at an invariant of a signature: it opens around an atomic
expression, gives what the body means, and leaves the plain weakest precondition, `WP[plain] e @ G ;
E \ ↑N {{ … }}`, against no call (`HeapLang/Sig/Notation.lean`), whose postcondition asks the body
back. With a name after the pattern (`iinv H with pat Hclose`) the closing update is that hypothesis
instead, as in Iris-Lean. The heap rules and tactics apply there; a triple does not, since a call
does not run across the change of mask. The premise `↑N ⊆ E` of each rule is a default argument
closed by `solve_ndisj` (`Model/Inv/Namespaces.lean`), as Iris's; namespaces are Iris-Lean's
(`nroot.@"spinlock"`).

### Invariants in invariants, programs in invariants

The body of an invariant is a code, and Iris's nested and impredicative invariants are codes
that mention an invariant or a program. Iris writes each under the later of its invariant; here
the handle is a part of the syntax and the program is a claim.

| The body mentions | Written | Iris | Case study |
|---|---|---|---|
| an invariant | `inv N' p` in the code: the code of that invariant | `inv N (… inv N' P …)` | `Tests/Interface/Saved.lean` |
| a library's handle | `isLock γ lk R` in the code: the code of the handle | `inv N (… is_lock γ lk R …)` | `Examples/NestedLocks.lean`, `Examples/SentHandles.lean` |
| a program | `□ known(runs f)`: a call claim | `□ WP f #() {{ _, True }}` | `Examples/Callback.lean`, `Examples/LockClient.lean` |
| a program with a specification | `□ ∀ v, known({{ p v }} f v {{ u, q u v }})`: a triple claim | `□ ∀ v, {{{ P v }}} f v {{{ u, RET u; Q u v }}}` | `HeapLang/Lib/LandinsKnot.lean`, `Examples/Twice.lean` |
| a program that opens this invariant | a claim known from the handle of the invariant, by coinduction | the same, by Löb induction | `Examples/LockedCallback.lean`, `Examples/TaskQueue/Clients.lean` |

A library's handle holds an invariant of the signature's own rank, so it has no rank in the
bound and no native code. It has a code, found from its definition, which the library declares
in one line (`HasCode`, §8); a leaf of `code(…)` that is a handle is that code, under the
handle's name, and `iinv` and the specifications of the libraries give the handle back under its
name. In `Examples/NestedLocks.lean`, an outer lock protects a cell that holds an inner lock:

```lean
/-- The resource of the inner lock: the counter `d` holds a natural number. -/
abbrev counterCode (d : Loc) : S.Code :=
  code(∃ n : Int, d ↦ hl_val(#n) ∗ ⌜0 ≤ n⌝)

/-- The resource of the outer lock: the cell `c` holds an inner lock of `Li` and its counter,
with the inner lock's handle. -/
abbrev cellCode (Li : Lock S) (c : Loc) : S.Code :=
  code(∃ (γ : Li.name) (lk : Val) (d : Loc), c ↦ hl_val((&lk, #d)) ∗
    Li.isLock γ lk (counterCode d))
```

Taking the outer lock gives `Li.isLock γ lk (counterCode d)`, persistent, which the client keeps
after it gives the outer lock back, as in Iris. In `Examples/LockedCallback.lean` the resource of
a lock holds the handle of an inner lock and the claim of a callback whose proof takes both
locks, so opens the invariant that stores it (`tick_known`, by `Sig.known_cofix_pure_step`):

```lean
/-- The resource of the outer lock: the cell `c` holds a callback with its claim, and the inner
lock `lki` protects the counter `d`. -/
abbrev cellCode (Li : Lock S) (lki : Val) (c d : Loc) : S.Code :=
  code(∃ f : Val, c ↦ f ∗ □ known(runs f) ∗ ∃ γ : Li.name, Li.isLock γ lki (counterCode d))
```

What a code does not store: the handle of an invariant as a native code, since a handle fits
only above the rank of its invariant (`Limits/Model/FloorHandle.lean`); a weakest precondition
as a native code, since a masked update at the full mask fits at no rank (`not_fits_fupd_top`,
`Model/Inv/Limits.lean`); and a predicate that mentions its own invariant, Iris's guarded
fixpoint, which is a node of the user's syntax (§9).

## 6. Specifications

A triple is Iris-Lean's Texan triple, at a signature (`HeapLang/Sig/Triple.lean`):

| Written | Is |
|---|---|
| `{{ P }} e @ E {{ v, RET w; Q }}` | the triple at every knowledge `G`, every `r g` |
| `{{ P }} e @ G ; E {{ v, RET w; Q }}` | the triple at the knowledge `G` |
| `[{ P }] e @ E [{ v, RET w; Q }]` | the total triple, at every `G` |
| inside `iprop(…)`: `{{ P }} e @ G ; E {{ … }}` | the persistent proposition of Iris-Lean |

A triple is a statement (`Prop`): it holds at every knowledge, or at the one it names, and at all
hypotheses `r g` of coinduction, so that it applies inside a claim and inside a loop. A proof
starts with `wp_start` (`Sig.triple_intro`), then Iris-Lean's `iintro %Φ HP HΦ`; the goal is
`WP e @ G ; E {{ v, Φ v }}`. It is applied by `wp_apply spec` as in Iris-Lean. The structural
rules of the weakest precondition have Iris-Lean's names (`Sig.wp_wand`, `Sig.wp_mono`,
`Sig.wp_fupd`, `Sig.fupd_wp`, and `Sig.twp_wand`, … for the total one, in the same file). A rule
that is not a triple and is used in a loop concludes `WP[r, g] e @ G ; E {{ Φ }}` and starts
with `Sig.gwp_of_wp`, as `wp_par` (`HeapLang/Lib/Par.lean`).

A specification names the knowledge when what it gives or takes is what a code means there, `P G`
under `[R.Means P]`, as `acquire_spec` of §1, or when it runs a claim of `G`. The client of a
library gives the code and its meaning, and the library gives `P G` back.

A specification taken as an argument is the triple in a proposition, as Iris writes it, at the
knowledge of the outer one. In `Examples/Twice.lean`:

```lean
theorem twice_spec (P : Int → Val → S.iProp) (f x : Val) (n : Int) {G : S.Know}
    {E : NSet Name} :
    {{ (□ ∀ (k : Int) (y : Val), {{ P k y }} hl(&f &y) @ G ; E
          {{ z, RET z; P (k + 1) z }}) ∗ P n x }}
      hl(&twice &f &x) @ G ; E {{ z, RET z; P (n + 2) z }} := by
```

A triple in a proposition is a weakest precondition, which no code takes: to store a
specification, store a claim (§7). The total triple is proved by induction on a measure in Lean,
as `countdown_spec` (`Tests/Interface/Total.lean`) by induction on `n`, and is closed by
`Sig.twpAt_total` (§10).

## 7. Recursion and stored programs

A loop is proved by `wp_cofix as IH`, the coinduction of the weakest precondition
(`ProgramLogic/WeakestPre/Cofix.lean`, by `gwp_cofix`), where Iris-Lean has `iloeb`. The hypothesis
`IH` is the goal, usable after a step of the program, as Löb's `▷` goal is; `generalizing` names
what the goal is generalized over. In `HeapLang/Lib/Quicksort.lean` (`append_spec`):

```lean
  wp_cofix as IH generalizing %l1 %ls1 %Φ
```

In `Iris/HeapLang/Lib/Quicksort.lean`:

```lean
  iloeb as IH generalizing %l1 %ls1 %Φ
```

A program that is stored, in the heap or in an invariant, is specified by a claim
(`HeapLang/Sig/Claims.lean`). A claim says that a program runs: a call claim
`known(WP e @ E {{ v, q }})` (`Sig.callClaim`), a triple claim `known({{ p }} e @ E {{ v, q }})`
(`Sig.tripleClaim`), with codes `p` and `q`. `known(c)` says that `c` is known, `S.known c`;
`known[G](c)` says that the knowledge `G` holds it, `G c`. A claim is a code, so a cell or an
invariant stores it, where Iris stores a weakest precondition under `▷`.

| Where Iris uses Löb induction or `▷` | Here | Case study |
|---|---|---|
| a callback in a cell that stores itself | a call claim | `Examples/Callback.lean` |
| a task that stores itself, run by a thread | a call claim | `Examples/StoredTask.lean` |
| two functions that call each other via cells | a family of claims | `Examples/EvenOdd.lean` |
| a callback that re-enters its caller | a family of call claims | `Examples/Reentrant.lean` |
| Landin's knot | a triple claim in the cell | `Examples/LandinsKnot.lean` |
| a stored function given a specification | triple claims | `Examples/Twice.lean` |

A claim is introduced by a pure step of its program: the step is the guard, as `▷` is in Iris.

| Rule | Introduces | From |
|---|---|---|
| `Sig.known_intro_pure_step` | a call claim | the weakest precondition after the step |
| `Sig.known_intro_pure_step_triple` | a triple claim | the triple of the program after the step |
| `Sig.known_cofix_pure_step` | a call claim | the same, with the claim itself at `G` |
| `Sig.known_cofix_pure_step_triple` | a triple claim | the same, with the claim itself at `G` |
| `Sig.known_cofix_map_pure_step` | a family of call claims | each, with all at `G` |
| `Sig.known_cofix_map_pure_step_triple` | a family of triple claims | each, with all at `G` |
| `Sig.known_consequence_triple` | a triple claim | another, by consequence |

Each proves the weakest precondition, or for a triple claim the triple, at every generated
knowledge `G` (`fun G _ => …`, then `wp_start` for a triple); the pure step is found by the
tactic `pure_step`. Each `_triple` rule has a form whose premise is the wand from the
precondition to the weakest precondition (`Sig.known_intro_pure_step_triple_wand`, …), from
which it is derived. A claim is used by `Sig.known_wp` or
`Sig.known_wp_triple`, which run a claim that `G` holds at `G`; `Sig.known_le` brings
`known(c)` to `known[G](c)`. In `Examples/Callback.lean`, a callback stores itself in the cell it
reads, and calls the task it finds there:

```lean
/-- The claim of a task: the call `f #()` runs, with the postcondition `True`. -/
abbrev runs (f : Val) : S.Claim :=
  S.callClaim ⊤ hl(&f #()) fun _ => code(True)

/-- The cell of tasks: `l` holds a function with the persistent claim that it runs. -/
abbrev taskCell (l : Loc) : S.Code :=
  code(∃ f : Val, l ↦ f ∗ □ known(runs f))

/-- `exchange l` is a known task, from the invariant of its cell, by its β-step at a knowledge that
holds its claim: the cell is closed with the claim, and the task found runs as a claim of the
knowledge. -/
theorem exchange_known (l : Loc) :
    inv taskN (taskCell (S := S) l) ⊢ known(runs (S := S) (exchange l)) := by
  refine Sig.known_cofix_pure_step fun G _ hself => ?_
  iintro #H
  wp_bind
  iinv H with ⟨%f, Hl, #Hf⟩ Hclose
  wp_xchg
  imod Hclose $$ [Hl]
  · iexists exchange l
    iframe Hl
    imodintro
    iapply hself $$ H
  imodintro
  wp_apply Sig.known_wp $$ Hf with %_ -
  itrivial
```

`hself` is the claim at `G`, from the invariant: it closes the cell with `exchange l` in it, where
Iris would use the Löb hypothesis under `▷`.

A generated knowledge is one at which the rules of claims are proved: the class `S.Generated G`
(`Sig.Generated`), whose one instance is what is known (`Sig.generated_known`). What is known is
in each (`Sig.known_le`), so a client that uses a known claim at its knowledge `G` asks
`[S.Generated G]`, and is closed at `S.known` by `Sig.triple_adequacy`.

A triple at `G` is not a claim. It is a statement about `G`, which no cell can hold; a claim that
`G` holds gives the triple at `G` (`Sig.known_wp_triple`), but not back: at the knowledge that
holds no claim, every claim is `False` and the triple of a program that runs none still holds. A
claim is introduced by the rules above only (`docs/two-foundations.md` §3).

A total claim carries a measure `n`: `known([{ p }] e @ E [{ v, q }] at n)`
(`Sig.totalTripleClaim`) and `known(WP e @ E [{ v, q }] at n)` (`Sig.totalCallClaim`). It is
introduced by `Sig.known_of_twp_triple` or `Sig.known_of_twp`, whose proof may run total claims of
smaller measures, and run at what is known by `Sig.known_twp_triple` or `Sig.known_twp`, into the
total weakest precondition. `Examples/EvenOdd.lean` (`parity_terminates`) and
`Examples/LandinsKnot.lean` (`main_terminates`) use them.

## 8. Writing a library

A library file reads in this order (`HeapLang/Lib/SpinLock.lean` is one):

1. the module docstring: Iris-Lean's counterpart, what differs, the main statements;
2. the programs, as values, `def acquire : Val := hl_val(…)`, and the namespace, an `abbrev`;
3. the predicates, at `variable {S : Sig}` with what the library asks (§3): the bodies of
   invariants as `abbrev … : S.Code := code(…)`, the handles as `def`, their ranks, and the code
   of each handle, `instance isLock_hasCode … := by unfold isLock; infer_instance`, so that a
   client stores the handle in an invariant (§5);
4. the specifications, as triples at `{G : S.Know}`, at a resource `R : S.Code` with
   `[R.Means P]`;
5. the instance of the interface, if there is one (`SpinLock.instLock`).

An interface is one class at a signature, with the programs, the handles, their laws, their
codes and the specifications as fields: `Lock` (`HeapLang/Lib/Lock.lean`), `RwLock`
(`HeapLang/Lib/RwLock.lean`), `TaskQueue` (`HeapLang/Lib/TaskQueue.lean`). A client takes
`[L : Lock S]`, and is closed at an instance.

The libraries of `HeapLang/Lib/`, beside Iris-Lean's of the same name in `Iris/HeapLang/Lib/`:

| Library | Lines | Iris-Lean | What differs in the statements |
|---|---|---|---|
| `Arith.lean` | 86 | 94 | triples, no later, no `Stuckness` |
| `Array.lean` | 299 | 258 | `arrayInit` given the weakest preconditions of its calls at `G` |
| `Assert.lean` | 58 | 43 | at `G`; a total rule `twp_assert` |
| `Counter.lean` | 311 | 303 | the tracker of rank `0`, not timeless |
| `Diverge.lean` | 48 | 45 | `wp_diverge` by `wp_cofix` |
| `LandinsKnot.lean` | 219 | 69 | the cell stores triple claims; total form |
| `Lock.lean` | 97 | 102 | `R : S.Code`; no `isLock_iff` |
| `NondetBool.lean` | 67 | 49 | the same |
| `Par.lean` | 96 | 77 | the first side's result a code |
| `Quicksort.lean` | 344 | 314 | the same; closed by `Sig.wp_adequacy` |
| `RwLock.lean` | 114 | 107 | the protected family a family of codes |
| `RwSpinLock.lean` | 484 | 469 | the same ghost state, in the base |
| `Spawn.lean` | 152 | 163 | the thread's result a code |
| `SpinLock.lean` | 192 | 222 | `R : S.Code`; no `is_lock_iff` |
| `TicketLock.lean` | 310 | 338 | the same ghost state, in the base |
| `Unwrap.lean` | 41 | 52 | a triple, no later |

Landin's knot has three forms: `landinsKnot_spec` (the functional given claims at `G`),
`wp_landinsKnot` (Iris-Lean's statement, with known claims) and `landinsKnot_total_spec`.
Libraries with no counterpart in Iris-Lean: `TaskQueue.lean` (152 lines, an interface whose tasks
are stored programs), `LockedQueue.lean` (223, a task queue on any lock) and `Mailbox.lean` (193,
a cell of one message, a task queue too).

Not ported: `Iris/HeapLang/Lib/ClairvoyantCoin.lean` and `Iris/HeapLang/Lib/LazyCoin.lean`, which
need prophecy variables (§12).

## 9. Extending the logic

Ghost state of one's own, first-order: a `UCMRA` `A`, owned by name in the base,
`ownBaseNamed γ a` (`Model/Ghost/Named.lean`), at the rank `0`. The library asks
`[Component (GenMap A) S.Base]` and the closed proof writes `heapSig (ExtRes := GenMap A)`, as the
tokens do (`Lib/Token.lean`, `token`). Iris-Lean's algebras are used as they are: `Excl`, `Auth`,
`FracAuth`, the monotone numbers (`Lib/MonoNat.lean`). Ownership by name has the laws and the
proof-mode instances of Iris-Lean's `iOwn` under its names (`ownNamed_valid_op`,
`ownNamed_update_op`; `Model/Logic/Own.lean`), so two elements at one name are combined and
checked by `icombine H₁ H₂ gives %Hv`, and one is split by a pattern.

Higher-order ghost state, whose elements hold propositions: a ghost constructor `F`, owned at a
rank, which the library asks by `[GhostIn F S.GF]` and the closed proof names by `ExtGF`. The test
`Tests/Interface/Var.lean` builds one, a variable that holds a proposition (`VarF`, `Var.alloc`,
`Var.agree`, `Var.update`), and `Tests/Interface/Extended.lean` closes it (`omegaSig`). Saved
propositions are in the core (`S.savedProp`, `Sig.savedProp_alloc`, `Sig.savedProp_update`).

A node of the syntax stands where Iris has a guarded recursive predicate: a proposition that
refers to itself under an invariant. `Examples/RecursiveMailbox.lean` defines one, a mailbox
whose message is a mailbox, in six steps:

1. the fragment, its operations and the positions of their children (`mailboxes`);
2. its algebra, what a node means (`mailboxAlgebra`);
3. its declaration, so that a signature that names it finds it (`mailboxes_algebraFor`);
4. at a signature, its membership and its algebra, as a library asks them;
5. its code and what it means in the user's words (`mailboxCode`, `mailboxCode_means`);
6. at a closed signature, the node by its name (`mailboxSig`).

Steps 4 to 6, in `Examples/RecursiveMailbox.lean`:

```lean
variable {S : Sig} [FragmentIn mailboxes S.nodes] [AlgebraIn S.level mailboxAlgebra]

/-- The code of the mailbox `l`: the formula of its node. -/
abbrev mailboxCode (l : Loc) : S.Code :=
  Code.ofForm (mailboxForm l)

/-- The value `m` is a mailbox: a location whose code has its invariant. -/
abbrev isMailbox (m : Val) : S.iProp :=
  iprop(∃ l : Loc, ⌜m = hl_val(#l)⌝ ∗ inv mailN (mailboxCode l))
```

and

```lean
abbrev mailboxSig : Sig := heapSig (extNodes := .single mailboxes)
```

The theory of nodes: `docs/two-foundations.md` §5.

An ask is a kind of claim with a validity of its own, which says when a claim of the kind is
known. The test `Tests/Model/Formula/Sums.lean` defines one (`facts`), and
`Tests/Interface/Extended.lean` closes a signature with it (`factSig`); the asks of the core are
the calls, the total calls and the stored updates (`Sig.storedUpdate_intro`,
`Sig.storedUpdate_elim`).

Another language. The program logic of `ProgramLogic/` is over Iris-Lean's languages
(`Iris.ProgramLogic.Language`) and program parameters `ProgramG`
(`ProgramLogic/WeakestPre/Core.lean`): a state interpretation and the postcondition of forked
threads. HeapLang's are in `HeapLang/Basic.lean`; a language of one's own starts there, with its
own program parameters, and restates the interface of `HeapLang/Sig/`, which is HeapLang's.

## 10. Closing a program

| Theorem | From | Gives, from every state `σ` |
|---|---|---|
| `Sig.triple_adequacy` | `{{ emp }} e @ S.known ; ⊤ {{ v, RET v; ⌜φ v⌝ }}` | `Adequate e σ φ` |
| `Sig.wp_adequacy` | `⊢ WP e {{ v, ⌜φ v⌝ }}` at what is known | `Adequate e σ φ` |
| `Sig.total_triple_adequacy` | `[{ emp }] e @ S.known ; ⊤ [{ v, RET v; ⌜φ v⌝ }]` | `Adequate e σ φ`, and every run terminates |
| `Sig.twp_total` | `⊢ WP e [{ Φ }]` at what is known | every run terminates |
| `Sig.twpAt_total` | the same, at any knowledge | every run terminates |

`Adequate e σ φ` (`ProgramLogic/WeakestPre/Adequacy.lean`) is Iris-Lean's `adequate` at
`NotStuck`: no reachable thread is stuck, and a value the main thread returns satisfies `φ`. A
triple at every knowledge, or at every generated knowledge, is a case of the premise of
`Sig.triple_adequacy`, given as it is. The forms `Sig.wp_adequacy_pointsTo` and
`Sig.twp_total_pointsTo` start from cells of the initial state. How adequacy is proved:
`docs/two-foundations.md` §6.

## 11. The tactics

`HeapLang/Tactics.lean`, beside `Iris/HeapLang/Tactic.lean`.

| Group | Tactics |
|---|---|
| Same name and use | `wp_pure`, `wp_pures`, `wp_rec`, `wp_lam`, `wp_let`, `wp_seq`, `wp_if`, |
| | `wp_unop`, `wp_binop`, `wp_op`, `wp_proj`, `wp_case`, `wp_match`, `wp_inj`, |
| | `wp_pair`, `wp_closure`, `wp_load`, `wp_store`, `wp_xchg`, `wp_faa`, `wp_free`, |
| | `wp_cmpxchg_suc`, `wp_cmpxchg_fail`, `wp_cmpxchg`, `wp_smart_apply`, `wp_finish`, |
| | `wp_expr_simp`, `iinv`, and the proof mode |
| Differs | `wp_bind` with no argument binds the head redex |
| | `wp_apply` leaves open premises last, postpones side conditions and instances |
| | `wp_alloc` at a count `#n` proves `0 < n` by `omega`, or leaves it last |
| | `wp_value` is Iris-Lean's `wp_value_head` |
| | no step takes a `▷` |
| Only here | `wp_cofix` (`ProgramLogic/WeakestPre/Cofix.lean`), `wp_start` (§6), |
| | `wp_fork`, `pure_step`, `solve_ndisj` |
| Not here | `iloeb`, `inext`, `wp_apply_post`, `wp_apply_raw`, `wp_smart_apply_raw` |

Iris-Lean writes `wp_apply wp_fork` where this package has `wp_fork`. The goals print in Iris-Lean's
notation; `Tests/Interface/Printing.lean` pins them.

## 12. What is not here, and the limits

There is no later modality, so nothing that needs one: later credits, the step-indexed models of
types, guarded fixpoints of propositions (a node stands there, §9), `inv_iff` and the
contractiveness of invariants. There are no prophecy variables, so no `ClairvoyantCoin`, and no
fairness or liveness beyond the termination of the total weakest precondition. Each limit of the
design is a theorem of `Limits/`:

| File | Shows |
|---|---|
| `Limits/Model/Diagonal.lean` | no decoder reads the diagonal of a rank |
| `Limits/Model/NegativeFixpoint.lean` | no proposition assumes its own refutation |
| `Limits/Model/FloorHandle.lean` | a handle does not fit at the rank of its label |
| `Limits/Model/NoRewriteUnderHandle.lean` | codes that read alike have distinct tags |
| `Limits/Model/UpdateLimit.lean` | a stored update runs at what is known only |
| `Limits/Model/WorldUpdate.lean` | a world-relative update has mixed variance |
| `Limits/ProgramLogic/LinkingLimit.lean` | closing a licence asks less than including it |
| `Limits/ProgramLogic/NoSameRankImport.lean` | no import at the same rank |
| `Limits/ProgramLogic/PlainNotKnown.lean` | a plain weakest precondition gives no claim |
| `Limits/ProgramLogic/PlainNotKnownTask.lean` | it does when the claim is free |
| `Limits/ProgramLogic/UnguardedImport.lean` | no import without the guard |

Each file's docstring states its theorem; `docs/two-foundations.md` §6 says what to expect.

## 13. Below the interface

The interface is built on a general weakest precondition, which nothing above needs:
`gwp β d J r g E e Φ` (`ProgramLogic/WeakestPre/WeakestPre.lean`), under a bound `β`, at a
decoder `d` of the claims, against a call specification `J`, at the hypotheses `r g` of
coinduction. `S.gwpAt G r g E e Φ` is it at the signature's bound, the decoder of `G` and the
calls at `G`. Its tests are in `Tests/ProgramLogic/`.

A program verified against a call specification is closed by linking: `CallSpec.pwp_close` and
`CallSpec.pwp_link` (`ProgramLogic/WeakestPre/Link.lean`) hide a library behind its
specification. `Tests/Interface/Linking.lean` does it at a signature (`client_closed`). The model
below, the tower of ranks and the knowledge, is tested in `Tests/Model/`; the theory is in
`docs/two-foundations.md` and `docs/consistent-knowledge.md`.
