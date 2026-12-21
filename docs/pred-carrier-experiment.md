# Should Lantana use `Pred (WorldBelow r)` for `Carrier r`?

**Yes, if the intended meaning of a carrier variable is “a proposition fitting at rank `r`.”** Lean accepts this definition at the original universe level. It gives exactly one representative per fitting proposition. That is the main reason I would choose it for this prototype. It saves almost no source code. If the only goal is a convenient quantifier over fitting propositions, the last experiment below gives that interface on the original model too.

I tested the [theory branch at 960e0f5c](https://github.com/mit-pdos/lantana/tree/960e0f5cce5cd0b05644b057c103bb4f3b426c36/no-step-index) with Lean 4.34.1 and the pinned dependencies. The experiment covers the full `no-step-index` package, including its HeapLang examples. The separate Lantana port was outside the experiment.

## 1. Where the algebra enters the recursion

Write $W_r$ for the resources below rank $r$, and $C_r$ for the type stored as the native payload at rank $r$. The proposed equations are

$$
W_r = B \times \prod_{s<r} GF(C_s),
\qquad C_r = \mathrm{Pred}(W_r).
$$

The possible circularity is worth checking. To build $\mathrm{Pred}(W_r)$, Lean needs the ordered algebra of $W_r$. To build that algebra, Lean needs the algebra of `GF (C s)` for each smaller rank. The existing assumption `[∀ X, UCMRA (GF X)]` supplies one for **any type** `X`. Lean never needs an algebra on `C s` itself. That is where the chain stops.

Here is the actual replacement in [World.lean](https://github.com/mit-pdos/lantana/blob/960e0f5cce5cd0b05644b057c103bb4f3b426c36/no-step-index/NoStepIndex/Model/Tower/World.lean). The original `PiBelow` already takes the previously constructed types as its last argument.

```lean
variable [UCMRA B] [∀ X, UCMRA (GF X)]

def Carrier : I → Type (max u v) :=
  Rank.lt_wf.fix (C := fun _ => Type (max u v)) fun r A =>
    Pred (PiBelow B GF r A)

abbrev WorldBelow (r : I) : Type (max u v) :=
  PiBelow B GF r fun s _ => Carrier B GF s

theorem carrier_eq (r : I) : Carrier B GF r = Pred (WorldBelow B GF r) :=
  Rank.lt_wf.fix_eq _ r
```

There is no extra functoriality or positivity assumption on `GF`. The equation still comes from `fix_eq`. We still need casts, now called `toPred` and `ofPred`, to cross that equality.

## 2. What actually gets simpler

Think of `Pred M` as this project's analogue of Iris's `uPred M`. It packages a predicate with two proofs. Truth implies validity, and truth persists when the resource grows to a valid extension.

Let `π = proj r` drop the upper components, and `ι = sect r` fill them with units. Suppressing casts, the two models give the following readings.

| Operation | Original | Experiment |
|---|---|---|
| `repr r P` at `u` | `P (ι u)` | `P (ι u)` with validity and monotonicity proofs |
| `lift r p` at `w` | `✓ w ∧ ∃ u, u ≼ₒ π w ∧ p u` | `✓ w ∧ p (π w)` |

The original `lift` takes the upward closure because a raw function can fail monotonicity. In the experiment `p` is already upward closed. The guard `✓ w` still matters. An invalid upper component can be invisible to `π`.

The two round trips explain the benefit fully.

1. **Start with a full proposition.** At a valid `w`, reading back `repr r P` gives `P (ι (π w))`. This equals `P w` exactly when `P` fits at `r`, meaning it depends only on the projection among valid worlds. The original already proves this.
2. **Start with a carrier element.** At `u`, restricting its lift gives `✓ (ι u) ∧ p (π (ι u))`. This reduces to `✓ u ∧ p u`, then to `p u` by `p.holds_valid`. Hence the new unconditional theorem.

```lean
theorem lift_repr (hP : Fits r P) : lift r (repr r P) = P
@[simp] theorem repr_lift (r : I) (p : Carrier B GF r) :
    repr r (lift r p) = p
```

In `PredChecks.lean` I proved both inverse laws for the maps between `Carrier B GF r` and `{P : IProp I B GF // Fits r P}` at arbitrary rank. In particular, `lift r p = lift r q` implies `p = q`. For an arbitrary full proposition, `lift r (repr r P)` remains `floor r P`. The rank restriction still applies.

## 3. A difference a formula can observe

On the original branch consider the raw predicates `p u := True` and `q u := (u = unit)`. They differ at any nonunit resource. Their lifts agree because the unit lies below every projection, so both lifts hold at every valid world. I constructed a nonunit resource in the actual rank-zero HeapLang model using a heap authority component.

I compiled the **same formula** in both versions, using the example's existing name `Raw` for its carrier.

```lean
def canonical : Code level :=
  Code.«forall» (El := El) .carrier fun x : Raw =>
    Code.pure (repr (0 : Ordinal.{0}) (lift 0 x) = x)
```

For every knowledge `G`, Lean proves that `level.eval G canonical.form` equals `iprop(False)` on the original and `iprop(True)` on the experiment. If the original formula held, both distinct predicates would equal the same re-encoding. In the experiment `repr_lift` proves every instance.

This is a semantic change for clients that inspect codes. It applies to native payloads only. The existing `equal_reading_distinct_tags` counterexample still compiles. A native `emp` and a syntax tree for `emp ∗ emp` can still have different registry tags.

### Exactly which raw codes disappear?

There is a precise answer *inside the old world*. Define `norm p := repr r (lift r p)`. In `RawNormalized.lean` I proved

```lean
lift r (norm p) = lift r p
norm (norm p) = norm p
norm p = norm q ↔ lift r p = lift r q
norm p = p ↔ ∃ P : Pred (WorldBelow B GF r), P.holds = toFun p
```

So the original already has a normalization operation. Its fixed points are exactly the valid, upward-closed predicates. This explains both the redundancy in the old carrier and why the new definition is natural. This is a local result about one world. Rebuilding the tower changes the argument of `GF` at every rank, and an arbitrary `GF` can observe that argument. I make no claim of an isomorphism between the two entire towers.

### What if users only want semantic binders?

I checked both `∀` and `∃` with the actual HeapLang formula constructors. Let `AtZero := {P : WProp // Fits 0 P}`.

- **With `Pred`**, an arbitrary body `f : Raw → Code level` may be quantified equivalently over `P : AtZero` using `f (repr 0 P.val)`. This works even if `f` inspects its argument's identity.
- **On either version**, accept a body `f : AtZero → Code level`. Implement the binder with the existing `.carrier` and pass the body `read x := ⟨lift 0 x, fits_lift 0 x⟩`. Every `P : AtZero` occurs because `read (repr 0 P.val) = P`. Repetitions have no effect on either quantifier.

The second interface is implemented in `SemanticBinders.lean` and compiled unchanged on both trees. It is enough if users always go through the semantic interface. The first result is stronger because it justifies the reading of the underlying carrier binder itself.

## 4. The migration and its size

The carrier patch changes executable Lean definitions or proofs in **six files**. Five more Lean files have comment changes only. The patch also updates documentation, counts and the obsolete `toFun` naming exception.

| File | What actually changed | Lines before → after |
|---|---|---:|
| `Model/Tower/World.lean` | Move algebra assumptions into the recursion and maps, update casts | 322 → 326 |
| `Model/Tower/Fits.lean` | Package the two proofs in `repr`, remove upward closure from `lift`, prove the new inverse | 317 → 315 |
| `Model/Tower/Floor.lean` | One rewrite proves `floor_holds_sect` | 56 → 51 |
| `Model/Ghost/Labels.lean` | Make the algebra instances available to `LabelAt` and `Label` | 184 → 185 |
| `Model/InvTower/Registry.lean` | Annotate three ambiguous uses of `•` | 318 → 320 |
| `Examples/Model/Ghost/Worlds.lean` | Add the missing algebra assumptions to two type-level examples | 207 → 208 |

The real technical cost is that **the type of a carrier now depends on the chosen algebra instances**. Lean first reported a missing `UCMRA B` at `LabelAt`. Generic code that only names a carrier needs the instances in scope too. In three registry lemmas a left-operand annotation such as `(enAt E₁ r : RegF (LabelAt B GF U r))` restored elaboration. The underlying registry arguments stayed the same.

The proof body of `lift_repr` fell from 13 lines to 4, and `floor_holds_sect` from 6 to 1. Adding the fields to `repr`, proving the other inverse and plumbing instances absorbed the savings. Across the review guide's 153 files, the core went from 14,115 to 14,114 lines and the examples from 10,185 to 10,186. **Both totals are 24,300 lines** before the optional performance patch.

The work in `Fits.wand`, `Fits.bupd` and the separating conjunction proof concerns how full worlds split and extend. It remains. The knowledge construction, world satisfaction, WP/RWP rules and task proofs required no proof changes. In particular, canonical native predicates do not make more same-rank WPs fit.

## 5. Lean performance and validation

I timed fresh package builds with shared warm dependencies, six Lean threads and the order reversed in the second pair. Each build rebuilt 154 modules including the umbrella module.

| Order | Raw carrier | Predicate carrier | Increase |
|---|---:|---:|---:|
| Raw first | 62.72 s | 76.15 s | 21.4% |
| Predicate first | 66.44 s | 77.53 s | 16.7% |
| Predicate first, both with scoped instances | 63.96 s | 68.06 s | 6.4% |

The first two pairs show a 19% increase in mean elapsed time. I tested a small mitigation in the HeapLang formula example world, where the base and ghost family are concrete.

```lean
scoped instance (priority := high) baseAlg : UCMRA Base := inferInstance
scoped instance (priority := high) ghostAlg (X : Type 1) : UCMRA (GF X) := inferInstance
```

These names let Lean reuse the existing instances in that scope. The separate patch applies to either carrier. The last row is one paired measurement, so treat it as preliminary. I also measured Lean's internal heartbeat counts in synchronous copies of individual modules. The percentages compare the predicate carrier with the raw one in each configuration.

| Module | Default | Both with scoped instances |
|---|---:|---:|
| `Model/Tower/Fits` | +2.4% | +2.4% |
| `Model/Tower/Floor` | −18.6% | −18.6% |
| `Examples/ProgramLogic/Formula/World` | +59.4% | +0.3% |
| `Examples/ProgramLogic/Formula/PlainNotKnown` | +69.7% | +0.1% |
| `Examples/ProgramLogic/Modules/QueueLink` | +71.5% | +9.9% |
| `Examples/Model/Ranks/RankInference` | +61.6% | +61.6% |

The scoped change helps the examples that use that world. Other concrete worlds still deserve attention. These measurements support an instance inference cost in the examples, without isolating every source of the slowdown.

**Both predicate variants passed all seven repository checks** including the layering, documentation, lint, naming and axiom audits. There were six expected lint findings, no new axioms and no uses of `sorryAx`. No heartbeat limit was raised. I verified the patches on fresh copies against the tested source.

## Recommendation

I would use the predicate carrier for the theory review. It lets the guide say quite literally that a native payload is a proposition on the smaller world, and makes that statement true even for higher-order clients inspecting the payload. I would keep the scoped instances in a separate change, since they also help the baseline. If preserving compatibility with arbitrary raw-code clients matters more, keep the original tower and expose the semantic binders. The attached kit contains both options and their proofs.
