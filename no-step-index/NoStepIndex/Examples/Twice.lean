module

public import NoStepIndex.HeapLang.Sig.Triple
public import NoStepIndex.HeapLang.Sig.Standard
public import NoStepIndex.HeapLang.Tactics

/-! # Twice: a function applied twice

`twice f x` applies `f` to `x`, then to its result. Its specification takes that of `f` once, as
Iris writes it: in its precondition, the persistent triple of `f` from each stage `P k` of a
family to the next, at the knowledge of the specification (`twice_spec`). Four clients, each
adequate from every state:
- a pure `f`, a callback that calls `twice` itself: `twice addTwo #0 + #1` returns `#5`
  (`twiceClient_spec`, `twiceClient_adequate`);
- a stateful `f`, which adds one to a cell: from `0`, the cell holds `2` (`tickClient_spec`,
  `tickClient_adequate`);
- `twice` stored in a cell, loaded and called at `incr` from `0`, and again: `#4`
  (`storedClient_spec`, `storedClient_adequate`);
- the claim of `twice` at `incr`, weakened by the consequence into a claim from no precondition,
  with an integer above the argument (`twice_known_above`), runs: from `0`, above `0`
  (`aboveClient_spec`, `aboveClient_adequate`).
The two clients of the stored claims are triples at every generated knowledge, where a known claim
is a claim of the knowledge (`Sig.known_le`).

Iris keeps a stored function with its triple in the invariant of the cell,
`inv N (∃ t, r ↦ t ∗ □ ∀ f x, {{ … }} t f x {{ … }})`, the load that reads the cell taking off the
later under which the invariant gives the triple. Here the invariant keeps the known triple claim
of the function (`twiceCell`), which runs at what is known (`Sig.known_wp_triple`), and its
precondition, a code, holds the known triple claims of `f` where Iris has the triple of `f`
(`twiceClaim`). The claim of `twice` is known by its first step, after which the claims of `f`
that the knowledge holds run as the triple of `f` does in `twice_spec` (`twice_known`).

## Main statements
`twice_spec`, `twiceClient_adequate`, `tickClient_adequate`, `twice_known`,
`storedClient_adequate`, `twice_known_above`, `aboveClient_adequate` -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Examples.Twice
open Iris Iris.BI Iris.ProofMode
open Iris.ProgramLogic Iris.ProgramLogic.Language
open Iris.HeapLang (Loc Exp Val State)
open HeapLangNotation
open scoped Sig

/-- Apply `f` to `x`, then to the result. -/
def twice : Val := hl_val(λ f x, f (f x))

variable {S : Sig}

/-! ## The specification -/

/-- From the triple of `f` from each stage `P k` to the next, `twice f x` runs from `P n x` and
returns `z` with `P (n + 2) z`. -/
theorem twice_spec (P : Int → Val → S.iProp) (f x : Val) (n : Int) {G : S.Know}
    {E : NSet Name} :
    {{ (□ ∀ (k : Int) (y : Val), {{ P k y }} hl(v(&f) v(&y)) @ G ; E
          {{ z, RET z; P (k + 1) z }}) ∗ P n x }}
      hl(v(&twice) v(&f) v(&x)) @ G ; E {{ z, RET z; P (n + 2) z }} := by
  wp_start
  iintro %Φ ⟨#Hf, HP⟩ HΦ
  wp_rec
  wp_pures
  wp_apply Hf $$ HP with %y HP
  wp_apply Hf $$ HP with %z HP
  rw [show n + 1 + 1 = n + 2 by omega]
  iapply HΦ $$ HP

/-! ## A pure function: a callback that calls `twice` -/

/-- Add one. -/
def incr : Val := hl_val(λ x, x + #1)

/-- Add two, by `twice incr`. -/
def addTwo : Val := hl_val(λ x, v(&twice) v(&incr) x)

/-- The triple of `incr` at every integer, at every knowledge and mask. -/
theorem incr_spec {G : S.Know} {E : NSet Name} :
    ⊢@{S.iProp} □ ∀ (k : Int) (y : Val), {{ ⌜y = hl_val(#k)⌝ }} hl(v(&incr) v(&y)) @ G ; E
      {{ z, RET z; ⌜z = hl_val(#((k + 1 : Int)))⌝ }} := by
  iintro !> %k %y !> %Φ %hy HΦ
  subst hy
  wp_rec
  wp_pures
  iapply HΦ
  ipureintro
  rfl

/-- The triple of `addTwo` from `2 k` to `2 (k + 1)`: `twice_spec` at `incr`. -/
theorem addTwo_spec {G : S.Know} {E : NSet Name} :
    ⊢@{S.iProp} □ ∀ (k : Int) (y : Val), {{ ⌜y = hl_val(#((2 * k : Int)))⌝ }}
      hl(v(&addTwo) v(&y)) @ G ; E {{ z, RET z; ⌜z = hl_val(#((2 * (k + 1) : Int)))⌝ }} := by
  iintro !> %k %y !> %Φ %hy HΦ
  wp_rec
  wp_apply twice_spec (fun k y => iprop(⌜y = hl_val(#k)⌝)) incr y (2 * k) $$ [] with %z %hz
  · iframe %hy
    iapply incr_spec
  iapply HΦ
  ipureintro
  rw [hz]
  congr 2
  omega

/-- `twice` with the callback `addTwo`, from `0`, then one more. -/
def twiceClient : Exp := hl(v(&twice) v(&addTwo) #0 + #1)

/-- The client returns `5`. -/
theorem twiceClient_spec : {{ emp }} twiceClient {{ v, RET v; ⌜v = hl_val(#5)⌝ }} := by
  wp_start
  iintro %Φ - HΦ
  unfold twiceClient
  wp_apply twice_spec (fun k y => iprop(⌜y = hl_val(#((2 * k : Int)))⌝)) addTwo hl_val(#0) 0 $$ []
    with %z %hz
  · isplitr
    · iapply addTwo_spec
    · ipureintro
      rfl
  rw [hz]
  wp_pures
  iapply HΦ
  ipureintro
  rfl

/-- From every state, the client returns `5`. -/
theorem twiceClient_adequate (σ : State) :
    Adequate twiceClient σ (fun v => v = hl_val(#5)) :=
  Sig.triple_adequacy (twiceClient_spec (S := heapSig)) σ

/-! ## A stateful function -/

/-- Add one to the cell `l`. -/
def tick (l : Loc) : Val := hl_val(λ _, faa(#l, #1))

/-- Allocate a cell holding `0`, tick it twice, read it. -/
def tickClient : Exp := hl(let l := ref(#0); v(&twice) (λ _, faa(l, #1)) #(); !l)

/-- The client returns `2`: the stage `k` of the cell is that it holds `k`. -/
theorem tickClient_spec : {{ emp }} tickClient {{ v, RET v; ⌜v = hl_val(#2)⌝ }} := by
  wp_start
  iintro %Φ - HΦ
  unfold tickClient
  wp_alloc l with Hl
  wp_pures
  rw [show hl_val(λ _, faa(#l, #1)) = tick l from rfl]
  wp_apply twice_spec (fun k _ => iprop(l ↦# k)) (tick l) hl_val(#()) 0 $$ [Hl] with %_ Hl
  · iframe Hl
    iintro !> %k %y !> %Ψ Hl HΨ
    wp_rec
    wp_faa
    iapply HΨ $$ Hl
  wp_pures
  wp_load
  iapply HΦ
  ipureintro
  rfl

/-- From every state, the client returns `2`. -/
theorem tickClient_adequate (σ : State) : Adequate tickClient σ (fun v => v = hl_val(#2)) :=
  Sig.triple_adequacy (tickClient_spec (S := heapSig)) σ

/-! ## `twice` stored in a cell -/

section Stored
variable (p : Int → Val → S.Code) {P : Int → Val → S.Know → S.iProp}
  [∀ k y, (p k y).Means (P k y)]

/-- The claim of `t` at `f`, `x` and `n`, the specification of `twice` with the codes `p`: from
the known triple claims of `f` from each stage to the next, and `p n x`, the call `t f x`
returns `z` with `p (n + 2) z`. -/
abbrev twiceClaim (t f x : Val) (n : Int) : S.Claim :=
  S.tripleClaim ⊤ hl(v(&t) v(&f) v(&x))
    code((□ ∀ (k : Int) (y : Val), known({{ p k y }} hl(v(&f) v(&y)) {{ z, p (k + 1) z }})) ∗
      p n x)
    fun z => p (n + 2) z

/-- The claim of `twice` is known at every function, argument and stage, by its first step: the
claims of `f` that the knowledge holds run as the triple of `f` in `twice_spec`. -/
theorem twice_known (f x : Val) (n : Int) : ⊢ known(twiceClaim p twice f x n) := by
  refine Sig.known_intro_pure_step_triple fun G _ => ?_
  iintro - ⟨#Hf, HP⟩
  wp_pures
  ihave Hk := Hf $$ %n %x
  wp_apply Sig.known_wp_triple $$ Hk HP with %y HP
  ihave Hk := Hf $$ %(n + 1) %y
  wp_apply Sig.known_wp_triple $$ Hk HP with %z HP
  rw [show n + 1 + 1 = n + 2 by omega]
  iexact HP

/-- The namespace of the cell. -/
abbrev twiceN : Namespace := nroot.@"twice"

/-- The cell `r` holds a function with the claims of `twice` at every function, argument and
stage. -/
abbrev twiceCell (r : Loc) : S.Code :=
  code(∃ t : Val, r ↦ t ∗ □ ∀ (f x : Val) (n : Int), known(twiceClaim p t f x n))

end Stored

/-- The stage `k` of a value: it is the integer `k`, the code of the stages of `incr`. -/
abbrev intStage (k : Int) (y : Val) : S.Code := code(⌜y = hl_val(#k)⌝)

/-- The claim of `incr` from each stage to the next is known, by its first step. -/
theorem incr_known (k : Int) (y : Val) :
    ⊢ known({{ intStage (S := S) k y }} hl(v(&incr) v(&y)) {{ z, intStage (k + 1) z }}) := by
  refine Sig.known_intro_pure_step_triple fun G _ => ?_
  iintro - %hy
  subst hy
  wp_pures
  ipureintro
  rfl

/-- The consequence: the claim of `twice` at `incr` and `n` gives the claim of the call from no
precondition, which returns an integer above `n`: the claims of `incr` are known. -/
theorem twice_known_above (n : Int) :
    ⊢ known(twiceClaim intStage twice incr hl_val(#n) n) -∗
      known(WP hl(v(&twice) v(&incr) #n) {{ z, ⌜∃ m : Int, z = hl_val(#m) ∧ n < m⌝ }}) :=
  Sig.known_consequence_triple fun G _ => by
    iintro -
    imodintro
    isplitr
    · isplitr
      · iintro !> %k %y
        iapply Sig.known_le
        iapply incr_known
      · ipureintro
        rfl
    · iintro %z %hz
      imodintro
      ipureintro
      exact ⟨n + 2, hz, by omega⟩

/-- `twice incr` from `0`. -/
def aboveClient : Exp := hl(v(&twice) v(&incr) #0)

/-- The client returns an integer above `0`, at every generated knowledge: the weakened claim
runs. -/
theorem aboveClient_spec {G : S.Know} [S.Generated G] :
    {{ emp }} aboveClient @ G ; ⊤ {{ z, RET z; ⌜∃ m : Int, z = hl_val(#m) ∧ 0 < m⌝ }} := by
  wp_start
  iintro %Φ - HΦ
  unfold aboveClient
  ihave Hk := twice_known (S := S) intStage incr hl_val(#0) 0
  ihave Hc := twice_known_above 0 $$ Hk
  ihave Hc := Sig.known_le (G := G) _ $$ Hc
  wp_apply Sig.known_wp $$ Hc with %z %hz
  iapply HΦ
  ipureintro
  exact hz

/-- From every state, the client returns an integer above `0`. -/
theorem aboveClient_adequate (σ : State) :
    Adequate aboveClient σ (fun z => ∃ m : Int, z = hl_val(#m) ∧ 0 < m) :=
  Sig.triple_adequacy (aboveClient_spec (S := heapSig)) σ

/-- Store `twice` in a cell, then call what the cell holds at `incr`, from `0`, and again. -/
def storedClient : Exp :=
  hl(let r := ref(v(&twice)); (!r) v(&incr) ((!r) v(&incr) #0))

/-- The client returns `4`, at every generated knowledge: each call runs the claim of the
function loaded from the cell, from the known claims of `incr`. -/
theorem storedClient_spec {G : S.Know} [S.Generated G] :
    {{ emp }} storedClient @ G ; ⊤ {{ v, RET v; ⌜v = hl_val(#4)⌝ }} := by
  wp_start
  iintro %Φ - HΦ
  unfold storedClient
  wp_alloc r with Hr
  wp_pures
  imod Sig.inv_alloc twiceN (twiceCell intStage r) $$ [Hr] with #Hinv
  · iexists twice
    iframe Hr
    iintro !> %f %x %n
    iapply Sig.known_le
    iapply twice_known
  wp_bind (!_)
  iinv Hinv with ⟨%t, Hr, #Ht⟩ Hclose
  wp_load
  imod Hclose $$ [Hr]
  · iexists t
    iframe Hr Ht
  imodintro
  ihave Hc := Ht $$ %incr %hl_val(#0) %0
  wp_apply Sig.known_wp_triple $$ Hc [] with %z %hz
  · isplitr
    · iintro !> %k %y
      iapply Sig.known_le
      iapply incr_known
    · ipureintro
      rfl
  wp_bind (!_)
  iinv Hinv with ⟨%t', Hr, #Ht'⟩ Hclose
  wp_load
  imod Hclose $$ [Hr]
  · iexists t'
    iframe Hr Ht'
  imodintro
  ihave Hc' := Ht' $$ %incr %z %2
  wp_apply Sig.known_wp_triple $$ Hc' [] with %w %hw
  · isplitr
    · iintro !> %k %y
      iapply Sig.known_le
      iapply incr_known
    · ipureintro
      exact hz
  iapply HΦ
  ipureintro
  exact hw

/-- From every state, the client returns `4`. -/
theorem storedClient_adequate (σ : State) : Adequate storedClient σ (fun v => v = hl_val(#4)) :=
  Sig.triple_adequacy (storedClient_spec (S := heapSig)) σ

end Examples.Twice
end NoStepIndex

end
