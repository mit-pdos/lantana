import CallStudy.ParkHeap
import NoStepIndex.Examples.LandinsKnot

/-! # Parked proofs: recursion through the store with exclusive tokens

The factorial by Landin's knot, the program of `Examples/LandinsKnot.lean`, against the operations
of parked proofs with exclusive tokens: no invariant, no `known`, no persistent token. The proof of
the tied function captures the cell of the knot, `l ↦ knot l`. Each run loads the cell, and at that
step parks the same proof again, with the cell in it, for a new token. The entry that is parked is
the coinduction hypothesis (`knot_entry`), which `calls` allows since a parked entry is at the
guarded hypotheses. The contract returns a token, so that a caller can call again.

What a single exclusive token gives is one entry at a time into the stored proof:
- Activations may overlap once the running one has parked again. Here every recursive call is made
  while its caller is suspended in the evaluation context.
- Between the handoff and the load no token exists. A second caller that reaches the function in
  that window has nothing to hand off, and only a wait in the program excludes it. An invariant
  that holds the token does not help: a caller takes the token at its own step, and it has no entry
  to park in its place.
- What the entry captures is not available to the caller while the function runs, nor to anybody
  until the function parks or returns it. The contract could return a resource of the entry, but
  then the entry could not be parked again.
- If all that the entry captures is persistent, whoever knows the proof parks copies, one for each
  call. A persistent token is needed when a caller meets a stored function whose proof it does not
  know, and the number of concurrent callers is not bounded in advance.

Comparison with `HeapLang/Lib/LandinsKnot.lean` and `Examples/LandinsKnot.lean`: there the
invariant of the cell stores codes of known triples, the tied function is known by its first step,
and the specification of the functional is stated at every knowledge. The specification is
duplicable, so nothing is returned. Here the statements are a contract, `interp`, whose
postcondition returns the token, and one entry; the points-to is owned and not shared. The package
separates the knot from the functional; here the factorial is proved inside the knot.

## Main statements
`load_park`, `knot_entry`, `main_wp`, `main_adequate` -/
noncomputable section
namespace NoStepIndex.CallStudy.ParkKnot
open Iris BI Iris.ProofMode Iris.Std Iris.Std.LawfulSet
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State)
open HeapLangNotation
open Ordinals Park ParkCalls
open ParkHeap (Base GF WProp Config D)
open ParkSwitch (tokens)
open HeapLang.LandinsKnot (landinsKnot)
open Examples.LandinsKnot (factorial factF main)

/-- The function that `landinsKnot` ties: it calls the functional at the content of its own cell.
An abbreviation, so that it is the closure that the program stores. -/
abbrev knot (l : Loc) : Val := hl_val(λ x, &factF (!#l) x)

variable {tk : Tokens Base GF Val}

/-- What a call at `n` returns: the factorial, and a token for the next call. -/
abbrev result (tk : Tokens Base GF Val) (f : Val) (n : Nat) (u : Val) : WProp :=
  iprop(⌜u = hl_val(#(factorial n : Int))⌝ ∗ ∃ m, tk.tok m f)

/-- The contract `f`: a call of `f` at a natural number returns the factorial and a token for `f`.
The cell of the knot is not mentioned. -/
abbrev interp (tk : Tokens Base GF Val) (f : Val) (x : Config) : WProp :=
  iprop(∃ n : Nat, ⌜x.1 = ⊤ ∧ x.2.1 = hl(&f #(n : Int))⌝ ∗ ∀ u, result tk f n u -∗ x.2.2 u)

variable {β : Bound Ordinal.{0}} {J : CallSpec Base GF Exp Val} {r g : Config → WProp}

/-- Call the function whose token is held. -/
theorem call_wp (hJ : calls β D tk (interp tk) ≤ J) (f : Val) (n m : Nat) {Φ : Val → WProp} :
    tk.tok m f ∗ (∀ u, result tk f n u -∗ Φ u) ⊢ gwp β D J r g ⊤ hl(&f #(n : Int)) Φ := by
  iintro ⟨Ht, HΦ⟩
  iapply tok_entry hJ rfl $$ Ht
  iexists n
  iframe HΦ
  ipureintro
  exact ⟨rfl, rfl⟩

/-- Load the content of the cell and park the entry of the knot, which takes the cell with it. The
entry is given as what it is proved from: the cell. -/
theorem load_park (hJ : calls β D tk (interp tk) ≤ J) (l : Loc) {Φ : Val → WProp}
    (hentry : l ↦ knot l ⊢ entry (interp tk) (gwpConf β D J g g) (knot l)) :
    l ↦ knot l ∗ (∀ m, tk.tok m (knot l) -∗ Φ (knot l)) ⊢ gwp β D J r g ⊤ hl(!#l) Φ := by
  refine Entails.trans ?_ (gwp_park_after (E₂ := ⊤) hJ rfl)
  iintro ⟨Hl, HΦ⟩
  imodintro
  wp_load
  imodintro
  iexists knot l
  isplitl [Hl]
  · iapply hentry $$ Hl
  iintro %m Ht
  imodintro
  iapply HΦ $$ Ht

/-- The entry of the knot. It captures the cell, exclusively. Its proof is by coinduction on the
configurations that the contract allows: at the load of its own cell it parks itself again. -/
theorem knot_entry (hJ : calls β D tk (interp tk) ≤ J) (l : Loc) :
    l ↦ knot l ⊢ entry (interp tk) (gwpConf β D J r g) (knot l) := by
  refine forall_intro fun x => wand_intro ?_
  refine gwp_cofix (l := fun x => iprop(l ↦ knot l ∗ interp tk (knot l) x))
    (E := x.1) (e := x.2.1) (Φ := x.2.2) fun g' _ hself x => ?_
  obtain ⟨E, e, Φ⟩ := x
  iintro ⟨Hl, %n, %h, HΦ⟩
  obtain ⟨rfl, rfl⟩ := h
  wp_rec
  wp_bind (!_)
  iapply load_park hJ l (forall_intro fun x => wand_intro ((hself x).trans gwp_base))
  iframe Hl
  iintro %m Ht
  -- From here on the function is a value with a token; its code is not looked at.
  generalize knot l = f
  unfold factF
  cases n with
  | zero =>
    wp_pures
    iapply HΦ
    isplitr
    · ipureintro
      rfl
    · iexists m
      iexact Ht
  | succ k =>
    have hdec : ((k + 1 : Nat) : Int) - 1 = k := by omega
    wp_pures
    isimp only [hdec]
    wp_bind (&f _)
    iapply call_wp hJ f k m
    iframe Ht
    iintro %u ⟨%hu, Ht⟩
    subst hu
    wp_pures
    iapply HΦ
    isplitr
    · ipureintro
      rw [factorial, Int.natCast_mul]
    · iexact Ht

theorem main_wp :
    ⊢ pwp β D (calls β D tk (interp tk)) ⊥ ⊤ main (fun v => iprop(⌜v = hl_val(#120)⌝)) := by
  unfold main landinsKnot
  wp_pures
  wp_alloc l with Hl
  wp_store
  wp_bind (!_)
  iapply load_park (CallSpec.le_refl _) l (knot_entry (CallSpec.le_refl _) l)
  iframe Hl
  iintro %m Ht
  iapply call_wp (CallSpec.le_refl _) (knot l) 5 m
  iframe Ht
  iintro %u ⟨%hu, -⟩
  ipureintro
  exact hu

/-- The factorial by Landin's knot is safe from every state and returns `120` if it returns. No
hypothesis is left. -/
theorem main_adequate (σ : State) : Adequate main σ (fun v => v = hl_val(#120)) :=
  ParkHeap.adequate_of_interp (β := .rank Rank.zero) (fun γ => interp (tokens γ)) fun _ => main_wp

end NoStepIndex.CallStudy.ParkKnot
