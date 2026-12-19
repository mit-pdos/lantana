module

public import NoStepIndex.Examples.Sig.Total

/-! # The adequacy forms at a signature

Each form of adequacy of `HeapLang/Sig/Adequacy.lean`, at every signature: of the weakest
precondition at what is known, and of the total one at a knowledge and at what is known, from no
assertion and from the points-to assertions of locations that the initial state holds.

A program that loads a location it has not allocated, `load l`, returns what the initial state
holds there, from the points-to assertion that adequacy gives (`load_adequate`), and terminates
(`load_terminates`); the countdown of `Examples/Sig/Total.lean` terminates from every state that
holds a natural number at its cell, by its total triple at a knowledge
(`countdown_terminatesAt`). A program that allocates its cell and loads it returns what it
stored, from every state (`allocLoad_adequate`), and terminates, at every knowledge
(`allocLoad_terminatesAt`); the total form at what is known from no assertion is used by the
other tests of `Examples/Sig/` (`Sig.twp_total`).

## Main statements
`load_adequate`, `load_terminates`, `countdown_terminatesAt`, `allocLoad_adequate`,
`allocLoad_terminatesAt` -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Examples.Interface.Adequacy
open Iris Iris.BI Iris.ProofMode
open Iris.ProgramLogic Iris.ProgramLogic.Language
open Iris.HeapLang (Loc Exp Val State)
open HeapLangNotation
open scoped Sig

variable {S : Sig}

/-! ## A location of the initial state -/

/-- Load the location `l`. -/
def load (l : Loc) : Exp := hl(!#l)

/-- At every knowledge, the load from `l ↦ v` returns `v`. -/
theorem load_wpAt (G : S.Know) (l : Loc) (v : Val) :
    l ↦ v ⊢ WP (load l) @ G ; ⊤ {{ w, ⌜w = v⌝ }} := by
  iintro Hl
  unfold load
  wp_load
  ipureintro; rfl

/-- At every knowledge, the load from `l ↦ v` terminates and returns `v`. -/
theorem load_twpAt (G : S.Know) (l : Loc) (v : Val) :
    l ↦ v ⊢ WP (load l) @ G ; ⊤ [{ w, ⌜w = v⌝ }] := by
  iintro Hl
  unfold load
  wp_load
  ipureintro; rfl

/-- The points-to assertion that adequacy gives at the location `l`, which the state `σ` holds
at `v`. -/
theorem initial_pointsTo {σ : State} {l : Loc} {v : Val} (hσ : σ.get? l = some (some v)) :
    ([∗list] l' ∈ [l], ∃ o, ⌜σ.get? l' = some o⌝ ∗ pointsTo l' (DFrac.own 1) o) ⊢
      (l ↦ v : S.iProp) := by
  iintro Hls
  icases BigSepL.bigSepL_singleton.1 $$ Hls with ⟨%o, %ho, Hl⟩
  rw [hσ] at ho
  cases ho
  iexact Hl

/-- The list of the one location `l` has no duplicate. -/
theorem initial_nodup (l : Loc) : [l].Nodup := List.nodup_cons.2 ⟨List.not_mem_nil, .nil⟩

/-- A state that holds a value at `l` allocates every location of the list of `l`. -/
theorem initial_allocated {σ : State} {l : Loc} {v : Val} (hσ : σ.get? l = some (some v)) :
    ∀ l' ∈ [l], σ.get? l' ≠ none := fun l' hl' => by
  rw [List.mem_singleton.1 hl', hσ]; exact Option.some_ne_none _

/-- At every signature, from every state that holds `v` at `l`, no thread of `load l` gets stuck,
and the main thread returns `v`. -/
theorem load_adequate (S : Sig) {σ : State} {l : Loc} {v : Val}
    (hσ : σ.get? l = some (some v)) : Adequate (load l) σ (fun w => w = v) :=
  Sig.wp_adequacy_pointsTo (S := S) (initial_nodup l) (initial_allocated hσ)
    ((initial_pointsTo hσ).trans (load_wpAt S.known l v))

/-- At every signature, from every state that holds a value at `l`, `load l` terminates. -/
theorem load_terminates (S : Sig) {σ : State} {l : Loc} {v : Val}
    (hσ : σ.get? l = some (some v)) : Relation.StronglyNormalizing ErasedStep ([load l], σ) :=
  Sig.twp_total_pointsTo (S := S) (initial_nodup l) (initial_allocated hσ)
    ((initial_pointsTo hσ).trans (load_twpAt S.known l v))

/-- At every signature and knowledge, from every state that holds the natural number `n` at `l`,
the countdown of the cell terminates, by its total triple at the knowledge. -/
theorem countdown_terminatesAt (S : Sig) (G : S.Know) {σ : State} {l : Loc} (n : Nat)
    (hσ : σ.get? l = some (some hl_val(#(n : Int)))) :
    Relation.StronglyNormalizing ErasedStep ([hl(v(&Total.countdown) #l)], σ) :=
  Sig.twpAt_total_pointsTo (G := G) (Φ := fun _ => iprop(True)) (initial_nodup l)
    (initial_allocated hσ) <| by
      iintro Hls
      ihave Hl := initial_pointsTo hσ $$ Hls
      wp_apply Total.countdown_spec n l $$ Hl with -
      itrivial

/-! ## A closed program -/

/-- Allocate a cell holding `#1` and load it. -/
def allocLoad : Exp := hl(let l := ref(#1); !l)

/-- At every signature, from every state, no thread of the program gets stuck, and the main thread
returns `#1`. -/
theorem allocLoad_adequate (S : Sig) (σ : State) :
    Adequate allocLoad σ (fun v => v = hl_val(#1)) :=
  Sig.wp_adequacy (S := S) (by
    unfold allocLoad
    wp_alloc l with Hl
    wp_pures
    wp_load
    ipureintro; rfl) σ

/-- At every signature and knowledge, the program terminates from every state. -/
theorem allocLoad_terminatesAt (S : Sig) (G : S.Know) (σ : State) :
    Relation.StronglyNormalizing ErasedStep ([allocLoad], σ) :=
  Sig.twpAt_total (G := G) (Φ := fun _ => iprop(True)) (by
    unfold allocLoad
    wp_alloc l with Hl
    wp_pures
    wp_load
    itrivial) σ

end Examples.Interface.Adequacy
end NoStepIndex

end
