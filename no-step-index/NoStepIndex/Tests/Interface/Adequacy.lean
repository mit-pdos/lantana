module

public import NoStepIndex.Tests.Interface.Total

/-! # The adequacy forms at a signature

The forms of adequacy of `HeapLang/Sig/Adequacy.lean` that the case studies do not use: from the
points-to assertions of the initial state, partial and total (`load_adequate`,
`countdown_terminatesAt`), and the total one at a knowledge (`allocLoad_terminatesAt`). -/

@[expose] public noncomputable section

namespace NoStepIndex
namespace Tests.Interface.Adequacy
open Iris Iris.BI Iris.ProofMode
open Iris.ProgramLogic Iris.ProgramLogic.Language
open Iris.HeapLang (Loc Exp Val State)
open HeapLangNotation
open scoped Sig

variable {S : Sig}

/-! ## A location of the initial state -/

/-- Load the location `l`. -/
def load (l : Loc) : Exp := hl(!#l)

theorem load_wpAt (G : S.Know) (l : Loc) (v : Val) :
    l ↦ v ⊢ WP (load l) @ G ; ⊤ {{ w, ⌜w = v⌝ }} := by
  iintro Hl
  unfold load
  wp_load
  ipureintro; rfl

theorem load_twpAt (G : S.Know) (l : Loc) (v : Val) :
    l ↦ v ⊢ WP (load l) @ G ; ⊤ [{ w, ⌜w = v⌝ }] := by
  iintro Hl
  unfold load
  wp_load
  ipureintro; rfl

/-- The points-to assertion that adequacy gives at `l`. -/
theorem initial_pointsTo {σ : State} {l : Loc} {v : Val} (hσ : σ.get? l = some (some v)) :
    ([∗list] l' ∈ [l], ∃ o, ⌜σ.get? l' = some o⌝ ∗ pointsTo l' (DFrac.own 1) o) ⊢
      (l ↦ v : S.iProp) := by
  iintro Hls
  icases BigSepL.bigSepL_singleton.1 $$ Hls with ⟨%o, %ho, Hl⟩
  rw [hσ] at ho
  cases ho
  iexact Hl

theorem initial_nodup (l : Loc) : [l].Nodup := List.nodup_cons.2 ⟨List.not_mem_nil, .nil⟩

theorem initial_allocated {σ : State} {l : Loc} {v : Val} (hσ : σ.get? l = some (some v)) :
    ∀ l' ∈ [l], σ.get? l' ≠ none := fun l' hl' => by
  rw [List.mem_singleton.1 hl', hσ]; exact Option.some_ne_none _

theorem load_adequate (S : Sig) {σ : State} {l : Loc} {v : Val}
    (hσ : σ.get? l = some (some v)) : Adequate (load l) σ (fun w => w = v) :=
  Sig.wp_adequacy_pointsTo (S := S) (initial_nodup l) (initial_allocated hσ)
    ((initial_pointsTo hσ).trans (load_wpAt S.known l v))

theorem load_terminates (S : Sig) {σ : State} {l : Loc} {v : Val}
    (hσ : σ.get? l = some (some v)) : Relation.StronglyNormalizing ErasedStep ([load l], σ) :=
  Sig.twp_total_pointsTo (S := S) (initial_nodup l) (initial_allocated hσ)
    ((initial_pointsTo hσ).trans (load_twpAt S.known l v))

theorem countdown_terminatesAt (S : Sig) (G : S.Know) {σ : State} {l : Loc} (n : Nat)
    (hσ : σ.get? l = some (some hl_val(#(n : Int)))) :
    Relation.StronglyNormalizing ErasedStep ([hl(&Total.countdown #l)], σ) :=
  Sig.twpAt_total_pointsTo (G := G) (Φ := fun _ => iprop(True)) (initial_nodup l)
    (initial_allocated hσ) <| by
      iintro Hls
      ihave Hl := initial_pointsTo hσ $$ Hls
      wp_apply Total.countdown_spec n l $$ Hl with -
      itrivial

/-! ## A closed program -/

/-- Allocate a cell holding `#1` and load it. -/
def allocLoad : Exp := hl(let l := ref(#1); !l)

theorem allocLoad_terminatesAt (S : Sig) (G : S.Know) (σ : State) :
    Relation.StronglyNormalizing ErasedStep ([allocLoad], σ) :=
  Sig.twpAt_total (G := G) (Φ := fun _ => iprop(True)) (by
    unfold allocLoad
    wp_alloc l with Hl
    wp_pures
    wp_load
    itrivial) σ

end Tests.Interface.Adequacy
end NoStepIndex

end
