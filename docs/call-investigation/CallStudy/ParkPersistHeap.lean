import CallStudy.ParkPersist
import CallStudy.ParkHeap

/-! # Persistent tokens in HeapLang

Two threads call the same stored closure at the same time, with no lock and no waiting. The closure
calls itself through its cell, and works on a counter that the threads share. The invariant of the
cell holds the closure and a persistent token, so a caller needs neither the code nor the proof of
what it loads. There is no `known`, and no exclusive token.

The limits of `ParkPersist.lean` are made concrete: with entries that may be arbitrary proofs, a
program that gets stuck has a proof, so no adequacy theorem holds.

## Main statements
`call_stored`, `count_entry`, `main_wp`, `main_adequate`, `not_loose_adequacy`,
`not_loose_guarded_adequacy` -/
noncomputable section
namespace NoStepIndex.CallStudy.ParkPersistHeap
open Iris BI Iris.ProofMode Iris.Std Iris.Std.LawfulSet ORA
open Iris.ProgramLogic Iris.ProgramLogic.Language Language.Notation PrimStep
open Iris.HeapLang (Loc Exp Val State HeapF)
open HeapLangNotation
open Ordinals Park ParkCalls ParkPersist
open ParkHeap (Base GF WProp Config D)
open ParkSwitch (NatMap)

/-! ## The program -/

/-- The stored closure: at `0` it increments the counter `l` and returns what it held; at a larger
number it calls the content of its own cell `c` at the predecessor. An abbreviation, so that it is
the closure that the program stores. -/
abbrev count (l c : Loc) : Val :=
  hl_val(λ x, if x = #0 then faa(#l, #1) else (!#c) (x - #1))

/-- Tie the closure to its cell; then two threads call the content of the cell. -/
def main : Exp := hl(
  let l := ref(#0);
  let c := ref(#());
  c ← (λ x, if x = #0 then faa(l, #1) else (!c) (x - #1));
  fork((!c) #3);
  (!c) #2)

/-! ## Persistent tokens -/

/-- The table of persistent entries as a ghost map from positions, with persistent elements. -/
def ptokens (γ : GName) : PTokens Base GF Val where
  auth T := iprop(∃ m : NatMap Val, ⌜∀ n, PartialMap.get? m n = T[n]?⌝ ∗ γ ↪●MAP m)
  tok n φ := γ ↪◯MAP[n]{.discard} φ
  persistent _ _ := inferInstance
  alloc T φ := by
    iintro ⟨%m, %hm, H⟩
    imod ghostMap_insert_persist T.length φ (by rw [hm]; simp) $$ H with ⟨H, Ht⟩
    imodintro
    iframe Ht
    iexists PartialMap.insert m T.length φ
    iframe H
    ipureintro
    intro n
    by_cases h : T.length = n
    · subst h
      rw [LawfulPartialMap.get?_insert_eq rfl]
      simp
    · rw [LawfulPartialMap.get?_insert_ne h, hm, List.getElem?_append]
      split
      · rfl
      · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]
  lookup T n φ := by
    iintro ⟨⟨%m, %hm, H⟩, Ht⟩
    icases ghostMap_lookup $$ [$H $Ht] with %h
    ipureintro
    rw [← hm, h]

theorem ptokens_empty {γ : GName} : (γ ↪●MAP (∅ : NatMap Val)) ⊢ (ptokens γ).auth [] := by
  change _ ⊢ iprop(∃ m : NatMap Val, ⌜∀ n, PartialMap.get? m n = ([] : List Val)[n]?⌝ ∗ γ ↪●MAP m)
  iintro H
  iexists ∅
  iframe H
  ipureintro
  intro n
  rw [LawfulPartialMap.get?_empty]
  rfl

instance (γ : GName) (n : Nat) (f : Val) :
    HasRank ((ptokens γ).tok n f) (Rank.zero : Ordinal.{0}) :=
  ⟨fits_ownBaseNamed _ γ _⟩

/-! ## The contract and the invariants -/

/-- The contract `f`: a call of `f` at a natural number returns a natural number. It mentions
neither the counter nor the cell. -/
abbrev pinterp (f : Val) (x : Config) : WProp :=
  iprop(∃ n : Nat, ⌜x.1 = ⊤ ∧ x.2.1 = hl(&f #(n : Int))⌝ ∗ ∀ i : Nat, x.2.2 hl_val(#(i : Int)))

/-- There is no exclusive contract. -/
abbrev interp (φ : Empty) (_ : Config) : WProp := nomatch φ

section Proofs
variable {β : Bound Ordinal.{0}} [RankIn (Rank.zero : Ordinal.{0}) β] (pk : PTokens Base GF Val)

abbrev ops (β : Bound Ordinal.{0}) (pk : PTokens Base GF Val) : CallSpec Base GF Exp Val :=
  pcalls β D noTokens interp pk pinterp

/-- The counter holds a natural number. -/
abbrev counterInv (l : Loc) : WProp := invP ⊤ iprop(∃ i : Nat, l ↦# (i : Int))

variable [∀ n f, HasRank (pk.tok n f) (Rank.zero : Ordinal.{0})]

/-- The cell holds some closure that has a persistent token. -/
abbrev cellInv (c : Loc) : WProp := invP ⊤ iprop(∃ (f : Val) (n : Nat), c ↦ f ∗ pk.tok n f)

variable {pk} {J : CallSpec Base GF Exp Val} {r g : Config → WProp}

/-! ## The proofs -/

/-- Load a closure from the cell and call it. The invariant keeps the token, so any number of
threads do this at once. -/
theorem call_stored (hJ : phandoffs pk pinterp ≤ J) (c : Loc) (n : Nat) {Φ : Val → WProp} :
    cellInv pk c ∗ (∀ i : Nat, Φ hl_val(#(i : Int))) ⊢ gwp β D J r g ⊤ hl((!#c) #(n : Int)) Φ := by
  iintro ⟨#I, HΦ⟩
  wp_bind (!_)
  iinv I with ⟨%f, %m, Hc, #Ht⟩ Hclose
  wp_load
  imod Hclose $$ [Hc]
  · iexists f, m
    iframe Hc Ht
  imodintro
  iapply ptok_entry hJ rfl $$ Ht
  iexists n
  iframe HΦ
  ipureintro
  exact ⟨rfl, rfl⟩

/-- The entry of the closure. It is persistent, begins with the β-step, and calls itself through
the token in the invariant of its cell. -/
theorem count_entry (hJ : phandoffs pk pinterp ≤ J) (l c : Loc) :
    counterInv l ∗ cellInv pk c ⊢
      pentry β D noTokens interp pinterp (gwpConf β D J g g) (count l c) := by
  iintro ⟨#L, #I⟩ !> %x ⟨%n, %h, HΦ⟩
  obtain ⟨E, e, Φ⟩ := x
  obtain ⟨rfl, rfl⟩ := h
  iapply wpPre_wpStep
  iapply wpPre_pure_step (e₂ := hl(if #(n : Int) = #0 then faa(#l, #1) else (!#c) (#(n : Int) - #1)))
    purePrimStep_beta
  cases n with
  | zero =>
    wp_pures
    iinv L with ⟨%i, Hl⟩ Hclose
    wp_faa
    imod Hclose $$ [Hl]
    · iexists i + 1
      rw [Int.natCast_add, Int.natCast_one]
      iexact Hl
    imodintro
    iapply HΦ
  | succ k =>
    have hdec : ((k + 1 : Nat) : Int) - 1 = k := by omega
    wp_pures
    isimp only [hdec]
    iapply call_stored hJ c k
    iframe I HΦ

theorem main_wp :
    ⊢ pwp β D (ops β pk) ⊥ ⊤ main (fun v => iprop(⌜∃ i : Nat, v = hl_val(#(i : Int))⌝)) := by
  unfold main
  wp_alloc l with Hl
  wp_pures
  imod invP_alloc (P := iprop(∃ i : Nat, l ↦# (i : Int))) ⊤ $$ [Hl] with #L
  · iexists 0
    iexact Hl
  wp_alloc c with Hc
  wp_pures
  wp_bind (_ ← _)
  -- The entry is deposited at the store. Its proof uses the invariant that holds its own token.
  iapply gwp_deposit_after (E₂ := ⊤) deposits_le_pcalls rfl
  imodintro
  wp_store
  imodintro
  iexists count l c
  iintro %n #Ht
  imod invP_alloc (P := iprop(∃ (f : Val) (n : Nat), c ↦ f ∗ pk.tok n f)) ⊤ $$ [Hc] with #I
  · iexists count l c, n
    iframe Hc Ht
  imodintro
  isplitl
  · iapply count_entry phandoffs_le_pcalls l c
    iframe L I
  wp_pures
  wp_fork
  · iapply call_stored phandoffs_le_pcalls c 3
    iframe I
    iintro %i
    itrivial
  wp_pures
  iapply call_stored phandoffs_le_pcalls c 2
  iframe I
  iintro %i
  ipureintro
  exact ⟨i, rfl⟩

end Proofs

/-! ## Adequacy -/

/-- The initial heap and an empty table of persistent entries. -/
theorem initial_ptokens (σ : State) : ∃ P : WProp, Initial ⊤ P ∧
    (P ⊢ |==> ∃ γ : GName, stateInterp σ ∗ (ptokens γ).auth []) := by
  refine ⟨_, initial_ownBase (heapInit_valid (H := HeapF) σ.heap []
    (unit_valid (α := GenMap (GhostMapR Nat Val NatMap)))), ?_⟩
  refine (ownBase_heapInit_stateInterp (M := GenMap (GhostMapR Nat Val NatMap)) (GF := GF)
    (σ := σ) (ls := []) List.nodup_nil (fun _ h => nomatch h)).trans ?_
  iintro ⟨Hσ, -⟩
  imod ghostMap_alloc_empty (K := Nat) (V := Val) (H := NatMap) with ⟨%γ, Ha⟩
  imodintro
  iexists γ
  iframe Hσ
  iapply ptokens_empty $$ Ha

/-- From every state the program is safe, and returns a natural number if it returns. No hypothesis
is left. -/
theorem main_adequate (σ : State) :
    Adequate main σ (fun v => ∃ i : Nat, v = hl_val(#(i : Int))) := by
  obtain ⟨P, hP, h⟩ := initial_ptokens σ
  refine pcalls_adequacy (B := Base) (GF := GF) (U := NativeOnly) (β := ⊤) (K := Empty) (K' := Val)
    hP (h.trans (bupd_mono (exists_elim fun γ => ?_)))
  iintro ⟨Hσ, Ha⟩
  iexists D, noTokens, interp, ptokens γ, pinterp
  imodintro
  iframe Hσ Ha
  isplitr
  · iapply noTokens_auth
  · iapply main_wp

/-! ## The limits, concretely -/

/-- A program that is stuck after one step. -/
def stuck : Exp := hl(v(λ _, #0 #()) #())

theorem stuck_step : stuck -ᵖ-> hl(&hl_val(#0) #()) := purePrimStep_beta

theorem not_adequate_stuck {φ : Val → Prop} : ¬ Adequate stuck default φ := by
  intro h
  have hs : ([stuck], (default : State)) -·->ₜₚ ([hl(&hl_val(#0) #())], default) := by
    obtain ⟨e₂, σ₂, efs, s⟩ := stuck_step.safe default
    obtain ⟨-, rfl, rfl, rfl⟩ := stuck_step.deterministic s
    exact ⟨_, .atomic s [] []⟩
  rcases h.not_stuck (.tail .refl hs) _ List.mem_cons_self with hv | hr
  · cases hv
  · exact ParkHeap.call_stuck default hr

/-- No adequacy theorem holds if a persistent entry may be an arbitrary proof. -/
theorem not_loose_adequacy :
    ¬ ∀ (e : Exp) (σ : State) (φ : Val → Prop),
      (∀ γ : GName, ⊢ pwp ⊤ D (deposits ⊤ D (ptokens γ) (looseEntry (again (ptokens γ)))
          looseEntry_mono ∪ phandoffs (ptokens γ) (again (ptokens γ))) ⊥ ⊤ e
          (fun v => iprop(⌜φ v⌝))) →
      Adequate e σ φ :=
  fun h => not_adequate_stuck (φ := fun _ => False) <| h _ _ _ fun _ =>
    loose_stuck hl_val(#0) CallSpec.le_union_left CallSpec.le_union_right stuck_step rfl

/-- The same if, moreover, a handoff to a persistent entry is allowed only after a step. -/
theorem not_loose_guarded_adequacy :
    ¬ ∀ (e : Exp) (σ : State) (φ : Val → Prop),
      (∀ γ : GName, ⊢ pwp ⊤ D (deposits ⊤ D (ptokens γ) (looseEntry (again (ptokens γ)))
          looseEntry_mono) (phandoff (ptokens γ) (again (ptokens γ))) ⊤ e
          (fun v => iprop(⌜φ v⌝))) →
      Adequate e σ φ :=
  fun h => not_adequate_stuck (φ := fun _ => False) <| h _ _ _ fun _ =>
    loose_stuck_guarded hl_val(#0) (CallSpec.le_refl _) (fun _ => .rfl) stuck_step rfl

end NoStepIndex.CallStudy.ParkPersistHeap
