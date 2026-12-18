module

public import Iris.Algebra.Auth
public import Iris.Algebra.Agree
public import Iris.Algebra.Frac
public import Iris.Algebra.Functions

/-! # The heap algebra

`HeapCam Loc Val`, fractional points-to assertions with an authority, over any types of
locations and values: at every location, Iris-Lean's authoritative algebra over an optional
fraction of an agreed value. The authority of a location holds the whole fraction of its content
(`HeapCam.whole`), so a fragment agrees with it, and only the whole fragment changes it
(`HeapCam.auth_op_frag_update`, `HeapCam.auth_alloc_update`, from Iris-Lean's local updates). -/

@[expose] public noncomputable section

namespace NoStepIndex
open Iris

universe u v

/-- The heap algebra: at every location, an authority over an optional fraction of a value, and
fragments, fractions of a value that agree. -/
abbrev HeapCam (Loc : Type u) (Val : Type v) : Type (max u v) :=
  Loc → Auth (Option (Qp × Agree (DiscreteO Val)))

namespace HeapCam

variable {Loc : Type u} {Val : Type v}

/-! Instance search builds the algebra from those of functions, `Auth`, options, pairs and
agreement, a term large enough that the algebra of a world with two heaps in its base passes the
size limit of instance search; these two instances give it once. -/

instance instUORA : UORA (HeapCam Loc Val) := inferInstance

instance instIsInc : IsInc (HeapCam Loc Val) := inferInstance

/-- The content `o` of a location as a fragment: the whole fraction of its value, or the unit at
an unallocated location. -/
def whole (o : Option Val) : Option (Qp × Agree (DiscreteO Val)) :=
  o.map fun v => (1, toAgree ⟨v⟩)

/-- The authority of the heap `σ`, at every location (`σ l = none`: `l` is unallocated). -/
def auth (σ : Loc → Option Val) : HeapCam Loc Val := fun l => ● whole (σ l)

open Classical in
/-- The fragment of fraction `q` of the location `l`, holding `v`. -/
def fragFrac (l : Loc) (q : Qp) (v : Val) : HeapCam Loc Val :=
  discreteFunSingleton l (◯ some (q, toAgree ⟨v⟩))

/-- The whole fragment of the location `l`, holding `v`: the fragment of fraction `1`. -/
abbrev frag (l : Loc) (v : Val) : HeapCam Loc Val := fragFrac l 1 v

open Classical in
/-- The whole fragments of the locations of `ls` that are allocated in `σ`, at their content. -/
def frags (σ : Loc → Option Val) (ls : List Loc) : HeapCam Loc Val :=
  fun l => ◯ if l ∈ ls then whole (σ l) else none

variable {σ σ' : Loc → Option Val} {l : Loc} {q q₁ q₂ : Qp} {v v' : Val} {ls : List Loc}

theorem whole_valid (o : Option Val) : ✓ whole o := by
  cases o
  · trivial
  · exact ⟨Qp.valid_one, Agree.toAgree_valid⟩

theorem auth_valid (σ : Loc → Option Val) : ✓ (auth σ : HeapCam Loc Val) :=
  fun l => Auth.auth_valid.mpr (whole_valid (σ l))

theorem fragFrac_valid_iff : ✓ (fragFrac l q v : HeapCam Loc Val) ↔ ✓ q := by
  classical
  rw [fragFrac, discreteFunSingleton_valid_iff, Auth.frag_valid]
  exact ⟨And.left, (⟨·, Agree.toAgree_valid⟩)⟩

theorem fragFrac_op_fragFrac (l : Loc) (q₁ q₂ : Qp) (v : Val) :
    (fragFrac l q₁ v • fragFrac l q₂ v : HeapCam Loc Val) = fragFrac l (q₁ + q₂) v := by
  classical
  rw [fragFrac, fragFrac, discreteFunSingleton_op_eq, ← Auth.frag_op, fragFrac]
  exact congrArg _ (congrArg (◯ ·) (congrArg some (Prod.ext rfl Agree.idemp)))

theorem eq_of_valid_fragFrac_op_fragFrac (h : ✓ (fragFrac l q₁ v • fragFrac l q₂ v')) :
    v = v' := by
  classical
  rw [fragFrac, fragFrac, discreteFunSingleton_op_eq, discreteFunSingleton_valid_iff,
    Auth.frag_op_valid] at h
  exact congrArg DiscreteO.car (toAgree_op_valid_iff_eq.mp h.2)

theorem lookup_of_valid_auth_op_fragFrac (h : ✓ (auth σ • fragFrac l q v)) : σ l = some v := by
  classical
  have hl := h l
  rw [DiscreteFun.op_apply, auth, fragFrac, discreteFunSingleton_self,
    Auth.auth_both_valid_discrete] at hl
  rcases hσ : σ l with _ | w <;> rw [hσ, whole] at hl
  · exact absurd hl.1 (by simp [Option.inc_iff])
  · refine congrArg some (congrArg DiscreteO.car ?_).symm
    obtain e | e := Option.some_inc_some_iff.mp hl.1
    · exact Agree.toAgree_inj (congrArg Prod.snd e)
    · exact Agree.toAgree_included.mp (Prod.inc_def.mp e).2

theorem lookup_of_valid_auth_op_frag (h : ✓ (auth σ • frag l v)) : σ l = some v :=
  lookup_of_valid_auth_op_fragFrac h

/-- Update: the content of a location is replaced by the owner of its whole fragment. The new
heap `σ'` holds `v'` at `l` and agrees with `σ` elsewhere. -/
theorem auth_op_frag_update (hl : σ' l = some v') (h : ∀ l', l' ≠ l → σ' l' = σ l') :
    auth σ • frag l v ~~> (auth σ' • frag l v' : HeapCam Loc Val) := by
  classical
  refine discreteFun_update fun l' => ?_
  simp only [DiscreteFun.op_apply, auth, frag, fragFrac]
  by_cases e : l' = l
  · subst e
    rw [discreteFunSingleton_self, discreteFunSingleton_self, hl]
    refine Auth.auth_update ?_
    rcases σ l' with _ | w
    · intro n mz _ e
      rcases mz with _ | _ | z <;> cases e
    · exact LocalUpdate.option (LocalUpdate.exclusive ⟨Qp.valid_one, Agree.toAgree_valid⟩)
  · rw [discreteFunSingleton_of_ne _ (Ne.symm e), discreteFunSingleton_of_ne _ (Ne.symm e),
      h l' e]
    exact Update.id

/-- Allocation: an unallocated location `l` receives the content `v`, and its whole fragment. The
new heap `σ'` holds `v` at `l` and agrees with `σ` elsewhere. -/
theorem auth_alloc_update (hσ : σ l = none) (hl : σ' l = some v)
    (h : ∀ l', l' ≠ l → σ' l' = σ l') :
    auth σ ~~> (auth σ' • frag l v : HeapCam Loc Val) := by
  classical
  refine discreteFun_update fun l' => ?_
  simp only [DiscreteFun.op_apply, auth, frag, fragFrac]
  by_cases e : l' = l
  · subst e
    rw [discreteFunSingleton_self, hl, hσ]
    exact Auth.auth_update_alloc
      (LocalUpdate.alloc_option none ⟨Qp.valid_one, Agree.toAgree_valid⟩)
  · rw [discreteFunSingleton_of_ne _ (Ne.symm e), h l' e, ORA.unit_right_id]
    exact Update.id

/-! ### The fragments of a list of locations -/

theorem frags_nil (σ : Loc → Option Val) : frags σ [] = (ORA.unit : HeapCam Loc Val) := by
  funext l
  simp [frags]
  rfl

theorem frags_cons (hl : l ∉ ls) (hv : σ l = some v) :
    frags σ (l :: ls) = (frag l v • frags σ ls : HeapCam Loc Val) := by
  classical
  funext l'
  simp only [DiscreteFun.op_apply, frags, frag, fragFrac]
  by_cases e : l' = l
  · subst e
    rw [discreteFunSingleton_self, ite_eq_left List.mem_cons_self, ite_eq_right hl, hv,
      ← Auth.frag_op]
    rfl
  · simp [discreteFunSingleton_of_ne _ (Ne.symm e), ORA.unit_left_id, e]

theorem auth_op_frags_valid (σ : Loc → Option Val) (ls : List Loc) :
    ✓ (auth σ • frags σ ls : HeapCam Loc Val) := fun l => by
  simp only [DiscreteFun.op_apply, auth, frags]
  refine Auth.auth_both_valid_discrete.mpr ⟨?_, whole_valid _⟩
  split
  · exact ORA.inc_refl _
  · exact ⟨whole (σ l), ORA.unit_left_id.symm⟩

end HeapCam

end NoStepIndex

end
