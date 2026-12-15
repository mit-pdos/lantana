module

public import Iris.Algebra.CMRA
public import Iris.Algebra.Updates
public import Iris.Algebra.Frac

/-! # The heap algebra

`HeapCam Loc Val`, fractional points-to assertions with an authority, over any types of
locations and values: the discrete functions `Loc → HCell Val` into the algebra `HCell Val` of
one location, built with `CMRA.ofDiscreteTotal`. A fragment and the authority agree on the
content, and only the whole fragment changes it (`HeapCam.auth_op_frag_update`,
`HeapCam.auth_alloc_update`). -/

@[expose] public noncomputable section

noncomputable section

namespace NoStepIndex
open Iris

universe u v

private theorem qp_not_one_add_le_one (q : Qp) : ¬ ((1 : Qp) + q).val ≤ 1 := by
  have := q.2
  simp only [Qp.val_add, Qp.val_one]
  grind

/-! ## The algebra of one location -/

/-- The resource of one location holding values in `Val`. -/
inductive HCell (Val : Type v) where
  /-- The unit: no resource. -/
  | empty
  /-- The authority, which knows the content of the location (`none`: unallocated). -/
  | auth (o : Option Val)
  /-- The fragment of fraction `q`: the location holds `v`. -/
  | frag (q : Qp) (v : Val)
  /-- The authority `auth o` together with the fragment `frag q v`. -/
  | both (o : Option Val) (q : Qp) (v : Val)
  /-- The invalid element, absorbing every other composition. -/
  | invalid

namespace HCell

variable {Val : Type v}

open Classical in
/-- Composition: `empty` is the unit, an authority and a fragment compose to `both`, fragments
of the same value add their fractions (fragments of different values are invalid), and every
other composition of non-units is invalid. -/
def op : HCell Val → HCell Val → HCell Val
  | empty, x => x
  | x, empty => x
  | auth o, frag q v => both o q v
  | frag q v, auth o => both o q v
  | frag q v, frag q' w => if v = w then frag (q + q') v else invalid
  | both o q v, frag q' w => if v = w then both o (q + q') v else invalid
  | frag q' w, both o q v => if v = w then both o (q + q') v else invalid
  | _, _ => invalid

/-- Validity: a fragment has a fraction of at most `1`, and an authority and a fragment together
agree on the content. -/
def Valid : HCell Val → Prop
  | empty => True
  | auth _ => True
  | frag q _ => q.val ≤ 1
  | both o q v => o = some v ∧ q.val ≤ 1
  | invalid => False

section eqns

variable {o o' : Option Val} {q q' : Qp} {v w : Val} {x y : HCell Val}

/-! The compositions of constructors, one lemma for each kind (the definition of `op` has
overlapping patterns, so its own equations have side conditions). -/

private theorem op_empty_left : op empty y = y := rfl
private theorem op_empty_right : op x empty = x := by cases x <;> rfl
private theorem op_invalid_left : op invalid y = invalid := by cases y <;> rfl
private theorem op_invalid_right : op x invalid = invalid := by cases x <;> rfl
private theorem op_auth_frag : op (auth o) (frag q v) = both o q v := rfl
private theorem op_frag_auth : op (frag q v) (auth o) = both o q v := rfl
open Classical in
private theorem op_frag_frag :
    op (frag q v) (frag q' w) = (if v = w then frag (q + q') v else invalid : HCell Val) := rfl
open Classical in
private theorem op_both_frag :
    op (both o q v) (frag q' w) = (if v = w then both o (q + q') v else invalid : HCell Val) :=
  rfl
open Classical in
private theorem op_frag_both :
    op (frag q' w) (both o q v) = (if v = w then both o (q + q') v else invalid : HCell Val) :=
  rfl
private theorem op_auth_auth : op (auth o) (auth o') = invalid := rfl
private theorem op_auth_both : op (auth o) (both o' q v) = invalid := rfl
private theorem op_both_auth : op (both o' q v) (auth o) = invalid := rfl
private theorem op_both_both : op (both o q v) (both o' q' w) = invalid := rfl

private theorem op_ite_right (x : HCell Val) (c : Prop) [Decidable c] (a b : HCell Val) :
    op x (if c then a else b) = if c then op x a else op x b := by
  by_cases h : c <;> simp [h]

private theorem op_ite_left (x : HCell Val) (c : Prop) [Decidable c] (a b : HCell Val) :
    op (if c then a else b) x = if c then op a x else op b x := by
  by_cases h : c <;> simp [h]

end eqns

theorem op_assoc (x y z : HCell Val) : op x (op y z) = op (op x y) z := by
  cases x <;> cases y <;> cases z <;>
    simp only [op_empty_left, op_empty_right, op_invalid_left, op_invalid_right, op_auth_frag,
      op_frag_auth, op_frag_frag, op_both_frag, op_frag_both, op_auth_auth, op_auth_both,
      op_both_auth, op_both_both, op_ite_left, op_ite_right] <;>
    (repeat' split) <;> (try simp_all) <;> grind

theorem op_comm (x y : HCell Val) : op x y = op y x := by
  cases x <;> cases y
  all_goals simp only [op_empty_left, op_empty_right, op_invalid_left, op_invalid_right,
    op_auth_frag, op_frag_auth, op_frag_frag, op_both_frag, op_frag_both, op_auth_auth,
    op_auth_both, op_both_auth, op_both_both]
  all_goals repeat' split
  all_goals try simp_all
  all_goals grind

theorem valid_of_valid_op (x y : HCell Val) (h : Valid (op x y)) : Valid x := by
  cases x <;> cases y <;>
    simp only [op_empty_left, op_empty_right, op_invalid_left, op_invalid_right, op_auth_frag,
      op_frag_auth, op_frag_frag, op_both_frag, op_frag_both, op_auth_auth, op_auth_both,
      op_both_auth, op_both_both] at h <;>
    (try split at h) <;> (try simp_all [Valid]) <;> grind

end HCell

instance {Val : Type v} : COFE (HCell Val) := COFE.ofDiscrete _
instance {Val : Type v} : OFE.Discrete (HCell Val) := ⟨fun h => h⟩

instance HCell.instCMRA {Val : Type v} : CMRA (HCell Val) :=
  CMRA.ofDiscreteTotal (fun _ => HCell.empty) HCell.op HCell.Valid HCell.op_assoc HCell.op_comm
    (fun _ => rfl)
    (fun _ => rfl)
    HCell.valid_of_valid_op
    (fun _ _ => ⟨.empty, rfl⟩)

instance HCell.instUCMRA {Val : Type v} : UCMRA (HCell Val) := UORA.ofUCMRAData {
  unit := .empty
  unit_valid := trivial
  unit_left_id := rfl
  pcore_unit := rfl }

namespace HCell

variable {Val : Type v} {x y : HCell Val} {o : Option Val} {q q₁ q₂ : Qp} {v w : Val} {n : SI}

theorem op_eq (x y : HCell Val) : x • y = HCell.op x y := rfl

theorem validN_iff : ✓{n} x ↔ ✓ x := .rfl

theorem auth_op_frag (o : Option Val) (q : Qp) (v : Val) : auth o • frag q v = both o q v := rfl

theorem valid_auth_op_frag_iff : ✓ (auth o • frag q v) ↔ o = some v ∧ q.val ≤ 1 := .rfl

theorem frag_valid_iff : ✓ (frag q v : HCell Val) ↔ q.val ≤ 1 := .rfl

theorem frag_op_frag (q₁ q₂ : Qp) (v : Val) : frag q₁ v • frag q₂ v = frag (q₁ + q₂) v := by
  rw [op_eq, op_frag_frag, ite_eq_left rfl]

theorem eq_of_valid_frag_op_frag (h : ✓ (frag q₁ v • frag q₂ w : HCell Val)) : v = w := by
  by_cases hvw : v = w
  · exact hvw
  · rw [op_eq, op_frag_frag, ite_eq_right hvw] at h
    exact h.elim

theorem eq_empty_of_valid_both_op (h : ✓ (both o 1 v • x)) : x = empty := by
  cases x with
  | empty => rfl
  | frag q w =>
    rw [op_eq, op_both_frag] at h
    by_cases e : v = w
    · rw [ite_eq_left e] at h
      exact (qp_not_one_add_le_one q h.2).elim
    · rw [ite_eq_right e] at h
      exact h.elim
  | _ => exact h.elim

theorem eq_empty_of_valid_auth_none_op (h : ✓ (auth (none : Option Val) • x)) : x = empty := by
  cases x with
  | empty => rfl
  | frag q w => cases h.1
  | _ => exact h.elim

end HCell

/-! ## The heap algebra -/

/-- The heap algebra: a resource of one location at every location. -/
abbrev HeapCam (Loc : Type u) (Val : Type v) : Type (max u v) := Loc → HCell Val

namespace HeapCam

variable {Loc : Type u} {Val : Type v}

/-- The authority of the heap `σ`, at every location (`σ l = none`: `l` is unallocated). -/
def auth (σ : Loc → Option Val) : HeapCam Loc Val := fun l => HCell.auth (σ l)

open Classical in
/-- The fragment of fraction `q` of the location `l`, holding `v`. -/
def fragFrac (l : Loc) (q : Qp) (v : Val) : HeapCam Loc Val :=
  fun l' => if l' = l then HCell.frag q v else HCell.empty

/-- The whole fragment of the location `l`, holding `v`: the fragment of fraction `1`. -/
abbrev frag (l : Loc) (v : Val) : HeapCam Loc Val := fragFrac l 1 v

open Classical in
/-- The whole fragments of the locations of `ls` that are allocated in `σ`, at their content. -/
def frags (σ : Loc → Option Val) (ls : List Loc) : HeapCam Loc Val :=
  fun l => if l ∈ ls then (match σ l with | some v => HCell.frag 1 v | none => HCell.empty)
    else HCell.empty

variable {σ σ' : Loc → Option Val} {l l' : Loc} {q q₁ q₂ : Qp} {v w : Val} {ls : List Loc}

theorem op_apply (x y : HeapCam Loc Val) (l : Loc) : (x • y) l = x l • y l := rfl

theorem auth_apply (σ : Loc → Option Val) (l : Loc) :
    (auth σ : HeapCam Loc Val) l = HCell.auth (σ l) := rfl

@[simp] theorem fragFrac_apply_self (l : Loc) (q : Qp) (v : Val) :
    (fragFrac l q v : HeapCam Loc Val) l = .frag q v := by
  simp [fragFrac]

theorem fragFrac_apply_of_ne (h : l' ≠ l) (q : Qp) (v : Val) :
    (fragFrac l q v : HeapCam Loc Val) l' = .empty := by
  simp [fragFrac, h]

theorem frag_apply_self (l : Loc) (v : Val) : (frag l v : HeapCam Loc Val) l = .frag 1 v :=
  fragFrac_apply_self l 1 v

theorem frag_apply_of_ne (h : l' ≠ l) (v : Val) : (frag l v : HeapCam Loc Val) l' = .empty :=
  fragFrac_apply_of_ne h 1 v

theorem auth_valid (σ : Loc → Option Val) : ✓ (auth σ : HeapCam Loc Val) := fun _ => trivial

theorem fragFrac_valid_iff : ✓ (fragFrac l q v : HeapCam Loc Val) ↔ ✓ q := by
  refine ⟨fun h => ?_, fun h l' => ?_⟩
  · have hl := h l
    rwa [fragFrac_apply_self, HCell.frag_valid_iff] at hl
  · by_cases e : l' = l
    · subst e; rw [fragFrac_apply_self, HCell.frag_valid_iff]; exact h
    · rw [fragFrac_apply_of_ne e]; trivial

theorem fragFrac_op_fragFrac (l : Loc) (q₁ q₂ : Qp) (v : Val) :
    (fragFrac l q₁ v • fragFrac l q₂ v : HeapCam Loc Val) = fragFrac l (q₁ + q₂) v :=
  funext fun l' => by
    rw [op_apply]
    by_cases e : l' = l
    · subst e; simp only [fragFrac_apply_self]; exact HCell.frag_op_frag q₁ q₂ v
    · simp only [fragFrac_apply_of_ne e]; rfl

theorem eq_of_valid_fragFrac_op_fragFrac (h : ✓ (fragFrac l q₁ v • fragFrac l q₂ w)) : v = w := by
  have hl := h l
  rw [op_apply, fragFrac_apply_self, fragFrac_apply_self] at hl
  exact HCell.eq_of_valid_frag_op_frag hl

theorem lookup_of_valid_auth_op_fragFrac (h : ✓ (auth σ • fragFrac l q v)) : σ l = some v := by
  have hl := h l
  rw [op_apply, auth_apply, fragFrac_apply_self, HCell.valid_auth_op_frag_iff] at hl
  exact hl.1

theorem lookup_of_valid_auth_op_frag (h : ✓ (auth σ • frag l v)) : σ l = some v :=
  lookup_of_valid_auth_op_fragFrac h

/-- Update: the content of a location is replaced by the owner of its whole fragment. The new
heap `σ'` holds `w` at `l` and agrees with `σ` elsewhere. -/
theorem auth_op_frag_update (hl : σ' l = some w) (h : ∀ l', l' ≠ l → σ' l' = σ l') :
    auth σ • frag l v ~~> (auth σ' • frag l w : HeapCam Loc Val) := by
  refine Update.total.mpr fun n z hz l' => ?_
  have hzl := hz l'
  rw [HCell.validN_iff] at hzl ⊢
  by_cases e : l' = l
  · subst e
    rw [op_apply, op_apply, auth_apply, frag_apply_self, HCell.auth_op_frag] at hzl
    rw [op_apply, op_apply, auth_apply, frag_apply_self, HCell.auth_op_frag,
      HCell.eq_empty_of_valid_both_op hzl, hl]
    exact ⟨rfl, Qp.valid_one⟩
  · rw [op_apply, op_apply, auth_apply, frag_apply_of_ne e] at hzl ⊢
    rwa [h l' e]

/-- Allocation: an unallocated location `l` receives the content `v`, and its whole fragment. The
new heap `σ'` holds `v` at `l` and agrees with `σ` elsewhere. -/
theorem auth_alloc_update (hσ : σ l = none) (hl : σ' l = some v)
    (h : ∀ l', l' ≠ l → σ' l' = σ l') :
    auth σ ~~> (auth σ' • frag l v : HeapCam Loc Val) := by
  refine Update.total.mpr fun n z hz l' => ?_
  have hzl := hz l'
  rw [HCell.validN_iff] at hzl ⊢
  by_cases e : l' = l
  · subst e
    rw [op_apply, auth_apply, hσ] at hzl
    rw [op_apply, op_apply, auth_apply, frag_apply_self, HCell.auth_op_frag,
      HCell.eq_empty_of_valid_auth_none_op hzl, hl]
    exact ⟨rfl, Qp.valid_one⟩
  · rw [op_apply, auth_apply] at hzl
    rw [op_apply, op_apply, auth_apply, frag_apply_of_ne e, h l' e]
    exact hzl

/-! ### The fragments of a list of locations -/

theorem frags_nil (σ : Loc → Option Val) : frags σ [] = (ORA.unit : HeapCam Loc Val) :=
  funext fun _ => by simp [frags]; rfl

theorem frags_cons (hl : l ∉ ls) (hv : σ l = some v) :
    frags σ (l :: ls) = (frag l v • frags σ ls : HeapCam Loc Val) := funext fun l' => by
  rw [op_apply]
  simp only [frags]
  by_cases e : l' = l
  · subst e
    rw [frag_apply_self, ite_eq_left List.mem_cons_self, ite_eq_right hl, hv]
    rfl
  · rw [frag_apply_of_ne e]
    by_cases hm : l' ∈ ls
    · rw [ite_eq_left (List.mem_cons_of_mem _ hm), ite_eq_left hm]; rfl
    · have hm' : l' ∉ l :: ls := fun h => (List.mem_cons.mp h).elim e hm
      rw [ite_eq_right hm', ite_eq_right hm]; rfl

theorem auth_op_frags_valid (σ : Loc → Option Val) (ls : List Loc) :
    ✓ (auth σ • frags σ ls : HeapCam Loc Val) := fun l => by
  rw [op_apply, auth_apply]
  by_cases hl : l ∈ ls
  · cases hσ : σ l with
    | none => simp [frags, hl, hσ]; trivial
    | some v => simp [frags, hl, hσ]; exact (HCell.valid_auth_op_frag_iff).mpr ⟨rfl, Qp.valid_one⟩
  · simp [frags, hl]; trivial

end HeapCam

end NoStepIndex

end

end
