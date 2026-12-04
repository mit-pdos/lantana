import Lantana.HeapLang.Examples.Flag

/-! Three kinds of code whose cost is unknown, and one unit that pays for all of them.

A spec asks `Budget G w d`: for each obligation of the bill `G`, one unit of the depth `d` at the
wait level `w`.  The wait level is a layer: it bounds the obligations the code may wait for.  The
depth is a measure: it bounds the functions the code may call.  The proof turns the unit into
`Fund G w μ` for the measure `μ` of any cost whose calls are of lower depths. -/

noncomputable section
namespace Proto

open Iris Iris.BI Iris.ProofMode Iris.Std Lantana Ordinals
open scoped Lantana.Measure Ordinals.Ordinal

/-! ## Wait levels -/

namespace Wait

/-- The layer of the accounts of the wait level `w`. -/
def layer (w : Layer) : Layer := 2 * w + 1

/-- The layer of the obligations of the wait level `v`. -/
def level (v : Layer) : Layer := 2 * v + 2

theorem layer_pos (w : Layer) : 0 < layer w :=
  Ordinal.lt_of_le_of_lt (Ordinal.zero_le _) (Ordinal.lt_add_of_pos_right _ Ordinal.zero_lt_one)

/-- The accounts of a level are below the obligations of that level and of the levels above:
those obligations can pay the code. -/
theorem layer_lt_level {w v : Layer} (h : w ≤ v) : layer w < level v := by
  have h12 : (1 : Layer) < 2 := Ordinal.ofNat_lt_ofNat_iff.mpr (by decide)
  refine Ordinal.lt_of_lt_of_le (Ordinal.add_lt_add_left h12 (2 * w)) ?_
  unfold level
  rw [← Ordinal.mul_succ, ← Ordinal.mul_succ]
  exact Ordinal.mul_le_mul_left (Ordinal.succ_le_succ h) 2

/-- The obligations of a lower level are below the accounts: the code may wait for them. -/
theorem level_lt_layer {v w : Layer} (h : v < w) : level v < layer w := by
  unfold level layer
  rw [← Ordinal.mul_succ]
  exact Ordinal.lt_of_le_of_lt (Ordinal.mul_le_mul_left (Ordinal.succ_le_of_lt h) 2)
    (Ordinal.lt_add_of_pos_right _ Ordinal.zero_lt_one)

theorem layer_lt_layer {w' w : Layer} (h : w' < w) : layer w' < layer w :=
  Ordinal.lt_trans (layer_lt_level Ordinal.le_rfl) (level_lt_layer h)

theorem layer_le_layer {w' w : Layer} (h : w' ≤ w) : layer w' ≤ layer w := by
  unfold layer
  rw [Ordinal.add_one_eq_succ, Ordinal.add_one_eq_succ]
  exact Ordinal.succ_le_succ (Ordinal.mul_le_mul_left h 2)

end Wait

/-! ## Depths -/

/-- A measure is below another when it is below it at every layer. -/
instance : LT Measure := ⟨fun d' d => ∀ ℓ : Layer, Measure.rep ℓ d' < Measure.rep ℓ d⟩

instance : LE Measure := ⟨fun d' d => ∀ ℓ : Layer, Measure.rep ℓ d' ≤ Measure.rep ℓ d⟩

namespace Depth

theorem le_refl (d : Measure) : d ≤ d := fun _ => Ordinal.le_rfl

theorem le_of_lt {d' d : Measure} (h : d' < d) : d' ≤ d := fun ℓ => Ordinal.le_of_lt (h ℓ)

theorem le_trans {d₁ d₂ d₃ : Measure} (h₁ : d₁ ≤ d₂) (h₂ : d₂ ≤ d₃) : d₁ ≤ d₃ :=
  fun ℓ => Ordinal.le_trans (h₁ ℓ) (h₂ ℓ)

theorem lt_of_lt_of_le {d₁ d₂ d₃ : Measure} (h₁ : d₁ < d₂) (h₂ : d₂ ≤ d₃) : d₁ < d₃ :=
  fun ℓ => Ordinal.lt_of_lt_of_le (h₁ ℓ) (h₂ ℓ)

theorem lt_of_le_of_lt {d₁ d₂ d₃ : Measure} (h₁ : d₁ ≤ d₂) (h₂ : d₂ < d₃) : d₁ < d₃ :=
  fun ℓ => Ordinal.lt_of_le_of_lt (h₁ ℓ) (h₂ ℓ)

theorem lt_succ (d : Measure) : d < d + 1 := fun ℓ => by
  rw [Measure.rep_add, Measure.rep_ofNat]
  exact Ordinal.lt_nadd_of_pos_right _ Ordinal.zero_lt_one

theorem lt_add_left {d' d : Measure} (h : d' < d) (e : Measure) : d' < e + d := fun ℓ => by
  rw [Measure.rep_add]
  exact Ordinal.lt_of_lt_of_le (h ℓ) (Ordinal.le_nadd_self _ _)

theorem lt_add_right {d' d : Measure} (h : d' < d) (e : Measure) : d' < d + e := fun ℓ => by
  rw [Measure.rep_add]
  exact Ordinal.lt_of_lt_of_le (h ℓ) (Ordinal.le_self_nadd _ _)

theorem add_lt_add_left {d' d : Measure} (h : d' < d) (e : Measure) : e + d' < e + d :=
  fun ℓ => by
    rw [Measure.rep_add, Measure.rep_add]
    exact Ordinal.nadd_lt_nadd_left (h ℓ) _

theorem nat_lt {m n : Nat} (h : m < n) : (m : Measure) < (n : Measure) := fun ℓ => by
  rw [Measure.rep_nat, Measure.rep_nat]
  exact Ordinal.ofNat_lt_ofNat_iff.mpr h

theorem nat_succ_le (n : Nat) : (n : Measure) + 1 ≤ ((n + 1 : Nat) : Measure) := fun ℓ => by
  rw [Measure.rep_add, Measure.rep_ofNat, Measure.rep_nat, Measure.rep_nat]
  exact Ordinal.le_of_eq (Ordinal.nadd_ofNat n 1)

theorem embed_lt {A : Type} {r : A → A → Prop} (hwf : WellFounded r) {a' a : A} (h : r a' a) :
    (⟪hwf, a'⟫ : Measure) < ⟪hwf, a⟫ :=
  fun ℓ => Measure.rep_embed_lt ℓ hwf h

/-- `ℵ` is above every rank, so above every natural number. -/
theorem embed_lt_large {A : Type} {r : A → A → Prop} (hwf : WellFounded r) (a : A) :
    (⟪hwf, a⟫ : Measure) < ℵ :=
  fun ℓ => Measure.rep_large_lt ℓ hwf a

theorem nat_lt_large (n : Nat) : (n : Measure) < ℵ :=
  embed_lt_large Nat.lt_wfRel.wf n

/-- The sum of the depths of a list: a depth at or above each of them. -/
def sum (ds : List Measure) : Measure := ds.foldr (· + ·) 0

/-- A depth above the depths of a list: the depth of a function that calls functions of those
depths. -/
def above (ds : List Measure) : Measure := sum ds + 1

theorem le_sum {d : Measure} {ds : List Measure} (h : d ∈ ds) : d ≤ sum ds := by
  induction ds with
  | nil => cases h
  | cons d₀ ds ih =>
    intro ℓ
    rw [show sum (d₀ :: ds) = d₀ + sum ds from rfl, Measure.rep_add]
    rcases List.mem_cons.mp h with rfl | h
    · exact Ordinal.le_self_nadd _ _
    · exact Ordinal.le_trans (ih h ℓ) (Ordinal.le_nadd_self _ _)

theorem sum_lt_above (ds : List Measure) : sum ds < above ds := lt_succ _

theorem lt_above {d : Measure} {ds : List Measure} (h : d ∈ ds) : d < above ds :=
  lt_of_le_of_lt (le_sum h) (sum_lt_above ds)

end Depth

/-! ## The unit of a depth -/

/-- A measure above the sums and products of counts, `ℵ` and `▽`. -/
def big : Measure := (▽ + ℵ) ^ ℵ

/-- The unit of the depth `d`. -/
def unit (d : Measure) : Measure := big ^ (d + 1)

/-- The cost of a piece of code.  Its symbols stand for the code whose cost is not known. -/
inductive Cost where
  /-- Code of known size. -/
  | steps (n : Nat)
  /-- A machine jump: the fuel `ℵ` that the jump rule asks. -/
  | jump
  /-- A call of a function of the depth `d`. -/
  | call (d : Measure)
  /-- A loop on a variant, with the cost of one pass. -/
  | loop (pass : Cost)
  /-- A loop that waits for an obligation, with the cost of one pass. -/
  | wait (pass : Cost)
  | seq (a b : Cost)

/-- The measure of a cost. -/
def Cost.measure : Cost → Measure
  | .steps n => (n : Measure)
  | .jump => ℵ
  | .call d => unit d
  | .loop b => b.measure * ℵ
  | .wait b => b.measure * ▽ + b.measure
  | .seq a b => a.measure + b.measure

/-- The calls of the cost are of depths below `d`. -/
def Cost.Below (d : Measure) : Cost → Prop
  | .steps _ => True
  | .jump => True
  | .call d' => d' < d
  | .loop b => b.Below d
  | .wait b => b.Below d
  | .seq a b => a.Below d ∧ b.Below d

/-! ### The unit of a depth pays every cost below the depth

At a layer, write `t` for `▽ + ℵ` and `b` for `big`, which is `t ^ ℵ`.  A cost below `d` is at
most `b ^ x * t ^ n` for some `x` at most `d` and some natural number `n`: a call of the depth
`d'` is `b ^ (d' + 1)`, and a loop, a wait or a sequence adds one factor `t`.  This is at most
`b ^ x * b`, so at most `b ^ (d + 1)`. -/

section Pays
variable (ℓ : Layer)

private def tt : Fuel := Measure.rep ℓ ▽ +ₕ Measure.rep ℓ ℵ

private def bb : Fuel := tt ℓ ^ⱼ Measure.rep ℓ ℵ

private theorem rep_big : Measure.rep ℓ big = bb ℓ := by
  unfold big bb tt
  rw [Measure.rep_pow, Measure.rep_add]

theorem rep_unit (d : Measure) :
    Measure.rep ℓ (unit d) = Measure.rep ℓ big ^ⱼ Ordinal.succ (Measure.rep ℓ d) := by
  unfold unit
  rw [Measure.rep_pow, Measure.rep_add, Measure.rep_ofNat]
  exact congrArg _ (Ordinal.nadd_one _)

private theorem nat_lt_large (k : Nat) : Ordinal.ofNat k < Measure.rep ℓ ℵ := by
  have h := Depth.nat_lt_large k ℓ
  rw [Measure.rep_nat] at h
  exact h

private theorem large_le_tt : Measure.rep ℓ ℵ ≤ tt ℓ := Ordinal.le_nadd_self _ _

private theorem one_le_large : (1 : Fuel) ≤ Measure.rep ℓ ℵ :=
  Ordinal.le_of_lt (nat_lt_large ℓ 1)

private theorem one_le_extend : (1 : Fuel) ≤ Measure.rep ℓ ▽ := by
  rw [Measure.rep_extend_eq]
  exact Ordinal.succ_le_of_lt (Ordinal.lt_of_le_of_lt (Ordinal.zero_le _) (lt_fairMeasureUb _))

private theorem tt_pos : 0 < tt ℓ :=
  Ordinal.lt_of_lt_of_le Ordinal.zero_lt_one (Ordinal.le_trans (one_le_large ℓ) (large_le_tt ℓ))

private theorem tt_le_bb : tt ℓ ≤ bb ℓ := by
  have h : tt ℓ ^ⱼ 1 ≤ bb ℓ := Ordinal.jpow_le_jpow Ordinal.le_rfl (one_le_large ℓ)
  rw [Ordinal.jpow_one (tt_pos ℓ)] at h
  exact h

private theorem bb_pos : 0 < bb ℓ := Ordinal.lt_of_lt_of_le (tt_pos ℓ) (tt_le_bb ℓ)

private theorem tt_pow_le_bb (n : Nat) : tt ℓ ^ⱼ Ordinal.ofNat n ≤ bb ℓ :=
  Ordinal.jpow_le_jpow Ordinal.le_rfl (Ordinal.le_of_lt (nat_lt_large ℓ n))

private theorem form_succ (x : Fuel) (n : Nat) :
    (bb ℓ ^ⱼ x ×ⱼ tt ℓ ^ⱼ Ordinal.ofNat n) ×ⱼ tt ℓ =
      bb ℓ ^ⱼ x ×ⱼ tt ℓ ^ⱼ Ordinal.ofNat (n + 1) := by
  rw [Ordinal.jmul_assoc, Ordinal.ofNat_succ, Ordinal.jpow_succ (tt_pos ℓ)]

private theorem form_mono {x x' : Fuel} {n n' : Nat} (hx : x ≤ x') (hn : n ≤ n') :
    bb ℓ ^ⱼ x ×ⱼ tt ℓ ^ⱼ Ordinal.ofNat n ≤ bb ℓ ^ⱼ x' ×ⱼ tt ℓ ^ⱼ Ordinal.ofNat n' :=
  Ordinal.jmul_le_jmul (Ordinal.jpow_le_jpow Ordinal.le_rfl hx)
    (Ordinal.jpow_le_jpow Ordinal.le_rfl (Ordinal.ofNat_le_ofNat_iff.mpr hn))

private theorem form_base {p : Fuel} (hp : p ≤ tt ℓ) :
    p ≤ bb ℓ ^ⱼ 0 ×ⱼ tt ℓ ^ⱼ Ordinal.ofNat 1 := by
  rw [Ordinal.jpow_zero, Ordinal.one_jmul, show Ordinal.ofNat 1 = (1 : Fuel) from rfl,
    Ordinal.jpow_one (tt_pos ℓ)]
  exact hp

private theorem form_wait (y : Fuel) : y ×ⱼ Measure.rep ℓ ▽ +ₕ y ≤ y ×ⱼ tt ℓ := by
  have h : y ×ⱼ Measure.rep ℓ ▽ +ₕ y = y ×ⱼ (Measure.rep ℓ ▽ +ₕ 1) := by
    rw [Ordinal.jmul_nadd, Ordinal.jmul_one]
  rw [h]
  exact Ordinal.jmul_le_jmul Ordinal.le_rfl (Ordinal.nadd_le_nadd Ordinal.le_rfl (one_le_large ℓ))

private theorem form_two (y : Fuel) : y +ₕ y ≤ y ×ⱼ tt ℓ := by
  have h : y +ₕ y = y ×ⱼ (1 +ₕ 1) := by
    rw [Ordinal.jmul_nadd, Ordinal.jmul_one]
  rw [h]
  exact Ordinal.jmul_le_jmul Ordinal.le_rfl
    (Ordinal.nadd_le_nadd (one_le_extend ℓ) (one_le_large ℓ))

private theorem Cost.rep_le_form (d : Measure) : (κ : Cost) → κ.Below d →
    ∃ (x : Fuel) (n : Nat), x ≤ Measure.rep ℓ d ∧
      Measure.rep ℓ κ.measure ≤ bb ℓ ^ⱼ x ×ⱼ tt ℓ ^ⱼ Ordinal.ofNat n
  | .steps k, _ => by
    refine ⟨0, 1, Ordinal.zero_le _, form_base ℓ ?_⟩
    show Measure.rep ℓ (k : Measure) ≤ tt ℓ
    rw [Measure.rep_nat]
    exact Ordinal.le_trans (Ordinal.le_of_lt (nat_lt_large ℓ k)) (large_le_tt ℓ)
  | .jump, _ => ⟨0, 1, Ordinal.zero_le _, form_base ℓ (large_le_tt ℓ)⟩
  | .call d', h => by
    refine ⟨Ordinal.succ (Measure.rep ℓ d'), 0, Ordinal.succ_le_of_lt (h ℓ), ?_⟩
    show Measure.rep ℓ (unit d') ≤ _
    rw [rep_unit, rep_big, Ordinal.ofNat_zero, Ordinal.jpow_zero, Ordinal.jmul_one]
  | .loop b, h => by
    obtain ⟨x, n, hx, hb⟩ := Cost.rep_le_form d b h
    refine ⟨x, n + 1, hx, ?_⟩
    show Measure.rep ℓ (b.measure * ℵ) ≤ _
    rw [Measure.rep_mul, ← form_succ ℓ x n]
    exact Ordinal.jmul_le_jmul hb (large_le_tt ℓ)
  | .wait b, h => by
    obtain ⟨x, n, hx, hb⟩ := Cost.rep_le_form d b h
    refine ⟨x, n + 1, hx, ?_⟩
    show Measure.rep ℓ (b.measure * ▽ + b.measure) ≤ _
    rw [Measure.rep_add, Measure.rep_mul, ← form_succ ℓ x n]
    exact Ordinal.le_trans
      (Ordinal.nadd_le_nadd (Ordinal.jmul_le_jmul hb Ordinal.le_rfl) hb) (form_wait ℓ _)
  | .seq a b, h => by
    obtain ⟨xa, na, hxa, ha⟩ := Cost.rep_le_form d a h.1
    obtain ⟨xb, nb, hxb, hb⟩ := Cost.rep_le_form d b h.2
    show ∃ (x : Fuel) (n : Nat), x ≤ Measure.rep ℓ d ∧
      Measure.rep ℓ (a.measure + b.measure) ≤ bb ℓ ^ⱼ x ×ⱼ tt ℓ ^ⱼ Ordinal.ofNat n
    rw [Measure.rep_add]
    rcases Ordinal.le_total xa xb with hab | hba
    · refine ⟨xb, max na nb + 1, hxb, ?_⟩
      rw [← form_succ ℓ xb (max na nb)]
      exact Ordinal.le_trans
        (Ordinal.nadd_le_nadd
          (Ordinal.le_trans ha (form_mono ℓ hab (Nat.le_max_left na nb)))
          (Ordinal.le_trans hb (form_mono ℓ Ordinal.le_rfl (Nat.le_max_right na nb))))
        (form_two ℓ _)
    · refine ⟨xa, max na nb + 1, hxa, ?_⟩
      rw [← form_succ ℓ xa (max na nb)]
      exact Ordinal.le_trans
        (Ordinal.nadd_le_nadd
          (Ordinal.le_trans ha (form_mono ℓ Ordinal.le_rfl (Nat.le_max_left na nb)))
          (Ordinal.le_trans hb (form_mono ℓ hba (Nat.le_max_right na nb))))
        (form_two ℓ _)

/-- The unit of a depth is above every cost whose calls are of lower depths. -/
theorem Cost.rep_le {d : Measure} (κ : Cost) (h : κ.Below d) :
    Measure.rep ℓ κ.measure ≤ Measure.rep ℓ (unit d) := by
  obtain ⟨x, n, hx, hκ⟩ := Cost.rep_le_form ℓ d κ h
  rw [rep_unit, rep_big]
  refine Ordinal.le_trans hκ
    (Ordinal.le_trans (Ordinal.jmul_le_jmul Ordinal.le_rfl (tt_pow_le_bb ℓ n)) ?_)
  rw [← Ordinal.jpow_succ (bb_pos ℓ)]
  exact Ordinal.jpow_le_jpow Ordinal.le_rfl (Ordinal.succ_le_succ hx)

end Pays

theorem unit_le {d' d : Measure} (h : d' ≤ d) : unit d' ≤ unit d := fun ℓ => by
  rw [rep_unit, rep_unit]
  exact Ordinal.jpow_le_jpow Ordinal.le_rfl (Ordinal.succ_le_succ (h ℓ))

theorem mul_le_mul_left {μ' μ : Measure} (h : μ' ≤ μ) (s : Measure) : s * μ' ≤ s * μ :=
  fun ℓ => by
    rw [Measure.rep_mul, Measure.rep_mul]
    exact Ordinal.jmul_le_jmul Ordinal.le_rfl (h ℓ)

/-! ## The unit and the account -/

section Fuel
variable {GF : BundledGFunctors} {Idx : Type} [ModelGS Idx GF]

/-- The measure `μ` of each obligation of `G`, at the layer `ℓ`. -/
def fuelsAt (G : OblIds) (ℓ : Layer) (μ : Measure) : IProp GF :=
  iprop([∗set] g ∈ G, Obl.fuel g ℓ μ)

/-- The account of a function at the wait level `w`. -/
def Fund (G : OblIds) (w : Layer) (μ : Measure) : IProp GF := fuelsAt G (Wait.layer w) μ

/-- One unit of the depth `d` for each obligation of the bill, at the wait level `w`: what a
spec asks. -/
def Budget (G : OblIds) (w : Layer) (d : Measure) : IProp GF := Fund G w (unit d)

variable (G : OblIds) (w : Layer)

/-- The unit pays every cost whose calls are of lower depths. -/
theorem Budget.pay {d : Measure} (κ : Cost) (h : κ.Below d) :
    Budget (GF := GF) G w d ⊢ |==> Fund G w κ.measure :=
  Obl.fuel_mono_set G (Wait.layer w) (Cost.rep_le _ κ h)

theorem Fund.mono {μ' μ : Measure} (h : μ' ≤ μ) : Fund (GF := GF) G w μ ⊢ |==> Fund G w μ' :=
  Obl.fuel_mono_set G (Wait.layer w) (h _)

theorem Fund.add (μ₁ μ₂ : Measure) :
    Fund (GF := GF) G w (μ₁ + μ₂) ⊣⊢ Fund G w μ₁ ∗ Fund G w μ₂ :=
  Obl.fuel_add_set G (Wait.layer w) μ₁ μ₂

/-- Code of known size: the account pays the steps. -/
theorem Fund.steps (μ : Measure) : Fund (GF := GF) G w μ ⊢ Obl.fuels G μ :=
  Obl.fuels_init G μ (Wait.layer w)

/-- A call: the unit of the callee's depth in the account is the callee's unit, at the wait level
of the account or at a lower one. -/
theorem Fund.call {w' : Layer} (h : w' ≤ w) (d : Measure) :
    Fund (GF := GF) G w (unit d) ⊢ |==> Budget G w' d :=
  Obl.fuel_layer_mono_set G (unit d) (Wait.layer_le_layer h)

/-- A call of a lower wait level: one unit of the account pays any depth. -/
theorem Fund.lower {w' : Layer} (h : w' < w) (d : Measure) :
    Fund (GF := GF) G w 1 ⊢ |==> Budget G w' d :=
  Obl.fuel_extend_set G (Wait.layer_lt_layer h) (unit d)

/-- A loop: `b * ℵ` starts at any rank and pays the first pass. -/
theorem Fund.loop {A : Type} {r : A → A → Prop} (hwf : WellFounded r) (a : A) (b : Measure) :
    Fund (GF := GF) G w (b * ℵ) ⊢ |==> (Fund G w (b * ⟪hwf, a⟫) ∗ Fund G w b) :=
  Obl.fuel_mul_set G (Wait.layer w) b (Measure.rep_large_lt _ hwf a)

/-- A loop: a lower rank pays a pass. -/
theorem Fund.pass {A : Type} {r : A → A → Prop} (hwf : WellFounded r) {a' a : A} (h : r a' a)
    (b : Measure) :
    Fund (GF := GF) G w (b * ⟪hwf, a⟫) ⊢ |==> (Fund G w (b * ⟪hwf, a'⟫) ∗ Fund G w b) :=
  Obl.fuel_mul_set G (Wait.layer w) b (Measure.rep_embed_lt _ hwf h)

/-- A wait: `Q` holds if it holds given one pass and the right to start again for each credit of
the obligation waited for.  The obligation is below the account. -/
theorem Fund.wait (k : OblId) {ℓ : Layer} (h : ℓ < Wait.layer w) (b : Measure) (Q : IProp GF) :
    □ ((Wit.cred k 1 ==∗ Q) ==∗ Fund G w b -∗ Q) ∗ Wit.layer k ℓ ∗ Fund G w (b * ▽ + b) ⊢
      |==> Q := by
  have hadd := (Fund.add (GF := GF) G w (b * ▽) b).1
  unfold Fund fuelsAt at hadd ⊢
  iintro ⟨#IH, #Wl, HF⟩
  icases hadd $$ HF with ⟨HFw, HF⟩
  imod Wit.layer_ind k ℓ G (Wait.layer w) b
    iprop(([∗set] g ∈ G, Obl.fuel g (Wait.layer w) b) -∗ Q) h $$ [HFw] with HP
  · isplitl []
    · imodintro
      iintro H
      iapply IH
      iintro Hc
      imod H $$ Hc with ⟨HF, HP⟩
      imodintro
      iapply HP $$ HF
    · isplitl []
      · iexact Wl
      · iexact HFw
  imodintro
  iapply HP $$ HF

/-- A wait for a fair event: the package of the fairness witness takes `b * ▽` of the account,
and each refused attempt pays `b` out.  No layer is compared. -/
theorem Fund.fairWait (kw : FairWitId) (α : Fuel) (F : OblMap (Layer × Measure)) (b : Measure) :
    Fair.fuels (GF := GF) kw α F ⊢ Fund G w (b * ▽) ==∗
      Fair.fuels kw α (F ∪ (FiniteMap.ofSet (Wait.layer w, b) G : OblMap (Layer × Measure))) :=
  Fair.fuels_add_map kw α F G (Wait.layer w) b

/-- A unit is a unit of every depth at or below its own. -/
theorem Budget.mono {d' d : Measure} (h : d' ≤ d) :
    Budget (GF := GF) G w d ⊢ |==> Budget G w d' :=
  Fund.mono G w (unit_le h)

/-- One unit pays two units of lower depths. -/
theorem Budget.two {d₁ d₂ d : Measure} (h₁ : d₁ < d) (h₂ : d₂ < d) :
    Budget (GF := GF) G w d ⊢ |==> (Budget G w d₁ ∗ Budget G w d₂) :=
  (Budget.pay G w (.seq (.call d₁) (.call d₂)) ⟨h₁, h₂⟩).trans
    (BIUpdate.mono (Fund.add G w _ _).1)

/-- A unit is a unit of every wait level at or below its own. -/
theorem Budget.down {w' : Layer} (h : w' ≤ w) (d : Measure) :
    Budget (GF := GF) G w d ⊢ |==> Budget G w' d :=
  Fund.call G w h d

/-- The unit pays one step. -/
theorem Budget.step (d : Measure) :
    Budget (GF := GF) G w d ⊢ |==> Obl.fuels G ((1 : Nat) : Measure) :=
  (Budget.pay G w (.steps 1) trivial).trans (BIUpdate.mono (Fund.steps G w _))

theorem Fund.subset {A B : OblIds} (μ : Measure) (h : B ⊆ A) :
    Fund (GF := GF) A w μ ⊢ Fund B w μ := by
  unfold Fund fuelsAt
  exact BigSepS.bigSepS_subseteq h

/-! ## Gas: a unit for each step of the code -/

/-- The cost of code of any size whose steps each take a unit of the depth `d`, and one unit in
hand. -/
def Cost.gas (d : Measure) : Cost := .seq (.loop (.call d)) (.call d)

/-- A unit of the depth `d` for each step of code of any size below `μ`. -/
def GasBelow (d μ : Measure) : IProp GF := Fund G w (unit d * μ)

theorem Fund.gas (d : Measure) :
    Fund (GF := GF) G w (Cost.gas d).measure ⊣⊢ GasBelow G w d ℵ ∗ Budget G w d :=
  Fund.add G w _ _

/-- A unit starts the gas of code of any size, at any lower depth. -/
theorem Budget.gas {d D : Measure} (h : d < D) :
    Budget (GF := GF) G w D ⊢ |==> (GasBelow G w d ℵ ∗ Budget G w d) :=
  (Budget.pay G w (Cost.gas d) ⟨h, h⟩).trans (BIUpdate.mono (Fund.gas G w d).1)

/-- The gas gives one unit and stays the gas of any smaller size. -/
theorem GasBelow.take {d μ' μ : Measure} (h : μ' < μ) :
    GasBelow (GF := GF) G w d μ ⊢ |==> (GasBelow G w d μ' ∗ Budget G w d) :=
  Obl.fuel_mul_set G (Wait.layer w) (unit d) (h _)

theorem GasBelow.subset {A B : OblIds} (d μ : Measure) (h : B ⊆ A) :
    GasBelow (GF := GF) A w d μ ⊢ GasBelow B w d μ :=
  Fund.subset w _ h

/-- The entry of a function that calls functions of the depths `ds`: the gas of its body, and
one unit in hand. -/
theorem Budget.enter (ds : List Measure) :
    Budget (GF := GF) G w (Depth.above ds) ⊢
      |==> (GasBelow G w (Depth.sum ds) ℵ ∗ Budget G w (Depth.sum ds)) :=
  Budget.gas G w (Depth.sum_lt_above ds)

/-- The entry of a function that waits: each pass has the gas of the body and one unit in hand. -/
theorem Budget.enterWait (ds : List Measure) :
    Budget (GF := GF) G w (Depth.above ds) ⊢
      |==> Fund G w ((Cost.gas (Depth.sum ds)).measure * ▽ + (Cost.gas (Depth.sum ds)).measure) :=
  Budget.pay G w (.wait (Cost.gas (Depth.sum ds)))
    ⟨Depth.sum_lt_above ds, Depth.sum_lt_above ds⟩

/-- The entry of a function that loops on a variant: each pass has the gas of the body and one
unit in hand. -/
theorem Budget.enterLoop (ds : List Measure) :
    Budget (GF := GF) G w (Depth.above ds) ⊢
      |==> Fund G w ((Cost.gas (Depth.sum ds)).measure * ℵ) :=
  Budget.pay G w (.loop (Cost.gas (Depth.sum ds)))
    ⟨Depth.sum_lt_above ds, Depth.sum_lt_above ds⟩

/-- The unit in hand is the unit of a callee. -/
theorem Budget.callee {d : Measure} {ds : List Measure} (h : d ∈ ds) :
    Budget (GF := GF) G w (Depth.sum ds) ⊢ |==> Budget G w d :=
  Budget.mono G w (Depth.le_sum h)

/-- A machine jump takes one unit: the unit pays the fuel of the jump and leaves the unit of a
lower depth. -/
theorem Budget.jump {d' d : Measure} (h : d' < d) :
    Budget (GF := GF) G w d ⊢ |==> (Fund G w ℵ ∗ Budget G w d') :=
  (Budget.pay G w (.seq .jump (.call d')) ⟨trivial, h⟩).trans
    (BIUpdate.mono (Fund.add G w _ _).1)

/-- A loop that waits, whose passes each take the unit of a lower depth. -/
theorem Budget.waitUnit {d' d : Measure} (h : d' < d) :
    Budget (GF := GF) G w d ⊢ |==> Fund G w (unit d' * ▽ + unit d') :=
  Budget.pay G w (.wait (.call d')) h

/-- A spec that asks a measure at the layer `0` is a spec of every depth and wait level. -/
theorem Budget.toLayerZero (d μ : Measure) :
    Budget (GF := GF) G w d ⊢ |==> fuelsAt G 0 μ :=
  (Budget.pay G w (.steps 1) trivial).trans
    ((BIUpdate.mono (Obl.fuel_extend_set G (Wait.layer_pos w) μ)).trans BIUpdate.trans)

/-! ## Obligations -/

/-- Obligations are born with one unit at their level.  The unit is a unit of every depth, at
every wait level that does not wait for that level. -/
theorem Budget.ofLevels {v : Layer} (h : w ≤ v) (d : Measure) :
    fuelsAt (GF := GF) G (Wait.level v) 1 ⊢ |==> Budget G w d :=
  Obl.fuel_extend_set G (Wait.layer_lt_level h) (unit d)

open BigSepS in
/-- The same for one obligation. -/
theorem Budget.ofLevel {v : Layer} (h : w ≤ v) (d : Measure) (k : OblId) :
    Obl.fuel (GF := GF) k (Wait.level v) 1 ⊢ |==> Budget {k} w d := by
  unfold Budget Fund fuelsAt
  exact (Obl.fuel_extend k (Wait.layer_lt_level h) (unit d)).trans
    (BIUpdate.mono (bigSepS_singleton (Φ := fun g => Obl.fuel g (Wait.layer w) (unit d))).2)

open BigSepS in
/-- A running function takes a new obligation into its account for one unit above the account. -/
theorem Fund.adopt {ℓ : Layer} (h : Wait.layer w < ℓ) (k : OblId) (μ : Measure) :
    Obl.fuel (GF := GF) k ℓ 1 ⊢ |==> Fund {k} w μ := by
  unfold Fund fuelsAt
  exact (Obl.fuel_extend k h μ).trans
    (BIUpdate.mono (bigSepS_singleton (Φ := fun g => Obl.fuel g (Wait.layer w) μ)).2)

/-! ## A clock: the rank of what is left to run -/

/-- A clock at the rank `a` that pays `s` for each step down. -/
def Clock (s : Measure) {A : Type} {r : A → A → Prop} (hwf : WellFounded r) (a : A) : IProp GF :=
  Fund G w (s * ⟪hwf, a⟫)

/-- A unit starts a clock at any rank, for any tick whose calls are of lower depths. -/
theorem Budget.clock {d : Measure} (κ : Cost) (h : κ.Below d) {A : Type} {r : A → A → Prop}
    (hwf : WellFounded r) (a : A) :
    Budget (GF := GF) G w d ⊢ |==> Clock G w κ.measure hwf a :=
  (Budget.pay G w (.loop κ) h).trans
    ((BIUpdate.mono
      (Fund.mono G w (mul_le_mul_left (Depth.le_of_lt (Depth.embed_lt_large hwf a)) _))).trans
      BIUpdate.trans)

/-- A unit starts a clock of machine jumps at any rank. -/
theorem Budget.jumpClock (d : Measure) {A : Type} {r : A → A → Prop} (hwf : WellFounded r)
    (a : A) :
    Budget (GF := GF) G w d ⊢ |==> Clock G w ℵ hwf a :=
  Budget.clock G w .jump trivial hwf a

theorem Clock.tick (s : Measure) {A : Type} {r : A → A → Prop} (hwf : WellFounded r) {a' a : A}
    (h : r a' a) :
    Clock (GF := GF) G w s hwf a ⊢ |==> (Clock G w s hwf a' ∗ Fund G w s) :=
  Fund.pass G w hwf h s

/-! ## The clock of machine code

The rank of the address `pc` under the loop variant `a`, in code that ends at `stop`, is the
pair `(a, stop - pc)`.  An instruction that moves forward lowers the address part; a jump back
lowers the variant.  Each pays the clock's tick `s`: no instruction is counted. -/

/-- The order of the ranks of machine code. -/
abbrev CodeLt {A : Type} (r : A → A → Prop) : A × Nat → A × Nat → Prop :=
  Prod.Lex r (fun m n : Nat => m < n)

theorem CodeLt.wf {A : Type} {r : A → A → Prop} (hwf : WellFounded r) : WellFounded (CodeLt r) :=
  (Prod.lex ⟨r, hwf⟩ Nat.lt_wfRel).wf

/-- The clock of machine code at the address `pc` under the variant `a`. -/
def CodeClock (s : Measure) {A : Type} {r : A → A → Prop} (hwf : WellFounded r) (a : A)
    (stop pc : Nat) : IProp GF :=
  Clock G w s (CodeLt.wf hwf) (a, stop - pc)

/-- A unit starts the clock anywhere. -/
theorem Budget.codeClock {d : Measure} (κ : Cost) (h : κ.Below d) {A : Type} {r : A → A → Prop}
    (hwf : WellFounded r) (a : A) (stop pc : Nat) :
    Budget (GF := GF) G w d ⊢ |==> CodeClock G w κ.measure hwf a stop pc :=
  Budget.clock G w κ h _ _

/-- An instruction that moves forward is paid by the address. -/
theorem CodeClock.forward (s : Measure) {A : Type} {r : A → A → Prop} (hwf : WellFounded r)
    (a : A) {stop pc pc' : Nat} (h : pc < pc') (h' : pc' ≤ stop) :
    CodeClock (GF := GF) G w s hwf a stop pc ⊢
      |==> (CodeClock G w s hwf a stop pc' ∗ Fund G w s) :=
  Clock.tick G w s (CodeLt.wf hwf) (Prod.Lex.right a (show stop - pc' < stop - pc by omega))

/-- A jump back is paid by the variant going down. -/
theorem CodeClock.back (s : Measure) {A : Type} {r : A → A → Prop} (hwf : WellFounded r)
    {a' a : A} (h : r a' a) (stop pc pc' : Nat) :
    CodeClock (GF := GF) G w s hwf a stop pc ⊢
      |==> (CodeClock G w s hwf a' stop pc' ∗ Fund G w s) :=
  Clock.tick G w s (CodeLt.wf hwf) (Prod.Lex.left _ _ h)

end Fuel

end Proto
