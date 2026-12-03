import Lantana.HeapLang.Examples.Flag

/-! Three kinds of code whose cost is unknown, and one unit that pays for all of them.

A class has two digits.  Its wait level bounds the obligations the code may wait for; its depth
bounds the functions it may call.  A spec asks `Budget G c`: one unit of the class `c` for each
obligation of the bill.  The proof opens it into `Fund G c μ` at the class's clock layer, where
`μ` is any measure: counts for code of known size, `ℵ` for loops, `▽` for waits. -/

noncomputable section
namespace Proto

open Iris Iris.BI Iris.ProofMode Iris.Std Lantana Ordinals
open scoped Lantana.Measure Ordinals.Ordinal

/-! ## Classes -/

/-- The class of a piece of code.  Both digits are ordinals.  The depths stay below a bound `κ`
that the development chooses: no map of two unbounded digits into the layers keeps the order. -/
structure Class (κ : Layer) where
  /-- The code waits only for obligations of a level below `wait`. -/
  wait : Layer
  /-- The code calls only classes of a smaller wait level, or of the same and a smaller depth. -/
  depth : Layer
  depth_lt : depth < κ

namespace Class

variable {κ : Layer}

/-- The layers one wait level takes: an account and a unit for each depth below `κ`. -/
def span (κ : Layer) : Layer := Ordinal.succ (Ordinal.succ κ)

/-- The layer of the account of a function of the class. -/
def clock (c : Class κ) : Layer := span κ * c.wait + Ordinal.succ c.depth

/-- The layer of the unit a spec of the class asks. -/
def unit (c : Class κ) : Layer := span κ * c.wait + Ordinal.succ (Ordinal.succ c.depth)

/-- The layer of the obligations of the wait level `v`. -/
def level (κ v : Layer) : Layer := span κ * Ordinal.succ v

instance : LT (Class κ) :=
  ⟨fun c' c => c'.wait < c.wait ∨ (c'.wait = c.wait ∧ c'.depth < c.depth)⟩

/-- The class one call above `c`. -/
def next (c : Class κ) (h : Ordinal.succ c.depth < κ) : Class κ :=
  ⟨c.wait, Ordinal.succ c.depth, h⟩

/-- The class of a natural depth. -/
def ofNat (hκ : ω ≤ κ) (w : Layer) (n : Nat) : Class κ :=
  ⟨w, Ordinal.ofNat n, Ordinal.lt_of_lt_of_le (Ordinal.ofNat_lt_omega n) hκ⟩

theorem lt_next (c : Class κ) (h : Ordinal.succ c.depth < κ) : c < c.next h :=
  Or.inr ⟨rfl, Ordinal.lt_succ _⟩

theorem ofNat_lt (hκ : ω ≤ κ) (w : Layer) {m n : Nat} (h : m < n) :
    ofNat hκ w m < ofNat hκ w n :=
  Or.inr ⟨rfl, Ordinal.ofNat_lt_ofNat_iff.mpr h⟩

/-- An infinite depth is above every natural depth of its wait level. -/
theorem ofNat_lt_of_omega_le {c : Class κ} (h : ω ≤ c.depth) (n : Nat) :
    ofNat (Ordinal.le_trans h (Ordinal.le_of_lt c.depth_lt)) c.wait n < c :=
  Or.inr ⟨rfl, Ordinal.lt_of_lt_of_le (Ordinal.ofNat_lt_omega n) h⟩

theorem lt_of_wait {c' c : Class κ} (h : c'.wait < c.wait) : c' < c :=
  Or.inl h

theorem lt_trans {c₁ c₂ c₃ : Class κ} (h₁ : c₁ < c₂) (h₂ : c₂ < c₃) : c₁ < c₃ := by
  rcases h₁ with h₁ | ⟨e₁, d₁⟩ <;> rcases h₂ with h₂ | ⟨e₂, d₂⟩
  · exact Or.inl (Ordinal.lt_trans h₁ h₂)
  · exact Or.inl (e₂ ▸ h₁)
  · exact Or.inl (e₁ ▸ h₂)
  · exact Or.inr ⟨e₁.trans e₂, Ordinal.lt_trans d₁ d₂⟩

/-- The account is below the unit: a unit opens into any measure of the account. -/
theorem clock_lt_unit (c : Class κ) : c.clock < c.unit :=
  Ordinal.add_lt_add_left (Ordinal.lt_succ _) _

/-- Every depth of a wait level is below the obligations of that level and of the levels above. -/
theorem unit_lt_level {c : Class κ} {v : Layer} (h : c.wait ≤ v) : c.unit < level κ v := by
  have hd : Ordinal.succ (Ordinal.succ c.depth) < span κ :=
    Ordinal.succ_lt_succ_iff.mpr (Ordinal.succ_lt_succ_iff.mpr c.depth_lt)
  refine Ordinal.lt_of_lt_of_le (Ordinal.add_lt_add_left hd _) ?_
  rw [← Ordinal.mul_succ]
  exact Ordinal.mul_le_mul_left (Ordinal.succ_le_succ h) _

/-- A unit of the account is a unit of every lower class. -/
theorem unit_le_clock {c' c : Class κ} (h : c' < c) : c'.unit ≤ c.clock := by
  rcases h with h | ⟨hw, hd⟩
  · refine Ordinal.le_trans (Ordinal.le_of_lt (unit_lt_level Ordinal.le_rfl)) ?_
    exact Ordinal.le_trans (Ordinal.mul_le_mul_left (Ordinal.succ_le_of_lt h) _)
      (Ordinal.le_add_right _ _)
  · unfold unit clock
    rw [hw]
    exact Ordinal.add_le_add_left (Ordinal.succ_le_succ (Ordinal.succ_le_of_lt hd)) _

/-- The obligations below the wait level are below the account: the code may wait for them. -/
theorem level_lt_clock {c : Class κ} {v : Layer} (h : v < c.wait) : level κ v < c.clock := by
  refine Ordinal.lt_of_le_of_lt (Ordinal.mul_le_mul_left (Ordinal.succ_le_of_lt h) _) ?_
  exact Ordinal.lt_add_of_pos_right _ (Ordinal.zero_lt_succ _)

theorem clock_lt_level {c : Class κ} {v : Layer} (h : c.wait ≤ v) : c.clock < level κ v :=
  Ordinal.lt_trans c.clock_lt_unit (unit_lt_level h)

end Class

/-! ## The unit and the account -/

section Fuel
variable {GF : BundledGFunctors} {Idx : Type} [ModelGS Idx GF] {κ : Layer}

/-- The measure `μ` of each obligation of `G`, at the layer `ℓ`. -/
def fuelsAt (G : OblIds) (ℓ : Layer) (μ : Measure) : IProp GF :=
  iprop([∗set] g ∈ G, Obl.fuel g ℓ μ)

/-- One unit of the class `c` for each obligation of the bill: what a spec asks. -/
def Budget (G : OblIds) (c : Class κ) : IProp GF := fuelsAt G c.unit 1

/-- The account of a function of the class `c`. -/
def Fund (G : OblIds) (c : Class κ) (μ : Measure) : IProp GF := fuelsAt G c.clock μ

variable (G : OblIds) (c : Class κ)

/-- The unit opens into any measure of the account. -/
theorem Budget.open (μ : Measure) : Budget (GF := GF) G c ⊢ |==> Fund G c μ :=
  Obl.fuel_extend_set G c.clock_lt_unit μ

theorem Fund.add (μ₁ μ₂ : Measure) :
    Fund (GF := GF) G c (μ₁ + μ₂) ⊣⊢ Fund G c μ₁ ∗ Fund G c μ₂ :=
  Obl.fuel_add_set G c.clock μ₁ μ₂

/-- Code of known size: the account pays the steps. -/
theorem Fund.steps (μ : Measure) : Fund (GF := GF) G c μ ⊢ Obl.fuels G μ :=
  Obl.fuels_init G μ c.clock

/-- A call: one unit of the account is the callee's unit. -/
theorem Fund.call {c' : Class κ} (h : c' < c) : Fund (GF := GF) G c 1 ⊢ |==> Budget G c' :=
  Obl.fuel_layer_mono_set G 1 (Class.unit_le_clock h)

/-- A loop: `b * ℵ` starts at any rank and pays the first pass. -/
theorem Fund.loop {A : Type} {r : A → A → Prop} (hwf : WellFounded r) (a : A) (b : Measure) :
    Fund (GF := GF) G c (b * ℵ) ⊢ |==> (Fund G c (b * ⟪hwf, a⟫) ∗ Fund G c b) :=
  Obl.fuel_mul_set G c.clock b (Measure.rep_large_lt c.clock hwf a)

/-- A loop: a lower rank pays a pass. -/
theorem Fund.pass {A : Type} {r : A → A → Prop} (hwf : WellFounded r) {a' a : A} (h : r a' a)
    (b : Measure) :
    Fund (GF := GF) G c (b * ⟪hwf, a⟫) ⊢ |==> (Fund G c (b * ⟪hwf, a'⟫) ∗ Fund G c b) :=
  Obl.fuel_mul_set G c.clock b (Measure.rep_embed_lt c.clock hwf h)

/-- A wait: `Q` holds if it holds given one pass and the right to start again for each credit of
the obligation waited for. -/
theorem Fund.wait (k : OblId) {ℓ : Layer} (h : ℓ < c.clock) (b : Measure) (Q : IProp GF) :
    □ ((Wit.cred k 1 ==∗ Q) ==∗ Fund G c b -∗ Q) ∗ Wit.layer k ℓ ∗ Fund G c (b * ▽ + b) ⊢
      |==> Q := by
  have hadd := (Fund.add (GF := GF) G c (b * ▽) b).1
  unfold Fund fuelsAt at hadd ⊢
  iintro ⟨#IH, #Wl, HF⟩
  icases hadd $$ HF with ⟨HFw, HF⟩
  imod Wit.layer_ind k ℓ G c.clock b iprop(([∗set] g ∈ G, Obl.fuel g c.clock b) -∗ Q) h $$ [HFw]
    with HP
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
    Fair.fuels (GF := GF) kw α F ⊢ Fund G c (b * ▽) ==∗
      Fair.fuels kw α (F ∪ (FiniteMap.ofSet (c.clock, b) G : OblMap (Layer × Measure))) :=
  Fair.fuels_add_map kw α F G c.clock b

/-- One unit pays two lower units. -/
theorem Budget.two {c₁ c₂ : Class κ} (h₁ : c₁ < c) (h₂ : c₂ < c) :
    Budget (GF := GF) G c ⊢ |==> (Budget G c₁ ∗ Budget G c₂) := by
  iintro H
  imod Budget.open G c (1 + 1) $$ H with H
  icases (Fund.add G c 1 1).1 $$ H with ⟨H₁, H₂⟩
  imod Fund.call G c h₁ $$ H₁ with H₁
  imod Fund.call G c h₂ $$ H₂ with H₂
  imodintro
  isplitl [H₁]
  · iexact H₁
  · iexact H₂

/-- A unit of a class is a unit of every lower class. -/
theorem Budget.lower {c' : Class κ} (h : c' < c) : Budget (GF := GF) G c ⊢ |==> Budget G c' := by
  iintro H
  imod Budget.open G c 1 $$ H with H
  iapply Fund.call G c h $$ H

/-! ## Obligations -/

/-- Obligations are born with one unit at their level.  The unit is a unit of every class that
does not wait for that level. -/
theorem Budget.ofLevels {v : Layer} (h : c.wait ≤ v) :
    fuelsAt (GF := GF) G (Class.level κ v) 1 ⊢ |==> Budget G c :=
  Obl.fuel_extend_set G (Class.unit_lt_level h) 1

open BigSepS in
/-- The same for one obligation. -/
theorem Budget.ofLevel {v : Layer} (h : c.wait ≤ v) (k : OblId) :
    Obl.fuel (GF := GF) k (Class.level κ v) 1 ⊢ |==> Budget {k} c := by
  unfold Budget fuelsAt
  exact (Obl.fuel_extend k (Class.unit_lt_level h) 1).trans
    (BIUpdate.mono (bigSepS_singleton (Φ := fun g => Obl.fuel g c.unit 1)).2)

open BigSepS in
/-- A running function takes a new obligation into its account for one unit above the account. -/
theorem Fund.adopt {ℓ : Layer} (h : c.clock < ℓ) (k : OblId) (μ : Measure) :
    Obl.fuel (GF := GF) k ℓ 1 ⊢ |==> Fund {k} c μ := by
  unfold Fund fuelsAt
  exact (Obl.fuel_extend k h μ).trans
    (BIUpdate.mono (bigSepS_singleton (Φ := fun g => Obl.fuel g c.clock μ)).2)

/-! ## The cost of code, in symbols -/

/-- The cost of a piece of code.  Its symbols stand for the code whose cost is not known. -/
inductive Cost where
  /-- Code of known size. -/
  | steps (n : Nat)
  /-- A call of a lower class. -/
  | call
  /-- A loop on a variant, with the cost of one pass. -/
  | loop (pass : Cost)
  /-- A loop that waits for an obligation, with the cost of one pass. -/
  | wait (pass : Cost)
  | seq (a b : Cost)

/-- The measure of a cost, at the layer of the account. -/
def Cost.measure : Cost → Measure
  | .steps n => (n : Measure)
  | .call => 1
  | .loop b => b.measure * ℵ
  | .wait b => b.measure * ▽ + b.measure
  | .seq a b => a.measure + b.measure

/-- A unit pays any cost. -/
theorem Budget.pay (κ : Cost) : Budget (GF := GF) G c ⊢ |==> Fund G c κ.measure :=
  Budget.open G c κ.measure

/-! ## A clock: the rank of what is left to run -/

/-- A clock at the rank `a` that pays `s` for each step down. -/
def Clock (s : Measure) {A : Type} {r : A → A → Prop} (hwf : WellFounded r) (a : A) : IProp GF :=
  Fund G c (s * ⟪hwf, a⟫)

/-- A unit starts a clock at any rank. -/
theorem Budget.clock (s : Measure) {A : Type} {r : A → A → Prop} (hwf : WellFounded r) (a : A) :
    Budget (GF := GF) G c ⊢ |==> Clock G c s hwf a :=
  Budget.open G c _

theorem Clock.tick (s : Measure) {A : Type} {r : A → A → Prop} (hwf : WellFounded r) {a' a : A}
    (h : r a' a) :
    Clock (GF := GF) G c s hwf a ⊢ |==> (Clock G c s hwf a' ∗ Fund G c s) :=
  Fund.pass G c hwf h s

/-! ## The clock of machine code

The rank of the address `pc` under the loop variant `a`, in code that ends at `stop`, is the
pair `(a, stop - pc)`.  An instruction that moves forward lowers the address part; a jump back
lowers the variant.  Each pays the clock's unit `s`: no instruction is counted. -/

/-- The order of the ranks of machine code. -/
abbrev CodeLt {A : Type} (r : A → A → Prop) : A × Nat → A × Nat → Prop :=
  Prod.Lex r (fun m n : Nat => m < n)

theorem CodeLt.wf {A : Type} {r : A → A → Prop} (hwf : WellFounded r) : WellFounded (CodeLt r) :=
  (Prod.lex ⟨r, hwf⟩ Nat.lt_wfRel).wf

/-- The clock of machine code at the address `pc` under the variant `a`. -/
def CodeClock (s : Measure) {A : Type} {r : A → A → Prop} (hwf : WellFounded r) (a : A)
    (stop pc : Nat) : IProp GF :=
  Clock G c s (CodeLt.wf hwf) (a, stop - pc)

/-- A unit starts the clock anywhere. -/
theorem Budget.codeClock (s : Measure) {A : Type} {r : A → A → Prop} (hwf : WellFounded r) (a : A)
    (stop pc : Nat) :
    Budget (GF := GF) G c ⊢ |==> CodeClock G c s hwf a stop pc :=
  Budget.clock G c s _ _

/-- An instruction that moves forward is paid by the address. -/
theorem CodeClock.forward (s : Measure) {A : Type} {r : A → A → Prop} (hwf : WellFounded r)
    (a : A) {stop pc pc' : Nat} (h : pc < pc') (h' : pc' ≤ stop) :
    CodeClock (GF := GF) G c s hwf a stop pc ⊢
      |==> (CodeClock G c s hwf a stop pc' ∗ Obl.fuels G s) :=
  (Clock.tick G c s (CodeLt.wf hwf)
    (Prod.Lex.right a (show stop - pc' < stop - pc by omega))).trans
    (BIUpdate.mono (sep_mono_right (Fund.steps G c s)))

/-- A jump back is paid by the variant going down. -/
theorem CodeClock.back (s : Measure) {A : Type} {r : A → A → Prop} (hwf : WellFounded r)
    {a' a : A} (h : r a' a) (stop pc pc' : Nat) :
    CodeClock (GF := GF) G c s hwf a stop pc ⊢
      |==> (CodeClock G c s hwf a' stop pc' ∗ Obl.fuels G s) :=
  (Clock.tick G c s (CodeLt.wf hwf) (Prod.Lex.left _ _ h)).trans
    (BIUpdate.mono (sep_mono_right (Fund.steps G c s)))

end Fuel

end Proto
