/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Budget.HeapLang.Tactics
public import Lantana.HeapLang.Sig.Printing

/-! # Tests of the gas tactics

At the general binders of HeapLang's laws: `size_lt_open`; `gas_step` and `gas_pures`, which end
at `g g` and keep a plain goal plain; `gas_pures` with facts, and in a loop by `lwp_cofix`, where
it stops at the coinduction hypothesis; `gas_fuel` before a heap step, and with a part of the code
that is not known; each form of `gas_unit`; `gas_choose` by a law with and without a fair choice;
bills paid by several gases (an insertion, an erasure, a union, a difference, a pair); each
refusal, pinned by its message. At a variable signature, after `lwp_start`: a function paid by a
unit of its depth and a client that pays its two calls from the gas of its own (`incr_spec`,
`incrTwice_spec`), a step at `r g`, a pure condition left as a goal, and refusals. See
`Lantana/Budget/HeapLang/Tactics.lean`. -/

@[expose] public noncomputable section

namespace LantanaTest.Budget.HeapLang.Tactics

open Iris Iris.BI Iris.ProofMode NoStepIndex Lantana Lantana.Model Lantana.HeapLang
open Lantana.HeapLangNotation
open Ordinals (Ordinal)
open scoped Lantana.Measure

/-- A function that calls itself forever. -/
def spin : Val := hl_val(rec spin x := spin x)

/-- A function that calls its argument twice. -/
def twice : Val := hl_val(λ f, f #(); f #())

/-! ## `size_lt_open` -/

example (e : Exp) : (hl(&e + #1)).size < (hl(#2 + (&e + #1))).size := by
  size_lt_open

/-- Nothing to compute: the sizes are compared as they are. -/
example (e : Exp) : e.size < e.size + 1 := by
  size_lt_open

section General

variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)] [HeapLangIn B]
  [ThreadMapIn B] [TraceIn Exp State Empty B] {U : Type 3 → Type 3} [InvIn GF U] {Idx : Type}
  [ModelIn Idx B] [FairChoices Idx]
variable {β : Bound Ordinal.{2}} {d : Label Ordinal.{2} B GF U → iProp B GF}
  {J : LCallSpec B GF Exp Val} {r g : LConf B GF Exp Val → iProp B GF} {i : ThreadId}
  {E : NSet Name} {C : List ECtxItem} {D : OblIds}

/-! ## `gas_step` and `gas_pures` -/

/-- The steps keep the bill, the gas at the size of the code after the step plus one, and the
token at the reduct; the goal ends at `g g`. -/
example (L : Layer) (δ : Depth) (Φ : Val → iProp B GF) :
    threadExpr i C hl(v(λ x, if x = #1 then #4 else x + #1) #2) ∗ thCarriers i D ∗
      Budget.gas D L δ ℵ ∗
      (threadExpr i C hl(#3) -∗ thCarriers i D -∗ Budget.gas D L δ ↑1 -∗
        glwp β d J g g i E hl(#3) Φ) ⊢
      glwp β d J r g i E hl(v(λ x, if x = #1 then #4 else x + #1) #2) Φ := by
  iintro ⟨HT, HD, HGas, H⟩
  gas_step
  gas_pures
  iapply H $$ HT HD HGas

/-- A plain goal stays plain. -/
example (L : Layer) (Φ : Val → iProp B GF) :
    threadExpr i C hl(v(λ x, if x = #1 then #4 else x + #1) #2) ∗ thCarriers i D ∗
      Budget.unit D L (Depth.above []) ∗
      (threadExpr i C hl(#3) -∗ plwp β d J ⊥ i E hl(#3) Φ) ⊢
      plwp β d J ⊥ i E hl(v(λ x, if x = #1 then #4 else x + #1) #2) Φ := by
  iintro ⟨HT, HD, HB, H⟩
  imod Budget.enter $$ HB with HGas
  gas_pures
  iapply H $$ HT

/- The second step into `spin` leaves as much code as there was: the gas does not pay for it.
The message names the gas and the expression. -/
/--
error: gas_step: no unit left in HGas : Budget.gas D L (Depth.inner []) ↑3 for a step of
  hl((v(rec spin x := spin x)) #())
the code that is left has the size 2, which is not below 2: a spec has to pay for it
-/
#guard_msgs in
example (L : Layer) (Φ : Val → iProp B GF) :
    threadExpr i C hl(v(&spin) #()) ⊢ thCarriers i D -∗ Budget.unit D L (Depth.above []) -∗
      glwp β d J r g i E hl(v(&spin) #()) Φ := by
  iintro HT HD HB
  imod Budget.enter $$ HB with HGas
  unfold spin
  gas_step
  gas_step

/-- `gas_pures` stops before the step that the gas does not pay for. -/
example (L : Layer) (Φ : Val → iProp B GF) :
    threadExpr i C hl(v(&spin) #()) ∗ thCarriers i D ∗ Budget.unit D L (Depth.above []) ∗
      (threadExpr i C hl(v(&spin) #()) -∗ Budget.gas D L (Depth.inner []) ↑3 -∗
        glwp β d J g g i E hl(v(&spin) #()) Φ) ⊢
      glwp β d J r g i E hl(v(&spin) #()) Φ := by
  iintro ⟨HT, HD, HB, H⟩
  imod Budget.enter $$ HB with HGas
  unfold spin
  gas_pures
  iapply H $$ HT HGas

/-- `gas_pures [hn]` decides `n ≤ 0` by the fact `hn` and goes on with the branch. -/
example (L : Layer) (δ : Depth) (n : Int) (hn : n ≤ 0) (Φ : Val → iProp B GF) :
    threadExpr i C hl(if #n ≤ #0 then #1 else #2) ∗ thCarriers i D ∗ Budget.gas D L δ ℵ ∗
      (threadExpr i C hl(#1) -∗ Φ hl_val(#1)) ⊢
      glwp β d J r g i E hl(if #n ≤ #0 then #1 else #2) Φ := by
  iintro ⟨HT, HD, HGas, H⟩
  gas_pures [hn]
  iapply glwp_value
  iapply H $$ HT

/-- Without facts, `gas_pures` stops at the comparison of open values. -/
example (L : Layer) (δ : Depth) (n : Int) (Φ : Val → iProp B GF) :
    threadExpr i C hl(v(λ x, if x ≤ #0 then #1 else #2) #n) ∗ thCarriers i D ∗
      Budget.gas D L δ ℵ ∗
      (threadExpr i C hl(if #(decide (n ≤ 0)) then #1 else #2) -∗
        glwp β d J g g i E hl(if #(decide (n ≤ 0)) then #1 else #2) Φ) ⊢
      glwp β d J r g i E hl(v(λ x, if x ≤ #0 then #1 else #2) #n) Φ := by
  iintro ⟨HT, HD, HGas, H⟩
  gas_pures
  iapply H $$ HT

/-- A counter that counts for ever, with an empty bill; the loop is stated before the increment.
A new gas pays the call of each round, and `gas_pures` stops after it, where the coinduction
hypothesis applies, although its gas would pay the increment. -/
def counter : Val := hl_val(rec loop x := loop (x + #1))

example (L : Layer) (n : Int) (Φ : Val → iProp B GF) :
    threadExpr i C hl(v(&counter) (#n + #1)) ∗ thCarriers i ∅ ⊢
      plwp β d J ⊥ i E hl(v(&counter) (#n + #1)) Φ := by
  iintro ⟨HT, HD⟩
  lwp_cofix as IH generalizing %n
  unfold counter
  ihave ∗HB := Budget.unit_empty L (Depth.above [])
  imod Budget.enter $$ HB with HGas
  gas_step
  iclear HGas
  ihave ∗HB := Budget.unit_empty L (Depth.above [])
  imod Budget.enter $$ HB with HGas
  gas_pures
  iapply IH $$ %(n + 1) HT HD

/-! ## `gas_fuel` -/

/-- The fuel of a load, applied by its tactic; the gas records the size of the code as it
stands. -/
example (L : Layer) (δ : Depth) (l : Loc) (Φ : Val → iProp B GF) :
    threadExpr i C hl(!#l + #1) ∗ thCarriers i D ∗ Budget.gas D L δ ℵ ∗ l ↦ hl_val(#2) ∗
      (threadExpr i C hl(#3) -∗ Budget.gas D L δ ↑1 -∗ glwp β d J g g i E hl(#3) Φ) ⊢
      glwp β d J r g i E hl(!#l + #1) Φ := by
  iintro ⟨HT, HD, HGas, Hl, H⟩
  gas_fuel HF
  lwp_load
  gas_step
  iapply H $$ HT HGas

/-- The fuel of a step from a part of the code that is not known, with `size_lt_open`. -/
example (L : Layer) (δ : Depth) (mk : Nat → Exp) (n : Nat) (Φ : Val → iProp B GF) :
    threadExpr i C hl(if #true then &(mk n) + #1 else #()) ∗ thCarriers i D ∗
      Budget.gas D L δ ℵ ∗
      (threadExpr i C hl(&(mk n) + #1) -∗ Obl.fuels D 1 -∗
        glwp β d J g g i E hl(&(mk n) + #1) Φ) ⊢
      glwp β d J r g i E hl(if #true then &(mk n) + #1 else #()) Φ := by
  iintro ⟨HT, HD, HGas, H⟩
  gas_step
  gas_fuel HF
  iapply H $$ HT HF

/-- The same when the code that is left is the unknown part alone. -/
example (L : Layer) (δ : Depth) (mk : Nat → Exp) (n : Nat) (Φ : Val → iProp B GF) :
    threadExpr i C hl(if #true then &(mk n) else #()) ∗ thCarriers i D ∗ Budget.gas D L δ ℵ ∗
      (threadExpr i C (mk n) -∗ Obl.fuels D 1 -∗ glwp β d J g g i E (mk n) Φ) ⊢
      glwp β d J r g i E hl(if #true then &(mk n) else #()) Φ := by
  iintro ⟨HT, HD, HGas, H⟩
  gas_step
  gas_fuel HF
  iapply H $$ HT HF

/-! ## `gas_unit` -/

/-- The unit of the gas's own depth and layer. -/
example (L : Layer) (δ : Depth) (f : Val) (Φ : Val → iProp B GF) :
    threadExpr i C hl(v(&f) #()) ∗ thCarriers i D ∗ Budget.gas D L δ ℵ ∗
      (Budget.unit D L δ -∗ glwp β d J r g i E hl(v(&f) #()) Φ) ⊢
      glwp β d J r g i E hl(v(&f) #()) Φ := by
  iintro ⟨HT, HD, HGas, H⟩
  gas_unit HU
  iapply H $$ HU

/-- A function that is a variable counts nothing: the calls of `f` are paid by its spec. The
unit of a lower depth. -/
example (L : Layer) (f : Val) (δ : Depth) (Φ : Val → iProp B GF) :
    threadExpr i C hl(v(&twice) v(&f)) ∗ thCarriers i D ∗ Budget.unit D L (Depth.above [δ]) ∗
      (Budget.unit D L δ -∗ glwp β d J g g i E hl(v(&f) #(); v(&f) #()) Φ) ⊢
      glwp β d J r g i E hl(v(&twice) v(&f)) Φ := by
  iintro ⟨HT, HD, HB, H⟩
  imod Budget.enter $$ HB with HGas
  unfold twice
  gas_step
  gas_unit HU : δ
  iapply H $$ HU

/- The fuel and the units record the size of the code as it stands: a second unit before a step
is refused. The size of the gas is a numeral. -/
/--
error: gas_unit: no unit left in HGas : Budget.gas D L (Depth.inner [δ]) ↑4 for a call in
  hl(v(&f) #(); v(&f) #())
the code that is left has the size 4, which is not below 4: a spec has to pay for it
-/
#guard_msgs in
example (L : Layer) (f : Val) (δ : Depth) (Φ : Val → iProp B GF) :
    threadExpr i C hl(v(&f) #(); v(&f) #()) ⊢ thCarriers i D -∗
      Budget.gas D L (Depth.inner [δ]) 5 -∗ glwp β d J r g i E hl(v(&f) #(); v(&f) #()) Φ := by
  iintro HT HD HGas
  gas_unit HU : δ
  gas_unit HU' : δ

/- A call of a function of a depth that the gas does not cover is refused. -/
/--
error: gas_unit: the depth of the call is not known to be at or below the depth of the gas: the
depth of the function has to list it
-/
#guard_msgs (substring := true) in
example (L : Layer) (f : Val) (δ : Depth) (Φ : Val → iProp B GF) :
    threadExpr i C hl(v(&f) #()) ⊢ thCarriers i D -∗ Budget.unit D L (Depth.above []) -∗
      glwp β d J r g i E hl(v(&f) #()) Φ := by
  iintro HT HD HB
  imod Budget.enter $$ HB with HGas
  gas_unit HU : δ

/-! ## `gas_choose` -/

/-- In a context, after the pure step before it: the gas pays both steps, the token and the bill
come back under their names, the number chosen under `%n`. -/
example (L : Layer) (δ : Depth) (hi : ∀ f : Idx, (FairChoices.choice f).thread ≠ i)
    (Φ : Val → iProp B GF) :
    threadExpr i C hl((if #true then chooseNat() else #0) + #1) ∗ thCarriers i D ∗
      Budget.gas D L δ ℵ ∗
      (∀ n : Nat, threadExpr i C hl(#(n : Int) + #1) -∗ thCarriers i D -∗
        Budget.gas D L δ ↑2 -∗ glwp β d J g g i E hl(#(n : Int) + #1) Φ)
      ⊢ glwp β d J r g i E hl((if #true then chooseNat() else #0) + #1) Φ := by
  iintro ⟨HT, HD, HGas, H⟩
  gas_choose glwp_chooseNat hi with %n
  iapply H $$ %n HT HD HGas

/-- With the count of a fair choice: what the law gives beside the token and the bill under the
pattern. -/
example (L : Layer) (δ : Depth) {f : Idx} {e : Nat} (hi : (FairChoices.choice f).thread = i)
    (hf : ∀ f', (FairChoices.choice f').thread = i → f' = f) (Φ : Val → iProp B GF) :
    threadExpr i C hl(chooseNat()) ∗ thCarriers i D ∗ Budget.gas D L δ ℵ ∗ Fair.count f e ∗
      (∀ n : Nat, Fair.count f (e + 1) ∨ Fair.count f e -∗ Φ hl_val(#(n : Int)))
      ⊢ glwp β d J r g i E hl(chooseNat()) Φ := by
  iintro ⟨HT, HD, HGas, Hc, H⟩
  gas_choose glwp_chooseNat_count hi hf $$ [$Hc] with %n (⟨-, Hc⟩ | ⟨-, Hc⟩)
  · iapply H $$ %n
    ileft
    iexact Hc
  · iapply H $$ %n
    iright
    iexact Hc

/- A pattern for what the law gives is refused when it gives nothing. -/
/-- error: gas_choose: the law gives nothing beside the token and the bill: `with %n` -/
#guard_msgs in
example (L : Layer) (δ : Depth) (hi : ∀ f : Idx, (FairChoices.choice f).thread ≠ i)
    (Φ : Val → iProp B GF) :
    threadExpr i C hl(chooseNat()) ⊢ thCarriers i D -∗ Budget.gas D L δ ℵ -∗
      glwp β d J r g i E hl(chooseNat()) Φ := by
  iintro HT HD HGas
  gas_choose glwp_chooseNat hi with %n H

/- The pattern of what the law gives is required. -/
/-- error: gas_choose: the law gives something beside the token and the bill: name it,
`with %n pat` -/
#guard_msgs (whitespace := lax) in
example (L : Layer) (δ : Depth) {f : Idx} {e : Nat} (hi : (FairChoices.choice f).thread = i)
    (hf : ∀ f', (FairChoices.choice f').thread = i → f' = f) (Φ : Val → iProp B GF) :
    threadExpr i C hl(chooseNat()) ⊢ thCarriers i D -∗ Budget.gas D L δ ℵ -∗ Fair.count f e -∗
      glwp β d J r g i E hl(chooseNat()) Φ := by
  iintro HT HD HGas Hc
  gas_choose glwp_chooseNat_count hi hf $$ [$Hc] with %n

/- The gas does not pay for the step before the choice: the message names it. -/
/--
error: gas_choose: no unit left in HGas : Budget.gas D L δ 3 for a step of
  hl(if #true then if #true then chooseNat() else #0 else #0)
the code that is left has the size 2, which is not below 2: a spec has to pay for it
-/
#guard_msgs in
example (L : Layer) (δ : Depth) (hi : ∀ f : Idx, (FairChoices.choice f).thread ≠ i)
    (Φ : Val → iProp B GF) :
    threadExpr i C hl(if #true then (if #true then chooseNat() else #0) else #0) ⊢
      thCarriers i D -∗ Budget.gas D L δ 3 -∗
      glwp β d J r g i E hl(if #true then (if #true then chooseNat() else #0) else #0) Φ := by
  iintro HT HD HGas
  gas_choose glwp_chooseNat hi with %n

/- No `chooseNat()` in evaluation position. -/
/--
error: gas_choose: no chooseNat() in
  hl(!#l)
-/
#guard_msgs in
example (L : Layer) (δ : Depth) (l : Loc) (Φ : Val → iProp B GF) :
    threadExpr i C hl(!#l) ⊢ thCarriers i D -∗ Budget.gas D L δ ℵ -∗
      glwp β d J r g i E hl(!#l) Φ := by
  iintro HT HD HGas
  gas_choose glwp_chooseNat nofun with %n

/-! ## Bills paid by several gases -/

/-- A bill with one more obligation is paid by the gas of the bill and the gas of the obligation,
and stays paid when the obligation is erased; a step, then a call at the lower layer of the
two. -/
example (L L' : Layer) (h : L' ≤ L) (k : OblId) (f : Val) (δ : Depth) (Φ : Val → iProp B GF) :
    threadExpr i C hl(v(&twice) v(&f)) ∗ thCarriers i (D.insert k) ∗
      Budget.gas D L (Depth.inner [δ]) ℵ ∗ Budget.gas {k} L' (Depth.inner [δ]) ℵ ∗
      (thCarriers i (D.insert k) -∗ thCarriers i ((D.insert k).erase k)) ∗
      (Budget.unit ((D.insert k).erase k) L' δ -∗
        glwp β d J g g i E hl(v(&f) #(); v(&f) #()) Φ) ⊢
      glwp β d J r g i E hl(v(&twice) v(&f)) Φ := by
  iintro ⟨HT, HD, HGas, HGk, Hk, H⟩
  unfold twice
  gas_step
  ihave HD := Hk $$ HD
  gas_unit HU : δ at L'
  iapply H $$ HU

/-- A bill of two obligations is paid by one gas for each, at different layers: the unit is at
a layer at or below both. -/
example (k₁ k₂ : OblId) (f : Val) (δ : Depth) (Φ : Val → iProp B GF) :
    threadExpr i C hl(v(&f) #()) ∗ thCarriers i {k₁, k₂} ∗ Budget.gas {k₁} 2 δ ℵ ∗
      Budget.gas {k₂} 1 δ ℵ ∗ (Budget.unit {k₁, k₂} 0 δ -∗ glwp β d J r g i E hl(v(&f) #()) Φ) ⊢
      glwp β d J r g i E hl(v(&f) #()) Φ := by
  iintro ⟨HT, HD, H₁, H₂, H⟩
  gas_unit HU at 0
  iapply H $$ HU

/-- A union and a difference: the fuel of a step from each gas. -/
example (K₁ K₂ K : OblIds) (L : Layer) (δ : Depth) (f : Val) (Φ : Val → iProp B GF) :
    threadExpr i C hl(v(&f) #()) ∗ thCarriers i ((K₁ ∪ K₂) \ K) ∗ Budget.gas K₁ L δ ℵ ∗
      Budget.gas K₂ L δ ℵ ∗
      (Obl.fuels ((K₁ ∪ K₂) \ K) 1 -∗ glwp β d J r g i E hl(v(&f) #()) Φ) ⊢
      glwp β d J r g i E hl(v(&f) #()) Φ := by
  iintro ⟨HT, HD, H₁, H₂, H⟩
  gas_fuel HF
  iapply H $$ HF

/-- At `r g`, a step by the gases of an insertion ends at `g g`. -/
example (L : Layer) (k : OblId) (δ : Depth) (Φ : Val → iProp B GF) :
    threadExpr i C hl(v(λ x, x + #1) #2) ∗ thCarriers i (D.insert k) ∗ Budget.gas D L δ ℵ ∗
      Budget.gas {k} L δ ℵ ∗ (threadExpr i C hl(#3) -∗ glwp β d J g g i E hl(#3) Φ) ⊢
      glwp β d J r g i E hl(v(λ x, x + #1) #2) Φ := by
  iintro ⟨HT, HD, HGas, HGk, H⟩
  gas_step
  gas_step
  iapply H $$ HT

/- A unit above the layer of a gas is refused. -/
/--
error: gas_unit: the layer of the unit is not known to be at or below the layer of the gas
-/
#guard_msgs (substring := true) in
example (k₁ k₂ : OblId) (f : Val) (δ : Depth) (Φ : Val → iProp B GF) :
    threadExpr i C hl(v(&f) #()) ⊢ thCarriers i {k₁, k₂} -∗ Budget.gas {k₁} 2 δ ℵ -∗
      Budget.gas {k₂} 1 δ ℵ -∗ glwp β d J r g i E hl(v(&f) #()) Φ := by
  iintro HT HD H₁ H₂
  gas_unit HU at 2

/- Gases at different layers give a unit only at a layer that is named. -/
/--
error: gas_unit: the gases of the bill are at different layers: give the layer of the unit
(gas_unit HB : d' at L')
-/
#guard_msgs in
example (k₁ k₂ : OblId) (f : Val) (δ : Depth) (Φ : Val → iProp B GF) :
    threadExpr i C hl(v(&f) #()) ⊢ thCarriers i {k₁, k₂} -∗ Budget.gas {k₁} 2 δ ℵ -∗
      Budget.gas {k₂} 1 δ ℵ -∗ glwp β d J r g i E hl(v(&f) #()) Φ := by
  iintro HT HD H₁ H₂
  gas_unit HU

/- Gases of different depths give a unit only of a depth that is named. -/
/--
error: gas_unit: the gases of the bill are of different depths: give the depth of the unit
(gas_unit HB : d')
-/
#guard_msgs in
example (k₁ k₂ : OblId) (f : Val) (δ₁ δ₂ : Depth) (Φ : Val → iProp B GF) :
    threadExpr i C hl(v(&f) #()) ⊢ thCarriers i {k₁, k₂} -∗ Budget.gas {k₁} 1 δ₁ ℵ -∗
      Budget.gas {k₂} 1 δ₂ ℵ -∗ glwp β d J r g i E hl(v(&f) #()) Φ := by
  iintro HT HD H₁ H₂
  gas_unit HU

/-! ## The other refusals -/

/- A bill that no gas pays. -/
/--
error: gas_fuel: no gas of the bill
  {k₁, k₂}
of the thread: a hypothesis Budget.gas D _ _ _ for it, one for each part of an insertion or a
union, or those of S for S.erase k or S \ K
-/
#guard_msgs in
example (k₁ k₂ : OblId) (f : Val) (δ : Depth) (Φ : Val → iProp B GF) :
    threadExpr i C hl(v(&f) #()) ⊢ thCarriers i {k₁, k₂} -∗ Budget.gas {k₁} 2 δ ℵ -∗
      glwp β d J r g i E hl(v(&f) #()) Φ := by
  iintro HT HD H₁
  gas_fuel HF

/- A gas whose size is neither `ℵ` nor a natural number. -/
/--
error: gas_step: the size of the gas is not ℵ or a natural number:
  μ
-/
#guard_msgs in
example (L : Layer) (δ : Depth) (μ : Measure) (Φ : Val → iProp B GF) :
    threadExpr i C hl(if #true then #1 else #2) ⊢ thCarriers i D -∗ Budget.gas D L δ μ -∗
      glwp β d J r g i E hl(if #true then #1 else #2) Φ := by
  iintro HT HD HGas
  gas_step

/-- error: gas_pures: the expression is a value -/
#guard_msgs in
example (L : Layer) (δ : Depth) (Φ : Val → iProp B GF) :
    threadExpr i C hl(#1) ⊢ thCarriers i D -∗ Budget.gas D L δ ℵ -∗
      glwp β d J r g i E hl(#1) Φ := by
  iintro HT HD HGas
  gas_pures

/--
error: gas_step: no one-step pure redex in
  hl(!#l)
-/
#guard_msgs in
example (L : Layer) (δ : Depth) (l : Loc) (Φ : Val → iProp B GF) :
    threadExpr i C hl(!#l) ⊢ thCarriers i D -∗ Budget.gas D L δ ℵ -∗
      glwp β d J r g i E hl(!#l) Φ := by
  iintro HT HD HGas
  gas_step

/--
error: gas_step: no hypothesis threadExpr i _
  hl(if #true then #1 else #2)
(the token of the thread)
-/
#guard_msgs in
example (L : Layer) (δ : Depth) (Φ : Val → iProp B GF) :
    thCarriers i D ∗ Budget.gas D L δ ℵ ⊢ glwp β d J r g i E hl(if #true then #1 else #2) Φ := by
  iintro ⟨HD, HGas⟩
  gas_step

/-- error: gas_unit: no hypothesis thCarriers i _ (the bill of the thread) -/
#guard_msgs in
example (L : Layer) (δ : Depth) (f : Val) (Φ : Val → iProp B GF) :
    threadExpr i C hl(v(&f) #()) ∗ Budget.gas D L δ ℵ ⊢ glwp β d J r g i E hl(v(&f) #()) Φ := by
  iintro ⟨HT, HGas⟩
  gas_unit HU

/-- error: gas_step: the goal is not a glwp of HeapLang in the proof mode -/
#guard_msgs in
example (P : iProp B GF) : P ⊢ P := by
  iintro HP
  gas_step

/-- error: gas_fuel: the goal is not a glwp of HeapLang in the proof mode -/
#guard_msgs in
example (P : iProp B GF) : P ⊢ P := by
  iintro HP
  gas_fuel HF

end General

/-! ## At a signature -/

section Signature

open scoped Lantana.HeapLang.Sig

variable {S : Sig}

/-- `λ l, l ← !l + 1`. -/
def incr : Val := hl_val(λ l, l ← !l + #1)

/-- The depth of `incr`, which calls nothing. -/
abbrev incrDepth : Depth := Depth.above []

/-- `incr` paid by a unit of its depth: a step, the fuel of the load, a step, the fuel of the
store. -/
theorem incr_spec (L : Layer) (i : ThreadId) (D : OblIds) (l : Loc) (n : Int) :
    l{{ thCarriers i D ∗ Budget.unit D L incrDepth ∗ l ↦ hl_val(#n) }}
      hl(v(&incr) #l) @ i
    l{{ RET hl_val(#()); thCarriers i D ∗ l ↦ hl_val(#(n + 1)) }} := by
  lwp_start
  iintro ⟨HD, HB, Hl⟩ HΦ
  imod Budget.enter $$ HB with HGas
  unfold incr
  gas_step
  gas_fuel HF₁
  lwp_load
  gas_step
  gas_fuel HF₂
  lwp_store
  lwp_value
  imodintro
  iapply HΦ
  iframe HT HD Hl

/-- `λ l, incr l; incr l`. -/
def incrTwice : Val := hl_val(λ l, v(&incr) l; v(&incr) l)

/-- The depth of `incrTwice`, which calls `incr`. -/
abbrev incrTwiceDepth : Depth := Depth.above [incrDepth]

/-- `incrTwice` paid by a unit of its depth: each call by a unit of the depth of `incr`. -/
theorem incrTwice_spec (L : Layer) (i : ThreadId) (D : OblIds) (l : Loc) (n : Int) :
    l{{ thCarriers i D ∗ Budget.unit D L incrTwiceDepth ∗ l ↦ hl_val(#n) }}
      hl(v(&incrTwice) #l) @ i
    l{{ RET hl_val(#()); thCarriers i D ∗ l ↦ hl_val(#(n + 1 + 1)) }} := by
  lwp_start
  iintro ⟨HD, HB, Hl⟩ HΦ
  imod Budget.enter $$ HB with HGas
  unfold incrTwice
  gas_step
  gas_unit HB : incrDepth
  lwp_apply incr_spec L i D l n $$ [$HD $HB $Hl] with ⟨HT, HD, Hl⟩
  gas_pures
  gas_unit HB : incrDepth
  lwp_apply incr_spec L i D l (n + 1) $$ [$HD $HB $Hl] with ⟨HT, HD, Hl⟩
  iapply HΦ
  iframe HT HD Hl

/-- At the hypotheses `r g` of a signature's judgment, a step ends at `g g`. -/
example (G : S.Know) (r g : LConf S.Base S.GF Exp Val → S.iProp) (i : ThreadId) (D : OblIds)
    (C : List ECtxItem) (L : Layer) (δ : Depth) (Φ : Val → S.iProp) :
    threadExpr i C hl(v(λ x, x + #1) #2) ∗ thCarriers i D ∗ Budget.gas D L δ ℵ ∗
      (threadExpr i C hl(#3) -∗ S.glwpAt G g g i ⊤ hl(#3) Φ) ⊢
      S.glwpAt G r g i ⊤ hl(v(λ x, x + #1) #2) Φ := by
  iintro ⟨HT, HD, HGas, H⟩
  gas_pures
  iapply H $$ HT

/-- A pure condition that `trivial` and `decide` do not prove is left as a goal. -/
example (i : ThreadId) (D : OblIds) (L : Layer) (v w : Val)
    (h : v.compareSafe w = true ∧ True) :
    l{{ thCarriers i D ∗ Budget.gas D L (Depth.inner []) ℵ }} hl(&v = &w) @ i
    l{{ RET hl_val(#(v == w)); thCarriers i D }} := by
  lwp_start
  iintro ⟨HD, HGas⟩ HΦ
  gas_step
  case hφ => exact h.1
  lwp_value
  imodintro
  iapply HΦ
  iframe HT HD

/- The second step into `spin` is refused, the code that is left being as large. -/
/--
error: gas_pures: no unit left in HGas : Budget.gas D L (Depth.inner []) ↑3 for a step of
  hl((v(rec spin x := spin x)) #())
the code that is left has the size 2, which is not below 2: a spec has to pay for it
-/
#guard_msgs in
example (i : ThreadId) (D : OblIds) (L : Layer) :
    l{{ thCarriers i D ∗ Budget.unit D L (Depth.above []) }} hl(v(&spin) #()) @ i
    l{{ RET hl_val(#()); thCarriers i D }} := by
  lwp_start
  iintro ⟨HD, HB⟩ HΦ
  imod Budget.enter $$ HB with HGas
  unfold spin
  gas_step
  gas_pures

/- The unit of a call at a bill that no gas pays. -/
/--
error: gas_unit: no gas of the bill
  D
of the thread: a hypothesis Budget.gas D _ _ _ for it, one for each part of an insertion or a
union, or those of S for S.erase k or S \ K
-/
#guard_msgs in
example (i : ThreadId) (D : OblIds) (L : Layer) (l : Loc) (n : Int) :
    l{{ thCarriers i D ∗ Budget.unit D L incrTwiceDepth ∗ l ↦ hl_val(#n) }}
      hl(v(&incrTwice) #l) @ i
    l{{ RET hl_val(#()); thCarriers i D ∗ l ↦ hl_val(#(n + 1 + 1)) }} := by
  lwp_start
  iintro ⟨HD, HB, Hl⟩ HΦ
  gas_unit HU : incrDepth

end Signature

end LantanaTest.Budget.HeapLang.Tactics

end
