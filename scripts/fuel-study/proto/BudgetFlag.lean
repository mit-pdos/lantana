import Budget
import Lantana.HeapLang.Examples.FlagClient

/-! The flag and its client against `Budget`.  A statement names a depth and no other measure,
and no proof opens a callee's spec or counts steps.  Each step takes one unit of the gas, and the
gas gives the next unit when the code that is left is smaller. -/

noncomputable section
namespace Proto

open Iris Iris.BI Lantana Lantana.HeapLang Lantana.Language Ordinals
open Lantana.HeapLang.Examples.Flag (flagTk isFlag flagInv v0 v1 alwaysN pointsToN pointsToN_subset)
open Lantana.HeapLang.Examples.FlagClient (writer reader xLoc xVal vUnit writerReturnN)
open Lantana.HeapLang.Examples
open scoped Lantana.TrSpec Lantana.TrProp Lantana.Measure Ordinals.Ordinal

/-! ## The size of code -/

mutual
/-- The size of code: one for each node that is not a value or a variable.  A closure that is
applied where it is written counts with its body. -/
def size : Exp → Nat
  | .val _ => 0
  | .var _ => 0
  | .rec_ _ _ e => size e + 1
  | .app (.val v) e₂ => bodySize v + size e₂ + 1
  | .app e₁ e₂ => size e₁ + size e₂ + 1
  | .unOp _ e => size e + 1
  | .binOp _ e₁ e₂ => size e₁ + size e₂ + 1
  | .if e₀ e₁ e₂ => size e₀ + max (size e₁) (size e₂) + 1
  | .pair e₁ e₂ => size e₁ + size e₂ + 1
  | .fst e => size e + 1
  | .snd e => size e + 1
  | .injL e => size e + 1
  | .injR e => size e + 1
  | .case e₀ e₁ e₂ => size e₀ + max (size e₁) (size e₂) + 2
  | .allocN e₁ e₂ => size e₁ + size e₂ + 1
  | .free e => size e + 1
  | .load e => size e + 1
  | .store e₁ e₂ => size e₁ + size e₂ + 1
  | .cmpXchg e₀ e₁ e₂ => size e₀ + size e₁ + size e₂ + 1
  | .xchg e₁ e₂ => size e₁ + size e₂ + 1
  | .faa e₁ e₂ => size e₁ + size e₂ + 1
  | .fork _ => 1
  | .label _ e => size e + 1
  | .chooseNat => 1

/-- The size of the body of a closure. -/
def bodySize : Val → Nat
  | .rec_ _ _ e => size e
  | _ => 0
end

/-- The steps of one run of a function: its call and its body. -/
def bodySteps (v : Val) : Nat := bodySize v + 1

open Lean Meta in
/-- The value of a closed natural number term, by the kernel's reduction. -/
def evalNatTerm (e : Expr) : MetaM Nat := do
  let r ← ofExceptKernelException (Kernel.whnf (← getEnv) (← getLCtx) e)
  match r.nat? <|> r.rawNatLit? with
  | some n => return n
  | none =>
    if r.isConstOf ``Nat.zero then return 0
    else throwError "nat%: not a numeral: {r}"

open Lean Elab Term Meta in
/-- The value of a closed natural number term, as a numeral. -/
elab "nat% " t:term : term => do
  let e ← instantiateMVars (← elabTerm t (some (mkConst ``Nat)))
  return mkNatLit (← evalNatTerm e)

example : (nat% bodySteps Flag.set) = 2 := rfl
example : (nat% bodySteps Flag.wait) = 6 := rfl
example : (nat% bodySteps writer) = 5 := rfl

/-! ## The gas of a thread -/

open Lean Elab Tactic Meta in
/-- Closes `m < n` when the kernel evaluates `m` and `n` to numerals.  The proof is `rfl` on
`Nat.ble`, which the kernel checks. -/
elab "nat_lt_eval" : tactic => withMainContext do
  let goal ← getMainGoal
  let ty ← instantiateMVars (← goal.getType)
  unless ty.isAppOfArity ``LT.lt 4 do throwError "nat_lt_eval: not a comparison{indentExpr ty}"
  let a := ty.getArg! 2
  let b := ty.getArg! 3
  let eval (e : Expr) : MetaM Nat := do
    try evalNatTerm e
    catch _ => throwError "the size of the code is not known: a spec has to pay for it{indentExpr e}"
  let x ← eval a
  let y ← eval b
  unless x < y do
    throwError "the code that is left has the size {x}, which is not below {y}: \
      a spec has to pay for it"
  let refl := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)
  goal.assign (mkApp3 (mkConst ``Nat.le_of_ble_eq_true) (mkApp (mkConst ``Nat.succ) a) b refl)
  replaceMainGoal []

/-- The size check for code with a part that is not known, such as a function that is a variable:
the sizes are compared with the unknown part left as it is. -/
macro "size_lt_open" : tactic =>
  `(tactic| (simp only [size, bodySize, Exp.subst, Exp.substStr, Exp.ofVal, ↓reduceIte] <;> omega))

/-- The code that is left is smaller than the code of the last unit, or the gas is `ℵ`. -/
macro "size_lt" : tactic =>
  `(tactic| first
    | exact Depth.nat_lt_large _
    | (refine Depth.nat_lt ?_; first | nat_lt_eval | size_lt_open | nat_lt_eval))

section Specs
variable {GF : BundledGFunctors} {Idx : Type} [ModelGS Idx GF] [HeapGS GF] [FairChoices Idx]
set_option linter.unusedSectionVars false

/-- After a step, the gas gives the next unit if the code that is left is smaller. -/
theorem GasBelow.next {G : OblIds} {w : Layer} {d μ : Measure} {i : ThreadId}
    {C : List ECtxItem} {e : Exp} :
    threadExpr (GF := GF) i C e ⊢ GasBelow G w d μ -∗ ⌜((size e : Nat) : Measure) < μ⌝ -∗
      |==> (threadExpr i C e ∗ GasBelow G w d ((size e : Nat) : Measure) ∗ Budget G w d) := by
  iintro HT HGas %h
  imod GasBelow.take G w h $$ HGas with ⟨HGas, HB⟩
  imodintro
  iframe

end Specs

/-- `gas_next HT HB HGas`: the gas `HGas` gives the unit `HB` for the code of the token `HT`. -/
macro "gas_next " HT:ident ppSpace HB:ident ppSpace HGas:ident : tactic =>
  `(tactic| (ihave Hnext := GasBelow.next $$ $HT:ident $HGas:ident
             imod Hnext $$ %(by size_lt) with ⟨$HT:ident, $HGas:ident, $HB:ident⟩))

/-- `gas_step HT HB HGas`: one pure step of the goal, paid by the unit in hand
`HB : Budget G w d`; the gas `HGas : GasBelow G w d μ` then gives the next unit for the code of
the token `HT`.  `gas_step HT HB HGas with Hc : o` also gives `Hc : £ₒ o`. -/
syntax (name := gasStep) "gas_step " colGt ident ppSpace colGt ident ppSpace colGt ident
  (" with " ident " : " term)? : tactic

macro_rules
  | `(tactic| gas_step $HT:ident $HB:ident $HGas:ident) =>
    `(tactic| (imod Budget.step _ _ _ $$ $HB:ident with $HB:ident
               lwp_step
               iclear $HB:ident
               gas_next $HT:ident $HB:ident $HGas:ident))
  | `(tactic| gas_step $HT:ident $HB:ident $HGas:ident with $Hc:ident : $o) =>
    `(tactic| (imod Budget.step _ _ _ $$ $HB:ident with $HB:ident
               lwp_step with $Hc:ident : $o
               iclear $HB:ident
               gas_next $HT:ident $HB:ident $HGas:ident))

section Specs
variable {GF : BundledGFunctors} {Idx : Type} [ModelGS Idx GF] [HeapGS GF] [FairChoices Idx]
set_option linter.unusedSectionVars false

/-! ## The flag -/

/-- The depth of `Flag.set`: it calls nothing. -/
abbrev setDepth : Measure := Depth.above []

/-- The depth of `Flag.wait`: it calls nothing. -/
abbrev waitDepth : Measure := Depth.above []

/-- `Flag.set` on the thread's own flag, at any wait level. -/
theorem set_thread_spec (w : Layer) (lc : Fuel) (i : ThreadId) (l : Loc) (G : OblIds)
    (k : OblId) (ℓ : Layer) (C : List ECtxItem) :
    ⊢@{IProp GF} l{{{ threadExpr i C hl(v(&Flag.set) #l) ∗ thKids i G ∗ thCarriers i G ∗
          Budget G w setDepth ∗ ⌜k ∈ G⌝ ∗ oblKids k ∅ ∗ flagTk l k ∗ isFlag l k ℓ }}}
        hl(v(&Flag.set) #l) @ i
      l{{{ RET hl_val(#()); threadExpr i C hl(#()) ∗ £ₒ lc ∗ thKids i (G.erase k) ∗
        thCarriers i (G.erase k) ∗ Obl.discharged k }}} := by
  iintro %Φ !> ⟨HT, HK, HG, HF, %hk, Hkk, HU, #Hflag⟩ HΦ
  imod Budget.enter G w [] $$ HF with ⟨HGas, HB⟩
  unfold isFlag Flag.set
  icases Hflag with ⟨#Wk, #HA⟩
  gas_step HT HB HGas with Hlc : lc +ₕ 1 +ₕ 1
  icases tlc_split.mp $$ Hlc with ⟨Hlc, Hc2⟩
  icases tlc_split.mp $$ Hlc with ⟨Hlc, Hc1⟩
  lwp_expr_simp
  imod Budget.step G w _ $$ HB with HF
  ihave Hacc := alwaysI_acc (E := ⊤) (N := alwaysN) (P := flagInv l k)
    (fun _ _ => CoPset.mem_full) $$ HA
  ihave Hacc := fupd_mupd (Expr := Exp) (State := State) _ _ _ $$ Hacc
  imod Hacc with ⟨Hinv, Hclose⟩
  iapply lwp_credit_later $$ Hc1
  inext
  unfold flagInv flagTk
  icases Hinv with (Hinv | ⟨#Hd, -⟩)
  rotate_left
  · iexfalso
    iapply untilI_discharged_false $$ HU Hd
  ihave HU := untilI_frac_add (q := 1) (Qp.half_add_half 1).symm $$ HU Hinv
  ihave HU := untilI_discharge (E := ⊤ \ ↑alwaysN) pointsToN_subset $$ HU
  ihave HU := fupd_mupd (Expr := Exp) (State := State) _ _ _ $$ HU
  imod HU
  iapply lwp_credit_later $$ Hc2
  inext
  icases HU with ⟨Hl, Hdis⟩
  iapply lwp_store (o := 0) (C := C) (G := G) (R := ∅) $$ [HT HG HF Hl]
  · iframe HT Hl
    iapply stepPre_nil $$ HG HF
  iintro ⟨HT, ⟨-, HG, -⟩, Hl⟩
  rw [show (hl_val(#1) : Val) = v1 from rfl]
  imod Hdis $$ %(.thread i) %G %hk HK Hkk Hl %_ with H
  imod H with ⟨Hl, HK, #Hd⟩
  imod Th.carriers_erase_discharged _ i G k $$ HG Hd with HG
  imodintro
  imod Hclose $$ [Hl]
  · inext
    iright
    iframe Hl
    iexact Hd
  imodintro
  iapply HΦ
  iframe
  iexact Hd

/-- `Flag.wait`, at any wait level whose accounts are above the flag's obligation.  The wait is
the rule `Fund.wait`; each pass has the gas of the body. -/
theorem wait_spec (w : Layer) (lc : Fuel) (i : ThreadId) (l : Loc) (G : OblIds) (k : OblId)
    (ℓ : Layer) (h : ℓ < Wait.layer w) (C : List ECtxItem) :
    ⊢@{IProp GF} l{{{ threadExpr i C hl(v(&Flag.wait) #l) ∗ thCarriers i G ∗
          Budget G w waitDepth ∗ isFlag l k ℓ }}}
        hl(v(&Flag.wait) #l) @ i
      l{{{ RET v1; threadExpr i C hl(#1) ∗ £ₒ lc ∗ thCarriers i G ∗
        Obl.discharged k }}} := by
  iintro %Φ !> ⟨HT, HG, HF, #Hflag⟩ HΦ
  unfold isFlag
  icases Hflag with ⟨#Wk, #HA⟩
  imod Budget.enterWait G w [] $$ HF with HF
  imod Fund.wait G w k h (Cost.gas (Depth.sum [])).measure
    iprop(threadExpr i C hl(v(&Flag.wait) #l) -∗ thCarriers i G -∗
      (threadExpr i C hl(#1) ∗ £ₒ lc ∗ thCarriers i G ∗ Obl.discharged k -∗ Φ v1) -∗
      lWP hl(v(&Flag.wait) #l) @ i {{ Φ }}) $$ [HF] with HP
  · isplitl []
    · imodintro
      iintro IH
      imodintro
      iintro HF HT HG HΦ
      icases (Fund.gas G w _).1 $$ HF with ⟨HGas, HB⟩
      unfold Flag.wait
      gas_step HT HB HGas with Hc : 1 +ₕ 1
      icases tlc_split.mp $$ Hc with ⟨Hc1, Hc2⟩
      lwp_expr_simp
      lwp_bind hl(!#l)
      imod Budget.step G w _ $$ HB with HF1
      ihave Hacc := alwaysI_acc (E := ⊤) (N := alwaysN) (P := flagInv l k)
        (fun _ _ => CoPset.mem_full) $$ HA
      ihave Hacc := fupd_mupd (Expr := Exp) (State := State) _ _ _ $$ Hacc
      imod Hacc with ⟨Hinv, Hclose⟩
      iapply lwp_credit_later $$ Hc1
      inext
      unfold flagInv
      icases Hinv with (Hinv | ⟨#Hd, Hl⟩)
      · ihave Hu := untilI_acc (E := ⊤ \ ↑alwaysN) pointsToN_subset $$ Hinv
        ihave Hu := fupd_mupd (Expr := Exp) (State := State) _ _ _ $$ Hu
        imod Hu
        iapply lwp_credit_later $$ Hc2
        inext
        icases Hu with ⟨Hl, Hucl⟩
        iapply lwp_load (o := 0) (C := _ ++ C) (G := G) (R := {k}) $$ [HT HG HF1 Hl]
        · iframe HT Hl
          iapply stepPre_wit $$ HG HF1 Wk
        iintro ⟨HT, ⟨-, HG, HW⟩, Hl⟩
        icases Wit.creds_singleton k $$ HW with (Hwc | #Hd)
        rotate_left
        · imod Hucl $$ [Hl] with Hu
          · inext
            iexact Hl
          iexfalso
          iapply untilI_discharged_false $$ Hu Hd
        imod Hucl $$ [Hl] with Hu
        · inext
          iexact Hl
        imodintro
        imod Hclose $$ [Hu]
        · inext
          ileft
          iexact Hu
        imodintro
        ihave HT := (threadExpr_fill i C _ _).mpr $$ HT
        lwp_expr_simp
        gas_next HT HB HGas
        gas_step HT HB HGas
        gas_step HT HB HGas
        gas_step HT HB HGas
        imod IH $$ Hwc with HP
        iapply HP $$ HT HG HΦ
      · iapply lwp_load (o := 0) (C := _ ++ C) (G := G) (R := ∅) $$ [HT HG HF1 Hl]
        · iframe HT Hl
          iapply stepPre_nil $$ HG HF1
        iintro ⟨HT, ⟨-, HG, -⟩, Hl⟩
        imod Hclose $$ [Hl]
        · inext
          iright
          iframe Hl
          iexact Hd
        imodintro
        ihave HT := (threadExpr_fill i C _ _).mpr $$ HT
        lwp_expr_simp
        gas_next HT HB HGas
        gas_step HT HB HGas
        gas_step HT HB HGas
        gas_step HT HB HGas with Hlc : lc
        iapply lwp_value'
        rw [show Φ hl_val(#1) = Φ v1 from rfl]
        iapply HΦ
        iframe
        iexact Hd
    isplitl []
    · iexact Wk
    · iexact HF
  iapply HP $$ HT HG HΦ

/-! ## The client -/

/-- The depth of the writer: it calls `Flag.set`. -/
abbrev writerDepth : Measure := Depth.above [setDepth]

/-- The depth of the reader: it calls `Flag.wait`. -/
abbrev readerDepth : Measure := Depth.above [waitDepth]

/-- The writer, at any wait level.  The call of `Flag.set` takes the unit in hand; nothing of
`Flag.set`'s cost appears. -/
theorem writer_spec (w : Layer) (i : ThreadId) (k kl : OblId) (ℓ : Layer) :
    ⊢@{IProp GF} l{{{ threadExpr i [] hl(v(&writer) #()) ∗ thActive i ∗ thKids i {k, kl} ∗
          thCarriers i {k, kl} ∗ Budget {k, kl} w writerDepth ∗ ⌜k ≠ kl⌝ ∗
          oblKids k ∅ ∗ oblKids kl ∅ ∗ flagTk xLoc k ∗
            finallyI writerReturnN kl 1 (exits vUnit @ i) ∗
          isFlag xLoc k ℓ }}}
        hl(v(&writer) #()) @ i
      l{{{ RET vUnit; threadExpr i [] hl(#()) ∗
        lwp.liftTerm i (fun _ _ => iprop(True)) vUnit }}} := by
  iintro %Φ !> ⟨HT, HA, HK, HG, HF, %hne, Hk, Hkl, Htk, HFl, #Hflag⟩ HΦ
  imod Budget.enter _ w [setDepth] $$ HF with ⟨HGas, HB⟩
  unfold writer xVal
  gas_step HT HB HGas
  lwp_expr_simp
  lwp_bind hl(v(&Flag.set) #xLoc) HT
  imod Budget.callee _ w (d := setDepth) (by simp) $$ HB with HB
  iapply set_thread_spec w 1 i xLoc {k, kl} k ℓ _ $$ [HT HK HG HB Hk Htk]
  · iframe
    isplitl
    · ipureintro
      simp
    · iexact Hflag
  iintro ⟨HT, Hc, HK, HG, -⟩
  ihave HT := (threadExpr_fill i [] _ _).mpr $$ HT
  lwp_expr_simp
  have hdiff : ∀ z, z ∈ ({k, kl} : OblIds).erase k ↔ z ∈ ({kl} : OblIds) := by
    intro z
    simp
    grind
  ihave HG := Th.carriers_congr hdiff $$ HG
  ihave HK := Par.kids_congr hdiff $$ HK
  ihave HGas := GasBelow.subset w _ _ (B := {kl}) (fun z hz => by simp at hz ⊢; simp [hz]) $$ HGas
  gas_next HT HB HGas
  gas_step HT HB HGas
  gas_step HT HB HGas
  lwp_expr_simp
  rw [show (hl(#()) : Exp) = .val vUnit from rfl]
  iapply lwp_value_mupd'.mpr
  ihave Hc := tlc_one_nat.mpr $$ Hc
  imod threadExpr_terminate_finally i ⊤ vUnit kl writerReturnN (fun _ _ => CoPset.mem_full)
    $$ HT Hc HA HK Hkl HFl with ⟨HT, #Hd⟩
  imodintro
  iapply HΦ
  iframe HT
  unfold lwp.liftTerm
  isplitl
  · iexact Hd
  · ipureintro
    trivial

/-- The reader, at any wait level whose accounts are above the flag's obligation. -/
theorem reader_spec (w : Layer) (i : ThreadId) (k kl : OblId) (ℓ : Layer)
    (h : ℓ < Wait.layer w) :
    ⊢@{IProp GF} l{{{ threadExpr i [] hl(v(&reader) #()) ∗ thActive i ∗ thKids i {kl} ∗
          thCarriers i {kl} ∗ Budget {kl} w readerDepth ∗ oblKids kl ∅ ∗
            finallyI writerReturnN kl 1 (exits v1 @ i) ∗
          isFlag xLoc k ℓ }}}
        hl(v(&reader) #()) @ i
      l{{{ RET v1; threadExpr i [] hl(#1) ∗ lwp.liftTerm i (fun _ _ => iprop(True)) v1 }}} := by
  iintro %Φ !> ⟨HT, HA, HK, HG, HF, Hkl, HFl, #Hflag⟩ HΦ
  imod Budget.enter _ w [waitDepth] $$ HF with ⟨HGas, HB⟩
  unfold reader xVal
  gas_step HT HB HGas
  lwp_expr_simp
  lwp_bind hl(v(&Flag.wait) #xLoc) HT
  imod Budget.callee _ w (d := waitDepth) (by simp) $$ HB with HB
  iapply wait_spec w 1 i xLoc {kl} k ℓ h _ $$ [HT HG HB]
  · iframe HT HG HB
    iexact Hflag
  iintro ⟨HT, Hc, HG, -⟩
  ihave HT := (threadExpr_fill i [] _ _).mpr $$ HT
  lwp_expr_simp
  unfold v1
  gas_next HT HB HGas
  gas_step HT HB HGas
  gas_step HT HB HGas
  lwp_expr_simp
  rw [show (hl(#1) : Exp) = .val hl_val(#1) from rfl]
  iapply lwp_value_mupd'.mpr
  ihave Hc := tlc_one_nat.mpr $$ Hc
  imod threadExpr_terminate_finally i ⊤ hl_val(#1) kl writerReturnN (fun _ _ => CoPset.mem_full)
    $$ HT Hc HA HK Hkl HFl with ⟨HT, #Hd⟩
  imodintro
  iapply HΦ
  iframe HT
  unfold lwp.liftTerm
  isplitl
  · iexact Hd
  · ipureintro
    trivial

/-! ## Creating the obligations -/

open Lantana.HeapLang.Examples.FlagClient (clientPost) in
/-- The commitments of the writer (thread `0`) and the reader (thread `1`), and their resources.
Each obligation has one unit at its level: the flag and the writer's return at level `0`, the
reader's return at level `1`. -/
def clientRes : IProp GF :=
  iprop(∃ k kl₁ kl₂ : OblId, ⌜k ≠ kl₁⌝ ∗ isFlag xLoc k (Wait.level 0) ∗ flagTk xLoc k ∗
    finallyI writerReturnN kl₁ 1 (exits vUnit @ 0) ∗ finallyI writerReturnN kl₂ 1 (exits v1 @ 1) ∗
    (thKids 0 {k, kl₁} ∗ thCarriers 0 {k, kl₁} ∗ oblKids k ∅ ∗ oblKids kl₁ ∅ ∗
      thKids 1 {kl₂} ∗ thCarriers 1 {kl₂} ∗ oblKids kl₂ ∅ ∗
      fuelsAt {k, kl₁} (Wait.level 0) 1 ∗ Obl.fuel kl₂ (Wait.level 1) 1))

open Lantana.HeapLang.Examples.FlagClient (clientPost) in
/-- `FlagClient.pre` without measures: the statement does not quantify the threads' fuel.  The
writer runs at the wait level `0`, the reader at the wait level `1`. -/
theorem pre :
    threadExpr (GF := GF) 0 [] hl(v(&writer) #()) ⊢ threadExpr 1 [] hl(v(&reader) #()) -∗
      xLoc ↦ some v0 -∗ thActive 0 -∗ thKids 0 ∅ -∗ thCarriers 0 ∅ -∗ thActive 1 -∗
      thKids 1 ∅ -∗ thCarriers 1 ∅ -∗
      |={⊤}=>m clientRes ∗
        (clientRes -∗ |={⊤}=>m
          lWP hl(v(&writer) #()) @ 0; ⊤ {{ lwp.liftTerm 0 clientPost }} ∗
          lWP hl(v(&reader) #()) @ 1; ⊤ {{ lwp.liftTerm 1 clientPost }}) := by
  iintro HT0 HT1 Hl HA0 HG0 HB0 HA1 HG1 HB1
  imod Flag.isFlag_init ⊤ xLoc (.thread 0) ∅ ∅ (Wait.level 0) 1 $$ [] Hl HG0 HB0 with
    ⟨%k, -, HG0, HB0, Hk, Fk, Htk, #Hflag⟩
  · iapply Par.le_thread
  imod untilI_alloc (E := ⊤) (.thread 0) _ _ (Wait.level 0) 1 $$ [] HG0 HB0 with
    ⟨%kl₁, %hkl₁, HG0, HB0, Hkl₁, Fkl₁, -, A₁⟩
  · iapply Par.le_thread
  imod A₁ $$ %⊤ %writerReturnN %iprop(True) %(exits vUnit @ 0) [] with U₁
  · inext
    ipureintro
    trivial
  imod untilI_alloc (E := ⊤) (.thread 1) ∅ ∅ (Wait.level 1) 1 $$ [] HG1 HB1 with
    ⟨%kl₂, -, HG1, HB1, Hkl₂, Fkl₂, -, A₂⟩
  · iapply Par.le_thread
  imod A₂ $$ %⊤ %writerReturnN %iprop(True) %(exits v1 @ 1) [] with U₂
  · inext
    ipureintro
    trivial
  have hne : k ≠ kl₁ := by
    rintro rfl
    exact hkl₁ Std.ExtTreeSet.mem_insert_self
  have h0 : ∀ z, z ∈ ((∅ : OblIds).insert k).insert kl₁ ↔ z ∈ ({k, kl₁} : OblIds) := by
    intro z
    simp
    grind
  have h1 : ∀ z, z ∈ (∅ : OblIds).insert kl₂ ↔ z ∈ ({kl₂} : OblIds) := by
    intro z
    simp
  imodintro
  isplitl [Htk U₁ U₂ HG0 HB0 Hk Hkl₁ HG1 HB1 Hkl₂ Fk Fkl₁ Fkl₂]
  · unfold clientRes finallyI fuelsAt
    iexists k, kl₁, kl₂
    isplitr
    · ipureintro
      exact hne
    isplitr
    · iexact Hflag
    iframe Htk U₁ U₂ Hk Hkl₁ Hkl₂ Fkl₂
    isplitl [HG0]
    · iapply Par.kids_congr h0 $$ HG0
    isplitl [HB0]
    · iapply Th.carriers_congr h0 $$ HB0
    isplitl [HG1]
    · iapply Par.kids_congr h1 $$ HG1
    isplitl [HB1]
    · iapply Th.carriers_congr h1 $$ HB1
    iapply (bigSepS_pair hne).mpr
    iframe
  iintro HP
  unfold clientRes
  icases HP with
    ⟨%k, %kl₁, %kl₂, %hne, #Hflag, Htk, HF₁, HF₂, HG0, HB0, Hk, Hkl₁, HG1, HB1, Hkl₂, Fs, Fkl₂⟩
  -- the units at the obligations' levels are the units of the threads' depths
  imod Budget.ofLevels {k, kl₁} 0 (v := 0) Ordinal.le_rfl writerDepth $$ Fs with Fs
  imod Budget.ofLevel 1 (v := 1) Ordinal.le_rfl readerDepth kl₂ $$ Fkl₂ with Fkl₂
  imodintro
  isplitl [HT0 HA0 HG0 HB0 Hk Hkl₁ Htk HF₁ Fs]
  · iapply writer_spec 0 0 k kl₁ (Wait.level 0) $$ [HT0 HA0 HG0 HB0 Fs Hk Hkl₁ Htk HF₁]
    · iframe
      isplitl
      · ipureintro
        exact hne
      · iexact Hflag
    iintro ⟨-, Hd⟩
    unfold lwp.liftTerm
    icases Hd with ⟨Hd, -⟩
    iframe Hd
    ipureintro
    rfl
  · iapply reader_spec 1 1 k kl₂ (Wait.level 0) (Wait.level_lt_layer Ordinal.zero_lt_one)
      $$ [HT1 HA1 HG1 HB1 Fkl₂ Hkl₂ HF₂]
    · iframe
      iexact Hflag
    iintro ⟨-, Hd⟩
    unfold lwp.liftTerm
    icases Hd with ⟨Hd, -⟩
    iframe Hd
    ipureintro
    rfl

end Specs
end Proto
