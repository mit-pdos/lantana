import Budget
import Lantana.HeapLang.Examples.FlagClient

/-! The flag and its client against `Budget`.  No statement names a measure, no proof opens a
callee's spec, and the counts come from the size of the code. -/

noncomputable section
namespace Proto

open Iris Iris.BI Lantana Lantana.HeapLang Lantana.Language Ordinals
open Lantana.HeapLang.Examples.Flag (flagTk isFlag flagInv v0 v1 alwaysN pointsToN pointsToN_subset)
open Lantana.HeapLang.Examples.FlagClient (writer reader xLoc xVal vUnit writerReturnN)
open Lantana.HeapLang.Examples
open scoped Lantana.TrSpec Lantana.TrProp Lantana.Measure Ordinals.Ordinal

/-! ## The size of code -/

/-- A bound of the steps of code without loops: one for each node that is not a value or a
variable.  A call counts one. -/
def size : Exp → Nat
  | .val _ => 0
  | .var _ => 0
  | .rec_ _ _ e => size e + 1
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

/-- The calls in code: the applications of something other than a `λ` written in place. -/
def calls : Exp → Nat
  | .val _ => 0
  | .var _ => 0
  | .rec_ _ _ e => calls e
  | .app (.rec_ _ _ e₁) e₂ => calls e₁ + calls e₂
  | .app e₁ e₂ => calls e₁ + calls e₂ + 1
  | .unOp _ e => calls e
  | .binOp _ e₁ e₂ => calls e₁ + calls e₂
  | .if e₀ e₁ e₂ => calls e₀ + max (calls e₁) (calls e₂)
  | .pair e₁ e₂ => calls e₁ + calls e₂
  | .fst e => calls e
  | .snd e => calls e
  | .injL e => calls e
  | .injR e => calls e
  | .case e₀ e₁ e₂ => calls e₀ + max (calls e₁) (calls e₂) + 1
  | .allocN e₁ e₂ => calls e₁ + calls e₂
  | .free e => calls e
  | .load e => calls e
  | .store e₁ e₂ => calls e₁ + calls e₂
  | .cmpXchg e₀ e₁ e₂ => calls e₀ + calls e₁ + calls e₂
  | .xchg e₁ e₂ => calls e₁ + calls e₂
  | .faa e₁ e₂ => calls e₁ + calls e₂
  | .fork _ => 0
  | .label _ e => calls e
  | .chooseNat => 0

/-- The steps of one run of a function: its call and its body. -/
def bodySteps : Val → Nat
  | .rec_ _ _ e => size e + 1
  | _ => 0

/-- The calls of one run of a function. -/
def bodyCalls : Val → Nat
  | .rec_ _ _ e => calls e
  | _ => 0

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
example : (nat% bodySteps writer) = 4 := rfl
example : (nat% bodyCalls writer) = 1 := rfl
example : (nat% bodyCalls Flag.wait) = 1 := rfl
example : (nat% bodyCalls Flag.set) = 0 := rfl

section Specs
variable {GF : BundledGFunctors} {Idx : Type} [ModelGS Idx GF] [HeapGS GF] [FairChoices Idx]
variable {κ : Layer}
set_option linter.unusedSectionVars false

/-- At entry, the unit becomes the steps of the body and one unit for each call. -/
theorem Budget.enter (G : OblIds) (c : Class κ) (n k : Nat) :
    Budget (GF := GF) G c ⊢ |==> (Obl.fuels G (n : Measure) ∗ Fund G c (k : Measure)) := by
  iintro H
  imod Budget.open G c ((n : Measure) + (k : Measure)) $$ H with H
  icases (Fund.add G c _ _).1 $$ H with ⟨H₁, H₂⟩
  imodintro
  isplitl [H₁]
  · iapply Fund.steps G c _ $$ H₁
  · iexact H₂

/-- At the entry of a wait loop, the unit becomes the cost `Cost.wait (.steps n)`. -/
theorem Budget.payWait (G : OblIds) (c : Class κ) (n : Nat) :
    Budget (GF := GF) G c ⊢ |==> Fund G c ((n : Measure) * ▽ + (n : Measure)) :=
  Budget.pay G c (.wait (.steps n))

/-- A call takes one unit of the account. -/
theorem Fund.callNat (G : OblIds) (c : Class κ) {c' : Class κ} (h : c' < c) (k : Nat) :
    Fund (GF := GF) G c ((k + 1 : Nat) : Measure) ⊢ |==> (Fund G c (k : Measure) ∗ Budget G c') := by
  have hsplit : Fund (GF := GF) G c ((k + 1 : Nat) : Measure) ⊢
      Fund G c (k : Measure) ∗ Fund G c ((1 : Nat) : Measure) := by
    unfold Fund fuelsAt
    exact (BigSepS.bigSepS_mono fun _ => (Obl.fuel_add_nat _ _ rfl).1).trans
      BigSepS.bigSepS_sep.mp
  iintro H
  icases hsplit $$ H with ⟨H, H₁⟩
  imod Fund.call G c h $$ H₁ with H₁
  imodintro
  isplitl [H]
  · iexact H
  · iexact H₁

/-! ## The flag -/

/-- `Flag.set` on the thread's own flag, at any class. -/
theorem set_thread_spec (c : Class κ) (lc : Fuel) (i : ThreadId) (l : Loc) (G : OblIds)
    (k : OblId) (ℓ : Layer) (C : List ECtxItem) :
    ⊢@{IProp GF} l{{{ threadExpr i C hl(v(&Flag.set) #l) ∗ thKids i G ∗ thCarriers i G ∗
          Budget G c ∗ ⌜k ∈ G⌝ ∗ oblKids k ∅ ∗ flagTk l k ∗ isFlag l k ℓ }}}
        hl(v(&Flag.set) #l) @ i
      l{{{ RET hl_val(#()); threadExpr i C hl(#()) ∗ £ₒ lc ∗ thKids i (G.erase k) ∗
        thCarriers i (G.erase k) ∗ Obl.discharged k }}} := by
  iintro %Φ !> ⟨HT, HK, HG, HF, %hk, Hkk, HU, #Hflag⟩ HΦ
  imod Budget.enter G c (nat% bodySteps Flag.set) 0 $$ HF with ⟨HF, -⟩
  unfold isFlag Flag.set
  icases Hflag with ⟨#Wk, #HA⟩
  lwp_step HT HG HF with Hlc : lc +ₕ 1 +ₕ 1
  icases tlc_split.mp $$ Hlc with ⟨Hlc, Hc2⟩
  icases tlc_split.mp $$ Hlc with ⟨Hlc, Hc1⟩
  lwp_expr_simp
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

/-- `Flag.wait`, at any class whose account is above the flag's obligation.  The wait is the
rule `Fund.wait`; each pass costs the steps of the body. -/
theorem wait_spec (c : Class κ) (lc : Fuel) (i : ThreadId) (l : Loc) (G : OblIds) (k : OblId)
    (ℓ : Layer) (h : ℓ < c.clock) (C : List ECtxItem) :
    ⊢@{IProp GF} l{{{ threadExpr i C hl(v(&Flag.wait) #l) ∗ thCarriers i G ∗
          Budget G c ∗ isFlag l k ℓ }}}
        hl(v(&Flag.wait) #l) @ i
      l{{{ RET v1; threadExpr i C hl(#1) ∗ £ₒ lc ∗ thCarriers i G ∗
        Obl.discharged k }}} := by
  iintro %Φ !> ⟨HT, HG, HF, #Hflag⟩ HΦ
  unfold isFlag
  icases Hflag with ⟨#Wk, #HA⟩
  imod Budget.payWait G c (nat% bodySteps Flag.wait) $$ HF with HF
  imod Fund.wait G c k h ((nat% bodySteps Flag.wait : Nat) : Measure)
    iprop(threadExpr i C hl(v(&Flag.wait) #l) -∗ thCarriers i G -∗
      (threadExpr i C hl(#1) ∗ £ₒ lc ∗ thCarriers i G ∗ Obl.discharged k -∗ Φ v1) -∗
      lWP hl(v(&Flag.wait) #l) @ i {{ Φ }}) $$ [HF] with HP
  · isplitl []
    · imodintro
      iintro IH
      imodintro
      iintro HF HT HG HΦ
      ihave HF := Fund.steps G c _ $$ HF
      unfold Flag.wait
      lwp_step with Hc : 1 +ₕ 1
      icases tlc_split.mp $$ Hc with ⟨Hc1, Hc2⟩
      lwp_expr_simp
      lwp_bind hl(!#l)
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
        icases Obl.fuels_succ G _ $$ HF with ⟨HF, HF1⟩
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
        lwp_step
        lwp_step
        lwp_step
        imod IH $$ Hwc with HP
        iapply HP $$ HT HG HΦ
      · icases Obl.fuels_succ G _ $$ HF with ⟨HF, HF1⟩
        iapply lwp_load (o := 0) (C := _ ++ C) (G := G) (R := ∅) $$ [HT HG HF1 Hl]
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
        lwp_step
        lwp_step
        lwp_step with Hlc : lc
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

/-- The writer, at any class above a class `c'`.  The call of `Flag.set` takes one unit of the
account and a proof that `c'` is lower; nothing of `Flag.set`'s cost appears. -/
theorem writer_spec {c' c : Class κ} (hc : c' < c) (i : ThreadId) (k kl : OblId) (ℓ : Layer) :
    ⊢@{IProp GF} l{{{ threadExpr i [] hl(v(&writer) #()) ∗ thActive i ∗ thKids i {k, kl} ∗
          thCarriers i {k, kl} ∗ Budget {k, kl} c ∗ ⌜k ≠ kl⌝ ∗
          oblKids k ∅ ∗ oblKids kl ∅ ∗ flagTk xLoc k ∗
            finallyI writerReturnN kl 1 (exits vUnit @ i) ∗
          isFlag xLoc k ℓ }}}
        hl(v(&writer) #()) @ i
      l{{{ RET vUnit; threadExpr i [] hl(#()) ∗
        lwp.liftTerm i (fun _ _ => iprop(True)) vUnit }}} := by
  iintro %Φ !> ⟨HT, HA, HK, HG, HF, %hne, Hk, Hkl, Htk, HFl, #Hflag⟩ HΦ
  imod Budget.enter _ c (nat% bodySteps writer) (nat% bodyCalls writer) $$ HF with ⟨HF, Hcalls⟩
  unfold writer xVal
  lwp_step HT HG HF
  lwp_expr_simp
  lwp_bind hl(v(&Flag.set) #xLoc) HT
  imod Fund.callNat _ c hc 0 $$ Hcalls with ⟨-, Hfs⟩
  iapply set_thread_spec c' 1 i xLoc {k, kl} k ℓ _ $$ [HT HK HG Hfs Hk Htk]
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
  ihave HF := Obl.fuels_subset _ (B := {kl}) (fun z hz => by simp at hz ⊢; simp [hz]) $$ HF
  lwp_step HT HG HF
  lwp_step HT HG HF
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

/-- The reader, at any class above a class `c'` whose account is above the flag's obligation. -/
theorem reader_spec {c' c : Class κ} (hc : c' < c) (i : ThreadId) (k kl : OblId) (ℓ : Layer)
    (h : ℓ < c'.clock) :
    ⊢@{IProp GF} l{{{ threadExpr i [] hl(v(&reader) #()) ∗ thActive i ∗ thKids i {kl} ∗
          thCarriers i {kl} ∗ Budget {kl} c ∗ oblKids kl ∅ ∗
            finallyI writerReturnN kl 1 (exits v1 @ i) ∗
          isFlag xLoc k ℓ }}}
        hl(v(&reader) #()) @ i
      l{{{ RET v1; threadExpr i [] hl(#1) ∗ lwp.liftTerm i (fun _ _ => iprop(True)) v1 }}} := by
  iintro %Φ !> ⟨HT, HA, HK, HG, HF, Hkl, HFl, #Hflag⟩ HΦ
  imod Budget.enter _ c (nat% bodySteps reader) (nat% bodyCalls reader) $$ HF with ⟨HF, Hcalls⟩
  unfold reader xVal
  lwp_step HT HG HF
  lwp_expr_simp
  lwp_bind hl(v(&Flag.wait) #xLoc) HT
  imod Fund.callNat _ c hc 0 $$ Hcalls with ⟨-, Hfw⟩
  iapply wait_spec c' 1 i xLoc {kl} k ℓ h _ $$ [HT HG Hfw]
  · iframe HT HG Hfw
    iexact Hflag
  iintro ⟨HT, Hc, HG, -⟩
  ihave HT := (threadExpr_fill i [] _ _).mpr $$ HT
  lwp_expr_simp
  unfold v1
  lwp_step HT HG HF
  lwp_step HT HG HF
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
  iprop(∃ k kl₁ kl₂ : OblId, ⌜k ≠ kl₁⌝ ∗ isFlag xLoc k (Class.level ω 0) ∗ flagTk xLoc k ∗
    finallyI writerReturnN kl₁ 1 (exits vUnit @ 0) ∗ finallyI writerReturnN kl₂ 1 (exits v1 @ 1) ∗
    (thKids 0 {k, kl₁} ∗ thCarriers 0 {k, kl₁} ∗ oblKids k ∅ ∗ oblKids kl₁ ∅ ∗
      thKids 1 {kl₂} ∗ thCarriers 1 {kl₂} ∗ oblKids kl₂ ∅ ∗
      fuelsAt {k, kl₁} (Class.level ω 0) 1 ∗ Obl.fuel kl₂ (Class.level ω 1) 1))

/-- The writer's class: it calls a function that calls nothing and waits for nothing. -/
def writerClass : Class ω := Class.ofNat Ordinal.le_rfl 0 1

/-- The reader's class: it calls a function that waits for level `0`. -/
def readerClass : Class ω := Class.ofNat Ordinal.le_rfl 1 1

open Lantana.HeapLang.Examples.FlagClient (clientPost) in
/-- `FlagClient.pre` without measures: the statement does not quantify the threads' fuel. -/
theorem pre :
    threadExpr (GF := GF) 0 [] hl(v(&writer) #()) ⊢ threadExpr 1 [] hl(v(&reader) #()) -∗
      xLoc ↦ some v0 -∗ thActive 0 -∗ thKids 0 ∅ -∗ thCarriers 0 ∅ -∗ thActive 1 -∗
      thKids 1 ∅ -∗ thCarriers 1 ∅ -∗
      |={⊤}=>m clientRes ∗
        (clientRes -∗ |={⊤}=>m
          lWP hl(v(&writer) #()) @ 0; ⊤ {{ lwp.liftTerm 0 clientPost }} ∗
          lWP hl(v(&reader) #()) @ 1; ⊤ {{ lwp.liftTerm 1 clientPost }}) := by
  iintro HT0 HT1 Hl HA0 HG0 HB0 HA1 HG1 HB1
  imod Flag.isFlag_init ⊤ xLoc (.thread 0) ∅ ∅ (Class.level ω 0) 1 $$ [] Hl HG0 HB0 with
    ⟨%k, -, HG0, HB0, Hk, Fk, Htk, #Hflag⟩
  · iapply Par.le_thread
  imod untilI_alloc (E := ⊤) (.thread 0) _ _ (Class.level ω 0) 1 $$ [] HG0 HB0 with
    ⟨%kl₁, %hkl₁, HG0, HB0, Hkl₁, Fkl₁, -, A₁⟩
  · iapply Par.le_thread
  imod A₁ $$ %⊤ %writerReturnN %iprop(True) %(exits vUnit @ 0) [] with U₁
  · inext
    ipureintro
    trivial
  imod untilI_alloc (E := ⊤) (.thread 1) ∅ ∅ (Class.level ω 1) 1 $$ [] HG1 HB1 with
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
  -- the units at the obligations' levels are the units of the threads' classes
  imod Budget.ofLevels {k, kl₁} writerClass (v := 0) Ordinal.le_rfl $$ Fs with Fs
  imod Budget.ofLevel readerClass (v := 1) Ordinal.le_rfl kl₂
    $$ Fkl₂ with Fkl₂
  imodintro
  isplitl [HT0 HA0 HG0 HB0 Hk Hkl₁ Htk HF₁ Fs]
  · iapply writer_spec (c := writerClass) (Class.ofNat_lt Ordinal.le_rfl 0 Nat.zero_lt_one) 0 k kl₁ (Class.level ω 0)
      $$ [HT0 HA0 HG0 HB0 Fs Hk Hkl₁ Htk HF₁]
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
  · iapply reader_spec (c := readerClass) (Class.ofNat_lt Ordinal.le_rfl 1 Nat.zero_lt_one) 1 k kl₂
      (Class.level ω 0)
      (Class.level_lt_clock (c := Class.ofNat Ordinal.le_rfl 1 0) Ordinal.zero_lt_one)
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
