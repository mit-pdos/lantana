/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.ToyMach.Rules
public import NoStepIndex.ProofMode.Invariants
public import Lantana.ToyMach.System.Wait

/-! # Tests of the bill and its fuel

A hart that owes an obligation runs instructions paid by the ledger; a blocked store is paid by
the ledger as well; the device's loop head with a reserve and a witness; the fuel of a lap and its
package; and the two ledger operations as model updates in front of a thread's weakest
precondition: under a hart, with its children in an open invariant, under the device, and by the
power thread under another thread's bill. At a signature `S` and a knowledge `G`, the secondary's
first boundaries are paid from its reserve and its later laps from a witness's package, and the
exit of its loop at the empty bill costs nothing.
See `docs/toymach.md`, §6. -/

@[expose] public noncomputable section

namespace LantanaTest.ToyMach.Bill

open Iris Iris.BI Iris.ProofMode NoStepIndex Lantana Lantana.ToyMach
open Ordinals (Ordinal)
open scoped Lantana.Measure

variable {B : Type 2} [UCMRA B] {GF : Type 3 → Type 3} [∀ X, UCMRA (GF X)] [Model.ModelIn Idx B]
  [ToyIn B] [TraceIn Expr State Event B] {U : Type 3 → Type 3} [InvIn GF U]
  {β : Bound Ordinal.{2}} {J : LCallSpec B GF Expr Val}

variable {γs : EraNames} {g : Nat} {h : HartId} {i : ThreadId}

section Bill

variable {d : NoStepIndex.Label Ordinal.{2} B GF U → iProp B GF}

/-! ## The ledger pays -/

/-- A hart that owes `k` sends a byte, then takes and frees the reservation: each instruction
moves on, and the ledger pays it at the rank of the program. -/
example {c : Idx → Nat} {k : OblId} {b : Nat} {q : List Nat} {r : Option HartId} {m : Prog} :
    queueVar γs q ⊢@{iProp B GF} resvVar γs r -∗
      (queueVar γs (q ++ [b]) -∗ resvVar γs none -∗ wpHartAt β d J γs g h i c {k} m) -∗
      wpHartAt β d J γs g h i c {k} (.send b (.reserve (.release m))) := by
  iintro Hq Hr K
  iapply wpHartAt_send_acc
  iapply NoStepIndex.fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  iexists q
  iframe Hq
  iintro Hq
  imod Hclose
  imodintro
  iapply wpHartAt_reserve_acc
  iapply NoStepIndex.fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  iexists r
  iframe Hr
  iintro Hr
  imod Hclose
  imodintro
  iapply wpHartAt_release_acc
  iapply NoStepIndex.fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  iexists _
  iframe Hr
  iintro Hr
  imod Hclose
  imodintro
  iapply K $$ Hq Hr

/-- The primary that owes `k`, at its store, with no fuel at hand: the ledger pays the store
and a blocked store, which stays at the store and retries, by coinduction. -/
example {c : Idx → Nat} {k : OblId} {l : List Nat} :
    storesHalf γs l ⊢@{iProp B GF}
      (storesHalf γs (l ++ [1]) -∗ wpHartAt β d J γs g .primary i c {k} .halt) -∗
      wpHartAt β d J γs g .primary i c {k} (.store 1 .halt) := by
  iintro Hl K
  iapply (wpHartAt_coind (c := fun _ : Unit => c) (D := fun _ => ({k} : OblIds))
    (m := fun _ => Prog.store 1 .halt)
    (I := fun _ => iprop(storesHalf γs l ∗
      (storesHalf γs (l ++ [1]) -∗ wpHartAt β d J γs g .primary i c {k} .halt)))) $$ [] %()
    [Hl K]
  rotate_left
  · iframe Hl K
  iintro !> %gh' %hg #IH %_ ⟨Hl, K⟩
  iapply wpHartAt_store_acc
  iapply NoStepIndex.fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  iexists l
  iframe Hl
  isplit
  · iintro Hl
    imod Hclose
    imodintro
    iapply wpThreadAt_hyp_mono hg hg
    iapply K $$ Hl
  · iintro Hl
    imod Hclose
    imodintro
    iapply IH $$ %()
    iframe Hl K

/-- The device that owes `k`, at its loop head with a witness of its arm: an idle step spends the
large unit of the reserve and its credit buys it back; the step to the pop arm is paid by the
ledger; by induction on the budget. -/
example {kw : FairWitId} {e : Nat} {k : OblId} {ℓ : Layer} (α : Fuel) :
    ∀ c : Idx → Nat, c (.arm i) = e →
      (∀ c', Obl.fuels {k} ℵ -∗ wpDevAt β d J γs g i c' {k} .pop) ⊢@{iProp B GF}
        Fair.wit kw (.arm i) e -∗
        Fair.fuels kw α ((∅ : OblMap (Layer × Measure)).insert k (ℓ, ℵ)) -∗ Obl.fuels {k} ℵ -∗
        wpDevAt β d J γs g i c {k} .top := by
  induction α using Ordinal.lt_wf.induction with
  | h α IH =>
    intro c he
    iintro Hd #Hw Hfu Hf
    iapply wpDevAt_top_wit_acc he $$ Hw Hf
    iapply NoStepIndex.fupd_mask_intro Std.LawfulSet.empty_subset
    iintro Hclose
    isplit
    · iintro Hf
      imod Hclose
      imodintro
      iapply Hd $$ Hf
    · iintro Hcr
      imod Hclose
      imod Fair.fuels_decr kw α _ $$ Hfu Hcr with ⟨%α₀, %hlt, Hfu, HP⟩
      ihave Hf := Obl.fuels_singleton_of_package k ℓ ℵ $$ HP
      imodintro
      iapply IH α₀ hlt c he $$ Hd Hw Hfu Hf

/-! ## The fuel of a lap -/

/-- The fuel of a lap of two instructions is two large units of each obligation. -/
example {D : OblIds} :
    (lapFuels D 2 : iProp B GF) ⊢ Obl.fuels D hartLarge ∗ Obl.fuels D hartLarge := by
  iintro H
  icases (lapFuels_succ D 1).1 $$ H with ⟨H₁, H⟩
  icases (lapFuels_succ D 0).1 $$ H with ⟨H₂, -⟩
  iframe H₁ H₂

/-- A witness on an obligation at a lower layer pays a lap of `n` instructions at each credit,
once its package is filled from the fuel of the bill. -/
example {k : OblId} {α : Fuel} {D : OblIds} {n : Nat} :
    Wit.fuels k 0 α ∅ ⊢@{iProp B GF} ([∗set] f ∈ D, Obl.fuel f 1 (lapMeasure n * ▽)) -∗
      Wit.cred k 1 ==∗ lapFuels D n := by
  iintro Hfu Hp Hcr
  imod lapPackage_fill k 0 α D 1 n Ordinal.zero_lt_one $$ Hfu Hp with Hfu
  imod lapPackage_refill k 0 α D 1 n $$ Hfu Hcr with ⟨%α₀, %_, -, Hlap⟩
  imodintro
  iexact Hlap

/-! ## The ledger's operations -/

/-- An obligation `k` made under a hart, from its children, joins its bill with a reserve of the
caller's choice; discharged at once below the hart, it leaves the bill again. -/
example {c : Idx → Nat} {K D : OblIds} {ℓ : Layer} {μ : Measure} {m : Prog} :
    thKids i K ⊢@{iProp B GF}
      (∀ k, thKids i ((K.insert k).erase k) -∗ Obl.fuel k ℓ μ -∗
        wpHartAt β d J γs g h i c ((D.insert k).erase k) m) -∗
      wpHartAt β d J γs g h i c D m := by
  iintro Hk K
  iapply wpThreadAt_bill
  iintro Hb
  imod billIs_insert_new ℓ μ $$ Hb Hk with ⟨%k, %_, Hb, Hk, Hkk, Ha, -, Hf⟩
  imod Obl.discharge_leaf ⊤ (.thread i) (K.insert k) k Std.ExtTreeSet.mem_insert_self $$
    Hk Hkk Ha with ⟨Hk, #Hd⟩
  imod billIs_erase_discharged $$ Hb Hd with Hb
  imodintro
  iexists _
  iframe Hb
  iapply K $$ Hk Hf

/-- An obligation made under a hart joins its bill with fuel at the rank of the program, so the
hart's next instruction, which moves on, is paid for it by the ledger. -/
example {c : Idx → Nat} {K D : OblIds} {ℓ : Layer} {μ : Measure} {b : Nat} {q : List Nat}
    {m : Prog} :
    thKids i K ⊢@{iProp B GF} queueVar γs q -∗
      (∀ k, thKids i (K.insert k) -∗ Obl.fuel k ℓ μ -∗ queueVar γs (q ++ [b]) -∗
        wpHartAt β d J γs g h i c (D.insert k) m) -∗
      wpHartAt β d J γs g h i c D (.send b m) := by
  iintro Hk Hq K
  iapply wpThreadAt_bill
  iintro Hb
  imod billIs_insert_new ℓ μ $$ Hb Hk with ⟨%k, %_, Hb, Hk, -, -, -, Hf⟩
  imodintro
  iexists _
  iframe Hb
  iapply wpHartAt_send_acc
  iapply NoStepIndex.fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  iexists q
  iframe Hq
  iintro Hq
  imod Hclose
  imodintro
  iapply K $$ Hk Hf Hq

/-- An obligation made under the device joins its bill; discharged, it leaves it. -/
example {c : Idx → Nat} {K D : OblIds} {ℓ : Layer} {μ : Measure} {m : DevProg} :
    thKids i K ⊢@{iProp B GF}
      (∀ k, thKids i ((K.insert k).erase k) -∗ Obl.fuel k ℓ μ -∗
        wpDevAt β d J γs g i c ((D.insert k).erase k) m) -∗
      wpDevAt β d J γs g i c D m := by
  iintro Hk K
  iapply wpThreadAt_bill
  iintro Hb
  imod billIs_insert_new ℓ μ $$ Hb Hk with ⟨%k, %_, Hb, Hk, Hkk, Ha, -, Hf⟩
  imod Obl.discharge_leaf ⊤ (.thread i) (K.insert k) k Std.ExtTreeSet.mem_insert_self $$
    Hk Hkk Ha with ⟨Hk, #Hd⟩
  imod billIs_erase_discharged $$ Hb Hd with Hb
  imodintro
  iexists _
  iframe Hb
  iapply K $$ Hk Hf

/-- The power thread makes an obligation under another thread's bill, from that thread's half of
the record of its bill and children, in front of its own weakest precondition. -/
example {j : ThreadId} {K D : OblIds} {ℓ : Layer} {μ : Measure} :
    billIs j D ⊢@{iProp B GF} thKids j K -∗
      (∀ k, billIs j (D.insert k) -∗ thKids j (K.insert k) -∗ Obl.fuel k ℓ μ -∗
        wpPower β d J i) -∗
      wpPower β d J i := by
  iintro Hb Hk K
  unfold wpPower
  iapply mupd_glwp
  imod billIs_insert_new ℓ μ $$ Hb Hk with ⟨%k, %_, Hb, Hk, -, -, -, Hf⟩
  imodintro
  iapply K $$ Hb Hk Hf

end Bill

/-! ## With the children in an invariant -/

section Invariant

variable [NativeLabel U] {δ : (r : Ordinal.{2}) → LabelAt B GF U r → iProp B GF}
  [ReadsNative δ] [RankIn 0 β]

/-- An obligation made under a hart whose children are in an invariant: the invariant stays open
around the model update at the smaller mask, and is closed with the new obligation among them. -/
example (N : Namespace) {c : Idx → Nat} {D : OblIds} {ℓ : Layer} {μ : Measure} {m : Prog} :
    invP ↑N iprop(∃ K, thKids i K) ⊢@{iProp B GF}
      (∀ k, Wit.layer k ℓ -∗ Obl.fuel k ℓ μ -∗ wpHartAt β (dec δ) J γs g h i c (D.insert k) m) -∗
      wpHartAt β (dec δ) J γs g h i c D m := by
  iintro #HI K
  iapply wpThreadAt_bill
  iintro Hb
  imod invP_acc (D := δ) (E := ⊤) (NSet.subset_univ _) $$ HI with ⟨⟨%K, Hk⟩, Hclose⟩
  imod billIs_insert_new (E := ⊤ \ ↑N) ℓ μ $$ Hb Hk with ⟨%k, %_, Hb, Hk, -, -, Hw, Hf⟩
  imod Hclose $$ [Hk] with -
  · iexists _
    iexact Hk
  imodintro
  iexists _
  iframe Hb
  iapply K $$ Hw Hf

end Invariant

/-! ## The secondary's wait -/

section Wait

open NoStepIndex.Formula

variable {S : Sig} {G : S.Know}

/-- The secondary that owes `k`, with the stores frozen at `[0, 1]`: its reserve pays the
boundaries of its entry and of its first load; the witness of `visible i 1`, allocated at its
count, pays the three boundaries of a lap per credit. -/
example (N : Namespace) {c : Idx → Nat} {k : OblId} {ℓ : Layer} :
    (code(storesHalf γs [0, 1]) : S.Code).handle ↑N ⊢ resvAlways g γs -∗ lapFuels {k} 2 -∗
      Obl.fuel k ℓ (lapMeasure 3 * ▽) -∗
      (∀ c', S.wpHartAt G γs g .secondary i c' {k} (.jump .spinExit)) -∗
      S.wpHartAt G γs g .secondary i c {k} secondaryProg := by
  iintro #Hst #Hres Hlap Hp Hexit
  icases (lapFuels_succ {k} 1).1 $$ Hlap with ⟨Hf₁, Hlap⟩
  icases (lapFuels_succ {k} 0).1 $$ Hlap with ⟨Hf₂, -⟩
  unfold secondaryProg
  iapply wpHartAt_jump $$ Hf₁
  iapply wpHartAt_wit_alloc (i := i) (f := .visible i 1) ⟨rfl, nofun⟩
  iintro %kw #Hw
  icases Fair.fuels_init kw _ _ $$ Hw with ⟨%α, Hfu⟩
  iapply wpThreadAt_fupd
  imod lapPackage_fair_fill kw α {k} ℓ 3 $$ Hfu [Hp] with Hfu
  · iapply BigSepS.bigSepS_singleton.mpr
    iexact Hp
  imodintro
  iapply spin_wait_obl N α rfl $$ Hst Hres Hw Hfu Hf₂ Hexit

/-- The exit of the secondary's loop at the empty bill costs nothing. -/
example {c : Idx → Nat} :
    resvAlways g γs ⊢@{S.iProp} S.wpHartAt G γs g .secondary i c ∅ (.jump .spinExit) := by
  iintro #Hres
  iapply spin_exit $$ Hres []
  · iapply lapFuels_empty
  iapply wpHartAt_halt

end Wait

end LantanaTest.ToyMach.Bill
