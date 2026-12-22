/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.HeapLang.Lib.TicketLock
public import Lantana.Lib.MonoZ

/-! # The ticket lock whose guarantee records that `next` never decreases

The program and the specifications of `TicketLock`, for a lock invariant that keeps `next` by
`monoCell`: half of `next`'s points-to beside the registration `nextGe` of the mono cell, an
always that holds the other half and the authority over the lower bounds of `next`. The
registration reads on the runs as `next ≥ n`, or `next` freed: its guarantee (`guar_monoInv`)
weakens the content of the always against the lower bound. The guarantees keep the registration,
so a lock that cannot be deleted is starvation free with no hypothesis about `next`
(`aliveFairLock_starvationFree`).

The library asks the signature for the resources of `TicketLock` and for the monotone integers
(`Component (GenMap MonoNat)`).

## Main statements
`monoCell`, `guar_monoInv`, `init_spec`, `acquire_spec`, `release_spec`, `delete_spec`,
`guar_isFairLock`, `guar_isFairLockAlive`, `isFairLock_register_alive`,
`aliveFairLock_starvationFree` -/

@[expose] public noncomputable section

namespace Lantana.HeapLang.TicketLockMono
open Iris Iris.BI Iris.ProofMode Iris.Std NoStepIndex NoStepIndex.Formula
open Lantana Lantana.Model Lantana.HeapLangNotation
open Lantana.HeapLang.TicketLock (IntMap TicketInfo vLock ticketLockN invN NextCell)
open Ordinals (Ordinal)
open scoped Lantana.Sig Lantana.TrProp Lantana.Measure

/-- The namespace of the mono cell. -/
abbrev monoN : Namespace := ticketLockN.@"mono"

/-- The ghost names of a ticket lock with a monotone `next`: those of `TicketLock` and the lower
bounds `γm` of `next`. -/
structure TicketLockName extends TicketLock.TicketLockName where
  /-- The lower bounds of `next`. -/
  γm : GName

/-- The ghost state of `TicketLock` is reused through this coercion. -/
instance : Coe TicketLockName TicketLock.TicketLockName := ⟨TicketLockName.toTicketLockName⟩

/-! ## The mono cell -/

section MonoCell
variable {S : Sig} [Component (GenMap MonoNat) S.Base]

/-- The content of the mono cell: the authority over the lower bounds of `next`, with half of
`next`'s points-to (`delete` leaves half of its freed points-to). -/
abbrev monoInv (γm : GName) (next : Loc) : S.Code :=
  code(∃ w : Int, (γm ↪●MZ w) ∗
    (next ↦{.own (Qp.half 1)} hl_val(#w) ∨ pointsTo next (.own (Qp.half 1)) (none : Option Val)))

/-- `next ≥ v`, or `next` has been freed. -/
def nextGeTrSpec (next : Loc) (v : Int) : TrProp (EventCfg Exp State Empty) :=
  (∃ₜ w : Int, ⌜v ≤ w⌝ₜ ∧ₜ pointsToTr next hl_val(#w)) ∨ₜ freedTrSpec next

/-- The registration of the mono cell for the value `v`. -/
def nextGe (γm : GName) (next : Loc) (v : Int) : S.iProp :=
  alwaysIAs 0 monoN (monoInv γm next) (nextGeTrSpec next v)

/-- The registration is persistent. -/
instance nextGe_persistent (γm : GName) (next : Loc) (v : Int) :
    Persistent (nextGe (S := S) γm next v) := by
  unfold nextGe; infer_instance

/-- The registration has a code, so that the lock invariant holds it. -/
instance nextGe_hasCode (γm : GName) (next : Loc) (v : Int) :
    HasCode S.level (nextGe (S := S) γm next v) := by
  unfold nextGe; infer_instance

/-- The guarantee of the registration, above the level of the cell. -/
instance guarOfAt_nextGe (G : S.Know) (γm : GName) (next : Loc) (v : Int) {t : Ordinal.{0}}
    [RankLe (Rank.succ 0) t] :
    GuarOfAt S.bound (S.level.dec G) t (nextGe γm next v) (□ₜ nextGeTrSpec next v) := by
  unfold nextGe; infer_instance

/-- A registration of the mono cell guarantees its reading from then on. -/
theorem guar_nextGe (γm : GName) (next : Loc) (v : Int) :
    ⊢ nextGe (S := S) γm next v ⊨ₜ[1] □ₜ nextGeTrSpec next v :=
  GuarOfAt.guar_of

/-- The cell guarantees `next ≥ v` (or `next` freed) once `v` is a lower bound. -/
theorem guar_monoInv (G : S.Know) (γm : GName) (next : Loc) (v : Int) :
    ∀ {Q : S.Know → S.iProp} [(monoInv γm next).Means Q],
      (γm ↪◯MZ v) ⊢ (Q G ⊨ₜ[0][G] nextGeTrSpec next v) := by
  have h' : (monoInv (S := S) γm next).Means _ := inferInstance
  intro Q h
  obtain rfl := h.pred_eq.symm.trans h'.pred_eq
  iintro #Lb
  iapply guarAt_mono (P := iprop((∃ w : Int, ⌜v ≤ w⌝ ∗ next ↦{.own (Qp.half 1)} hl_val(#w)) ∨
    pointsTo next (.own (Qp.half 1)) (none : Option Val)))
  · imodintro
    iintro ⟨%w, A, (P | F)⟩
    · ihave %⟨-, h⟩ := monoZ_auth_lb_valid $$ [$A $Lb]
      ileft
      iexists w
      iframe P
      ipureintro
      exact h
    · iright
      iexact F
  unfold nextGeTrSpec
  iapply guarAt_or
  · iapply guarAt_exists
    iintro %w
    iapply guarAt_sep
    · iapply guarAt_pure
    · iapply guarAt_stateFact (next ↦{.own (Qp.half 1)} hl_val(#w))
  · iapply guarAt_stateFact (pointsTo next (.own (Qp.half 1)) (none : Option Val))

/-- The allocation of the cell, with its first registration. -/
theorem nextGe_alloc {G : S.Know} {E : NSet Name} (γm : GName) (next : Loc) (v : Int) :
    (γm ↪◯MZ v) ⊢ (∃ w : Int, (γm ↪●MZ w) ∗ (next ↦{.own (Qp.half 1)} hl_val(#w) ∨
      pointsTo next (.own (Qp.half 1)) (none : Option Val))) -∗
      |={E}=>m[G] nextGe γm next v := by
  iintro #Lb HI
  unfold nextGe
  iapply Level.alwaysIAs_alloc 0 monoN (monoInv γm next) $$ [] HI
  iapply guar_monoInv G γm next v $$ Lb

/-- A registration at the lower bound `v`, from one at `v'`, whose always it reuses. -/
theorem nextGe_register {G : S.Know} {E : NSet Name} (γm : GName) (next : Loc) (v v' : Int)
    (hN : ↑monoN ⊆ E := by solve_ndisj) :
    nextGe γm next v' ⊢ (γm ↪◯MZ v) -∗ |={E}=>m[G] nextGe γm next v := by
  iintro #NG #Lb
  unfold nextGe
  iapply Level.alwaysIAs_register hN $$ [] []
  · iapply Level.alwaysIAs_handle $$ NG
  · iapply guar_monoInv G γm next v $$ Lb

/-- The lock invariant keeps half of `next ↦ n` and the registration of the mono cell for `n`;
`faa` increments the authority with `next` and registers the cell for `n + 1`, `free` leaves half
of the freed points-to in the cell. -/
abbrev monoCell (γm : GName) : NextCell S where
  own next n := iprop(next ↦{.own (Qp.half 1)} hl_val(#n) ∗ nextGe γm next n)
  own_hasCode _ _ := inferInstance
  faa G next n := by
    iintro ⟨Half, #NG⟩
    ihave #J := NG
    iunfold nextGe at J
    iinv J with ⟨%w, Auth, (Half0 | Fr)⟩ CloseJ
    rotate_left
    · ihave %h := pointsTo_agree $$ [Half Fr]
      · iframe Half Fr
      simp at h
    ihave %h := pointsTo_agree $$ [Half Half0]
    · iframe Half Half0
    obtain rfl : n = w := by simpa using h
    icombine Half Half0 as PtrNext
    imod (fupd_mask_subset (β := S.bound) (d := S.level.dec G)
      (E₁ := (⊤ \ ↑invN) \ ↑monoN) (E₂ := ∅) LawfulSet.empty_subset) with Hclose
    imodintro
    iframe PtrNext
    iintro PtrNext
    imod Hclose
    ieval (rewrite [← Qp.half_add_half 1]) at PtrNext
    icases PtrNext with ⟨Half, Half0⟩
    imod monoZ_update (n' := n + 1) (by omega) $$ Auth with ⟨Auth, #Lb⟩
    imod CloseJ $$ [Auth Half0] with -
    · iexists n + 1
      iframe Auth
      ileft
      iexact Half0
    imod nextGe_register γm next (n + 1) n $$ NG Lb with #NG1
    imodintro
    iframe Half NG1
  free G next n := by
    iintro ⟨Half, #NG⟩
    ihave #J := NG
    iunfold nextGe at J
    iinv J with ⟨%w, Auth, (Half0 | Fr)⟩ CloseJ
    rotate_left
    · ihave %h := pointsTo_agree $$ [Half Fr]
      · iframe Half Fr
      simp at h
    ihave %h := pointsTo_agree $$ [Half Half0]
    · iframe Half Half0
    obtain rfl : n = w := by simpa using h
    icombine Half Half0 as PtrNext
    imod (fupd_mask_subset (β := S.bound) (d := S.level.dec G) (E₁ := ⊤ \ ↑monoN) (E₂ := ∅)
      LawfulSet.empty_subset) with Hclose
    imodintro
    iframe PtrNext
    iintro Fr
    imod Hclose
    ieval (rewrite [← Qp.half_add_half 1]) at Fr
    icases Fr with ⟨Fr, -⟩
    imod CloseJ $$ [Auth Fr] with -
    · iexists n
      iframe Auth
      iright
      iexact Fr
    imodintro
    ipureintro
    trivial

end MonoCell

/-! ## The handles

Those of `TicketLock`, whose invariant keeps `next` by `monoCell`. -/

section Handles
variable {S : Sig} [GhostMapIn Int TicketInfo IntMap S.Base]
  [GhostMapIn Int (Option OblId) IntMap S.Base] [Component (GenMap (GhostVarR Int)) S.Base]
  [Component (GenMap LockLevelR) S.Base] [Component (GenMap (GhostVarR Unit)) S.Base]
  [Component (GenMap MonoNat) S.Base]

/-- The ticket lock `tl` with ghost names `γ`, protecting `R`. -/
def isFairLock (tl : Val) (γ : TicketLockName) (R : S.Code) : S.iProp :=
  TicketLock.isFairLockWith (monoCell γ.γm) tl γ R

/-- The handle is persistent. -/
instance isFairLock_persistent (tl : Val) (γ : TicketLockName) (R : S.Code) :
    Persistent (isFairLock tl γ R) := by
  unfold isFairLock; infer_instance

/-- The handle has a code. -/
instance isFairLock_hasCode (tl : Val) (γ : TicketLockName) (R : S.Code) :
    HasCode S.level (isFairLock tl γ R) := by
  unfold isFairLock; infer_instance

/-- A lock that cannot be deleted (its holder keeps the discarded alive token). -/
def isFairLockAlive (tl : Val) (γ : TicketLockName) (R : S.Code) : S.iProp :=
  TicketLock.isFairLockAliveWith (monoCell γ.γm) tl γ R

/-- The handle of a lock that cannot be deleted is persistent. -/
instance isFairLockAlive_persistent (tl : Val) (γ : TicketLockName) (R : S.Code) :
    Persistent (isFairLockAlive tl γ R) := by
  unfold isFairLockAlive; infer_instance

/-- The handle of a lock that cannot be deleted has a code. -/
instance isFairLockAlive_hasCode (tl : Val) (γ : TicketLockName) (R : S.Code) :
    HasCode S.level (isFairLockAlive tl γ R) := by
  unfold isFairLockAlive; infer_instance

/-- A lock that cannot be deleted is a lock. -/
theorem isFairLockAlive_isFairLock (tl : Val) (γ : TicketLockName) (R : S.Code) :
    isFairLockAlive tl γ R ⊢ isFairLock tl γ R :=
  TicketLock.isFairLockAliveWith_isFairLockWith _ tl γ R

end Handles

/-! ## The specifications

Those of `TicketLock` over `monoCell`. -/

section Specs
variable {S : Sig} [GhostMapIn Int TicketInfo IntMap S.Base]
  [GhostMapIn Int (Option OblId) IntMap S.Base] [Component (GenMap (GhostVarR Int)) S.Base]
  [Component (GenMap LockLevelR) S.Base] [Component (GenMap (GhostVarR Unit)) S.Base]
  [Component (GenMap MonoNat) S.Base]
open Lantana.HeapLang.TicketLock (init acquire release delete lockToken)

/-- `init`: the caller gets the alive token and the level `ℓ` of the lock, and makes the lock
from the meaning of the protected resource; the mono cell is allocated at `0`. -/
theorem init_spec : ∃ μ : Measure, ∀ (ℓ : Layer) (i : ThreadId) (D : OblIds) (G : S.Know),
    l{{ thCarriers i D ∗ ([∗set] g ∈ D, Obl.fuel g 0 μ) }}
      hl(v(&init) #()) @ G ; i ; ⊤
    l{{ (tl : Val) (γ : TicketLockName), RET tl; thCarriers i D ∗ (γ.γa ↪VAR ()) ∗
        lockLevel γ.γc (.own 1) ℓ ∗
        ∀ (E₁ : NSet Name) (R : S.Code), R.pred G -∗ |={E₁}=>m[G] isFairLock tl γ R }} := by
  obtain ⟨μ, h⟩ := TicketLock.init_spec_with (S := S)
  refine ⟨μ, fun ℓ i D G => ?_⟩
  lwp_start
  iintro Hpre HΦ
  imod monoZ_alloc 0 (by omega) with ⟨%γm, Auth, #Lb⟩
  lwp_apply h ℓ i D G $$ [$Hpre] with %tl %γ ⟨HT, HD, AL, CF, %next, Hnext, Hmk⟩
  iapply HΦ $$ %tl %⟨γ, γm⟩
  iframe HT HD AL CF
  iintro %E₁ %R HR
  ieval (rewrite [← Qp.half_add_half 1]) at Hnext
  icases Hnext with ⟨Hnext, Hnext0⟩
  imod nextGe_alloc γm next 0 $$ Lb [Auth Hnext0] with #NG
  · iexists 0
    iframe Auth
    ileft
    iexact Hnext0
  unfold isFairLock
  iapply Hmk $$ %(monoCell γm) %E₁ %R [Hnext] HR
  isplitl [Hnext]
  · iexact Hnext
  · iexact NG

/-- `release` serves the next ticket, as `TicketLock.release_spec_with`. -/
theorem release_spec : ∃ μ : Measure, ∀ (i : ThreadId) (D : OblIds) (p : Parent) (K : OblIds)
    (tl : Val) (γ : TicketLockName) (dq : DFrac) (κu : OblId) (R : S.Code)
    {P : S.Know → S.iProp} [R.Means P] (G : S.Know),
    l{{ thCarriers i D ∗ ([∗set] g ∈ D, Obl.fuel g 0 μ) ∗ Par.kids p K ∗ ⌜κu ∈ K⌝ ∗
        oblKids κu ∅ ∗ lockToken γ κu ∗ P G ∗ (γ.γa ↪VAR{dq} ()) ∗ isFairLock tl γ R }}
      hl(v(&release) v(&tl)) @ G ; i ; ⊤
    l{{ RET hl_val(#()); thCarriers i (D.erase κu) ∗ Par.kids p (K.erase κu) ∗
        (γ.γa ↪VAR{dq} ()) }} :=
  TicketLock.release_spec_with.imp fun _ h i D p K tl γ => h (monoCell γ.γm) i D p K tl γ

/-- `delete` serves the next ticket and frees both cells, as `TicketLock.delete_spec_with`. -/
theorem delete_spec : ∃ μ : Measure, ∀ (i : ThreadId) (D : OblIds) (p : Parent) (K : OblIds)
    (tl : Val) (γ : TicketLockName) (κu : OblId) (R : S.Code) {P : S.Know → S.iProp}
    [R.Means P] (G : S.Know),
    l{{ thCarriers i D ∗ ([∗set] g ∈ D, Obl.fuel g 0 μ) ∗ Par.kids p K ∗ ⌜κu ∈ K⌝ ∗
        oblKids κu ∅ ∗ lockToken γ κu ∗ P G ∗ (γ.γa ↪VAR ()) ∗ isFairLock tl γ R }}
      hl(v(&delete) v(&tl)) @ G ; i ; ⊤
    l{{ RET hl_val(#()); thCarriers i (D.erase κu) ∗ Par.kids p (K.erase κu) ∗ P G }} :=
  TicketLock.delete_spec_with.imp fun _ h i D p K tl γ => h (monoCell γ.γm) i D p K tl γ

/-- `acquire` takes a ticket and waits, as `TicketLock.acquire_spec_with`. -/
theorem acquire_spec : ∃ μ : Measure, ∀ (m : Measure) (i : ThreadId) (D : OblIds) (tl : Val)
    (γ : TicketLockName) (dq₁ dq₂ : DFrac) (ℓ : Layer) (R : S.Code) {P : S.Know → S.iProp}
    [R.Means P] (G : S.Know),
    l{{ thCarriers i D ∗ ([∗set] g ∈ D, Obl.fuel g ℓ.succ μ) ∗ thKids i D ∗
        (γ.γa ↪VAR{dq₁} ()) ∗ lockLevel γ.γc dq₂ ℓ ∗ isFairLock tl γ R }}
      hl(v(&acquire) v(&tl)) @ G ; i ; ⊤
    l{{ (κu : OblId), RET hl_val(#()); ⌜κu ∉ D⌝ ∗ thCarriers i (D.insert κu) ∗
        thKids i (D.insert κu) ∗ oblKids κu ∅ ∗ Obl.fuel κu ℓ m ∗ (γ.γa ↪VAR{dq₁} ()) ∗
        lockLevel γ.γc dq₂ ℓ ∗ lockToken γ κu ∗ P G }} :=
  TicketLock.acquire_spec_with.imp fun _ h m i D tl γ => h (monoCell γ.γm) m i D tl γ

end Specs

/-! ## The trace properties

Those of `TicketLock`, with the registration of the mono cell for the current `n`,
`□ₜ nextGeTrSpec next n`, beside half of `next`. -/

/-- The guarantee of the alive branch of the lock invariant. -/
def lockInvAliveTrSpec (next curr : Loc) : TrProp (EventCfg Exp State Empty) :=
  ∃ₜ (n : Int) (c : Int),
    (pointsToTr next hl_val(#n) (.own (Qp.half 1)) ∧ₜ □ₜ nextGeTrSpec next n) ∧ₜ
    pointsToTr curr hl_val(#c) (.own Qp.quarter) ∧ₜ ⌜0 ≤ c ∧ c ≤ n⌝ₜ ∧ₜ
    TicketLock.holderTrSpec curr c n

/-- The guarantee of the lock invariant: its left disjunct (a deleted lock) is ghost state. -/
def lockInvTrSpec (next curr : Loc) : TrProp (EventCfg Exp State Empty) :=
  ⌜True⌝ₜ ∨ₜ lockInvAliveTrSpec next curr

/-- The guarantee of `isFairLock`, vacuous on the runs since the lock can be deleted; see
`guar_isFairLockAlive`. -/
def fairLockTrSpec (tl : Val) : TrProp (EventCfg Exp State Empty) :=
  ∃ₜ (next : Loc) (curr : Loc), ⌜tl = vLock next curr⌝ₜ ∧ₜ □ₜ lockInvTrSpec next curr ∧ₜ
    □ₜ TicketLock.lockTokenInvTrSpec curr

/-- The guarantee of a lock that cannot be deleted. -/
def aliveFairLockTrSpec (tl : Val) : TrProp (EventCfg Exp State Empty) :=
  fairLockTrSpec tl ∧ₜ
    ∃ₜ (next : Loc) (curr : Loc), ⌜tl = vLock next curr⌝ₜ ∧ₜ □ₜ lockInvAliveTrSpec next curr

/-! ## The guarantees

The registration is read at the level `1`, above the level `0` of the mono cell; the contents of
the lock's invariants at the level `1` of their always, and the handles at the level `2`. -/

section Guarantee
variable {S : Sig} [GhostMapIn Int TicketInfo IntMap S.Base]
  [GhostMapIn Int (Option OblId) IntMap S.Base] [Component (GenMap LockLevelR) S.Base]
  [Component (GenMap MonoNat) S.Base]

/-- The guarantee of the alive branch of the lock invariant at `monoCell`: the one of
`TicketLock.guar_lockInvAlive`, with the registration's for the current `n`. -/
theorem guar_lockInvAlive (G : S.Know) (γt γo γc γm : GName) (next curr : Loc) (R : S.Code) :
    ∀ {Q : S.Know → S.iProp} [(TicketLock.lockInvAlive (monoCell γm) γt γo γc next curr R).Means Q],
      ⊢ Q G ⊨ₜ[1][G] lockInvAliveTrSpec next curr := by
  have h' : (TicketLock.lockInvAlive (monoCell (S := S) γm) γt γo γc next curr R).Means _ :=
    inferInstance
  intro Q h
  obtain rfl := h.pred_eq.symm.trans h'.pred_eq
  unfold lockInvAliveTrSpec
  iapply guarAt_exists
  iintro %n
  iapply guarAt_exists
  iintro %c
  iapply guarAt_exists_ghost
  iintro %tickets
  iapply guarAt_exists_ghost
  iintro %obls
  iapply guarAt_sep
  · iapply IntoGuarAt.into_guar
  iapply guarAt_sep
  · iapply IntoGuarAt.into_guar
  iapply guarAt_sep_drop_left
  iapply guarAt_sep_drop_left
  iapply guarAt_sep
  · iapply guarAt_pure_weaken
    exact fun h => ⟨h.2.2.1, h.2.2.2⟩
  iapply guarAt_sep_drop_left
  iapply TicketLock.guar_holderSt G γt γo γc curr R c n

/-- The guarantee of the lock invariant at `monoCell`. -/
theorem guar_lockInv [Component (GenMap (GhostVarR Unit)) S.Base] (G : S.Know)
    (γt γo γc γa γm : GName) (next curr : Loc) (R : S.Code) :
    ∀ {Q : S.Know → S.iProp}
      [(TicketLock.lockInv (monoCell γm) γt γo γc γa next curr R).Means Q],
      ⊢ Q G ⊨ₜ[1][G] lockInvTrSpec next curr := by
  have h' : (TicketLock.lockInv (monoCell (S := S) γm) γt γo γc γa next curr R).Means _ :=
    inferInstance
  intro Q h
  obtain rfl := h.pred_eq.symm.trans h'.pred_eq
  unfold lockInvTrSpec
  iapply guarAt_or
  · iapply guarAt_true
  · iapply guar_lockInvAlive G γt γo γc γm next curr R

variable [Component (GenMap (GhostVarR Int)) S.Base] [Component (GenMap (GhostVarR Unit)) S.Base]

/-- The guarantee of the handle as an instance, for the guarantees of the formulas that hold a
lock. -/
instance guarOfAt_isFairLock (G : S.Know) (tl : Val) (γ : TicketLockName) (R : S.Code)
    {t : Ordinal.{0}} [hst : RankLe (Rank.succ 1) t] :
    GuarOfAt S.bound (S.level.dec G) t (isFairLock tl γ R) (fairLockTrSpec tl) := ⟨by
  have h1t : (1 : Ordinal.{0}) < t := Rank.succ_le_iff.mp hst.le
  unfold isFairLock TicketLock.isFairLockWith fairLockTrSpec
  iapply guarAt_exists
  iintro %next
  iapply guarAt_exists
  iintro %curr
  iapply guarAt_sep
  · iapply guarAt_pure
  iapply guarAt_sep
  · iapply Level.guar_alwaysI_valid h1t fun G' =>
      guar_lockInv G' γ.γt γ.γo γ.γc γ.γa γ.γm next curr R
  · iapply Level.guar_alwaysI_valid h1t fun G' =>
      TicketLock.guar_lockTokenInv G' γ.γo γ.γk curr R⟩

/-- The guarantee of the handle, at the level above the lock's invariants. -/
theorem guar_isFairLock (tl : Val) (γ : TicketLockName) (R : S.Code) :
    ⊢ isFairLock tl γ R ⊨ₜ[2] fairLockTrSpec tl :=
  GuarOfAt.guar_of

/-- The guarantee of a lock that cannot be deleted as an instance. -/
instance guarOfAt_isFairLockAlive (G : S.Know) (tl : Val) (γ : TicketLockName) (R : S.Code)
    {t : Ordinal.{0}} [hst : RankLe (Rank.succ 1) t] :
    GuarOfAt S.bound (S.level.dec G) t (isFairLockAlive tl γ R) (aliveFairLockTrSpec tl) := ⟨by
  have h1t : (1 : Ordinal.{0}) < t := Rank.succ_le_iff.mp hst.le
  have hF : TicketLock.isFairLockWith (monoCell γ.γm) tl γ R = isFairLock tl γ R := rfl
  unfold isFairLockAlive TicketLock.isFairLockAliveWith aliveFairLockTrSpec
  rw [hF]
  iapply guarAt_sep
  · iapply (GuarOfAt.guar_of (P := isFairLock tl γ R))
  iapply guarAt_exists
  iintro %next
  iapply guarAt_exists
  iintro %curr
  iapply guarAt_sep
  · iapply guarAt_pure
  iapply (Level.guar_alwaysIAs h1t).trans (guarAt_weaken (TrProp.always_mono (Level.canon_le
    fun G' => guar_lockInvAlive G' γ.γt γ.γo γ.γc γ.γm next curr R)))⟩

/-- The guarantee of a lock that cannot be deleted, at the level above the lock's invariants. -/
theorem guar_isFairLockAlive (tl : Val) (γ : TicketLockName) (R : S.Code) :
    ⊢ isFairLockAlive tl γ R ⊨ₜ[2] aliveFairLockTrSpec tl :=
  GuarOfAt.guar_of

/-- A discarded alive token rules out deletion: the lock invariant is registered under its alive
branch. -/
theorem isFairLock_register_alive {G : S.Know} {E : NSet Name} (tl : Val) (γ : TicketLockName)
    (R : S.Code) (hE : ↑invN ⊆ E := by solve_ndisj) :
    isFairLock tl γ R ⊢ (γ.γa ↪VAR{.discard} ()) -∗ |={E}=>m[G] isFairLockAlive tl γ R :=
  TicketLock.isFairLockWith_register_alive _ tl γ R hE

end Guarantee

/-! ## The runs

A lock that cannot be deleted makes release progress (`TicketLock.releaseProgress`), and here its
`next` never decreases, hence it is starvation free. -/

/-- The alive branch at every time gives release progress. -/
theorem lockInvAliveTrSpec_releaseProgress (next curr : Loc) :
    (□ₜ lockInvAliveTrSpec next curr) ⊆ TicketLock.releaseProgress next curr := by
  intro τ h m hm n c hn hc hlt
  obtain ⟨n', c', ⟨hn', -⟩, hc', -, hcase⟩ := h m hm
  obtain rfl : n = n' := by
    simpa using pointsToTr_agree (dq₁ := .own 1) (dq₂ := .own (Qp.half 1)) hn hn'
  obtain rfl : c = c' := by
    simpa using pointsToTr_agree (dq₁ := .own 1) (dq₂ := .own Qp.quarter) hc hc'
  rcases hcase with ⟨h, -⟩ | ⟨-, m', hm', ⟨hpts, -⟩, -⟩
  · exact absurd (show c = n from h) (by have : c < n := hlt; omega)
  · exact ⟨m', hm', hpts, fun _ _ _ => trivial⟩

/-- `next` never decreases: at each position, the registration of the mono cell for the current
`n` gives `next ≥ n` or `next` freed from then on, and the alive branch keeps `next`
allocated. -/
theorem lockInvAliveTrSpec_nextMonotone (next curr : Loc) :
    (□ₜ lockInvAliveTrSpec next curr) ⊆ TicketLock.nextMonotone next := by
  rintro ⟨k, τf⟩ hal m hm n hn m' hm'
  dsimp only at hm hm'
  obtain ⟨n₀, c₀, ⟨hn₀, hge⟩, -⟩ := hal m hm
  obtain ⟨n₁, c₁, ⟨hn₁, -⟩, -⟩ := hal m' (by dsimp only; omega)
  obtain rfl : n = n₀ := by
    simpa using pointsToTr_agree (dq₁ := .own 1) (dq₂ := .own (Qp.half 1)) hn hn₀
  rcases hge m' hm' with ⟨w, hw, hnw⟩ | hfr
  · exact ⟨w, hnw, hw⟩
  · exact (not_freedTrSpec_of_pointsToTr (dq := .own (Qp.half 1)) hn₁ hfr).elim

/-- A lock that cannot be deleted makes release progress. -/
theorem aliveFairLock_releaseProgress (tl : Val) (τ : Trace (EventCfg Exp State Empty))
    (h : aliveFairLockTrSpec tl τ) :
    ∃ next curr : Loc, tl = vLock next curr ∧ TicketLock.releaseProgress next curr τ := by
  obtain ⟨-, next, curr, htl, hal⟩ := h
  exact ⟨next, curr, htl, lockInvAliveTrSpec_releaseProgress next curr τ hal⟩

/-- The `next` of a lock that cannot be deleted never decreases. -/
theorem aliveFairLock_nextMonotone (tl : Val) (τ : Trace (EventCfg Exp State Empty))
    (h : aliveFairLockTrSpec tl τ) :
    ∃ next curr : Loc, tl = vLock next curr ∧ TicketLock.nextMonotone next τ := by
  obtain ⟨-, next, curr, htl, hal⟩ := h
  exact ⟨next, curr, htl, lockInvAliveTrSpec_nextMonotone next curr τ hal⟩

/-- Hence a lock that cannot be deleted is starvation free, with no hypothesis about `next`. -/
theorem aliveFairLock_starvationFree (tl : Val) (τ : Trace (EventCfg Exp State Empty))
    (h : aliveFairLockTrSpec tl τ) :
    ∃ next curr : Loc, tl = vLock next curr ∧ TicketLock.starvationFree next curr τ := by
  obtain ⟨-, next, curr, htl, hal⟩ := h
  exact ⟨next, curr, htl, TicketLock.releaseProgress_starvationFree next curr τ
    (lockInvAliveTrSpec_releaseProgress next curr τ hal)
    (lockInvAliveTrSpec_nextMonotone next curr τ hal)⟩

end Lantana.HeapLang.TicketLockMono

end
