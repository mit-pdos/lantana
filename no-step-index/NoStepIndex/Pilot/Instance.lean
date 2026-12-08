/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NoStepIndex.Pilot.Adequacy
public import NoStepIndex.Ghost.Own
public import NoStepIndex.Algebra.HeapCam
public import Iris.Algebra.Lib.MonoList

/-! # An instance of the trace interface

`TraceSig I C W` holds, at the name `0` of four indices, the history, the registry and the model
history (model states with their positions) as append-only lists (`MonoList`), and the tokens of
the obligations as exclusive cells `(k, b)` (`HeapCam`). `traceG` is the trace interface on them,
and `traceStart c` a valid resource that owns the start of a run from `c`, so that
`alwaysI_adequacy_closed` and `countdown_adequacy_closed` assume nothing of the ghost state. See
`docs/trace-without-step-indexing.md`, §7. -/

@[expose] public noncomputable section

namespace NoStepIndex
open Iris Iris.BI Iris.ProofMode

/-! ## Append-only lists -/

section MonoList

variable {I : Type} [Rank I] {U : Type → Type} {G : GSig.{0}} {α : Type}
  [ElemG G (MonoList (DiscreteO α))]

theorem map_mk_inj : ∀ {l₁ l₂ : List α}, l₁.map DiscreteO.mk = l₂.map DiscreteO.mk → l₁ = l₂
  | [], [], _ => rfl
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | _ :: _, _ :: _, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    rw [DiscreteO.eqv_inj h.1, map_mk_inj h.2]

theorem map_mk_prefix {l₁ l₂ : List α} (h : l₁.map DiscreteO.mk <+: l₂.map DiscreteO.mk) :
    l₁ <+: l₂ := by
  obtain ⟨t, ht⟩ := h
  obtain ⟨a, b, rfl, ha, _⟩ := List.map_eq_append_iff.mp ht.symm
  exact ⟨b, by rw [map_mk_inj ha]⟩

/-- The authority of the list `l` at the name `γ`. -/
def mlAuth (γ : GName) (l : List α) : IProp I (GRes G) U :=
  iOwn γ (MonoList.auth (DFrac.own 1) (l.map DiscreteO.mk))

/-- A snapshot of the list at the name `γ`: it extends `l`. -/
def mlLb (γ : GName) (l : List α) : IProp I (GRes G) U :=
  iOwn γ (MonoList.lb (l.map DiscreteO.mk))

instance mlLb_persistent (γ : GName) (l : List α) :
    Persistent (mlLb γ l : IProp I (GRes G) U) := by
  unfold mlLb; infer_instance

instance HasRank.mlAuth (γ : GName) (l : List α) :
    HasRank (NoStepIndex.mlAuth γ l : IProp I (GRes G) U) Rank.zero := by
  unfold NoStepIndex.mlAuth; infer_instance

instance HasRank.mlLb (γ : GName) (l : List α) :
    HasRank (NoStepIndex.mlLb γ l : IProp I (GRes G) U) Rank.zero := by
  unfold NoStepIndex.mlLb; infer_instance

theorem mlAuth_lb (γ : GName) (l : List α) : mlAuth γ l ⊢ (mlLb γ l : IProp I (GRes G) U) := by
  unfold mlAuth mlLb
  exact iOwn_mono (MonoList.included _ _)

theorem mlAuth_lb_prefix (γ : GName) (l l' : List α) :
    mlAuth γ l ∗ mlLb γ l' ⊢ (iprop(⌜l' <+: l⌝) : IProp I (GRes G) U) := by
  unfold mlAuth mlLb
  exact iOwn_valid_op.trans (pure_mono fun h => map_mk_prefix ((MonoList.both_valid _ _).mp h))

theorem mlLb_agree (γ : GName) (l l' : List α) :
    mlLb γ l ∗ mlLb γ l' ⊢ (iprop(⌜l <+: l' ∨ l' <+: l⌝) : IProp I (GRes G) U) := by
  unfold mlLb
  exact iOwn_valid_op.trans (pure_mono fun h =>
    ((MonoList.lb_op_valid _ _).mp h).imp map_mk_prefix map_mk_prefix)

theorem mlAuth_snoc (γ : GName) (l : List α) (a : α) :
    mlAuth γ l ⊢ (|==> mlAuth γ (l ++ [a]) : IProp I (GRes G) U) := by
  unfold mlAuth
  exact iOwn_update (MonoList.update _ ⟨[DiscreteO.mk a], by simp⟩)

end MonoList

/-! ## The signature -/

/-- The cameras of the trace layer: the history, the registry, the model history and the token
cells of the obligations. -/
def TraceSig (I C W : Type) : GSig.{0}
  | 0 => ⟨MonoList (DiscreteO C)⟩
  | 1 => ⟨MonoList (DiscreteO (Nat × RegEntry I C))⟩
  | 2 => ⟨MonoList (DiscreteO (Nat × Obls W))⟩
  | 3 => ⟨HeapCam (Nat × Bool) Bool⟩
  | _ => ⟨Unit⟩

section Sig

variable {I C W : Type}

instance TraceSig.elemHist : ElemG (TraceSig I C W) (MonoList (DiscreteO C)) :=
  ElemG.ofEq 0 rfl

instance TraceSig.elemReg : ElemG (TraceSig I C W) (MonoList (DiscreteO (Nat × RegEntry I C))) :=
  ElemG.ofEq 1 rfl

instance TraceSig.elemModel : ElemG (TraceSig I C W) (MonoList (DiscreteO (Nat × Obls W))) :=
  ElemG.ofEq 2 rfl

instance TraceSig.elemTok : ElemG (TraceSig I C W) (HeapCam (Nat × Bool) Bool) :=
  ElemG.ofEq 3 rfl

end Sig

/-- No application labels: the invariants of the trace layer hold native propositions. -/
abbrev NoLabel : Type → Type := fun _ => PEmpty.{1}

/-! ## The model history -/

section Model

variable {W : Type}

/-- The states of one obligation at the position `m` and later: an unallocated obligation may
become anything, an assigned one stays assigned or is discharged at `m` or later, and a
discharged one stays discharged at the same position. -/
def OblLe (m : Nat) : Option (OblSt W) → Option (OblSt W) → Prop
  | none, _ => True
  | some (.assigned _), some (.assigned _) => True
  | some (.assigned _), some (.discharged n') => m ≤ n'
  | some (.discharged n), some (.discharged n') => n = n'
  | some _, _ => False

theorem OblLe.refl (m : Nat) : ∀ o : Option (OblSt W), OblLe m o o
  | none => trivial
  | some (.assigned _) => trivial
  | some (.discharged _) => rfl

theorem OblLe.trans {m m' : Nat} (hm : m ≤ m') {o o' o'' : Option (OblSt W)}
    (h₁ : OblLe m o o') (h₂ : OblLe m' o' o'') : OblLe m o o'' := by
  rcases o with _ | (_ | _) <;> rcases o' with _ | (_ | _) <;> rcases o'' with _ | (_ | _) <;>
    simp_all [OblLe]
  omega

/-- A model state with its position, and a later one. -/
def SnapLe (a b : Nat × Obls W) : Prop := a.1 ≤ b.1 ∧ ∀ k, OblLe a.1 (a.2 k) (b.2 k)

theorem SnapLe.refl (a : Nat × Obls W) : SnapLe a a :=
  ⟨Nat.le_refl _, fun k => OblLe.refl _ (a.2 k)⟩

theorem SnapLe.trans {a b c : Nat × Obls W} (h₁ : SnapLe a b) (h₂ : SnapLe b c) : SnapLe a c :=
  ⟨Nat.le_trans h₁.1 h₂.1, fun k => OblLe.trans h₁.1 (h₁.2 k) (h₂.2 k)⟩

/-- The model history `L` ends at the model state `Ω` at `n`, which is later than every state
of `L`, and every discharge of `Ω` happened at or before `n`. -/
def OblInv (n : Nat) (Ω : Obls W) (L : List (Nat × Obls W)) : Prop :=
  L.getLast? = some (n, Ω) ∧ (∀ e ∈ L, SnapLe e (n, Ω)) ∧
    ∀ k n', Ω k = some (.discharged n') → n' ≤ n

theorem OblInv.snoc {n n' : Nat} {Ω Ω' : Obls W} {L : List (Nat × Obls W)} (h : OblInv n Ω L)
    (hle : SnapLe (n, Ω) (n', Ω')) (hd : ∀ k p, Ω' k = some (.discharged p) → p ≤ n') :
    OblInv n' Ω' (L ++ [(n', Ω')]) := by
  refine ⟨by simp, fun e he => ?_, hd⟩
  rcases List.mem_append.mp he with he | he
  · exact (h.2.1 e he).trans hle
  · rw [List.mem_singleton.mp he]; exact SnapLe.refl _

/-- The contents of the token cells of the model state `Ω`: the two cells of an assigned
obligation hold `true`, those of a discharged one `false`. -/
def tokSt (Ω : Obls W) (l : Nat × Bool) : Option Bool :=
  match Ω l.1 with
  | none => none
  | some (.assigned _) => some true
  | some (.discharged _) => some false

end Model

/-! ## The obligations -/

section Obligations

variable {I : Type} [Rank I] {C W : Type}

local notation "TProp" => IProp I (GRes (TraceSig I C W)) NoLabel

/-- The authority of the model history at the model state `Ω` at `n`. -/
def modelAuth (n : Nat) (Ω : Obls W) : TProp :=
  iprop(∃ L : List (Nat × Obls W), mlAuth 0 L ∗ ⌜OblInv n Ω L⌝)

/-- The authority of the token cells. -/
def cells (σ : Nat × Bool → Option Bool) : TProp := iOwn 0 (HeapCam.auth σ)

/-- The token cell `l`, holding `v`. -/
def cell (l : Nat × Bool) (v : Bool) : TProp := iOwn 0 (HeapCam.frag l v)

/-- The authority of the model state `Ω` at `n`. -/
def oblAuthI (n : Nat) (Ω : Obls W) : TProp := iprop(modelAuth n Ω ∗ cells (tokSt Ω))

/-- A half of the token of `k`: one of its two cells, holding `true`. -/
def assignedI (k : Nat) : TProp := iprop(∃ b, cell (C := C) (W := W) (k, b) true)

/-- `k` was discharged at `n'`: a snapshot of the model history says so. -/
def dischargedAtI (k n' : Nat) : TProp :=
  iprop(∃ (L : List (Nat × Obls W)) (m : Nat) (Ω₀ : Obls W),
    ⌜(m, Ω₀) ∈ L ∧ Ω₀ k = some (.discharged n')⌝ ∗ mlLb 0 L)

/-- `k` was assigned at `m`: a snapshot of the model history says so. -/
def assignedAtI (k m : Nat) : TProp :=
  iprop(∃ (L : List (Nat × Obls W)) (Ω₀ : Obls W) (w : W),
    ⌜(m, Ω₀) ∈ L ∧ Ω₀ k = some (.assigned w)⌝ ∗ mlLb 0 L)

theorem modelAuth_lb {n : Nat} {Ω : Obls W} {L₀ : List (Nat × Obls W)} :
    modelAuth n Ω ∗ mlLb 0 L₀ ⊢ (iprop(⌜∀ e ∈ L₀, SnapLe e (n, Ω)⌝) : TProp) := by
  unfold modelAuth
  iintro ⟨⟨%L, HL, %hinv⟩, HL₀⟩
  ihave %hpre := mlAuth_lb_prefix 0 L L₀ $$ [HL HL₀]
  · isplitl [HL]
    · iexact HL
    · iexact HL₀
  ipureintro
  exact fun e he => hinv.2.1 e (hpre.subset he)

theorem modelAuth_snapshot {n : Nat} {Ω : Obls W} :
    modelAuth n Ω ⊢ (iprop(∃ L : List (Nat × Obls W), ⌜(n, Ω) ∈ L⌝ ∗ mlLb 0 L) : TProp) := by
  unfold modelAuth
  iintro ⟨%L, HL, %hinv⟩
  iexists L
  isplitr
  · ipureintro; exact List.mem_of_getLast? hinv.1
  · iapply mlAuth_lb $$ HL

theorem modelAuth_step {n n' : Nat} {Ω Ω' : Obls W} (hle : SnapLe (n, Ω) (n', Ω'))
    (hd : ∀ k p, Ω' k = some (.discharged p) → p ≤ n') :
    modelAuth n Ω ⊢ (|==> modelAuth n' Ω' : TProp) := by
  unfold modelAuth
  iintro ⟨%L, HL, %hinv⟩
  imod mlAuth_snoc (I := I) (U := NoLabel) (G := TraceSig I C W) 0 L (n', Ω') $$ HL with HL
  imodintro
  iexists L ++ [(n', Ω')]
  isplitl [HL]
  · iexact HL
  · ipureintro; exact hinv.snoc hle hd

theorem modelAuth_discharged_le {n : Nat} {Ω : Obls W} :
    modelAuth n Ω ⊢ (iprop(⌜∀ k n', Ω k = some (.discharged n') → n' ≤ n⌝) : TProp) := by
  unfold modelAuth
  iintro ⟨%L, -, %hinv⟩
  ipureintro
  exact hinv.2.2

theorem cells_cell {σ : Nat × Bool → Option Bool} {l : Nat × Bool} {v : Bool} :
    cells σ ∗ cell l v ⊢ (iprop(⌜σ l = some v⌝) : TProp) := by
  unfold cells cell
  exact iOwn_valid_op.trans (pure_mono HeapCam.lookup_of_valid_auth_op_frag)

theorem cell_cell_ne {l l' : Nat × Bool} {v v' : Bool} :
    cell l v ∗ cell l' v' ⊢ (iprop(⌜l ≠ l'⌝) : TProp) := by
  unfold cell
  exact iOwn_valid_op.trans (pure_mono fun h e => by
    subst e; exact HeapCam.not_valid_frag_op_frag h)

theorem cells_set {σ σ' : Nat × Bool → Option Bool} {l : Nat × Bool} {v w : Bool}
    (hl : σ' l = some w) (h : ∀ l', l' ≠ l → σ' l' = σ l') :
    cells σ ∗ cell l v ⊢ (|==> (cells σ' ∗ cell l w) : TProp) := by
  unfold cells cell
  exact iOwn_op.2.trans ((iOwn_update (HeapCam.auth_op_frag_update hl h)).trans
    (bupd_mono iOwn_op.1))

theorem cells_alloc {σ σ' : Nat × Bool → Option Bool} {l : Nat × Bool} {v : Bool}
    (hσ : σ l = none) (hl : σ' l = some v) (h : ∀ l', l' ≠ l → σ' l' = σ l') :
    cells σ ⊢ (|==> (cells σ' ∗ cell l v) : TProp) := by
  unfold cells cell
  exact (iOwn_update (HeapCam.auth_alloc_update hσ hl h)).trans (bupd_mono iOwn_op.1)

/-! ### The laws -/

theorem oblAuthI_assigned (n : Nat) (Ω : Obls W) (k : Nat) :
    oblAuthI n Ω ∗ assignedI (C := C) k ⊢ (iprop(⌜∃ w, Ω k = some (.assigned w)⌝) : TProp) := by
  unfold oblAuthI assignedI
  iintro ⟨⟨-, HT⟩, %b, Hc⟩
  ihave %h := cells_cell $$ [HT Hc]
  · isplitl [HT]
    · iexact HT
    · iexact Hc
  ipureintro
  unfold tokSt at h
  split at h
  · cases h
  · exact ⟨_, by assumption⟩
  · cases h

theorem oblAuthI_dischargedAt (n : Nat) (Ω : Obls W) (k n' : Nat) :
    oblAuthI n Ω ∗ dischargedAtI (C := C) k n' ⊢
      (iprop(⌜Ω k = some (.discharged n')⌝) : TProp) := by
  unfold oblAuthI dischargedAtI
  iintro ⟨⟨HM, -⟩, %L, %m, %Ω₀, %⟨hmem, hd⟩, HL⟩
  ihave %hle := modelAuth_lb $$ [HM HL]
  · isplitl [HM]
    · iexact HM
    · iexact HL
  ipureintro
  have h := (hle _ hmem).2 k
  simp only [hd] at h
  revert h
  cases Ω k with
  | none => exact False.elim
  | some st =>
    cases st with
    | assigned _ => exact False.elim
    | discharged _ => exact fun h => by rw [h]

theorem oblAuthI_assignedAt (n : Nat) (Ω : Obls W) (k m : Nat) :
    oblAuthI n Ω ∗ assignedAtI (C := C) k m ⊢
      (iprop(⌜∃ st, Ω k = some st ∧ ∀ n', st = .discharged n' → m ≤ n'⌝) : TProp) := by
  unfold oblAuthI assignedAtI
  iintro ⟨⟨HM, -⟩, %L, %Ω₀, %w, %⟨hmem, ha⟩, HL⟩
  ihave %hle := modelAuth_lb $$ [HM HL]
  · isplitl [HM]
    · iexact HM
    · iexact HL
  ipureintro
  have h := (hle _ hmem).2 k
  simp only [ha] at h
  revert h
  cases Ω k with
  | none => exact False.elim
  | some st =>
    cases st with
    | assigned w' => exact fun _ => ⟨_, rfl, fun _ h => by cases h⟩
    | discharged p => exact fun h => ⟨_, rfl, fun _ e => by cases e; exact h⟩

theorem oblAuthI_discharged_le (n : Nat) (Ω : Obls W) :
    oblAuthI (C := C) n Ω ⊢
      (iprop(⌜∀ k n', Ω k = some (.discharged n') → n' ≤ n⌝) : TProp) := by
  unfold oblAuthI
  iintro ⟨HM, -⟩
  iapply modelAuth_discharged_le $$ HM

theorem assignedAtI_intro (n : Nat) (Ω : Obls W) (k : Nat) (w : W)
    (h : Ω k = some (.assigned w)) : oblAuthI (C := C) n Ω ⊢ (assignedAtI k n : TProp) := by
  unfold oblAuthI assignedAtI
  iintro ⟨HM, -⟩
  icases modelAuth_snapshot $$ HM with ⟨%L, %hmem, HL⟩
  iexists L, Ω, w
  isplitr
  · ipureintro; exact ⟨hmem, h⟩
  · iexact HL

theorem snapLe_set_discharged {n : Nat} {Ω : Obls W} {k : Nat} {w : W}
    (hk : Ω k = some (.assigned w)) : SnapLe (n, Ω) (n, Ω.set k (.discharged n)) := by
  refine ⟨Nat.le_refl n, fun k' => ?_⟩
  change OblLe n (Ω k') (Ω.set k (.discharged n) k')
  by_cases e : k' = k
  · subst e
    rw [hk, Obls.set_self]
    exact Nat.le_refl n
  · rw [Obls.set_of_ne _ e]
    exact OblLe.refl _ _

theorem snapLe_set_assigned {n : Nat} {Ω : Obls W} {k : Nat} (w : W) (hk : Ω k = none) :
    SnapLe (n, Ω) (n, Ω.set k (.assigned w)) := by
  refine ⟨Nat.le_refl n, fun k' => ?_⟩
  change OblLe n (Ω k') (Ω.set k (.assigned w) k')
  by_cases e : k' = k
  · subst e
    rw [hk]
    trivial
  · rw [Obls.set_of_ne _ e]
    exact OblLe.refl _ _

theorem oblAuthI_discharge (n : Nat) (Ω : Obls W) (k : Nat) :
    oblAuthI n Ω ∗ assignedI (C := C) k ∗ assignedI (C := C) k ⊢
      (|==> (oblAuthI n (Ω.set k (.discharged n)) ∗ dischargedAtI (C := C) k n) : TProp) := by
  unfold oblAuthI assignedI
  iintro ⟨⟨HM, HT⟩, ⟨%b₁, H₁⟩, ⟨%b₂, H₂⟩⟩
  ihave %hne := cell_cell_ne $$ [H₁ H₂]
  · isplitl [H₁]
    · iexact H₁
    · iexact H₂
  ihave %h₁ := cells_cell $$ [HT H₁]
  · isplitl [HT]
    · iexact HT
    · iexact H₁
  have hb : b₂ = !b₁ := by
    cases b₁ <;> cases b₂ <;> simp_all
  subst hb
  obtain ⟨w, hk⟩ : ∃ w, Ω k = some (.assigned w) := by
    unfold tokSt at h₁
    simp only at h₁
    split at h₁
    · cases h₁
    · exact ⟨_, by assumption⟩
    · cases h₁
  have hd := snapLe_set_discharged (n := n) hk
  ihave %hle := modelAuth_discharged_le $$ HM
  imod modelAuth_step hd (fun k' p hp => by
    by_cases e : k' = k
    · subst e; rw [Obls.set_self] at hp; cases hp; exact Nat.le_refl n
    · rw [Obls.set_of_ne _ e] at hp; exact hle k' p hp) $$ HM with HM
  let σ₁ : Nat × Bool → Option Bool := fun l => if l = (k, b₁) then some false else tokSt Ω l
  imod cells_set (σ := tokSt Ω) (σ' := σ₁) (l := (k, b₁)) (v := true) (w := false)
    (by simp [σ₁]) (fun l' e => by simp [σ₁, e]) $$ [HT H₁] with ⟨HT, -⟩
  · isplitl [HT]
    · iexact HT
    · iexact H₁
  imod cells_set (σ := σ₁) (σ' := tokSt (Ω.set k (.discharged n))) (l := (k, !b₁)) (v := true)
    (w := false) (by simp [tokSt, Obls.set]) (fun l' e => by
      obtain ⟨k', b'⟩ := l'
      by_cases ek : k' = k
      · subst ek
        have : b' = b₁ := by cases b' <;> cases b₁ <;> simp_all
        subst this
        simp [σ₁, tokSt, Obls.set]
      · have : (k', b') ≠ (k, b₁) := fun h => ek (congrArg Prod.fst h)
        simp [σ₁, tokSt, Obls.set, ek, this]) $$ [HT H₂] with ⟨HT, -⟩
  · isplitl [HT]
    · iexact HT
    · iexact H₂
  icases modelAuth_snapshot $$ HM with ⟨%L, %hmem, #HL⟩
  imodintro
  isplitl [HM HT]
  · isplitl [HM]
    · iexact HM
    · iexact HT
  · unfold dischargedAtI
    iexists L, n, Ω.set k (.discharged n)
    isplitr
    · ipureintro; exact ⟨hmem, Obls.set_self _ _ _⟩
    · iexact HL

theorem oblAuthI_alloc (n : Nat) (Ω : Obls W) (k : Nat) (w : W) (h : Ω k = none) :
    oblAuthI n Ω ⊢
      (|==> (oblAuthI n (Ω.set k (.assigned w)) ∗ assignedI (C := C) k ∗ assignedI (C := C) k) :
        TProp) := by
  unfold oblAuthI assignedI
  iintro ⟨HM, HT⟩
  ihave %hle := modelAuth_discharged_le $$ HM
  imod modelAuth_step (snapLe_set_assigned (n := n) w h) (fun k' p hp => by
    by_cases e : k' = k
    · subst e; rw [Obls.set_self] at hp; cases hp
    · rw [Obls.set_of_ne _ e] at hp; exact hle k' p hp) $$ HM with HM
  let σ₁ : Nat × Bool → Option Bool := fun l => if l = (k, false) then some true else tokSt Ω l
  imod cells_alloc (σ' := σ₁) (l := (k, false)) (v := true) (by simp [tokSt, h])
    (by simp [σ₁]) (fun l' e => by simp [σ₁, e]) $$ HT with ⟨HT, H₁⟩
  imod cells_alloc (σ' := tokSt (Ω.set k (.assigned w))) (l := (k, true)) (v := true)
    (by simp [σ₁, tokSt, h]) (by simp [tokSt, Obls.set]) (fun l' e => by
      obtain ⟨k', b'⟩ := l'
      by_cases ek : k' = k
      · subst ek
        have : b' = false := by cases b' <;> simp_all
        subst this
        simp [σ₁, tokSt, Obls.set]
      · have : (k', b') ≠ (k, false) := fun h => ek (congrArg Prod.fst h)
        simp [σ₁, tokSt, Obls.set, ek, this]) $$ HT with ⟨HT, H₂⟩
  imodintro
  isplitl [HM HT]
  · isplitl [HM]
    · iexact HM
    · iexact HT
  isplitl [H₁]
  · iexists false
    iexact H₁
  · iexists true
    iexact H₂

theorem oblAuthI_update (n n' : Nat) (Ω Ω' : Obls W) (hn : n ≤ n')
    (h : ∀ k, OblSt.SameKind (Ω k) (Ω' k)) :
    oblAuthI (C := C) n Ω ⊢ (|==> oblAuthI n' Ω' : TProp) := by
  have hσ : tokSt Ω = tokSt Ω' := funext fun l => by
    have hl := h l.1
    unfold tokSt
    revert hl
    cases Ω l.1 with
    | none => cases Ω' l.1 <;> simp [OblSt.SameKind]
    | some st =>
      cases st <;> (cases e : Ω' l.1 with
        | none => simp [OblSt.SameKind]
        | some st' => cases st' <;> simp [OblSt.SameKind])
  have hle : SnapLe (n, Ω) (n', Ω') := by
    refine ⟨hn, fun k => ?_⟩
    have hk := h k
    revert hk
    change OblSt.SameKind (Ω k) (Ω' k) → OblLe n (Ω k) (Ω' k)
    cases Ω k with
    | none => intro _; trivial
    | some st =>
      cases st <;> (cases Ω' k with
        | none => simp [OblSt.SameKind]
        | some st' => cases st' <;> simp [OblSt.SameKind, OblLe])
  unfold oblAuthI
  iintro ⟨HM, HT⟩
  ihave %hd := modelAuth_discharged_le $$ HM
  imod modelAuth_step hle (fun k p hp => by
    have hk := h k
    rw [hp] at hk
    rcases e : Ω k with _ | (_ | q)
    · rw [e] at hk; simp [OblSt.SameKind] at hk
    · rw [e] at hk; simp [OblSt.SameKind] at hk
    · rw [e] at hk
      simp only [OblSt.SameKind] at hk
      subst hk
      exact Nat.le_trans (hd k q e) hn) $$ HM with HM
  imodintro
  isplitl [HM]
  · iexact HM
  · rw [← hσ]
    iexact HT

end Obligations

/-! ## The interface -/

section Interface

variable {I : Type} [Rank I] {C W : Type}

instance traceG : TraceG I (GRes (TraceSig I C W)) NoLabel C W where
  interp _ u := nomatch u
  hist h := mlAuth 0 h
  histLb h := mlLb 0 h
  regAuth l := mlAuth 0 l
  regLb l := mlLb 0 l
  histLb_persistent _ := inferInstance
  regLb_persistent _ := inferInstance
  hist_lb h := mlAuth_lb 0 h
  hist_lb_prefix h h' := mlAuth_lb_prefix 0 h h'
  hist_snoc h c := mlAuth_snoc 0 h c
  regAuth_lb l := mlAuth_lb 0 l
  regLb_agree l l' := mlLb_agree 0 l l'
  regAuth_snoc l pe := mlAuth_snoc 0 l pe
  oblAuth := oblAuthI
  assigned := assignedI (C := C) (W := W)
  dischargedAt := dischargedAtI (C := C) (W := W)
  assignedAt := assignedAtI (C := C) (W := W)
  dischargedAt_persistent _ _ := by unfold dischargedAtI; infer_instance
  assignedAt_persistent _ _ := by unfold assignedAtI; infer_instance
  oblAuth_assigned := oblAuthI_assigned
  oblAuth_dischargedAt := oblAuthI_dischargedAt
  oblAuth_assignedAt := oblAuthI_assignedAt
  oblAuth_discharged_le := oblAuthI_discharged_le
  assignedAt_intro := assignedAtI_intro
  oblAuth_discharge := oblAuthI_discharge
  oblAuth_alloc := oblAuthI_alloc
  oblAuth_update := oblAuthI_update
  fits_hist _ := HasRank.fits
  fits_histLb _ := HasRank.fits
  fits_regAuth _ := HasRank.fits
  fits_regLb _ := HasRank.fits
  fits_oblAuth _ _ := by
    unfold oblAuthI modelAuth cells; exact HasRank.fits
  fits_assigned _ := by unfold assignedI cell; exact HasRank.fits
  fits_dischargedAt _ _ := by unfold dischargedAtI; exact HasRank.fits
  fits_assignedAt _ _ := by unfold assignedAtI; exact HasRank.fits

end Interface

/-! ## The start of a run -/

section Start

variable {I : Type} [Rank I] {C W : Type}

local notation "TProp" => IProp I (GRes (TraceSig I C W)) NoLabel

/-- The resource of the start of a run from `c`: the history `[c]`, the empty registry, the model
history of the empty model state at `0`, and the token cells of the empty model state. -/
def traceStart (c : C) : GRes (TraceSig I C W) :=
  iSingleton _ 0 (MonoList.auth (DFrac.own 1) ([c].map DiscreteO.mk)) •
    (iSingleton _ 0
      (MonoList.auth (DFrac.own 1) (([] : List (Nat × RegEntry I C)).map DiscreteO.mk)) •
    (iSingleton _ 0
      (MonoList.auth (DFrac.own 1) ([((0 : Nat), (Obls.empty : Obls W))].map DiscreteO.mk)) •
    iSingleton _ 0 (HeapCam.auth (tokSt (Obls.empty : Obls W)))))

theorem iSingleton_apply_of_ne {G : GSig.{0}} {A : Type} [ORA A] [E : ElemG G A] {γ : GName}
    {a : A} {τ : GType} (h : E.τ ≠ τ) : iSingleton G γ a τ = UORA.unit :=
  discreteFunSingleton_of_ne _ h

theorem valid_iSingleton_op {G : GSig.{0}} {A : Type} [ORA A] [E : ElemG G A] {γ : GName}
    {a : A} (ha : ✓ a) {y : GRes G} (hy : ✓ y) (hτ : y E.τ = UORA.unit) :
    ✓ (iSingleton G γ a • y) := by
  intro τ
  change ✓ (iSingleton G γ a τ • y τ)
  by_cases h : E.τ = τ
  · subst h
    rw [hτ, ORA.unit_right_id]
    exact iSingleton_valid_iff.mpr ha E.τ
  · rw [iSingleton_apply_of_ne h, ORA.unit_left_id]
    exact hy τ

theorem op_apply_unit {G : GSig.{0}} {x y : GRes G} {τ : GType} (hx : x τ = UORA.unit)
    (hy : y τ = UORA.unit) : (x • y) τ = UORA.unit := by
  change x τ • y τ = _
  rw [hx, hy]
  exact ORA.unit_left_id

omit [Rank I] in
theorem traceStart_valid (c : C) : ✓ (traceStart (I := I) (W := W) c) := by
  unfold traceStart
  refine valid_iSingleton_op (MonoList.auth_valid _) (valid_iSingleton_op
    (MonoList.auth_valid _) (valid_iSingleton_op (MonoList.auth_valid _)
      (iSingleton_valid_iff.mpr (HeapCam.auth_valid _)) ?_) ?_) ?_
  · exact iSingleton_apply_of_ne (by exact (by decide : (3 : Nat) ≠ 2))
  · exact op_apply_unit (iSingleton_apply_of_ne (by exact (by decide : (2 : Nat) ≠ 1)))
      (iSingleton_apply_of_ne (by exact (by decide : (3 : Nat) ≠ 1)))
  · exact op_apply_unit (iSingleton_apply_of_ne (by exact (by decide : (1 : Nat) ≠ 0)))
      (op_apply_unit (iSingleton_apply_of_ne (by exact (by decide : (2 : Nat) ≠ 0)))
        (iSingleton_apply_of_ne (by exact (by decide : (3 : Nat) ≠ 0))))

theorem ownM_base_op {G : GSig.{0}} (x y : GRes G) :
    (Pred.ownM (World.base (x • y)) : IProp I (GRes G) NoLabel) ⊢
      Pred.ownM (World.base x) ∗ Pred.ownM (World.base y) := by
  rw [← World.base_op]
  exact (Pred.ownM_op _ _).1

theorem ownM_base_iSingleton {G : GSig.{0}} {A : Type} [ORA A] [ElemG G A] (γ : GName) (a : A) :
    (Pred.ownM (World.base (iSingleton G γ a)) : IProp I (GRes G) NoLabel) ⊢ iOwn γ a := by
  unfold iOwn; exact .rfl

/-- **The start of a run**, owned by `traceStart c`. -/
theorem traceStart_own (c : C) :
    (Pred.ownM (World.base (traceStart (I := I) (W := W) c)) : TProp) ⊢
      upd iprop(hist [c] ∗ oblAuth 0 (Obls.empty : Obls W) ∗
        regAuth ([] : List (Nat × RegEntry I C))) := by
  change _ ⊢ upd iprop(mlAuth 0 [c] ∗ oblAuthI 0 (Obls.empty : Obls W) ∗
    mlAuth 0 ([] : List (Nat × RegEntry I C)))
  unfold traceStart oblAuthI modelAuth cells mlAuth
  iintro H
  icases ownM_base_op $$ H with ⟨H₁, H⟩
  icases ownM_base_op $$ H with ⟨H₂, H⟩
  icases ownM_base_op $$ H with ⟨H₃, H₄⟩
  ihave H₁ := ownM_base_iSingleton 0 _ $$ H₁
  ihave H₂ := ownM_base_iSingleton 0 _ $$ H₂
  ihave H₃ := ownM_base_iSingleton 0 _ $$ H₃
  ihave H₄ := ownM_base_iSingleton 0 _ $$ H₄
  imodintro
  isplitl [H₁]
  · iexact H₁
  isplitl [H₃ H₄]
  · isplitl [H₃]
    · iexists [((0 : Nat), (Obls.empty : Obls W))]
      isplitl [H₃]
      · iexact H₃
      · ipureintro
        refine ⟨rfl, fun e he => ?_, fun _ _ h => by cases h⟩
        rw [List.mem_singleton.mp he]
        exact SnapLe.refl _
    · iexact H₄
  · iexact H₂

end Start

/-! ## Closed adequacy -/

section Closed

variable {I : Type} [Rank I] {C : Type} [RunSpec C]

/-- **A state fact registered at the start holds at every position of the run**, with the
instance: no premise on the ghost state. -/
theorem alwaysI_adequacy_closed {W : Type} [MeasureOrder W]
    {Rest : Nat → Obls W → IProp I (GRes (TraceSig I C W)) NoLabel} {N : Name → Prop}
    (hN : ∀ l : List Name, ∃ i, i ∉ l ∧ N i) {P : IProp I (GRes (TraceSig I C W)) NoLabel}
    {s : I} [HasRank P s] {φ : C → Prop} [StateFact P φ] {τf : Nat → C} (hrun : Run τf)
    (hstep : ⊢ physStep (sys Rest)) (hR : ⊢ upd iprop(Rest 0 Obls.empty ∗ P)) :
    ∀ n, φ (τf n) :=
  alwaysI_adequacy hN (traceStart_valid (τf 0)) hrun (traceStart_own (τf 0)) hstep hR

/-- **The system `countdown` discharges the obligation of a registered `until` formula**, with
the instance: `G₁` holds until `G₂` on every run, with no premise on the ghost state or the
steps. -/
theorem countdown_adequacy_closed {N : Name → Prop} (hN : ∀ l : List Name, ∃ i, i ∉ l ∧ N i)
    {k : Nat} {P Q : IProp I (GRes (TraceSig I C Nat)) NoLabel} {r r' : I} [HasRank P r]
    [HasRank Q r'] {G₁ G₂ : TrProp C} (hG₁ : ⊢ P ⊨ₜ G₁) (hG₂ : ⊢ Q ⊨ₜ G₂) (c : Nat)
    {τf : Nat → C} (hrun : Run τf) (hPQ : ⊢ upd iprop(P ∗ Q)) :
    TrProp.until G₁ G₂ ⟨0, τf⟩ :=
  countdown_adequacy hN (k := k) hG₁ hG₂ c (traceStart_valid (τf 0)) hrun
    (traceStart_own (τf 0)) hPQ

/-- **An `always` formula nested in the content of an `until` formula**, with the instance. -/
theorem countdown_nest_adequacy_closed {N₁ N₂ : Name → Prop}
    (hN₁ : ∀ l : List Name, ∃ i, i ∉ l ∧ N₁ i) (hN₂ : ∀ l : List Name, ∃ i, i ∉ l ∧ N₂ i)
    {k : Nat} {P R Q : IProp I (GRes (TraceSig I C Nat)) NoLabel} {s r r' : I} [HasRank P s]
    [HasRank R r] [HasRank Q r'] {G G₂ : TrProp C} (hG : ⊢ P ⊨ₜ G) (hG₂ : ⊢ Q ⊨ₜ G₂) (c : Nat)
    {τf : Nat → C} (hrun : Run τf) (hPRQ : ⊢ upd iprop(P ∗ R ∗ Q)) :
    TrProp.until (TrProp.always G) G₂ ⟨0, τf⟩ :=
  countdown_nest_adequacy (k := k) hN₁ hN₂ hG hG₂ c (traceStart_valid (τf 0)) hrun
    (traceStart_own (τf 0)) hPRQ

end Closed

end NoStepIndex

end
