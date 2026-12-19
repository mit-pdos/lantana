module

public import NoStepIndex.HeapLang.Laws
public import NoStepIndex.ProgramLogic.WeakestPre.TotalWeakestPre

/-! # HeapLang: the total weakest precondition

The laws of `twp` at HeapLang: the primitive laws, which are those of a pre-fixed point
(`HeapLang/Laws.lean`) at `twp`, and in a section of their own the laws at an array
(`HeapLang/Array.lean`): the allocation of `n` locations (`twp_allocN`) and the loads and stores
at an offset (`twp_load_offset`, `twp_store_offset`, …). -/

@[expose] public section

namespace NoStepIndex
open Iris BI
open Iris.ProgramLogic
open Iris.HeapLang (Loc Exp Val ECtxItem)
open scoped HeapLangNotation
open Ordinals (Ordinal)

variable {B : Type} [UCMRA B] {GF : Type 1 → Type 1} [∀ X, UCMRA (GF X)]
  {U : Type 1 → Type 1} [InvIn GF U] [HeapLangIn B]
variable {β : Bound Ordinal.{0}} {d : Label Ordinal.{0} B GF U → iProp B GF} {E : NSet Name}
  {Φ : Val → iProp B GF}

/-! ## Primitive laws for `twp` -/

section twp

variable {l : Loc} {v v' v₁ v₂ : Val} {e : Exp}

theorem twp_alloc :
    ⊢ (∀ l : Loc, l ↦ v -∗ Φ hl_val(#l)) -∗
      twp β d E hl(ref(v(&v))) Φ :=
  wpPre_fold_alloc (fun a => (twp_unfold a).2)

theorem twp_load {dq : DFrac} :
    ⊢ l ↦{dq} v -∗ (l ↦{dq} v -∗ Φ v) -∗
      twp β d E hl(!#l) Φ :=
  wpPre_fold_load (fun a => (twp_unfold a).2)

theorem twp_store :
    ⊢ l ↦ v -∗ (l ↦ v' -∗ Φ hl_val(#())) -∗
      twp β d E hl(#l ← v(&v')) Φ :=
  wpPre_fold_store (fun a => (twp_unfold a).2)

theorem twp_free :
    ⊢ l ↦ v -∗ (pointsTo l (DFrac.own 1) none -∗ Φ hl_val(#())) -∗
      twp β d E hl(free(#l)) Φ :=
  wpPre_fold_free (fun a => (twp_unfold a).2)

theorem twp_xchg :
    ⊢ l ↦ v -∗ (l ↦ v' -∗ Φ v) -∗
      twp β d E hl(xchg(#l, v(&v'))) Φ :=
  wpPre_fold_xchg (fun a => (twp_unfold a).2)

theorem twp_faa {i₁ i₂ : Int} :
    ⊢ l ↦ hl_val(#i₁) -∗ (l ↦ hl_val(#(i₁ + i₂)) -∗ Φ hl_val(#i₁)) -∗
      twp β d E hl(faa(#l, #i₂)) Φ :=
  wpPre_fold_faa (fun a => (twp_unfold a).2)

theorem twp_cmpXchg_fail {dq : DFrac} (hne : v ≠ v₁) (hsafe : v.compareSafe v₁) :
    ⊢ l ↦{dq} v -∗ (l ↦{dq} v -∗ Φ hl_val((&v, #false))) -∗
      twp β d E hl(cmpXchg(#l, v(&v₁), v(&v₂))) Φ :=
  wpPre_fold_cmpXchg_fail (fun a => (twp_unfold a).2) hne hsafe

theorem twp_cmpXchg_suc (heq : v = v₁) (hsafe : v.compareSafe v₁) :
    ⊢ l ↦ v -∗ (l ↦ v₂ -∗ Φ hl_val((&v, #true))) -∗
      twp β d E hl(cmpXchg(#l, v(&v₁), v(&v₂))) Φ :=
  wpPre_fold_cmpXchg_suc (fun a => (twp_unfold a).2) heq hsafe

theorem twp_fork :
    ⊢ twp β d NSet.univ e (fun _ => iprop(True)) -∗ Φ hl_val(#()) -∗ twp β d E hl(fork(&e)) Φ :=
  wpPre_fold_fork (fun a => (twp_unfold a).2)

end twp

/-! ## Arrays: the allocation of `n` locations, the loads and stores at an offset

The laws at an array (`HeapLang/Array.lean`) of the pre-fixed points (`HeapLang/Laws.lean`) at
`twp`: Iris-Lean's `twp_allocN`, `twp_load_offset`, … -/

section array

variable {l : Loc} {dq : DFrac} {vs : List Val} {v v' v₁ v₂ : Val} {off : Nat} {n : Int}

/-- The allocation of `n` locations holding `v`, for `n` positive, gives the array of `n` copies of
`v` (Iris-Lean's `twp_allocN`). -/
theorem twp_allocN (hn : 0 < n) :
    ⊢ (∀ l : Loc, l ↦∗ List.replicate n.toNat v -∗ Φ hl_val(#l)) -∗
      twp β d E hl(allocn(#n, v(&v))) Φ :=
  wpPre_fold_allocN (fun a => (twp_unfold a).2) hn

/-- The load at the offset `off` of an array, at any fraction (Iris-Lean's `twp_load_offset`). -/
theorem twp_load_offset (h : vs[off]? = some v) :
    ⊢ l ↦∗{dq} vs -∗ (l ↦∗{dq} vs -∗ Φ v) -∗ twp β d E hl(!#(l + off)) Φ :=
  wpPre_fold_load_offset (fun a => (twp_unfold a).2) h

/-- The store at the offset `off` of an array (Iris-Lean's `twp_store_offset`). -/
theorem twp_store_offset (h : vs[off]? = some v) :
    ⊢ l ↦∗ vs -∗ (l ↦∗ vs.set off v' -∗ Φ hl_val(#())) -∗
      twp β d E hl(#(l + off) ← v(&v')) Φ :=
  wpPre_fold_store_offset (fun a => (twp_unfold a).2) h

/-- The exchange at the offset `off` of an array (Iris-Lean's `twp_xchg_offset`). -/
theorem twp_xchg_offset (h : vs[off]? = some v) :
    ⊢ l ↦∗ vs -∗ (l ↦∗ vs.set off v' -∗ Φ v) -∗ twp β d E hl(xchg(#(l + off), v(&v'))) Φ :=
  wpPre_fold_xchg_offset (fun a => (twp_unfold a).2) h

/-- The fetch and add at the offset `off` of an array (Iris-Lean's `twp_faa_offset`). -/
theorem twp_faa_offset {i₁ i₂ : Int} (h : vs[off]? = some hl_val(#i₁)) :
    ⊢ l ↦∗ vs -∗ (l ↦∗ vs.set off hl_val(#(i₁ + i₂)) -∗ Φ hl_val(#i₁)) -∗
      twp β d E hl(faa(#(l + off), #i₂)) Φ :=
  wpPre_fold_faa_offset (fun a => (twp_unfold a).2) h

/-- The failing compare and exchange at the offset `off` of an array, at any fraction (Iris-Lean's
`twp_cmpXchg_fail_offset`). -/
theorem twp_cmpXchg_fail_offset (h : vs[off]? = some v) (hne : v ≠ v₁)
    (hsafe : v.compareSafe v₁) :
    ⊢ l ↦∗{dq} vs -∗ (l ↦∗{dq} vs -∗ Φ hl_val((&v, #false))) -∗
      twp β d E hl(cmpXchg(#(l + off), v(&v₁), v(&v₂))) Φ :=
  wpPre_fold_cmpXchg_fail_offset (fun a => (twp_unfold a).2) h hne hsafe

/-- The successful compare and exchange at the offset `off` of an array (Iris-Lean's
`twp_cmpXchg_true_offset`). -/
theorem twp_cmpXchg_suc_offset (h : vs[off]? = some v) (heq : v = v₁)
    (hsafe : v.compareSafe v₁) :
    ⊢ l ↦∗ vs -∗ (l ↦∗ vs.set off v₂ -∗ Φ hl_val((&v, #true))) -∗
      twp β d E hl(cmpXchg(#(l + off), v(&v₁), v(&v₂))) Φ :=
  wpPre_fold_cmpXchg_suc_offset (fun a => (twp_unfold a).2) h heq hsafe

/-! The laws at a vector `ws : Vector Val sz` and an index `off : Fin sz`, which are those at the
list of the vector (Iris-Lean's `…_vec`). -/

variable {sz : Nat} {ws : Vector Val sz} {off : Fin sz}

/-- `twp_allocN` at the list of a vector (Iris-Lean's `twp_allocN_vec`). -/
theorem twp_allocN_vec (hn : 0 < n) :
    ⊢ (∀ l : Loc, l ↦∗ (Vector.replicate n.toNat v).toList -∗ Φ hl_val(#l)) -∗
      twp β d E hl(allocn(#n, v(&v))) Φ :=
  Vector.toList_replicate ▸ twp_allocN hn

/-- `twp_load_offset` at a vector and an index (Iris-Lean's `twp_load_offset_vec`). -/
theorem twp_load_offset_vec :
    ⊢ l ↦∗{dq} ws.toList -∗ (l ↦∗{dq} ws.toList -∗ Φ ws[off]) -∗
      twp β d E hl(!#(l + off.val)) Φ :=
  twp_load_offset (by simp)

/-- `twp_store_offset` at a vector and an index (Iris-Lean's `twp_store_offset_vec`). -/
theorem twp_store_offset_vec :
    ⊢ l ↦∗ ws.toList -∗ (l ↦∗ (ws.set off v').toList -∗ Φ hl_val(#())) -∗
      twp β d E hl(#(l + off.val) ← v(&v')) Φ := by
  rw [Vector.toList_set]
  exact twp_store_offset (v := ws[off]) (by simp)

/-- `twp_xchg_offset` at a vector and an index (Iris-Lean's `twp_xchg_offset_vec`). -/
theorem twp_xchg_offset_vec :
    ⊢ l ↦∗ ws.toList -∗ (l ↦∗ (ws.set off v').toList -∗ Φ ws[off]) -∗
      twp β d E hl(xchg(#(l + off.val), v(&v'))) Φ := by
  rw [Vector.toList_set]
  exact twp_xchg_offset (by simp)

/-- `twp_faa_offset` at a vector and an index (Iris-Lean's `twp_faa_offset_vec`). -/
theorem twp_faa_offset_vec {i₁ i₂ : Int} (h : ws[off] = hl_val(#i₁)) :
    ⊢ l ↦∗ ws.toList -∗ (l ↦∗ (ws.set off hl_val(#(i₁ + i₂))).toList -∗ Φ hl_val(#i₁)) -∗
      twp β d E hl(faa(#(l + off.val), #i₂)) Φ := by
  rw [Vector.toList_set]
  exact twp_faa_offset (by simpa using h)

/-- `twp_cmpXchg_fail_offset` at a vector and an index (Iris-Lean's
`twp_cmpXchg_fail_offset_vec`). -/
theorem twp_cmpXchg_fail_offset_vec (hne : ws[off] ≠ v₁) (hsafe : ws[off].compareSafe v₁) :
    ⊢ l ↦∗{dq} ws.toList -∗ (l ↦∗{dq} ws.toList -∗ Φ hl_val((&ws[off], #false))) -∗
      twp β d E hl(cmpXchg(#(l + off.val), v(&v₁), v(&v₂))) Φ :=
  twp_cmpXchg_fail_offset (by simp) hne hsafe

/-- `twp_cmpXchg_suc_offset` at a vector and an index (Iris-Lean's
`twp_cmpXchg_true_offset_vec`). -/
theorem twp_cmpXchg_suc_offset_vec (heq : ws[off] = v₁) (hsafe : ws[off].compareSafe v₁) :
    ⊢ l ↦∗ ws.toList -∗ (l ↦∗ (ws.set off v₂).toList -∗ Φ hl_val((&ws[off], #true))) -∗
      twp β d E hl(cmpXchg(#(l + off.val), v(&v₁), v(&v₂))) Φ := by
  rw [Vector.toList_set]
  exact twp_cmpXchg_suc_offset (by simp) heq hsafe

end array

end NoStepIndex

end
