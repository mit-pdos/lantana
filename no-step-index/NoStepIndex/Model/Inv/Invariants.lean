module

public import NoStepIndex.Model.Inv.FUpd

/-! # Invariants without a later

An invariant is a registered cell with its label: `tag k c` at a raw cell `k`, or `inv N c`, some
cell whose name is in the namespace `N` with the label `c`. Its meaning is the decoder `d` of the
world satisfaction that it is opened against, and opening yields the body `d c` itself, with no
later (`docs/two-foundations.md` §2). Opening takes the enabled tokens of the namespace, so the
mask after it is `E \ N`; the one condition on the domain is that the cells that can hold the
label are cells of the domain. The rules are proved once, for every registry and decoder; the
tower gives them the form a client writes, the invariant at a label of a rank
(`Model/InvTower/Invariants.lean`). `Examples/Model/Inv/Opening.lean` shows the use in the proof
mode. -/

@[expose] public section

namespace NoStepIndex
open Iris BI Iris.ProofMode Registry Iris.Std.LawfulSet

variable {PROP : Type _} [BI PROP] [BIAffine PROP] [BIUpdate PROP] {Ce Nm K : Type _}
  [Registry PROP Ce Nm K]

variable {S : NSet Ce} {d : K → PROP}

/-- Opening the cell `k` of the domain takes the enabled token of its name. -/
theorem tag_acc {E : NSet Nm} {k : Ce} {c : K} (hkS : k ∈ S) (hkE : name (PROP := PROP) k ∈ E) :
    tag (PROP := PROP) k c ⊢
      fupd S d E (E \ {name (PROP := PROP) k})
        iprop(d c ∗ (d c -∗ fupd S d (E \ {name (PROP := PROP) k}) E emp)) := by
  have hsplit := ownE_diff_sep (PROP := PROP) (NSet.singleton_subset hkE)
  rw [fupd_eq, fupd_eq]
  iintro #Htag ⟨Hw, HE⟩
  icases hsplit.1 $$ HE with ⟨HE, Hk⟩
  icases tag_open hkS $$ [$Hw $Htag $Hk] with ⟨Hw, Hd, HD⟩
  imodintro
  iframe
  iintro Hd ⟨Hw, HE⟩
  icases tag_close hkS $$ [$Hw $Htag $Hd $HD] with ⟨Hw, Hk⟩
  ihave HE := hsplit.2 $$ [$HE $Hk]
  imodintro
  iframe

/-- The invariant `c` in the namespace `N`: some cell whose name is in `N` is registered with the
label `c`. Its body is `d c` for the decoder `d` of the world satisfaction it is opened against. -/
def inv (N : NSet Nm) (c : K) : PROP :=
  iprop(∃ k, ⌜name (PROP := PROP) k ∈ N⌝ ∗ tag k c)

omit [BIAffine PROP] in
theorem inv_eq (N : NSet Nm) (c : K) :
    inv (PROP := PROP) N c = iprop(∃ k, ⌜name (PROP := PROP) k ∈ N⌝ ∗ tag k c) :=
  rfl

omit [BIAffine PROP] in
instance inv_persistent (N : NSet Nm) (c : K) : Persistent (inv (PROP := PROP) N c) := by
  unfold inv; infer_instance

/-- Allocation at a label `c k` that may mention the fresh cell `k`: the body is established after
the cell and its tag are known, so it may store an update at the mask `E ∖ {name k}`, which opens
every invariant whose name is not that of `k`. -/
theorem inv_alloc_dep {E N : NSet Nm} (c : Ce → K)
    (hfresh : PredInfinite fun k =>
      k ∈ S ∧ name (PROP := PROP) k ∈ N ∧ admits (PROP := PROP) k (c k)) :
    (∀ k, ⌜name (PROP := PROP) k ∈ N⌝ -∗ tag k (c k) -∗ d (c k)) ⊢
      fupd S d E E iprop(∃ k, ⌜name (PROP := PROP) k ∈ N⌝ ∗ tag k (c k)) := by
  rw [fupd_eq]
  iintro Hd ⟨Hw, HE⟩
  imod tag_alloc_dep c (fun k => name (PROP := PROP) k ∈ N) hfresh $$ [$Hw $Hd]
    with ⟨%k, %hk, Hw, #Htag⟩
  imodintro
  iframe
  iexists k
  iframe %hk Htag

theorem inv_alloc_self {E N : NSet Nm} {c : K}
    (hfresh : PredInfinite fun k => k ∈ S ∧ name (PROP := PROP) k ∈ N ∧ admits (PROP := PROP) k c) :
    (inv N c -∗ d c) ⊢ fupd S d E E (inv N c) := by
  refine Entails.trans ?_ (inv_alloc_dep (fun _ => c) hfresh)
  unfold inv
  iintro Hd %k %hk #Htag
  iapply Hd
  iexists k
  iframe %hk Htag

theorem inv_alloc {E N : NSet Nm} {c : K}
    (hfresh : PredInfinite fun k => k ∈ S ∧ name (PROP := PROP) k ∈ N ∧ admits (PROP := PROP) k c) :
    d c ⊢ fupd S d E E (inv N c) :=
  (wand_intro sep_elim_left).trans (inv_alloc_self hfresh)

/-- Opening an invariant whose label can be held only by cells of the domain (`hS`), from a mask
that contains its namespace. -/
theorem inv_acc {E N : NSet Nm} {c : K} (hS : ∀ k, admits (PROP := PROP) k c → k ∈ S)
    (hNE : N ⊆ E) :
    inv N c ⊢ fupd S d E (E \ N) iprop(d c ∗ (d c -∗ fupd S d (E \ N) E emp)) := by
  unfold inv
  iintro ⟨%k, %hk, #Htag⟩
  ihave %ha := tag_admits $$ Htag
  imod tag_acc (d := d) (E := E) (hS k ha) (hNE _ hk) $$ Htag with ⟨Hd, Hclose⟩
  imod fupd_mask_subset (S := S) (d := d) (E₁ := E \ {name (PROP := PROP) k})
    (diff_subset_diff_right (NSet.singleton_subset hk)) with Hrestore
  imodintro
  iframe Hd
  iintro Hd
  imod Hrestore
  iapply Hclose
  iexact Hd

/-- Allocation of an open invariant in the namespace `N`, at a label `c k` that may mention the
fresh cell `k`: the tag is given at once, at the mask `E ∖ N`, and the body only when it is
closed. -/
theorem inv_alloc_open_dep {E N : NSet Nm} (c : Ce → K)
    (hfresh : PredInfinite fun k =>
      k ∈ S ∧ name (PROP := PROP) k ∈ N ∧ admits (PROP := PROP) k (c k))
    (hNE : N ⊆ E) :
    ⊢ fupd S d E (E \ N) iprop(∃ k, ⌜name (PROP := PROP) k ∈ N⌝ ∗ tag k (c k) ∗
      (d (c k) -∗ fupd S d (E \ N) E emp)) := by
  have hfresh' : PredInfinite fun k =>
      k ∈ S ∧ (k ∈ S ∧ name (PROP := PROP) k ∈ N) ∧ admits (PROP := PROP) k (c k) :=
    fun l => let ⟨k, ⟨hkS, hkN, ha⟩, hkl⟩ := hfresh l; ⟨k, ⟨hkS, ⟨hkS, hkN⟩, ha⟩, hkl⟩
  have hE := ownE_diff_sep (PROP := PROP) hNE
  rw [fupd_eq, fupd_eq]
  iintro ⟨Hw, HE⟩
  imod tag_alloc_open c (fun k => k ∈ S ∧ name (PROP := PROP) k ∈ N) hfresh' $$ Hw
    with ⟨%k, ⟨%hkS, %hkN⟩, Hw, #Htag, HD⟩
  have hN := ownE_diff_sep (PROP := PROP) (NSet.singleton_subset hkN)
  icases hE.1 $$ HE with ⟨HE, HN⟩
  icases hN.1 $$ HN with ⟨HN, Hk⟩
  ispecialize Hw $$ Hk
  imodintro
  iframe
  iexists k
  iframe %hkN Htag
  iintro Hd ⟨Hw, HE⟩
  icases tag_close hkS $$ [$Hw $Htag $Hd $HD] with ⟨Hw, Hk⟩
  ihave HN := hN.2 $$ [$HN $Hk]
  ihave HE := hE.2 $$ [$HE $HN]
  imodintro
  iframe

/-- Allocation of an open invariant in the namespace `N`: the handle is given at once, at the mask
`E ∖ N`, and the body `d c` only when it is closed. -/
theorem inv_alloc_open {E N : NSet Nm} {c : K}
    (hfresh : PredInfinite fun k => k ∈ S ∧ name (PROP := PROP) k ∈ N ∧ admits (PROP := PROP) k c)
    (hNE : N ⊆ E) :
    ⊢ fupd S d E (E \ N) iprop(inv N c ∗ (d c -∗ fupd S d (E \ N) E emp)) :=
  (inv_alloc_open_dep (fun _ => c) hfresh hNE).trans <| fupd_mono <| exists_elim fun k =>
    sep_assoc.2.trans (sep_mono_left
      (exists_intro (Ψ := fun k => iprop(⌜name (PROP := PROP) k ∈ N⌝ ∗ tag k c)) k))

end NoStepIndex

end
