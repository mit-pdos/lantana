module

public import NoStepIndex.Model.Inv.FUpd

/-! # Invariants without a later

An invariant is a registered name with its label: `tag k c` at a raw name `k`, or `inv N c`, some
name of the namespace `N` with the label `c`. Its meaning is the decoder `d` of the world
satisfaction that it is opened against, and opening yields the body `d c` itself, with no later
(`docs/two-foundations.md` §2). `Examples/Model/Inv/Opening.lean` shows the use in the proof
mode. -/

@[expose] public section

namespace NoStepIndex
open Iris BI Iris.ProofMode Registry

variable {PROP : Type _} [BI PROP] [BIAffine PROP] [BIUpdate PROP] {Nm K : Type _}
  [Registry PROP Nm K]

variable {S : NSet Nm} {d : K → PROP}

theorem tag_acc {E : NSet Nm} {k : Nm} {c : K} (hkS : S k) (hkE : E k) :
    tag (PROP := PROP) k c ⊢ fupd S d E (NSet.diff E (NSet.single k))
      iprop(d c ∗ (d c -∗ fupd S d (NSet.diff E (NSet.single k)) E emp)) := by
  have hsplit := ownE_diff_sep (PROP := PROP) (NSet.single_subset hkE)
  unfold fupd
  iintro #Htag ⟨Hw, HE⟩
  icases hsplit.1 $$ HE with ⟨HE, Hk⟩
  icases tag_open hkS $$ [Hw Hk] with ⟨Hw, Hd, HD⟩
  · isplitl [Hw]
    · iexact Hw
    isplitr
    · iexact Htag
    · iexact Hk
  imodintro
  isplitl [Hw]
  · iexact Hw
  isplitl [HE]
  · iexact HE
  isplitl [Hd]
  · iexact Hd
  iintro Hd ⟨Hw, HE⟩
  icases tag_close hkS $$ [Hw Hd HD] with ⟨Hw, Hk⟩
  · isplitl [Hw]
    · iexact Hw
    isplitr
    · iexact Htag
    isplitl [Hd]
    · iexact Hd
    · iexact HD
  imodintro
  isplitl [Hw]
  · iexact Hw
  isplitl [HE Hk]
  · iapply hsplit.2
    isplitl [HE]
    · iexact HE
    · iexact Hk
  · itrivial

/-- The invariant `c` in the namespace `N`: some name of `N` is registered with the label `c`.
Its body is `d c` for the decoder `d` of the world satisfaction it is opened against. -/
def inv (N : NSet Nm) (c : K) : PROP :=
  iprop(∃ k, ⌜N k⌝ ∗ tag k c)

omit [BIAffine PROP] in
theorem inv_eq (N : NSet Nm) (c : K) : inv (PROP := PROP) N c = iprop(∃ k, ⌜N k⌝ ∗ tag k c) :=
  rfl

omit [BIAffine PROP] in
instance inv_persistent (N : NSet Nm) (c : K) : Persistent (inv (PROP := PROP) N c) := by
  unfold inv; infer_instance

/-- Allocation at a label `c k` that may mention the fresh name `k`: the body is established after
the name and its tag are known, so it may store an update at the mask `E ∖ {k}`, which opens
every invariant but its own. -/
theorem inv_alloc_dep {E N : NSet Nm} (c : Nm → K)
    (hfresh : ∀ l : List Nm, ∃ k, k ∉ l ∧ S k ∧ N k ∧ admits (PROP := PROP) k (c k)) :
    (∀ k, ⌜N k⌝ -∗ tag k (c k) -∗ d (c k)) ⊢ fupd S d E E iprop(∃ k, ⌜N k⌝ ∗ tag k (c k)) := by
  unfold fupd
  iintro Hd ⟨Hw, HE⟩
  imod tag_alloc_dep c N hfresh $$ [$Hw $Hd] with ⟨%k, %hk, Hw, #Htag⟩
  imodintro
  isplitl [Hw]
  · iexact Hw
  isplitl [HE]
  · iexact HE
  · iexists k
    isplitr
    · ipureintro; exact hk
    · iexact Htag

theorem inv_alloc_self {E N : NSet Nm} {c : K}
    (hfresh : ∀ l : List Nm, ∃ k, k ∉ l ∧ S k ∧ N k ∧ admits (PROP := PROP) k c) :
    (inv N c -∗ d c) ⊢ fupd S d E E (inv N c) := by
  refine Entails.trans ?_ (inv_alloc_dep (fun _ => c) hfresh)
  unfold inv
  iintro Hd %k %hk #Htag
  iapply Hd
  iexists k
  isplitr
  · ipureintro; exact hk
  · iexact Htag

theorem inv_alloc {E N : NSet Nm} {c : K}
    (hfresh : ∀ l : List Nm, ∃ k, k ∉ l ∧ S k ∧ N k ∧ admits (PROP := PROP) k c) :
    d c ⊢ fupd S d E E (inv N c) :=
  (wand_intro sep_elim_left).trans (inv_alloc_self hfresh)

theorem inv_acc {E N : NSet Nm} {c : K} (hNS : NSet.Subset N S) (hNE : NSet.Subset N E) :
    inv N c ⊢
      fupd S d E (NSet.diff E N) iprop(d c ∗ (d c -∗ fupd S d (NSet.diff E N) E emp)) := by
  unfold inv
  iintro ⟨%k, %hk, #Htag⟩
  have hsub : NSet.Subset (NSet.diff E N) (NSet.diff E (NSet.single k)) :=
    fun k' h => ⟨h.1, fun hk' => h.2 (hk' ▸ hk)⟩
  imod tag_acc (d := d) (hNS k hk) (hNE k hk) $$ Htag with ⟨Hd, Hclose⟩
  imod fupd_mask_subset (S := S) (d := d) hsub with Hrestore
  imodintro
  isplitl [Hd]
  · iexact Hd
  iintro Hd
  imod Hrestore
  iapply Hclose
  iexact Hd

/-- Allocation of an open invariant in the namespace `N`, at a label `c k` that may mention the
fresh name `k`: the tag is given at once, at the mask `E ∖ N`, and the body only when it is
closed. -/
theorem inv_alloc_open_dep {E N : NSet Nm} (c : Nm → K)
    (hfresh : ∀ l : List Nm, ∃ k, k ∉ l ∧ S k ∧ N k ∧ admits (PROP := PROP) k (c k))
    (hNE : NSet.Subset N E) :
    ⊢ fupd S d E (NSet.diff E N)
      iprop(∃ k, ⌜N k⌝ ∗ tag k (c k) ∗ (d (c k) -∗ fupd S d (NSet.diff E N) E emp)) := by
  have hfresh' : ∀ l : List Nm, ∃ k, k ∉ l ∧ S k ∧ (S k ∧ N k) ∧ admits (PROP := PROP) k (c k) :=
    fun l => let ⟨k, hkl, hkS, hkN, ha⟩ := hfresh l; ⟨k, hkl, hkS, ⟨hkS, hkN⟩, ha⟩
  have hE := ownE_diff_sep (PROP := PROP) hNE
  unfold fupd
  iintro ⟨Hw, HE⟩
  imod tag_alloc_open c (fun k => S k ∧ N k) hfresh' $$ Hw with ⟨%k, %hk, Hw, #Htag, HD⟩
  obtain ⟨hkS, hkN⟩ := hk
  have hN := ownE_diff_sep (PROP := PROP) (NSet.single_subset hkN)
  icases hE.1 $$ HE with ⟨HE, HN⟩
  icases hN.1 $$ HN with ⟨HN, Hk⟩
  ispecialize Hw $$ Hk
  imodintro
  isplitl [Hw]
  · iexact Hw
  isplitl [HE]
  · iexact HE
  iexists k
  isplitr
  · ipureintro; exact hkN
  isplitr [HN HD]
  · iexact Htag
  iintro Hd ⟨Hw, HE⟩
  icases tag_close hkS $$ [Hw Hd HD] with ⟨Hw, Hk⟩
  · isplitl [Hw]
    · iexact Hw
    isplitr
    · iexact Htag
    isplitl [Hd]
    · iexact Hd
    · iexact HD
  imodintro
  isplitl [Hw]
  · iexact Hw
  isplitl [HE HN Hk]
  · iapply hE.2
    isplitl [HE]
    · iexact HE
    iapply hN.2
    isplitl [HN]
    · iexact HN
    · iexact Hk
  · itrivial

/-- Allocation of an open invariant in the namespace `N`: the handle is given at once, at the mask
`E ∖ N`, and the body `d c` only when it is closed. -/
theorem inv_alloc_open {E N : NSet Nm} {c : K}
    (hfresh : ∀ l : List Nm, ∃ k, k ∉ l ∧ S k ∧ N k ∧ admits (PROP := PROP) k c)
    (hNE : NSet.Subset N E) :
    ⊢ fupd S d E (NSet.diff E N) iprop(inv N c ∗ (d c -∗ fupd S d (NSet.diff E N) E emp)) :=
  (inv_alloc_open_dep (fun _ => c) hfresh hNE).trans <| fupd_mono <| exists_elim fun k =>
    sep_assoc.2.trans (sep_mono_left (exists_intro (Ψ := fun k => iprop(⌜N k⌝ ∗ tag k c)) k))

end NoStepIndex

end
