import NoStepIndex.Model.Inv.FUpd

/-! # Invariants without a later

An invariant is a registered name together with its label: `tag k c` at a raw name `k`, or
`inv N c` (some name of the namespace `N` carries the label `c`). Its meaning is given by the
decoder `d` of the world satisfaction it is opened against: opening yields the body `d c`
itself, with no later (`docs/two-foundations.md` §2).

* `inv_acc_raw`: the accessor of a raw name.
* `inv_alloc_dep`: allocate a fresh name of a namespace with a label that may mention the name,
  from a body established after the name and its tag are known; `inv_alloc_self`: at a fixed
  label, from a body that may use its own handle; `inv_alloc`: from the body alone.
* `inv_acc`: the accessor of an invariant in a namespace.

The closing examples show the proof-mode use: open with `imod`, use the body, close. -/

namespace NoStepIndex
open Iris BI Iris.ProofMode Registry

variable {PROP : Type _} [BI PROP] [BIAffine PROP] [BIUpdate PROP] {Nm K : Type _}
  [Registry PROP Nm K]

variable {S : NSet Nm} {d : K → PROP}

/-- The accessor of a raw name `k` of the domain, enabled in the mask `E`: open it to obtain the
body `d c` and a way to close it. -/
theorem inv_acc_raw {E : NSet Nm} {k : Nm} {c : K} (hkS : S k) (hkE : E k) :
    tag (PROP := PROP) k c ⊢ fupd S d E (NSet.diff E (NSet.single k))
      iprop(d c ∗ (d c -∗ fupd S d (NSet.diff E (NSet.single k)) E emp)) := by
  have hsplit := ownE_diff_sep (PROP := PROP) (NSet.single_subset hkE)
  unfold fupd
  iintro #Htag ⟨Hw, HE⟩
  icases hsplit.1 $$ HE with ⟨HE, Hk⟩
  icases ownI_open hkS $$ [Hw Hk] with ⟨Hw, Hd, HD⟩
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
  icases ownI_close hkS $$ [Hw Hd HD] with ⟨Hw, Hk⟩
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
instance inv_persistent (N : NSet Nm) (c : K) : Persistent (inv (PROP := PROP) N c) := by
  unfold inv; infer_instance

/-- **Allocation at a label that depends on the name**: a fresh name `k` of the namespace `N` is
registered with the label `c k`, which may mention `k` itself; the body `d (c k)` is established
after the name and its tag are known (`ownI_alloc_dep`). So the body may store an update at the
mask `E ∖ {k}`, which opens every invariant but its own. The freshness hypothesis asks for a name
of the domain in `N` that admits its label, outside any finite list. -/
theorem inv_alloc_dep {E N : NSet Nm} (c : Nm → K)
    (hfresh : ∀ l : List Nm, ∃ k, k ∉ l ∧ S k ∧ N k ∧ admits (PROP := PROP) k (c k)) :
    (∀ k, ⌜N k⌝ -∗ tag k (c k) -∗ d (c k)) ⊢ fupd S d E E iprop(∃ k, ⌜N k⌝ ∗ tag k (c k)) := by
  unfold fupd
  iintro Hd ⟨Hw, HE⟩
  imod ownI_alloc_dep c N hfresh $$ [Hw Hd] with ⟨%k, %hk, Hw, #Htag⟩
  · isplitl [Hw]
    · iexact Hw
    · iexact Hd
  imodintro
  isplitl [Hw]
  · iexact Hw
  isplitl [HE]
  · iexact HE
  · iexists k
    isplitr
    · ipureintro; exact hk
    · iexact Htag

/-- **Allocation from the handle**: allocate the invariant `c` in the namespace `N` from a body
that may use the handle itself (`inv_alloc_dep` at a constant label). -/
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

/-- Allocate the invariant `c` in the namespace `N` from its body `d c` (`inv_alloc_self`, the
logic being affine). -/
theorem inv_alloc {E N : NSet Nm} {c : K}
    (hfresh : ∀ l : List Nm, ∃ k, k ∉ l ∧ S k ∧ N k ∧ admits (PROP := PROP) k c) :
    d c ⊢ fupd S d E E (inv N c) :=
  (wand_intro sep_elim_left).trans (inv_alloc_self hfresh)

/-- The accessor of an invariant in the namespace `N`, contained in the domain and enabled in the
mask `E`: open it to obtain the body `d c` and a way to close it. -/
theorem inv_acc {E N : NSet Nm} {c : K} (hNS : NSet.Subset N S) (hNE : NSet.Subset N E) :
    inv N c ⊢
      fupd S d E (NSet.diff E N) iprop(d c ∗ (d c -∗ fupd S d (NSet.diff E N) E emp)) := by
  unfold inv
  iintro ⟨%k, %hk, #Htag⟩
  have hsub : NSet.Subset (NSet.diff E N) (NSet.diff E (NSet.single k)) :=
    fun k' h => ⟨h.1, fun hk' => h.2 (hk' ▸ hk)⟩
  imod inv_acc_raw (d := d) (hNS k hk) (hNE k hk) $$ Htag with ⟨Hd, Hclose⟩
  imod fupd_mask_subset (S := S) (d := d) hsub with Hrestore
  imodintro
  isplitl [Hd]
  · iexact Hd
  iintro Hd
  imod Hrestore
  iapply Hclose
  iexact Hd

/-! ## Examples: opening, using and closing an invariant in the proof mode -/

section examples

variable {E N : NSet Nm} {c : K}

/-- Open an invariant, run a basic update on its body that also produces `Q`, close it. -/
example {Q : PROP} (hNS : NSet.Subset N S) (hNE : NSet.Subset N E) :
    inv N c ∗ (d c ==∗ d c ∗ Q) ⊢ fupd S d E E Q := by
  iintro ⟨#Hinv, Hstep⟩
  imod inv_acc hNS hNE $$ Hinv with ⟨Hd, Hclose⟩
  imod Hstep $$ Hd with ⟨Hd, HQ⟩
  imod Hclose $$ Hd
  imodintro
  iexact HQ

/-- Nested invariants: the body of the outer invariant `c` holds the handle of the inner one
`c'`, in a disjoint namespace. Open the outer, copy the handle out, open the inner while the
outer is still open (at the mask `E ∖ N`), use both bodies, close the inner, then the outer. -/
example {N' : NSet Nm} {c' : K} {Q : PROP} (hNS : NSet.Subset N S) (hNE : NSet.Subset N E)
    (hN'S : NSet.Subset N' S) (hN'E : NSet.Subset N' E) (hNN' : NSet.Disjoint N N')
    (hbody : d c ⊢ inv N' c' ∗ d c) :
    inv N c ∗ (d c ∗ d c' -∗ d c ∗ d c' ∗ Q) ⊢ fupd S d E E Q := by
  have hN'E' : NSet.Subset N' (NSet.diff E N) := fun k h => ⟨hN'E k h, fun h' => hNN' k h' h⟩
  iintro ⟨#Hinv, Huse⟩
  imod inv_acc hNS hNE $$ Hinv with ⟨Hd, Hclose⟩
  icases hbody $$ Hd with ⟨#Hinv', Hd⟩
  imod inv_acc hN'S hN'E' $$ Hinv' with ⟨Hd', Hclose'⟩
  icases Huse $$ [Hd Hd'] with ⟨Hd, Hd', HQ⟩
  · isplitl [Hd]
    · iexact Hd
    · iexact Hd'
  imod Hclose' $$ Hd'
  imod Hclose $$ Hd
  imodintro
  iexact HQ

end examples

end NoStepIndex
