import NoStepIndex.Tower.Block

/-! # Label signatures and open blocks: decoders à la carte

The application labels of the tower form one functor `U : Type u → Type u`, and the decoder
`dec D` reads them by one interpretation `D` (`NoStepIndex/Tower/Decoder.lean`), which a recursive
block defines at each rank (`NoStepIndex/Tower/Block.lean`). Both are global: a library that fixes
its own `U` and `D` cannot be used next to another one. This file makes a library parametric in
the ambient `U` and `D`, in the style of "data types à la carte" (Swierstra, JFP 2008), so that
the labels and the blocks of several libraries combine by a sum.

* **Signatures.** A *label signature* is a functor `V : Type u → Type u`; at rank `r` its labels
  carry data of type `Carrier B U r` (the raw predicates of rank `r` of the *ambient* signature
  `U`). Signatures combine by a sum, `LabelSum V W X = V X ⊕ W X`, with the empty signature
  `LabelEmpty` as its unit.
* **Containment.** `LabelIn V U` says that the signature `V` is contained in the ambient signature
  `U`: an injection `V X → U X`, uniform in the data type `X`. Instance search finds it in any
  tree of sums: every signature is contained in itself (`LabelIn.refl`), and a signature contained
  in one summand is contained in the sum (`LabelIn.left`, `LabelIn.right`); the empty signature is
  contained everywhere (`LabelIn.ofEmpty`). So `LabelIn V₂ (LabelSum V₁ (LabelSum V₂ V₃))` is found,
  and so is containment in a left-nested sum. (The usual arrangement of "à la carte" recurses on
  the right only; here both summands are searched, by backtracking. A signature that occurs twice
  in a sum is found at one of its occurrences.)
* **Open blocks.** A `SubBlock I B U V` is a block for the labels of `V`, *open* in the ambient
  signature `U`: at each rank `r` its operator defines the meaning of the labels of `V` of rank
  `r` from a candidate interpretation of *all* the labels of `U` of rank `r`, monotonically and
  preserving fitting at `Rank.succ r`, as a `Block` does. So a library reads the labels of the
  other libraries (for instance, under an existential over all the labels of rank `r`) without
  knowing them.
* **Sums.** Open blocks for `V` and for `W` combine into an open block for `LabelSum V W`
  (`SubBlock.sum`), which reads each summand by its own block; the empty open block
  (`SubBlock.empty`) is the unit. An open block for all the labels, `SubBlock I B U U`, is a block
  (`SubBlock.toBlock`), with its least and greatest solutions `blockLfp`, `blockGfp`, both
  `Stratified`.
* **Solutions.** `F.Solves D` (for `F : SubBlock I B U V` with `[LabelIn V U]`) says that the
  interpretation `D` of the ambient labels unfolds by `F` at the labels of `V`:
  `D r (inj v) ⊣⊢ F.op r (D r) v`. A library states its laws once, against any `U`, `D` with
  `[LabelIn V U] [F.Solves D]`.
* **Assembling a decoder.** A program picks the sum of the signatures of the libraries it uses,
  the sum `H` of their open blocks, and a solution `D` of `H.toBlock` (`blockLfp` or `blockGfp`, or
  any `D` with `[H.Ambient D]`). Instance search then finds `F.Solves D` for every library `F` of
  the sum (`SubBlock.solves_of_ambient`): from `H.Ambient D` it reads the ambient block `H` (an
  output of the search), and it walks down the sum `H` along the path of the containment found for
  `LabelIn V U` (`SubBlock.Restricts`, instances `restricts_refl`, `restricts_left`,
  `restricts_right`). The decomposition is also stated directly: a solution of a sum solves both
  summands, along the composite injections, and conversely (`SubBlock.solves_sum_iff`).

What it buys: a library (saved propositions, `NoStepIndex/Tower/Saved.lean`; a recursive block of
its own, `NoStepIndex/Examples/LabelSum.lean`) is written once against `[LabelIn V U] [F.Solves D]`,
and any number of libraries are used at one decoder, built by a sum, with their laws available by
instance search. Nothing new is needed of the world or of the registry: the sum is a sum of
functors, and its block is a block. -/

noncomputable section

namespace NoStepIndex
open Iris Iris.BI

universe u

/-! ## Signatures and containment -/

/-- The sum of two label signatures: a label of `LabelSum V W` is a label of `V` or a label of
`W`, carrying data of the same type. -/
def LabelSum (V W : Type u → Type u) : Type u → Type u := fun X => V X ⊕ W X

/-- The empty label signature: no labels. -/
def LabelEmpty : Type u → Type u := fun _ => PEmpty.{u + 1}

/-- The signature `V` is contained in the ambient signature `U`: an injection of the labels of `V`
into the labels of `U`, uniform in the type of the data the labels carry. -/
class LabelIn (V U : Type u → Type u) where
  /-- The injection of the labels of `V` into the labels of `U`. -/
  inj : {X : Type u} → V X → U X
  /-- The injection is injective. -/
  inj_injective : ∀ {X : Type u}, Function.Injective (@inj X)

namespace LabelIn

variable {V W W' U : Type u → Type u}

/-- Every signature is contained in itself. -/
instance refl (V : Type u → Type u) : LabelIn V V where
  inj v := v
  inj_injective h := h

/-- A signature contained in the left summand is contained in the sum. -/
instance left [h : LabelIn V W] : LabelIn V (LabelSum W W') where
  inj v := Sum.inl (h.inj v)
  inj_injective e := h.inj_injective (Sum.inl.inj e)

/-- A signature contained in the right summand is contained in the sum. -/
instance right [h : LabelIn V W'] : LabelIn V (LabelSum W W') where
  inj v := Sum.inr (h.inj v)
  inj_injective e := h.inj_injective (Sum.inr.inj e)

/-- The empty signature is contained in every signature. -/
instance (priority := low) ofEmpty (U : Type u → Type u) : LabelIn LabelEmpty U where
  inj v := PEmpty.elim v
  inj_injective {_} v := PEmpty.elim v

/-- Containment is transitive. (Not an instance: instance search finds containment by the shape
of the ambient sum.) -/
@[instance_reducible] def trans (h₁ : LabelIn V W) (h₂ : LabelIn W U) : LabelIn V U where
  inj v := h₂.inj (h₁.inj v)
  inj_injective e := h₁.inj_injective (h₂.inj_injective e)

/-- The injection of the left summand into a sum. -/
abbrev inl (V W : Type u → Type u) : LabelIn V (LabelSum V W) := @left V V W (refl V)

/-- The injection of the right summand into a sum. -/
abbrev inr (V W : Type u → Type u) : LabelIn W (LabelSum V W) := @right W V W (refl W)

end LabelIn

/-! ## Open blocks -/

section
variable {I : Type u} [Rank I] {B : Type u} [UCMRA B] {U V W W' : Type u → Type u}

variable (I B U) in
/-- A block for the labels of the signature `V`, open in the ambient signature `U`: for each rank
`r`, an operator that defines the meaning of the labels of `V` of rank `r` from a candidate
interpretation of all the labels of `U` of rank `r`, monotone and preserving fitting at
`Rank.succ r`. -/
structure SubBlock (V : Type u → Type u) where
  /-- The operator of rank `r`. -/
  op : (r : I) → (U (Carrier B U r) → IProp I B U) → V (Carrier B U r) → IProp I B U
  /-- The monotonicity certificate: each operator is monotone in the candidate, pointwise. -/
  mono : ∀ r ⦃X Y : U (Carrier B U r) → IProp I B U⦄, (∀ u, X u ⊢ Y u) →
    ∀ v, op r X v ⊢ op r Y v
  /-- The level certificate: each operator preserves fitting at the successor of its rank. -/
  fits : ∀ r (X : U (Carrier B U r) → IProp I B U), (∀ u, Fits (Rank.succ r) (X u)) →
    ∀ v, Fits (Rank.succ r) (op r X v)

namespace SubBlock

/-- The sum of two open blocks: it reads a label of each summand by the block of that summand. -/
def sum (F : SubBlock I B U V) (G : SubBlock I B U W) : SubBlock I B U (LabelSum V W) where
  op r X := Sum.elim (F.op r X) (G.op r X)
  mono r _ _ h := Sum.rec (F.mono r h) (G.mono r h)
  fits r X h := Sum.rec (F.fits r X h) (G.fits r X h)

/-- The empty open block, for the empty signature. -/
def empty : SubBlock I B U LabelEmpty where
  op _ _ v := PEmpty.elim v
  mono _ _ _ _ v := PEmpty.elim v
  fits _ _ _ v := PEmpty.elim v

/-- An open block for all the labels of the ambient signature is a block. -/
def toBlock (F : SubBlock I B U U) : Block I B U := ⟨F.op, F.mono, F.fits⟩

/-- The sum reads a label of the left summand by the left block. -/
@[simp] theorem sum_op_inl (F : SubBlock I B U V) (G : SubBlock I B U W) (r : I)
    (X : U (Carrier B U r) → IProp I B U) (v : V (Carrier B U r)) :
    (F.sum G).op r X (Sum.inl v) = F.op r X v := rfl

/-- The sum reads a label of the right summand by the right block. -/
@[simp] theorem sum_op_inr (F : SubBlock I B U V) (G : SubBlock I B U W) (r : I)
    (X : U (Carrier B U r) → IProp I B U) (w : W (Carrier B U r)) :
    (F.sum G).op r X (Sum.inr w) = G.op r X w := rfl

/-- The operator of the block of an open block is its operator. -/
@[simp] theorem toBlock_op (F : SubBlock I B U U) : F.toBlock.op = F.op := rfl

/-! ## Solutions -/

/-- The interpretation `D` of the ambient labels solves the open block `F` on the labels of `V`:
at every rank, the meaning of the injection of a label of `V` unfolds by the operator of `F`. -/
class Solves [LabelIn V U] (F : SubBlock I B U V)
    (D : (r : I) → U (Carrier B U r) → IProp I B U) : Prop where
  /-- The unfolding at the injection of a label of `V`. -/
  unfold : ∀ r (v : V (Carrier B U r)), D r (LabelIn.inj v) ⊣⊢ F.op r (D r) v

/-- The open block `H` for all the labels is the ambient block of the interpretation `D`: `D`
unfolds by `H` at every label. The block `H` is an output of instance search, read off `D`
(`blockLfp H.toBlock`, `blockGfp H.toBlock`, or a hypothesis `[H.Ambient D]`). -/
class Ambient (H : outParam (SubBlock I B U U)) (D : (r : I) → U (Carrier B U r) → IProp I B U) :
    Prop where
  /-- The unfolding at a label. -/
  unfold : ∀ r (u : U (Carrier B U r)), D r u ⊣⊢ H.op r (D r) u

/-- The open block `G` for the labels of `W` restricts to the open block `F` along the containment
of `V` in `W`: at the injection of a label of `V`, the operator of `G` is the operator of `F`.
Its instances follow the path of the containment found by instance search (`LabelIn.refl`,
`LabelIn.left`, `LabelIn.right`, `LabelIn.ofEmpty`) down the shape of the sum `G`, which instance
search sees through reducible definitions only: an ambient block is best named by an `abbrev`. -/
class Restricts [LabelIn V W] (G : SubBlock I B U W) (F : SubBlock I B U V) : Prop where
  /-- The operator at the injection of a label. -/
  op_inj : ∀ r (X : U (Carrier B U r) → IProp I B U) (v : V (Carrier B U r)),
    G.op r X (LabelIn.inj v) ⊣⊢ F.op r X v

/-- An open block restricts to itself. -/
instance restricts_refl (F : SubBlock I B U V) : @Restricts I _ B _ U V V (.refl V) F F :=
  ⟨fun _ _ _ => .rfl⟩

/-- A sum restricts along the left summand as the left block does. -/
instance restricts_left [h : LabelIn V W] (G₁ : SubBlock I B U W) (G₂ : SubBlock I B U W')
    (F : SubBlock I B U V) [hG : G₁.Restricts F] :
    @Restricts I _ B _ U V (LabelSum W W') (@LabelIn.left V W W' h) (G₁.sum G₂) F :=
  ⟨hG.op_inj⟩

/-- A sum restricts along the right summand as the right block does. -/
instance restricts_right [h : LabelIn V W'] (G₁ : SubBlock I B U W) (G₂ : SubBlock I B U W')
    (F : SubBlock I B U V) [hG : G₂.Restricts F] :
    @Restricts I _ B _ U V (LabelSum W W') (@LabelIn.right V W W' h) (G₁.sum G₂) F :=
  ⟨hG.op_inj⟩

/-- Every open block restricts to every open block of the empty signature. -/
instance restricts_ofEmpty (G : SubBlock I B U W) (F : SubBlock I B U LabelEmpty) :
    @Restricts I _ B _ U LabelEmpty W (.ofEmpty W) G F :=
  ⟨fun _ _ v => PEmpty.elim v⟩

variable {D : (r : I) → U (Carrier B U r) → IProp I B U}

/-- A library found in the ambient block solves its open block: the solution of the ambient
block `H` unfolds, at the injection of a label of `V`, by `H`, which restricts to `F` along the
path of the containment. Instance search finds `F.Solves D` this way for every summand `F` of
the ambient sum. -/
instance solves_of_ambient [LabelIn V U] {F : SubBlock I B U V} {H : SubBlock I B U U}
    [hD : H.Ambient D] [hH : H.Restricts F] : F.Solves D :=
  ⟨fun r v => (hD.unfold r _).trans (hH.op_inj r (D r) v)⟩

/-- Every interpretation solves every open block of the empty signature. -/
instance solves_ofEmpty (F : SubBlock I B U LabelEmpty) :
    @Solves I _ B _ U LabelEmpty (.ofEmpty U) F D :=
  ⟨fun _ v => PEmpty.elim v⟩

/-- The least solution of a block of an open block has it as its ambient block. -/
instance ambient_blockLfp (H : SubBlock I B U U) : H.Ambient (blockLfp H.toBlock) :=
  ⟨blockLfp_unfold H.toBlock⟩

/-- The greatest solution of a block of an open block has it as its ambient block. -/
instance ambient_blockGfp (H : SubBlock I B U U) : H.Ambient (blockGfp H.toBlock) :=
  ⟨blockGfp_unfold H.toBlock⟩

/-- An interpretation with ambient block `H` solves the block `H.toBlock`. -/
instance isFixedPoint_of_ambient {H : SubBlock I B U U} [hD : H.Ambient D] :
    H.toBlock.IsFixedPoint D :=
  ⟨hD.unfold⟩

/-- The ambient block of `D` is `H` exactly when `D` solves the block `H.toBlock`. -/
theorem ambient_iff_isFixedPoint {H : SubBlock I B U U} :
    H.Ambient D ↔ H.toBlock.IsFixedPoint D :=
  ⟨fun h => ⟨h.unfold⟩, fun h => ⟨h.unfold⟩⟩

/-- An open block for all the labels is solved, along the containment of the ambient signature in
itself, exactly by the solutions of its block. -/
theorem solves_refl_iff {H : SubBlock I B U U} :
    @Solves I _ B _ U U (.refl U) H D ↔ H.toBlock.IsFixedPoint D :=
  ⟨fun h => ⟨h.unfold⟩, fun h => ⟨h.unfold⟩⟩

/-- The decoder of a solution reads the injection of a label of `V` by unfolding the operator. -/
theorem Solves.dec_unfold [LabelIn V U] {F : SubBlock I B U V} [F.Solves D] {r : I}
    (v : V (Carrier B U r)) : dec D ⟨r, .inr (LabelIn.inj v)⟩ ⊣⊢ F.op r (D r) v :=
  Solves.unfold r v

/-- A solution of an open block solves its restrictions, along the composite containment. -/
theorem Solves.of_restricts [h₁ : LabelIn V W] [h₂ : LabelIn W U] {G : SubBlock I B U W}
    {F : SubBlock I B U V} [hD : G.Solves D] [hG : G.Restricts F] :
    @Solves I _ B _ U V (h₁.trans h₂) F D :=
  letI := h₁.trans h₂
  ⟨fun r v => (hD.unfold r (LabelIn.inj v)).trans (hG.op_inj r (D r) v)⟩

/-- A solution of a sum solves both summands, along the composite injections, and conversely. -/
theorem solves_sum_iff [ι : LabelIn (LabelSum V W) U] {F : SubBlock I B U V}
    {G : SubBlock I B U W} :
    (F.sum G).Solves D ↔
      @Solves I _ B _ U V ((LabelIn.inl V W).trans ι) F D ∧
        @Solves I _ B _ U W ((LabelIn.inr V W).trans ι) G D :=
  ⟨fun h => ⟨@Solves.mk _ _ _ _ _ _ ((LabelIn.inl V W).trans ι) _ _
      fun r v => h.unfold r (Sum.inl v),
    @Solves.mk _ _ _ _ _ _ ((LabelIn.inr V W).trans ι) _ _ fun r w => h.unfold r (Sum.inr w)⟩,
    fun ⟨hF, hG⟩ => ⟨fun r => Sum.rec (fun v => hF.unfold r v) (fun w => hG.unfold r w)⟩⟩

/-- A solution of a sum solves the left summand. -/
theorem Solves.sum_left [LabelIn (LabelSum V W) U] {F : SubBlock I B U V}
    {G : SubBlock I B U W} [h : (F.sum G).Solves D] :
    @Solves I _ B _ U V ((LabelIn.inl V W).trans ‹_›) F D :=
  (solves_sum_iff.1 h).1

/-- A solution of a sum solves the right summand. -/
theorem Solves.sum_right [LabelIn (LabelSum V W) U] {F : SubBlock I B U V}
    {G : SubBlock I B U W} [h : (F.sum G).Solves D] :
    @Solves I _ B _ U W ((LabelIn.inr V W).trans ‹_›) G D :=
  (solves_sum_iff.1 h).2

/-- A fixed point of the block of a sum of two open blocks, for the sum of their signatures,
solves both of them (along the injections found by instance search). -/
theorem solves_of_isFixedPoint_sum {F : SubBlock I B (LabelSum V W) V}
    {G : SubBlock I B (LabelSum V W) W} {D : (r : I) → LabelSum V W (Carrier B (LabelSum V W) r) →
      IProp I B (LabelSum V W)} [h : (F.sum G).toBlock.IsFixedPoint D] :
    F.Solves D ∧ G.Solves D :=
  have : (F.sum G).Ambient D := ambient_iff_isFixedPoint.2 h
  ⟨inferInstance, inferInstance⟩

/-- The least and the greatest solutions of the block of a sum solve both summands, and are
stratified decoders. -/
theorem solves_blockLfp_blockGfp_sum (F : SubBlock I B (LabelSum V W) V)
    (G : SubBlock I B (LabelSum V W) W) :
    (F.Solves (blockLfp (F.sum G).toBlock) ∧ G.Solves (blockLfp (F.sum G).toBlock) ∧
      Stratified (blockLfp (F.sum G).toBlock)) ∧
    (F.Solves (blockGfp (F.sum G).toBlock) ∧ G.Solves (blockGfp (F.sum G).toBlock) ∧
      Stratified (blockGfp (F.sum G).toBlock)) :=
  ⟨⟨inferInstance, inferInstance, inferInstance⟩, ⟨inferInstance, inferInstance, inferInstance⟩⟩

/-- Every interpretation solves the empty open block: it is the unit of the sum. -/
theorem solves_empty : (empty : SubBlock I B U LabelEmpty).Solves D := inferInstance

/-- Instance search in a sum of three signatures, nested to the right: each of the three open
blocks is solved by the least and by the greatest solution of the block of their sum. -/
example {V₁ V₂ V₃ : Type u → Type u}
    (F₁ : SubBlock I B (LabelSum V₁ (LabelSum V₂ V₃)) V₁)
    (F₂ : SubBlock I B (LabelSum V₁ (LabelSum V₂ V₃)) V₂)
    (F₃ : SubBlock I B (LabelSum V₁ (LabelSum V₂ V₃)) V₃) :
    F₁.Solves (blockGfp (F₁.sum (F₂.sum F₃)).toBlock) ∧
      F₂.Solves (blockGfp (F₁.sum (F₂.sum F₃)).toBlock) ∧
      F₃.Solves (blockGfp (F₁.sum (F₂.sum F₃)).toBlock) ∧
      F₂.Solves (blockLfp (F₁.sum (F₂.sum F₃)).toBlock) :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance⟩

/-- Instance search in a sum of three signatures, nested to the left, at any solution. -/
example {V₁ V₂ V₃ : Type u → Type u}
    (F₁ : SubBlock I B (LabelSum (LabelSum V₁ V₂) V₃) V₁)
    (F₂ : SubBlock I B (LabelSum (LabelSum V₁ V₂) V₃) V₂)
    (F₃ : SubBlock I B (LabelSum (LabelSum V₁ V₂) V₃) V₃)
    (D : (r : I) → LabelSum (LabelSum V₁ V₂) V₃ (Carrier B (LabelSum (LabelSum V₁ V₂) V₃) r) →
      IProp I B (LabelSum (LabelSum V₁ V₂) V₃))
    [((F₁.sum F₂).sum F₃).Ambient D] :
    F₁.Solves D ∧ F₂.Solves D ∧ F₃.Solves D :=
  ⟨inferInstance, inferInstance, inferInstance⟩

end SubBlock

end

end NoStepIndex

end
