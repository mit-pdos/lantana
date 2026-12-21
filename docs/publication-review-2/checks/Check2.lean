import NoStepIndex
open NoStepIndex Iris

/-- C3. The algebra of the ghost map and the algebra of the heap are one algebra. -/
example (K V : Type) (H : Type → Type) [Iris.Std.LawfulFiniteMap H K] :
    GhostMapR K V H = HeapR K V H := rfl

-- C4. One short name, two statements (inside `namespace Sig` the second shadows the first).
#check @NoStepIndex.twp_wand
#check @NoStepIndex.Sig.twp_wand
-- C5. Four spellings of "the type of propositions".
#check @NoStepIndex.IProp
#check @NoStepIndex.iProp
#check @NoStepIndex.Sig.iProp
