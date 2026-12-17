/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.BaseLogic.Obligations.Obligation
public import Lantana.BaseLogic.Obligations.Witness
public import Lantana.BaseLogic.Obligations.FairWitness
public import Lantana.BaseLogic.Obligations.ModelRel
public import Lantana.BaseLogic.Obligations.Forest
public import Lantana.BaseLogic.Obligations.ModelHistory
public import Lantana.BaseLogic.Obligations.OSatGhost
public import Lantana.BaseLogic.Obligations.OSat
public import Lantana.BaseLogic.Obligations.OWit
public import Lantana.BaseLogic.Obligations.OInv
public import Lantana.BaseLogic.Obligations.OPredsBase
public import Lantana.BaseLogic.Obligations.OForestGhost
public import Lantana.BaseLogic.Obligations.ForestMaps
public import Lantana.BaseLogic.Obligations.OForestNodes
public import Lantana.BaseLogic.Obligations.OForest
public import Lantana.BaseLogic.Obligations.OForestSteps
public import Lantana.BaseLogic.Obligations.OFair
public import Lantana.BaseLogic.Obligations.MUpd
public import Lantana.BaseLogic.Obligations.OPreds
public import Lantana.BaseLogic.Obligations.Rounds

/-! # The obligation model

The entry of the model of obligations, in the namespace `Lantana.Model` (but for
`Lantana.ModelGS_gen`). Its pure part: obligations and witnesses with their steps (`Obligation`,
`Witness`), the round relations (`ModelRel`), the pure forest invariant `ForestWf` (`Forest`)
and the fairness witnesses (`FairWitness`). Its ghost state: the model history (`ModelHistory`),
the obligations with `osat` (`OSatGhost`, `OSat`), the witnesses with `owit` (`OWit`),
invariants over the state of an obligation (`OInv`), the user predicates (`OPredsBase`,
`OPreds`), the forest with `oforest` (`OForestGhost`, `ForestMaps`, `OForestNodes`, `OForest`,
`OForestSteps`), the fairness witnesses with `ofair` (`OFair`), the model interpretation with
the model update `mupd` (`MUpd`), and the forest operations as model updates (`Rounds`).
See `docs/model.md`. -/
