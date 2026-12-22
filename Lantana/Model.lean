/-
Copyright (c) The Lantana-Lean Contributors
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lantana.Model.Obligations.Obligation
public import Lantana.Model.Obligations.Witness
public import Lantana.Model.Obligations.ModelRel
public import Lantana.Model.Obligations.Forest
public import Lantana.Model.Obligations.FairWitness
public import Lantana.Model.Obligations.ForestMaps
public import Lantana.Model.Ghost.Cells
public import Lantana.Model.Ghost.OSatGhost
public import Lantana.Model.Ghost.OSat
public import Lantana.Model.Ghost.OWit
public import Lantana.Model.Ghost.ModelHistory
public import Lantana.Model.Ghost.OForestGhost
public import Lantana.Model.Ghost.OForestNodes
public import Lantana.Model.Ghost.OForest
public import Lantana.Model.Ghost.OForestSteps
public import Lantana.Model.Ghost.OFair
public import Lantana.Model.Preds
public import Lantana.Model.Inv
public import Lantana.Model.ForestPreds
public import Lantana.Model.Update
public import Lantana.Model.Rounds
public import Lantana.Model.Fits

/-! # The obligation model

Obligations, witnesses, the forest and its steps, their ghost state, the predicates of obligations
and of the forest, the invariants over obligations, the model update, the rounds of the forest,
and fitting. -/
