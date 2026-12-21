20261218
`no-step-index/NoStepIndex/Model/Order/GPaco.lean`:
- `gpaco`'s Rocq library has a set of useful tactics. Do we have such tactics? Or, do we still need such tactics in Lean?


`no-step-index/NoStepIndex/Model/Inv/WSat.lean`:
- *FIX requested* `(S : NSet Nm)` accounting should be abstracted away from any user-visible interface, such as `fupd`, `wp`, and such, unless fundamentally required, such as the rank accounting for interacting with invariants.
- More open-ended question: can the decoder `(d : K → PROP)` also be hidden? Answering this question needs a more deeper understanding of how the "consistent knowledge" technique combines with `wp`.
