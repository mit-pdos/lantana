20261217 (WIP; don't touch)
Overall: the purpose of this prototype is to present a clean and ideal formalization of the core theory, so that other projects can quickly learn and adapt the core theory. To minimize the overhead of studying the theory, the critical path (the two main directories, `Model` and `ProgramLogic`) should only hold the essential theory. Any file containing examples or applications should go outside of the critical path (for example, `Examples` and `HeapLagn`).
`no-step-index/NoStepIndex/Model/Logic/Polarity.lean`:
- What is this file used for?
- Why is `Rel` named as `Rel`? Is there a better name?
- In `Rel`, why does `Q` have a persistence modality (`□ Q`)? Can we remove it?
`no-step-index/NoStepIndex/Model/Inv/NSet.lean`:
- Can we reuse what Iris-Lean developed? I believe they have a similar library. Or is there a reason to develop our own library?
`no-step-index/NoStepIndex/Model/Inv/WSat.lean`:
- Why do we need the `S : NSet Nm` parameter for `wsat`? Iris's `wsat` doesn't have that, if I remember correctly.
`no-step-index/NoStepIndex/Model/Inv/FUpdLe.lean`:
- Again, do we really need `S`? If we can remove it, this file's `S`-related parts can be removed (we probalby still need the `d`-related parts).
`no-step-index/NoStepIndex/Model/Inv/Flat.lean`:
- Question: `FlatProp` needs `FlatWorld B K` to be a `UORA`, but I don't see `FlatWorld`, `Cells`, or `Cell` declared as instances of `UORA` or `ORA`. Is this automatically inferred?
- This file looks like a nice small example, but it's going to be subsumed by the full stratified semantic model, right? In that case, we should remove this file from the core path, and place it somewhere like examples. The core path should contain the files that are really the core of the theory, and not contain demonstrative examples or applications. Examples go to examples directory, applications go to their own directory (such as a HeapLang instance).
`no-step-index/NoStepIndex/Model/Tower/Rank.lean`:
- The `Rank Nat` instance should be removed, at least from the critical path. It's subsumed by the Ordinal instance.
`no-step-index/NoStepIndex/Model/Tower/World.lean`:
- What is `ghost` for? Is it the construction we'll use throughout, or just an example? If just an example, we should move it out of the critical path. If it's the generic construction, why do we have the base `B` the first place?

