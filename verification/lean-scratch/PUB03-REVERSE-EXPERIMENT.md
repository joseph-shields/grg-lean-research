# PUB03 reverse-time derivative experiment

`PUB03Reverse.lean` is an **uncompiled experiment**, outside the imported
Lean target. It tries to compose a left derivative with $t\mapsto-t$. The
chain-rule result resolves the operator-norm matrix topology, while the
existing theorem target resolves the default matrix topology. A local
high-priority norm instance did not reconcile the two. The scratch compile
failed on that type mismatch; it is not a proof or an axiom. The separate
`PUB03InverseContinuity.lean` and `PUB03Continuity.lean` scratch checks did
compile and their substantive lemmas were incorporated into `InverseODE.lean`.

**Superseded by a checked route:** `ReverseGrowth.lean` takes the default
matrix derivative entry by entry, applies the scalar time-reversal chain
rule, and reassembles the matrix derivative in the same topology. It now
proves backward and two-sided Grönwall bounds. The failed scratch proof is
retained as an experiment; its mismatch is no longer a current proof gate.
Full-interval gluing and source-$C^2$ derivative binding remain open.
