# Contributing

Corrections to the mathematics, formal statements, proof correspondence, and
documentation are welcome. Identify the manuscript edition and theorem address
or named Lean declaration involved.

## Proof changes

1. State the mathematical claim and its hypotheses. Reuse existing definitions
   and results where they express the same statement.
2. Compile the affected module, for example:

   ```sh
   lake build Continuance.GRG.GoldenContinuation
   ```

3. Check new declarations' transitive axiom dependencies and update the relevant
   theorem index or source map. Run broader integration checks when shared
   foundations or imports change.

Use the pinned toolchain and dependency metadata. The
[verification guide](docs/verification.md) documents the current core audit and
the distinction between selected and complete audits.

## Evidence and documentation

Preserve original manuscripts, historical receipts, and failed results. New
evidence should identify its source revision, command, result, and scope.
Keep formal proof coverage separate from numerical or empirical claims.

Documentation-only changes need link, source-reference, and formatting checks.
A fresh proof or numerical verification claim requires its corresponding run.
Update manuscript-to-Lean links when a formal statement or its location changes.
