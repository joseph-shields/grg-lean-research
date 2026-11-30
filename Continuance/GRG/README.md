# GRG formalization

These modules implement the core GRG results in the `Continuance.GRG` namespace.
They reuse the existing Number Ocean, root-geometry, and tidal reconstruction
libraries. [Continuance.lean](../../Continuance.lean) imports the formalization.

[Core theorem index](../../docs/core-theorems.md) ·
[Verification](../../docs/verification.md) · [Paper](../../sources/GRG-v1.1/01_Final_Manuscript/GRG_Governing_Construction_v1.1.pdf)

| Module | Mathematical role |
| --- | --- |
| [WholeContrast](WholeContrast.lean) | Whole/contrast coordinates, polarization, reflection, and square-root balance (T1, T8) |
| [RelationalDescription](RelationalDescription.lean) | Observation profiles, sufficient quotients, and context congruence (T2) |
| [GoldenContinuation](GoldenContinuation.lean) | Copy recurrence, fixed-ratio classification, contrast contraction, occurrence readout, and polar factors (T3) |
| [RootCarrier](RootCarrier.lean) | Comparison code, lattice coordinates, isometry, and reflection correspondence (T4) |
| [RootCompletion](RootCompletion.lean) | Lattice minima, exhaustive shortest-vector sets, counts, and generator reachability (T4) |
| [RetainedOccurrence](RetainedOccurrence.lean) | Retained paths, signed-turn endpoint fibres, and optimal history encodings (T5) |
| [RootDynamics](RootDynamics.lean) | Quarter-turn closure and retained occurrence on the E₈ carrier (T5) |
| [GeometricResponse](GeometricResponse.lean) | Exponential transport, opposed comparison, and links to the tidal inverse (T6) |
| [ArithmeticContinuation](ArithmeticContinuation.lean) | Prime-power/LCM counting identity and rounding bound (T7) |

Read the definitions and hypotheses with each theorem. The core index supplies
the manuscript correspondence; the module files contain the formal statements
and proof terms.
