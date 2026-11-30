---
title: "A Global Consistency Test for Reciprocal Radiation Cosmologies — Working Verification Supplement"
paper_id: PUB07
author: Joseph Shields
version: "0.1a"
date: 2026-10-17
content_type: verification-supplement
status: private-working-edition
tags: [continuance, scientific-paper, pub07, verification]
---

# PUB07 — Working verification supplement

**Read the matched pair:** [[PUB07 - Working manuscript 2026-10-17.pdf|11-page paper]] · [[PUB07 - Working supplement 2026-10-17.pdf|2-page supplement]].

The supplement identifies its exact parent PDF by SHA-256: `bd125c8e5a4685217cb29c55af17f663363762347b3be426ca3824b3b909fe47`. This binds the two working files; the supplied author-review PDF and the older [[PUB07 - Source Notes|source notes]] remain separate historical evidence.

## What is checked

| Result | Formal scope |
| --- | --- |
| Proposition 4.1 | Lean checks the strict radiation threshold and constructs a supercritical expanding history with the required proper-time and conformal endpoints, under the declared homogeneous model. |
| Corollary 4.2 | Lean checks the contradiction between the equal-curvature, preserved-constant reciprocal prescription and that strict threshold. |

The curvature and reciprocal coefficient rules are stated premises. They are not a generic metric theorem. Supporting branch formulas, Tod's different normalization and the dust-power calculation have separate evidence scope. The 34 of 34 SymPy algebra checks were rerun with SymPy 1.14.0; they do not prove the endpoint theorem or establish an observed crossover.

[[PUB07 - Proof Package|Result-by-result proof package]] · [[PUB07 - Working PDF and build evidence|Build receipt and source hashes]] · [[PUB07 - A Global Consistency Test for Reciprocal Radiation Cosmologies|Live manuscript]]
