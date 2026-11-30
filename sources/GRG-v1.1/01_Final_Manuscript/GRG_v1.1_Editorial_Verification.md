# GRG — final manuscript v1.1: editorial and mathematical continuity record

30 November 2026. Source: GRG Governing Construction v1.0, including its authoritative LaTeX, Markdown, and PDF. The new revision is an editorial successor; the historical v1.0 manuscript, source atlas v0.15, and v12 Lean handoff remain unchanged.

## Revision decisions

- Recast the abstract and governing foundation as a research argument; preserve the square-first sequence, author/editor credits, and governing relational thesis.
- Refine approximately 80 source passages, including the T2 composition argument, T3 fixed-ratio factorization and orbit readout, T4 unrestricted coordinate/parity equivalence and shortest-vector argument, T5 signed-turn fibre and minimal bit bound, T6 exponential conjugation, and T7 finite-product interchange and rounding loss.
- Clarify the domains of observations, curvature, metric and tidal inverse reconstruction. Preserve the physical interpretation of retained history without conflating information capacity, route length and measured physical duration.
- Make T8 valid at the nonnegative boundary (x=0 gives an infimum, not an attained minimum), consistent with the existing Lean lower-bound domain. Keep the source's analytic extraction and transfer estimates distinct from the optimization identity.
- Preserve every T1–T8 and S1–S3 address and its tagged display verbatim. Add a source and formal-verification paragraph citing the existing public repository commit and its historical core receipt; do not claim a new Lean build.
- Improve typesetting, figure placement, PDF metadata, and bibliography. The final PDF has 11 A4 pages and the figure is retained in the Markdown as an equivalent text diagram. The companion atlas remains v0.15.

## Checks performed

| Check | Result |
|---|---|
| Eleven tagged LaTeX displays compared with v1.0 | Byte-for-byte identical |
| Eleven tagged Markdown displays compared with revised LaTeX | Exact contents matched |
| Golden fixed-ratio factorization and contrast step | Symbolic checks passed |
| All sixteen binary codewords and weight enumerator | Exact enumeration passed |
| Code-lattice minimum vectors mapped against all 240 standard roots | Exact set equality passed |
| Signed-word endpoint fibres, lengths 1–10 (2,046 words) | Exact enumeration passed |
| LuaLaTeX compilation (two runs after final layout change) | Successful, no overfull, underfull or unresolved-reference warnings reported |
| Page render and inspection | All pages rendered; layout, equation/figure placement and bibliography reviewed |
| New Lean compilation, transitive axioms, external analytic or empirical verification | Not performed in this environment |

The finite checks supplement the written universal derivations; they are not a fresh formal kernel proof. The repo baseline is `b1fb50ed16446bca3640b06a0d7fc0b367959006`. Existing v12 handoff is still the most recent Lean release tooling. Its manuscript hash pins refer to v1.0, and must be updated deliberately if v1.1 is selected for GitHub. No GitHub changes were made. Do not overwrite old receipts or change the original atlas to match an editorial revision.

## Release file identities (SHA-256)

- `GRG_Governing_Construction_v1.1.tex`: `e385a9ca096173496afa36e4549be7e0f1747c9565c625b94130a34c4ff3edda`
- `GRG_Governing_Construction_v1.1.md`: `6f2664b3b12742ea34529b31b85607768ccebdecd69ae7bafae2cab7658b32f4`
- `GRG_Governing_Construction_v1.1.pdf`: `221669ac47160238e27253d1554c73031f8720f4665a12dbc57c3f9b7384b7aa`
