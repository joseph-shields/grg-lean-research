# PUB01 — source sweep and verification claims

**Source identity:** current working `sources/PUB01/source/paper.tex`, SHA-256 `5004e5a83733125c378fdf1fd71ea3fe881033f90c2874b69b28015ee77e11cf` (edition 1.0c). The preserved delivered source is separately identified in the source import record. This page audits the source's prose, tables and figures alongside the numbered results. It does not turn finite tests into proofs of universal statements.

## What the source sweep found

The mathematical clauses from the definitions through the dual-root example (lines 45–553) map to the 11 checked numbered results and 45 checked supporting entries in [[PUB01 - Supporting claim inventory]]. This includes displayed examples and the five figures' mathematical content. The remaining substantive quantitative claims occur in the verification section (lines 557–574). They are execution records, with the scope below. The lineage and attribution paragraph (lines 576–580) is provenance, not a mathematical theorem; its external citation audit is in `sources/PUB01/bibliography/SOURCE_AUDIT.md`. Independent mathematical review remains open.

## Archived four-suite execution

`sources/PUB01/audit/reproduction/summary.json` records 24 law-book, 15 integrated-audit, 16 carrier/integration and 9 publication-specific distinct methods: **64 passed**, with a separate optimized run of the nine publication methods counted as zero additional methods. It records matching input hashes and zero exit codes. This is the **delivered source edition's archived execution**, not a rerun for the working PDF or this sweep. The 19 October working paper now labels this an archived delivered-source record; its [[PUB01 - Working PDF and build evidence|build note]] and matched supplement state the temporal limit.

`sources/PUB01/audit/reproduction/integrated.json` records the inherited exact rechecks: **3,588** regime rows and **1,423** regenerated polynomial–modulus rows. It also records **118,593** carry cases, **121,134** onset cases and **5,991** invariant word partitions, which the supplement reports. These are checked instances, not counts of independent laws. `sources/PUB01/audit/current_runs/fresh_integrated_test_results.json` separately contains the same inherited row counts from a later saved run; this sweep only inspected its receipt.

## Publication-specific source table

Both `verification/computations/PUB01-opt0.json` and `verification/computations/PUB01-opt1.json` report all nine methods passing. The numbers below are from the normal receipt's `scopes` object; the optimized receipt nests the same values under `scopes.SCOPE`. They are finite computation counts.

| Paper lines 563–574 | Recorded value | Evidence and scope |
| --- | ---: | --- |
| Simultaneous-root systems / source pairs | 152 / 95,192 | `dual_systems`, `dual_small_pairs`; finite roots and pairs in supplement P06 |
| Complete dual recovery modulo 89 | 7,921 | `dual_mod89_pairs`; independently enumerated in `verification/computations/PUB01-dual-examples-exact.json` |
| Periodic fractions / generating series | 3,822 | `periodic_fraction_checks`; supplement P07 |
| Future-partition systems | 5,896 | `future_partition_systems`; supplement P08 |
| Full-cycle Fourier comparisons | 24 | `fourier_cases`; supplement P05 |
| Exact spectral polynomial gcds | 5 | `exact_spectral_gcd_checks`; independently recomputed for modulo 65 in `verification/computations/PUB01-binary65-spectral-exact.json` |
| Maximum normalized Fourier residual | 7.727379113557587 × 10⁻¹⁶ | `max_normalized_fourier_residual`, below the printed 8 × 10⁻¹⁶; P05's configured acceptance bound is 2 × 10⁻¹² |

The Fourier bound is a numerical acceptance check, not the definition of a zero Fourier coefficient. The five modulo-65 gcd checks use exact symbolic arithmetic; the separate standard-library receipt gives monic gcd coefficients `[-1, 0, 0, 0, 0, 0, 1]`, namely z⁶ − 1. The general spectral transfer result has its own Lean proof. The supplement explicitly notes that the stronger intermediate equality of each singular value with a Fourier multiplier magnitude has not been separately formalized.

## Figures and source lineage

The five figures are source-defined vector plots or diagrams: modulo-178 transitions (figure 1), `data/language_1553.csv` (figure 2), `data/spectrum_65.csv` (figure 3), the cyclic de Bruijn word (figure 4), and the dual-root recovery square (figure 5). The exact displayed values are treated in the state-law, modulo-1553, binary-65, de Bruijn and dual-recovery proof pages respectively. The printed carry table uses `data/carry_89.csv` and has a separate exact receipt. The figure audit establishes their stated mathematical inputs and data paths; visual QA of the built PDFs is recorded in [[PUB01 - Working PDF and build evidence]].

The source-lineage counts (22 and 27 entries in the v0.4 branches) and the dated public-reference check are historical provenance, not additional Lean claims. Their source materials and citation audit remain preserved under `sources/PUB01/inputs/` and `sources/PUB01/bibliography/`. This sweep did not independently recheck external publication history.

## Paper-level status

The frozen mathematical claim inventory now has no identified uncovered clause after this sweep: 11/11 numbered results and 45/45 registered PUB01 supporting claims are checked in their declared models. The quantitative verification statements above are accounted for as archived or saved execution evidence. **Independent mathematical review remains open.** The frozen source paper and its dated working PDFs have different build and test provenance; neither is a publication approval.

[[PUB01 - Proof Package|PUB01 package]] · [[PUB01 - Supporting claim inventory|Supporting claims]] · [[PUB01 - Working PDF and build evidence|PDF evidence]] · [[Proof standard|Evidence labels]]
