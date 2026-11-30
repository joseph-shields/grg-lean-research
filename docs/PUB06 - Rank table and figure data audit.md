# PUB06 — rank table and calculated-figure audit

**Source:** current PUB06 paper, table 1 and figures 1–2; companion figures 1–2. **Evidence:** the rank formula is Lean checked; the saved plotted rows have a separate finite CSV audit. No observational data are claimed.

[[PUB06 - Proof Package|Numbered results]] · [[PUB06 - Unnumbered assertions inventory|Source-line map]] · [[Proof standard|Evidence labels]]

## Six table rows from one kernel formula

[[PUB06 - Plane-turn null space proof|Theorem 3.1]] proves $\dim\ker\mathcal D=c+s(s+1)/2-1$ with $s=3-r$ for the actual plane-turn map. The printed table has five STF coordinates, so the number read is $5-\dim\ker\mathcal D$.

| Normal geometry | Span $r$ | Graph components $c$ | Kernel dimension | Readable components |
| --- | ---: | ---: | ---: | ---: |
| One normal | 1 | 1 | 3 | 2 |
| Two independent, nonperpendicular normals | 2 | 1 | 1 | 4 |
| Two perpendicular normals | 2 | 2 | 2 | 3 |
| Three perpendicular normals | 3 | 3 | 2 | 3 |
| Connected normals spanning a plane | 2 | 1 | 1 | 4 |
| Spanning normals with a connected graph | 3 | 1 | 0 | 5 |

The table uses **exact** nonzero dot products. It is a substitution into the checked general theorem, with the indicated geometric $r,c$ values; this page is not a separate Lean theorem about floating-point classifications.

## Saved figure rows

`tools/check_pub06_figure_data.py` rereads the four source CSVs, checks the analytic endpoints and caption-sensitive properties, and writes `verification/computations/PUB06-figure-data-audit.json`. The full verifier reruns this finite audit and checks its source and data hashes. The 20-file figure provenance receipt separately checks the declared CSV, generator, PDF, SVG and PNG hashes. All four PNGs were visually inspected for legible axes, legends and labels.

| Location | Saved input | Finite audit | Analytic proof |
| --- | --- | --- | --- |
| Paper figure 1, two-plane conditioning | `sources/PUB06/data/two_full_angle.csv` | 180 angle rows match the five printed information eigenvalues and derived condition number within $5\times10^{-12}$ absolute error; the $90^\circ$ minimum is $1/3$. | [[PUB06 - Two-orbit sensitivity proof\|Proposition 4.2]] |
| Paper figure 2, plane information | `sources/PUB06/data/information_spectra.csv` | 15 rows cover three designs; perpendicular has two numerical zeros and three $1/3$ per-orbit values, while all five balanced values are $1/5$ per orbit. | [[PUB06 - Plane-turn null space proof\|Theorem 3.1]] and [[PUB06 - Isotropic plane-turn reconstruction proof\|Theorem 5.1]] |
| Companion figure 1, lost orbits | `sources/PUB06/data/erasure_spectra.csv` | All 63 nonempty retained subsets appear once, with expected rank and the printed worst minima for one through six axes. The three-axis worst value is $3/5-1/\sqrt5$. | [[PUB06 - Orbit-record erasure proof\|Corollary 5.2]] and [[PUB06 - Triple orientation classes proof\|triple classes]] |
| Companion figure 2, reversed pairs | `sources/PUB06/data/reversed_pair_control.csv` | 81 saved amplitudes from 0 to 0.08; unpaired error rises, while paired tensor and rotation-recovery errors stay below $10^{-12}$ in this noiseless calculation. | [[PUB06 - Matched orientation separation proof\|Proposition 6.1]] |

These checks test the saved numerical samples and labels. The Lean proofs cover the stated mathematical families; the CSV audit does not prove a universal result or a physical detection. The two companion plots are not figures in the paper body.
