# PUB02 — supporting claims and evidence

**Status:** The eleven numbered results are Lean checked. This map covers the
additional claims that must be resolved before the whole paper can be called
complete. A finite check is evidence for its stated inputs; it does not prove a
general algorithm correct.

**Reading order:** [[PUB02 - Proof Package|Result index]] →
[[PUB02 - Scheduled Scalar Recovery and Error Correction for Modular Recurrences|Manuscript]] →
the sections below. The original source edition and archived supplement remain
under `sources/PUB02/`; the checked formal files are under
`Continuance/ScheduledRecovery/`.

## Frozen-source readiness sweep (19 October 2026)

This 19 October sweep used the then-current 422-line working `sources/PUB02/source/paper.tex`, SHA-256
`57671c97be4761220bb30d70df86806a7e7677e51bf1ca0f72240b4ed788fbff`. The preserved 423-line frozen review snapshot is `review/source_snapshots/PUB02/paper.tex` in the supplied review tree, SHA-256 `16fe42670752b586d2d4d8261babad71f44ac5343b8bbf13e15ac9ccac6b41ff`; current working edition 0.1b has SHA-256 `ff17714066daab4dcb7da941c19698a95deac071faf3b43d0daabcb054be4f59`.
Its 11 numbered statements are Lean checked. The source-order comparison found
one unnumbered mathematical bridge needing its own binding: the two-reading
determinant criterion at line 115. It is now registered as
`PUB02/TWO-READING-DETERMINANT-RECOVERY` with two checked Lean declarations
and the readable explanation in [[PUB02 - Recurrence and sampling proof]].

The remaining source material falls into the finite examples, table, figures,
algorithm claims, citation comparisons and scope limits mapped below. The
mathematical examples have the listed Lean or independent finite checks.
The **whole paper remains open** because unrestricted Python inverse, distance
and decoder input/runtime semantics have not been fully refined against their
formal contracts; the decoder's typed validation, row, `zip`, cap and search loops have a Lean bridge,
and source-level finite comparisons are recorded separately.
The `sequence_pair` binary arithmetic now has a general Lean proof and a
bounded independent source-code check in [[PUB02 - Fast doubling implementation proof]].
The claimed $O(mq^2)$ decoder cost, fast doubling and trial-division/projective
search are descriptions of the supplied implementation, not Lean complexity
proofs. External historical comparison and independent mathematical/software
review remain open, as does full-page visual inspection in Obsidian. The source
edition and dated working PDFs have distinct build and execution provenance.

## Mathematical examples and explanatory claims

| Manuscript location | Claim | Current evidence | Remaining work |
| --- | --- | --- | --- |
| Model and recovery problem; opening record | State $(7,11)$ modulo 30 produces $(7,11,18,29,17,16,3,19,22)$ | Lean: `modulo30_nine_readings` in `Examples.lean`; exact data in `data/examples.json` | None for this finite equality |
| Dynamics | $U$ has determinant $-1$ and the displayed predecessor; the full state is reversible | Lean: `updateEquiv`, `shiftEquiv` in `Fibres.lean` and matrix identities in `Identities.lean` | State the exact matrix-to-pair correspondence together in the proof narrative |
| After Lemma 2.1 | Two readings recover the state exactly when their determinant is a unit | Lean: `sampling_determinant`, `two_reading_determinant_unit_iff_gcd`, `two_reading_recovery_iff_determinant_unit`; [[PUB02 - Recurrence and sampling proof\|readable bridge]] | None for the mathematical criterion |
| Three readings and Table 1 | Pair fibres have sizes 2, 3, 5; joint fibre 1; image counts 450, 300, 180, 900 | Lean: `modulo30_pair03_fibre` through `modulo30_triple_image` in `LagReduction.lean` | None for the stated finite counts |
| Three-reading inverse | $f=y_8-10y_3-3y_0$ for all 900 states; $(7,29,22)$ returns $(7,11)$ | Lean: `modulo30_triple_explicit_inverse`, `modulo30_worked_readings`; supplied test 06 | None for the stated formula |
| Sampling plateau and Figure 1 | Sampling every five updates leaves five states; adding time six removes the ambiguity | General Lean: `uniform_schedule_fibre_card`; finite Lean: `modulo30_strobe_and_repair`; independent direct enumeration checks all ten plotted row pairs in `verification/pub02-support-audit.json` | None for the plotted finite series; retain the general Lean theorem and source model distinction |
| Sensor example | Modulo 89, $(1,10)$ is an eigen-reading and $(79,1)$ is invisible at every time | Lean: `modulo89_sensor_determinant`, `modulo89_sensor_invisible_all_times`, `modulo89_sensor_history_formula` in `Sensors.lean` | None for the stated mathematical example |
| Prime ranks in nine-reading example | $z_1(2)=3$, $z_1(3)=4$, $z_1(5)=5$ | Lean: `modulo2_sampling_rank`, `modulo3_sampling_rank`, `modulo5_sampling_rank` | None for the three rank values |
| Nine-reading separation | The nine consecutive readings modulo 30 have state distance 6; hence two substitutions, five erasures, or one substitution and three erasures are uniformly correctable | Lean: `modulo30_nine_distance`, `modulo30_nine_damage_limits` in `Examples.lean`; general theorem in `Damage.lean`; supplied tests 17–19 | None for the stated mathematical distance and uniform budgets |
| Printed damaged word | With substitutions at times 2 and 6, the printed received word identifies one in-budget state | Lean: `modulo30_printed_damaged_unique`, with the actual state $(7,11)$ supplied as the fitting witness | None under the stated recurrence and two-substitution model; real-world model validity remains an assumption |
| Sharpness example | $(0,15)$ differs from zero in six readings; printed received word is three substitutions from each | Lean: `modulo30_sharp_difference_readings`, `modulo30_three_error_boundary`, and failure at three substitutions in `modulo30_nine_damage_limits`; general converse in `Damage.lean` | None for the exact boundary; the displayed record and abstract non-uniqueness are both checked |
| Prime-power contrast | Modulo 5 and 25, times $(0,25)$ have fibre sizes 5 and 25, while state separation remains zero | Lean: general radical theorem and existing finite contrast in `Radical.lean` | None for the numerical contrast; keep fibre and distance meanings distinct |
| Complete-period comparison, Table 2 | Finite codes at primes 7, 11 and 19 have the displayed lengths, ranks, distances and weight counts | [[PUB02 - Complete period table proof\|Readable Lean certificate]] checks all three cases; independent direct enumeration of all 49, 121 and 361 states in `verification/pub02-support-audit.json` agrees, as does supplied test 25 | Independent specialist comparison remains open before any priority claim |
| Rate statement | An injective $m$-reading record carries $q^2$ states and rate $2/m$ base-$q$ symbols | [[PUB02 - Symbol rate proof\|Lean rate definition and theorem]] uses the actual vector record, $q\ge2$ and its positive sample count | None for the stated mathematical rate; operational channel capacity is not asserted |

## Algorithms and verification claims

The nine-reading certificate is a finite Lean proof, separate from the
general distance theorem. `modulo30_nine_distance` reduces the actual
sampling matrix to its nine explicit rows. It checks the lower bound for
every nonzero vector in $(\mathbb Z/30\mathbb Z)^2$ and checks that $(0,15)$
attains weight six. The Lean kernel audits the resulting proof term; this
uses ordinary `decide`, not native computation as an extra axiom. The
general theorem then turns distance six into the stated damage thresholds.

| Manuscript location | Claim | Current evidence | Remaining work |
| --- | --- | --- | --- |
| Reference algorithms | Consecutive-word syndrome equations are necessary and sufficient for consistency | Lean: `consecutive_syndrome_iff_record` in `Algorithms.lean`; supplied exhaustive test 26 over 9,350 short words | None for the mathematical criterion; Python implementation correspondence remains part of software review |
| Reference inverse | Extended Euclidean recovery returns the unique state for an attained injective record; it checks the entire supplied word | Mathematical inverse and consistency proved in `Fibres.lean`; closed `backward` coordinates, `sequence_pair` arithmetic, [[PUB02 - Labelled schedule and replay proof\|sorting/replay]], [[PUB02 - Bezout loop implementation proof\|nonnegative Bézout loop]], [[PUB02 - Validated exact recovery wrapper proof\|mathematical return path]], [[PUB02 - Exact recovery outcome proof\|three-way scheduled result contract]], [[PUB02 - Typed input validation proof\|ordinary tagged finite-list validation]], and [[PUB02 - Sorted labelled recovery bridge proof\|validated caller-order to scheduled-record bridge]] Lean checked; [[PUB02 - Exact recovery control-flow audit\|source-order branch audit]] and 2,140 independently enumerated source outcomes checked in a bounded domain; supplied methods 04–08, 21 | Prove unrestricted Python object/exception refinement; standalone negative Bézout inputs remain outside the checked domain |
| Damage decoder | Exhaustive search returns one state only if exactly one candidate fits; its stated cap is $10^6$ states | [[PUB02 - Decoder contract proof\|Lean typed validation, row, zip, cap and search proof]] for tagged finite inputs; 45,680 independent source-bound comparisons, 24 cap controls and 13 invalid-input controls in `verification/pub02-decoder-audit.json`; ten Python-object boundary controls in `verification/pub02-decoder-object-boundary.json`; supplied tests 17–24 | Full Python-semantics/source-to-Lean refinement on unrestricted inputs and independent software review remain open |
| Distance implementation | Trial division, projective-period search, list buckets, lifted witness and optimal-distance integer expression implement their typed mathematical formulas | [[PUB02 - Trial division implementation proof\|prime factors]], [[PUB02 - Distance helper rank search proof\|rank search]], [[PUB02 - Distance bucket and witness proof\|distance and witness]] and [[PUB02 - Optimal distance runner proof\|optimum runner]] Lean checked; bounded source audit: 249 factor outputs, 368 ranks, 56 composite rejections, 1,887 distances, 1,887 witnesses, 1,440 optimum settings and six validation controls | Unrestricted Python object/exception and `Counter` runtime semantics; independent review remains open |
| Test-suite counts | 26 methods, 621 fibre systems, 621 distance systems, 7,425 schedule comparisons, and other supplement counts | `verification/pub02-support-audit.json` maps all 28 archived counters to their source methods, matches normal/optimized values and fresh 26-method pass lists, and independently derives 13 loop-bound totals | None for count provenance; software correctness on unrestricted inputs remains a separate gate |
| Figure values | Two figures plot exact constructed residues and fibre counts | Independent recurrence enumeration checks all 19 CSV rows and source caption semantics; archived figure-ledger input and six output hashes match; both PNGs and [[PUB02 - Working PDF and build evidence\|working PDF pages]] visually inspected | Actual full-page viewing in Obsidian remains open |

## Finite data and count audit

Run `python3 tools/check_pub02_support.py` from the proof-tree root to recreate
`verification/pub02-support-audit.json`. The checker does **not** import the
paper's fast-doubling, fibre, distance or decoder implementation. It iterates
the recurrence directly and enumerates all 900 modulo-30 states for the
plotted schedules and damaged word. All ten sampling-figure row pairs and all
nine damaged-record rows match their CSVs. Only $(7,11)$ is within two
substitutions of the plotted received word.

For Table 2 it independently enumerates the complete state sets at primes
7, 11 and 19, obtaining respectively periods 16, 10, 18; ranks 8, 10, 18;
distances 14, 9, 17; and weight multiplicities $(0:1,14:48)$,
$(0:1,9:100,10:20)$, and $(0:1,17:324,18:36)$. These direct-enumeration
checks are independent of the paper's optimized routines. The separate Lean
certificates prove the same finite table entries from the defined sampled
records; neither method establishes a literature priority claim.

The same receipt maps each of 28 archived counters to its named test method.
The archived normal and optimized counters agree, and both fresh source-bound
26-method pass lists match the source method names. Thirteen domain totals,
including the 621 fibre/distance systems, 132,273 states, 131,652 nonzero
differences, 7,425 candidate schedules and 9,350 syndrome words, are
recomputed from the explicit loop bounds. Other archived counters retain
their execution provenance but were not independently rederived here.
Both supplied figure PNGs were inspected: labels, square/circle or cross/open
circle markers, and solid/dashed lines distinguish the series without relying
only on colour. Obsidian full-page visual QA remains open.

## Prose and provenance

The working main manuscript and its Obsidian reading copy use impersonal
scientific prose. Authorship, citations and contribution disclosures identify
provenance and are not personal appeals. The archived source supplement retains
one first-person phrase ("Our complete-period modulo-11 generator"). The
separately labelled [[PUB02 - Working PDF and build evidence|working supplement]]
replaces it with "The complete-period modulo-11 generator" and records the
exact source patch. Preserved originals and archived evidence remain intact.

The supplied source, its tests and the new Lean certificates have different
roles. The paper's infinite-family conclusions rest on the numbered proofs.
The finite table now has concrete Lean certificates. Software outputs still
need the implementation correspondence and review listed above. No whole-paper
completion is claimed.

[[PUB02 - Proof Package|PUB02 proof package]] · [[Proof standard|Evidence labels]]
