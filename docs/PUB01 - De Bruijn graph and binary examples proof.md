# PUB01 — de Bruijn graph and binary examples

**Source:** frozen `paper.tex`, lines 455–467. **Status:** the general graph, directed route, Euler circuit, cyclic digit reading and both printed binary examples are Lean checked.

## The graph the source constructs

For base $\beta>1$ and order $m=w+1$, let vertices be the $\beta^w$ padded words of width $w$ and edges the $\beta^{w+1}$ padded words of width $w+1$. The edge runs from its prefix (integer division by $\beta$) to its suffix (remainder modulo $\beta^w$). `debruijnPrefix`, `debruijnSuffix`, `debruijnOutgoing` and `debruijnIncoming` give these actual finite objects and both edge constructors. Explicit equivalences between each incident-edge fibre and the $\beta$ symbols prove **exactly $\beta$ outgoing and $\beta$ incoming edges** at every vertex.

For any source and target vertices, `debruijn_target_route` pads the target to exactly $w$ base-$\beta$ digits and appends those symbols along actual outgoing edges. The endpoint is the target. Its proof uses Mathlib's padded base digits and an exact modular fold identity; `debruijnPath_val` connects that arithmetic to the graph edge constructors. `debruijn_path_has_walk` records the actual edge list, so reachability is a graph statement rather than only an arithmetic endpoint equation.

`finite_directed_euler_circuit` proves the finite directed Euler construction used in the manuscript. It represents a walk by its ordered edge list and proves its net outgoing flow at a vertex equals the start indicator minus the finish indicator. Among trails that never repeat an edge, it chooses one of maximum length. In a balanced graph the trail must close: if it ended elsewhere, its final vertex would have an unused outgoing edge, contradicting maximality. Removing any closed trail leaves a balanced residual graph. If the first circuit touches a vertex with an unused outgoing edge, a residual closed trail can be spliced there, making a longer trail without repeats. Reachability ensures an unused edge would be reachable from the start, so this splicing contradiction forces the maximal circuit to contain **every edge**. This argument also covers parallel directed edges and loops because edges have their own identities.

`debruijn_euler_circuit` applies that theorem to the padded-word graph for every $\beta>1$ and every width $w\geq0$. It produces a closed sequence of distinct $m$-digit edge labels and proves every $m$-digit word appears in it. Consecutive labels overlap because the suffix of one edge is the prefix of the next, including the closing step.

The digit string is the list of final base-$\beta$ digits of those ordered edges. For a circular window beginning at position $i$, `cyclicDigitWindowValue` rotates that list to $i$, takes $m=w+1$ digits and reads them with the first digit most significant. `debruijn_edge_step` shows that overlapping edges update the running window value by appending the next digit. `debruijn_walk_window_getElem` proves that any $m$ consecutive edge digits read as their final edge label. Rotating the closed walk handles windows crossing the end of the list. Precisely, `debruijn_circuit_window_eq_shifted_edge` identifies the window at $i$ with the circuit edge at position $(i+w)\bmod\beta^m$. This fixed rotation preserves distinctness and coverage. `debruijn_digit_cycle` therefore produces a **single cyclic digit list of length $\beta^m$** with every $m$-digit word occurring as a circular window exactly once, including order one.

For the **actual constructed digit list**, `debruijn_digit_cycle_no_short_period` proves that no positive rotation shorter than its length preserves the list: such a rotation would repeat its circular windows, contradicting their injectivity. The earlier `complete_windows_length`, `complete_windows_no_short_shift` and `cyclic_windows_forbid_digit_shift` give conditional forms for other cycles. To realize the constructed list as a rational remainder stream, Lean excludes the all-maximal expansion: if its padded integer were $\beta^L-1$, digit representation uniqueness would make every digit $\beta-1$, hence every rotation would preserve the list. The checked shorter-period result rules that out. `debruijn_digit_cycle_rational_realization` therefore proves $W<\beta^L-1$ for $L=\beta^m$ and applies `rational_word_realization` to the canonical starting remainder $W$. Its fraction is $W/(\beta^{\beta^m}-1)$, and the actual period-$L$ quotient word is $W$.

## Order three: $23/255$

Lean checks that starting with remainder 23, doubling modulo 255 returns to 23 after eight distinct states and prints the padded digits `00010111`. Its eight circular three-bit windows, in source order, are

$$000,001,010,101,011,111,110,100.$$

They are exactly the eight binary words of width three, each once. `binary_order_three_cycle`, `binary_order_three_printed_word`, `binary_order_three_digits`, `binary_order_three_windows` and `binary_order_three_windows_complete` bind the figure to the actual remainder machine.

## Order four: $2479/65535$

The same checks give the sixteen distinct states and the printed padded digits `0000100110101111`. Its sixteen four-bit windows have integer values

$$0,1,2,4,9,3,6,13,10,5,11,7,15,14,12,8,$$

which are every value from 0 through 15 exactly once. The order-four Lean declarations check the recurrence, word and windows.

`tools/pub01_debruijn_examples_exact.py` independently parses the frozen manuscript's two printed fractions and binary words, plus all eight figure window labels. It recomputes both quotient/remainder streams and all **8 + 16** cyclic windows with Python integers. The full verifier reruns the script and checks a receipt tied to the frozen manuscript SHA-256. These concrete examples also check that the paper's chosen cycles match their printed fractions and figure labels; the general existence theorem does not prescribe either displayed cycle.

| Source clause | Evidence and status |
| --- | --- |
| Edge prefix/suffix and exact in/out-degree | `debruijnPrefix`, `debruijnSuffix`, `debruijn_outdegree`, `debruijn_indegree` — Lean checked |
| Target-symbol route for every $\beta,m$ | `append_target_digits_reaches`, `debruijn_target_route` — Lean checked |
| Euler circuit for every $\beta,m$ | `finite_directed_euler_circuit`, `debruijn_euler_circuit` — Lean checked |
| Circular digit windows from the general circuit | `debruijn_circuit_window_eq_shifted_edge`, `debruijn_digit_cycle` — Lean checked, including wraparound |
| Constructed cycle length and no shorter circular shift | `debruijn_digit_cycle`, `debruijn_digit_cycle_no_short_period` — Lean checked |
| General de Bruijn rational realization | `debruijn_digit_cycle_rational_realization` — Lean checked for the constructed word and printed denominator |
| Both printed binary streams and all windows | `binary_order_three_*`, `binary_order_four_*`, plus `PUB01-debruijn-examples-exact.json` — checked |

**Code:** `Continuance/NumberOcean/DirectedEuler.lean` and `Continuance/NumberOcean/DeBruijnExamples.lean`. Independent mathematical review and native Obsidian visual inspection remain open.

[[PUB01 - Supporting claim inventory|Supporting inventory]] · [[PUB01 - Eventually periodic series and endpoint proof|Repeating-word fractions]] · [[PUB01 - Proof Package|PUB01 result map]]
