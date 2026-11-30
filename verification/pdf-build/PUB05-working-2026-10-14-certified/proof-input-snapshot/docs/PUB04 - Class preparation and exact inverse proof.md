# PUB04 — class preparation and exact inverse

**Result:** [[PUB04 - Positive Source-Pair Preparations for Separating Screened Field Responses#Proposition 4.1 — Class preparation and exact inverse|Proposition 4.1]].
**Formal status:** Partial for the paper's concrete root graph. Lean checks the complete finite class algebra, the exact displayed five-class table, and a conditional joint-preparation theorem. The link from all 240 explicit roots to the required relation counts and projector coefficients is still an open Lean obligation.

## Uniform-marginal class preparation

Let $N$ be the number of labels. Each label has $n_s>0$ partners in relation class $s$, both as a first and as a second label. For any nonnegative class probabilities $p_s$ summing to one, assign each pair

$$\Pi_{ij}=\frac{p_{s(i,j)}}{Nn_{s(i,j)}}.$$

Lean groups a row sum by relation class. Each class contributes $n_s\cdot p_s/(Nn_s)=p_s/N$, so the row marginal is $1/N$; the same count assumption gives the column marginal. Every entry is nonnegative, and summing all rows gives total mass one. `class_preparation_is_uniform_joint_law` checks all these claims. The paper's populations $n=(1,56,126,56,1)$ have positive entries and sum to 240; Lean checks both arithmetic facts. The general theorem still takes the actual row and column counts of the root relation as hypotheses.

## Exact inverse and weighted coordinates

For an arbitrary real coefficient vector $F$, let $Y_s=\sum_l c_l(s)F_l$, $w_s=n_s/240$, $d_l$ be the listed rank, and $a_l(s)=w_sc_l(s)/d_l$. From the weighted table identity

$$\sum_s w_sc_l(s)c_m(s)=d_l\delta_{lm},$$

finite sum interchange gives $\sum_s a_l(s)Y_s=F_l$. `class_inverse_recovers_coefficients` checks this for a general finite table. `root_class_table_weighted_orthogonality` checks all 25 instances of the exact integer table printed in the manuscript, by exact rational arithmetic. `root_class_inverse_recovers_coefficients` then certifies its five inverse rows for every real response vector.

Define $O_{ls}=\sqrt{w_s/d_l}\,c_l(s)$, $x_s=\sqrt{w_s}Y_s$ and $z_l=\sqrt{d_l}F_l$. Lean checks the displayed square-root formula, $OO^{\mathsf T}=I_5$ and $Ox=z$ in `root_class_weighted_transform_orthogonal` and `root_class_weighted_coordinates`. Thus the inverse has Euclidean condition number one in these declared weighted coordinates. This does not state a condition number for an arbitrary physical noise model.

## Remaining source binding

The imported theorem `class_preparation_and_exact_inverse` joins the preparation and table results, with explicit relation-count hypotheses. To promote the paper's concrete proposition to a Lean-checked result, verify the 240-root relation counts and bind the printed $c_l(s)$ values to $240(P_l)_{ij}$ for the spectral projectors of the exact root-graph Laplacian, including their listed ranks. The source package's exact Python checks support these facts but are not Lean certificates. A Lean `native_decide` experiment over the 240 source roots compiled, but its native-evaluation axioms failed the proof package's axiom audit. A kernel-checked `decide` attempt exceeded 5 GiB memory and was interrupted; a full-table eigenvalue attempt was also interrupted after 120 seconds of CPU time. The attempted code is retained under `experiments/`, outside the verified library. No formal root-geometry or projector certificate is claimed from it, and no physical preparation or measurement is claimed.

[[PUB04 - Proof Package|PUB04 package]] · [[Proof standard|Evidence labels]]
