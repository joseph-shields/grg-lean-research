# PUB04 — class preparation and exact inverse

**Result:** [[PUB04 - Positive Source-Pair Preparations for Separating Screened Field Responses#Proposition 4.1 — Class preparation and exact inverse|Proposition 4.1]].
**Formal status:** Lean-checked for the named Proposition 4.1 on the supplied 240-root graph. Lean proves the concrete joint preparation, exact inverse, weighted orthogonal coordinates and all five graph projector identities. Independent specialist mathematical review remains open.

## Uniform-marginal class preparation

Let $N$ be the number of labels. Each label has $n_s>0$ partners in relation class $s$, both as a first and as a second label. For any nonnegative class probabilities $p_s$ summing to one, assign each pair

$$\Pi_{ij}=\frac{p_{s(i,j)}}{Nn_{s(i,j)}}.$$

Lean groups a row sum by relation class. Each class contributes $n_s\cdot p_s/(Nn_s)=p_s/N$, so the row marginal is $1/N$; the same count assumption gives the column marginal. Every entry is nonnegative, and summing all rows gives total mass one. `class_preparation_is_uniform_joint_law` checks all these claims. The paper's populations $n=(1,56,126,56,1)$ have positive entries and sum to 240; Lean checks both arithmetic facts. The general theorem states these count hypotheses explicitly. `root_class_preparation_and_exact_inverse` discharges them using the checked counts of the supplied 240-root relation.

## Exact root data and the first row

`RootGeometry.lean` stores each of the supplied 240 doubled-coordinate roots as one base-5 natural. `tools/generate_pub04_root_geometry.py --check` compares the generated Lean geometry and connectivity files byte for byte with fresh renderings of `sources/PUB04/data/roots_doubled.csv`. Lean's kernel checks that the array has 240 entries, the codes are distinct, every decoded root has doubled squared norm eight, and the five relation populations seen from root zero are exactly $(1,56,126,56,1)$. `RootGeometryBridge.lean` identifies this population vector with the finite class algebra and proves relation symmetry. `tools/generate_pub04_root_regularities.py --check` source-binds fifteen 16-row Lean certificates; `RootClassRegularity.lean` combines them into all-row counts $(1,56,126,56,1)$, derives all-column counts by symmetry, and proves degree 56 at every root. `RootConnectivityProof.lean` separately proves all-pairs connectivity from checked parent edges.

`tools/generate_pub04_root_diagonal.py --check` source-binds another fifteen 16-row certificates. Their Lean assembly proves that relation class zero contains exactly the equal-label pairs among all 57,600 ordered pairs. Define the five printed table matrices by $T_l(i,j)=c_l(s(i,j))/240$. `RootProjectorEntries.lean` proves $\sum_lT_l=I$, symmetry, $T_0(i,j)=1/240$, $T_l(i,i)=d_l/240$, $\operatorname{tr}T_l=d_l$, and the expected row and column sums. `RootReflectionOrbit.lean` extends fifteen checked root-zero intersection certificates to every ordered pair by eight coordinate-verified root reflections and a checked 240-root orbit. `RootProjectorActual.lean` then proves $T_lT_m=\delta_{lm}T_l$, $LT_l=\lambda_lT_l$, and $L=\sum_l\lambda_lT_l$ for the actual graph, with $\lambda=(0,28,48,58,60)$. Their checked traces are $d=(1,8,35,112,84)$; for finite-dimensional idempotents, trace equals rank. An explicit `Matrix.rank` theorem for each sector has not been added.

## The checked level-28 sector

`tools/generate_pub04_coordinate_eigen.py --check` source-binds fifteen 16-root Lean certificates showing that each of the eight doubled-coordinate signals has adjacency eigenvalue $28$. `RootCoordinateSpectral.lean` proves the corresponding Laplacian eigenvalue $28$ for the actual $56I-A_1$ graph. It also checks the exact $8\times8$ coordinate Gram matrix $X^\mathsf TX=240I_8$ and proves the eight coordinate signals independent by an explicit left inverse.

`tools/generate_pub04_first_table.py --check` source-binds fifteen more 16-root certificates showing the printed level-28 coefficients equal every doubled-root inner product. `RootFirstProjector.lean` then proves $T_{28}=XX^\mathsf T/240$, $T_{28}^2=T_{28}$ and $LT_{28}=28T_{28}$ in Lean. Symmetry and diagonal trace eight were already checked. The factorization and Gram identity identify its image with the eight independent coordinate signals, giving the source sector dimension eight. The remaining sectors and cross-products follow from the checked all-root intersection table.

[[PUB04 - Root intersection symmetry proof|Root intersection and symmetry bridge]] gives the kernel-checked root-zero table, eight Lean-verified reflections, all-root orbit transport and unconditional projector identities. An exact Python scan independently checks all 57,600 ordered root pairs.

## Exact inverse and weighted coordinates

For an arbitrary real coefficient vector $F$, let $Y_s=\sum_l c_l(s)F_l$, $w_s=n_s/240$, $d_l$ be the listed rank, and $a_l(s)=w_sc_l(s)/d_l$. From the weighted table identity

$$\sum_s w_sc_l(s)c_m(s)=d_l\delta_{lm},$$

finite sum interchange gives $\sum_s a_l(s)Y_s=F_l$. `class_inverse_recovers_coefficients` checks this for a general finite table. `root_class_table_weighted_orthogonality` checks all 25 instances of the exact integer table printed in the manuscript, by exact rational arithmetic. `root_class_inverse_recovers_coefficients` then certifies its five inverse rows for every real response vector.

Define $O_{ls}=\sqrt{w_s/d_l}\,c_l(s)$, $x_s=\sqrt{w_s}Y_s$ and $z_l=\sqrt{d_l}F_l$. Lean checks the displayed square-root formula, $OO^{\mathsf T}=I_5$ and $Ox=z$ in `root_class_weighted_transform_orthogonal` and `root_class_weighted_coordinates`. Thus the inverse has Euclidean condition number one in these declared weighted coordinates. This does not state a condition number for an arbitrary physical noise model.

## Source binding and scope

The source-bound generators are checked byte for byte against the supplied CSV. Lean checks their finite assertions with `decide`, then proves the orbit transport and matrix deductions symbolically. The proposition concerns the exact finite root graph and its class-response model; no physical preparation or measurement is claimed. Earlier failed whole-table experiments remain recorded under `experiments/`.

[[PUB04 - Proof Package|PUB04 package]] · [[Proof standard|Evidence labels]]
