# PUB05 — four pre-rotations

**Result:** [[PUB05 - Two-Spin State Reconstruction from One-Spin Readout#Theorem 4.2 — Four pre-rotations are necessary and sufficient|Theorem 4.2]].
**Formal status:** Lean checked within the manuscript's stated model of first-spin unitaries represented by $SO(3)$ rotations. This includes universal zero- through three-setting physical obstructions, generic four-setting sufficiency, explicit identity and $x,y,z$ quarter-turn gates, and exact observation ranks $9,12,14,15$.

## Measurement contract

`preparedHistory R a b T` is the source's vector history after a fixed first-spin pre-rotation: it feeds $Ra$, $b$, and $RT$ into the already checked free-history formula. `prepared_history_equal_iff` states exactly what a complete vector history at one setting determines. The identity setting determines both marginals and the skew correlation record, so any remaining correlation difference is symmetric.

`PreparationUnitary.lean` defines the physical preparation $\rho\mapsto(V\otimes I)\rho(V^\dagger\otimes I)$. Its `PauliRepresents V R` hypothesis is the explicit matrix equation $V^\dagger\sigma_iV=\sum_jR_{ij}\sigma_j$, in the source's active rotation convention. Lean proves from this equation that the first marginal becomes $Ra$ and the correlation matrix becomes $RT$. Under $V^\dagger V=I$, it also proves that the second marginal stays $b$, positivity and unit trace are preserved, the prepared density equals the source Bloch expansion with coefficients $(Ra,b,RT)$, and every swap-evolved first-spin matrix trace equals `preparedHistory`. The source defines an allowed preparation as a unitary represented by $R\in SO(3)$; the unitarity, Pauli representation and proper rotation properties appear as explicit Lean hypotheses for arbitrary allowed settings.

`QuarterUnitary.lean` supplies the four concrete gates needed for existence: the identity and $V_x,V_y,V_z$ for positive $\pi/2$ turns. Lean checks $V_j^\dagger V_j=I$ and all three Pauli conjugation equations for each gate against the exact `rotationAbout` matrices. The three axes are proved unit and linearly independent. `four_unitary_physical_histories_injective` then concludes equality of arbitrary positive trace-one two-spin states from equality of the actual four matrix-trace histories.

## Why four settings suffice in this model

For each of three unit axes $n_j$ and angles with $\sin\theta_j\ne0$, Lemma 4.1 makes an invisible symmetric difference satisfy

$$Sn_j=(\operatorname{tr}S)n_j.$$

`three_independent_axes_force_zero` proves that if these axes are linearly independent, then $S=0$. It puts them in the columns of a matrix, uses its nonzero determinant to conclude $S=(\operatorname{tr}S)I_3$, and traces this equality to force $\operatorname{tr}S=0$. `four_prepared_histories_injective` combines this with the identity free-history classification. `four_prepared_physical_states_injective` then uses the Pauli-product Bloch expansion to prove equality of arbitrary positive unit-trace two-spin density matrices from equality of all four prepared histories.

## Why three arbitrary proper settings fail

`exists_nonzero_common_normal` uses rank-nullity to choose a nonzero vector $k$ perpendicular to two relative rotation axes, even if the axes coincide. The manuscript uses $I_3-2kk^T$ for unit $k$. Lean avoids a normalization step and constructs the equivalent scaled direction

$$S=\|k\|^2I_3-2kk^T.$$

`two_axis_witness_symmetric`, `two_axis_witness_trace`, and `two_axis_witness_nonzero` establish that this is a nonzero symmetric matrix with trace $\|k\|^2$. For either axis $n_j$, $Sn_j=(\operatorname{tr}S)n_j$. `angle_hidden_of_trace_axis` applies Lemma 4.1 at every angle, including identity and half-turn endpoints. Thus `two_axis_hidden_obstruction` gives a nonzero difference hidden by identity and both rotations.

`three_relative_preparations_noninjective_physical` first proved this when the relative rotations were supplied in Rodrigues form. The unconditional `three_preparations_noninjective_physical` now proves it for **any** three proper rotations. It does not need an angle for either relative rotation.

`three_unitary_preparations_noninjective_physical` transfers this obstruction to the actual first-spin unitary operations and matrix-trace histories for any three allowed represented gates. The one- and two-setting physical gate variants are checked as well; zero settings need no readout relation. The physical transfer uses the exact Pauli representation premise and no numerical approximation.

For each relative rotation $Q_j=R_jR_0^T$, `proper_rotation_exists_unit_axis` gives a fixed unit axis $n_j$. `exists_nonzero_common_normal` gives nonzero $k$ perpendicular to both. Put $q=\|k\|^2$ and $S=qI_3-2kk^T$. To show $\operatorname{cvec}(Q_jS)=0$ for an arbitrary proper $Q_j$, `RotationFrame.lean` uses the invertible frame $F=(n_j,k,n_j\times k)$. Lean proves

$$\det F=q,\qquad F^TF=\operatorname{diag}(1,q,q),\qquad SF=F\operatorname{diag}(q,-q,q).$$

The matrix $\widehat Q_j=F^{-1}Q_jF$ fixes the first basis vector, preserves this diagonal Gram matrix and has determinant one. Its last two coordinates therefore form a proper planar rotation with rows $(a,-b)$ and $(b,a)$. The weighted product $F^TQ_jSF$ is symmetric by direct multiplication, and invertibility of $F$ gives $(Q_jS)^T=Q_jS$. By `oriented_correlation_zero_iff_symmetric`, the prepared history cannot see $S$ at either additional setting. Transporting it back through $R_0^T$ and applying the checked positive-state construction gives two **distinct positive, unit-trace density matrices** with the same complete histories at all three settings.

## Zero, one and two settings

`proper_rotation_sub_one_det_zero` proves that every proper real $3\times3$ rotation has eigenvalue $1$: orthogonality and determinant one make $\det(R-I_3)$ equal to its own negative in odd dimension. `proper_rotation_exists_unit_axis` then extracts and normalizes a nonzero fixed vector. The same argument applies to the relative rotation $R_1R_0^T$ of two proper preparations.

For one setting, a transported nonzero symmetric correlation matrix is invisible. For two settings, let $n$ be the relative rotation's fixed unit axis and put $S=nn^T$. The matrix is nonzero and symmetric, and $(R_1R_0^T)S=S$. Transporting $S$ back through $R_0^T$ gives a nonzero correlation difference invisible at both settings. `one_preparation_noninjective_physical` and `two_preparations_noninjective_physical` turn these differences into distinct positive trace-one states with identical complete histories. `zero_preparations_noninjective_physical` records the immediate no-measurement case. The two-setting theorem needs no axis-angle representation.

## Quarter-turn coordinate ladder

For the source's order $x,y,z$ and quarter-turn angle, Lean checks the hidden symmetric normal forms. Unlisted mixed entries vanish:

| Settings after identity | Hidden symmetric matrix | Free parameters |
| --- | --- | ---: |
| None | Arbitrary symmetric $3\times3$ matrix | 6 |
| $x$ | $S_{xx}=t,\ S_{yy}=p,\ S_{zz}=-p,\ S_{yz}=q$ | 3 |
| $x,y$ | $\operatorname{diag}(t,t,-t)$ | 1 |
| $x,y,z$ | $0$ | 0 |

`x_quarter_turn_hidden_normal_form`, `xy_quarter_turns_hidden_normal_form`, and `xyz_quarter_turns_hidden_zero` prove these shapes; the one-axis and two-axis parameter maps are injective. The new `observationMap` is a linear map on all fifteen real Bloch coefficients. It records both three-component marginals and one oriented correlation vector for each selected preparation. `observation_eq_iff_prepared_histories` proves that, when the list starts with identity, equality of these finite records is exactly equality of the complete vector history at every setting.

`observation_rank_of_kernel_parameters` turns each explicit kernel parameterization into a finrank equation by a linear equivalence and rank–nullity. `identity_observation_finrank`, `identity_x_observation_finrank`, `identity_xy_observation_finrank`, and `identity_xyz_observation_finrank` prove the source's successive identifiable dimensions **$9,12,14,15$**, respectively. The first three have kernel dimensions $6,3,1$; the fourth has zero kernel and full rank $15$. These are statements about the full fifteen-coordinate observation maps, not counts inferred from a table.

## Scope and further review

The manuscript quantifies over **every** collection of at most three allowed $SO(3)$ represented preparations. Lean checks each cardinality from zero through three for actual physical readouts and proves four-setting sufficiency for arbitrary supplied independent nondegenerate represented gates. The explicit quarter-turn gates witness that four such settings exist. A converse classification of unconstrained two-by-two unitaries is outside the manuscript's allowed-setting definition. Independent specialist review and actual full-page Obsidian visual QA remain open as separate evidence gates.

The source statement, bound declarations, and remaining subclaims are recorded in `claim-registry.json`. The current full verification receipt is in `verification/current-proof-receipt.json`.

[[PUB05 - Proof Package|PUB05 package]] · [[Proof standard|Evidence labels]]
