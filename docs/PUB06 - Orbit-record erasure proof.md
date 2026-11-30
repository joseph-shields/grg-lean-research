# PUB06 — orbit-record erasures

**Corollary 5.2 is Lean checked within the manuscript's exact normalized tangent-readout model.** Lean proves the three-axis recovery boundary, all six printed worst-subset smallest information eigenvalues, and the stated error bound for the least-squares inverse recomputed from retained noisy tangent readings. The supplement's complete triple characteristic polynomials are separately Lean checked for all twenty actual source triples in [[PUB06 - Triple orientation classes proof]].

[[PUB06 - Quadrupole Recovery from Orbital Precession#Corollary 5.2 — Exact erasure boundary and stability|Source corollary]] · [[PUB06 - Proof Package|Paper proof map]].

## Why three axes recover the tensor

The six normalized axes are exactly the manuscript's golden-ratio directions, as checked for Theorem 5.1. For any distinct pair, `ico_distinct_axis_dot_sq` proves that their squared dot product is $1/5$. Thus no pair is orthogonal, and the plane-normal graph on any three distinct axes is connected.

For three selected axes, the Gram determinant is

$$1+2abc-a^2-b^2-c^2,$$

where $a,b,c$ are the three pairwise dot products. Each square is $1/5$, so the determinant is $2/5+2abc>0$. `ico_three_axes_span` proves this inequality for every injective choice of three axes and deduces that they span three-space. `ico_three_distinct_planes_recover` then applies the checked Theorem 3.1 criterion to the **actual tangent plane-readout map**. Hence every STF tensor is uniquely determined by these three readings.

`ico_two_planes_do_not_recover` uses a separate dimension argument: two selected axes span at most a two-dimensional subspace, so the same actual plane-readout map has a nonzero STF kernel. The result holds even if the two selected axes coincide.

`ico_small_retained_zero_information` strengthens this to every retained **set** of at most two printed axes. The unit-normal kernel construction gives a nonzero STF tensor whose actual retained tangent readings all vanish. Its Frobenius square is proved strictly positive; every retained reading energy is a sum of nonnegative vector squares. `icoRetainedInformationOperator` is a linear operator built from the physical plane readout and its adjoint; `ico_small_retained_zero_eigenvalue` proves that the kernel tensor is its zero eigenvector. Thus zero is the least information eigenvalue for each one- or two-axis subset.


## Exact five-retained sensitivity

`icoRetainedEnergy` sums the squared **actual tangent readings** on a selected set. `ico_retained_erased_energy` proves that retained and omitted energies add to the six-axis tight-frame total $(6/5)\lVert Q\rVert_F^2$. `ico_retained_information_trace` checks that a retained set of $k$ unit-normal planes has information trace $k$.

For each printed axis, `ico_one_plane_energy_le_half_frobenius` proves that its reading energy is at most $\lVert Q\rVert_F^2/2$. The proof expands the STF tensor in five coordinates and gives sums of squares for the three possible coordinate-plane positions. Removing one axis therefore leaves at least $(6/5-1/2)\lVert Q\rVert_F^2=(7/10)\lVert Q\rVert_F^2$.

The bound is sharp for **every** erased axis. `icoErasureTangent` specifies a unit tangent vector; `icoErasureTensor` is its symmetric outer product with that axis. Lean checks that this tensor has Frobenius square $1/2$ and omitted-plane reading energy $1/4$. `ico_five_retained_min_sensitivity` packages the universal $7/10$ Rayleigh bound and this nonzero equality witness. Thus the five-retained source value is established exactly, without relying on the numerical subset check.

## Subset-spectrum cross-check

### Three retained planes: exact minimum and class evidence

`IcosahedralThreePlaneCoordinates.lean` defines the defect between the energy of three **actual tangent readings** and $(3/5-1/\sqrt5)\lVert Q\rVert_F^2$. Its generic bridge proves that a nonnegative coordinate defect is precisely a physical lower bound on retained sensitivity.

Four representative retained triples have entrywise Lean-checked positive-weight rank-one matrix factorizations: printed axes (1,2,3), (1,2,5), (1,3,5) and (1,3,6). The first and last representatives attain the proposed minimum. For (1,3,6), the equality tensor has five-coordinate vector $(0,0,-1,1,-1)$ and Frobenius square $6$. `IcosahedralThreePlaneSymmetry.lean` carries lower-bound certificates through cyclic coordinate relabeling and a sign flip. `IcosahedralThreePlaneAll.lean` lists all twenty labeled subsets and proves by finite decision that the list is exhaustive. `ico_all_three_retained_min_sensitivity` gives the universal sharp $3/5-1/\sqrt5$ result.

`tools/pub06_three_plane_exact.py` separately computes all twenty defects over exact rational pairs $a+b\sqrt5$. It checks each $LDL^T$ identity and nonnegative pivots, ten positive-norm equality witnesses, and the manuscript supplement's two factored characteristic-polynomial classes. The complete certificate is in `verification/computations/PUB06-three-plane-exact.json`. Lean proves the minimum through its own four representative matrix factorizations; it does not check the Python algorithm or yet prove the full characteristic-polynomial classification.

### Four retained planes: exact arithmetic and formal boundary

`IcosahedralFourPlaneCoordinates.lean` proves that each five-by-five coordinate information matrix has the quadratic form of the **actual tangent reading**. It also proves that the defect matrix $(8/5)H-E_i-E_j$ represents $(4/5)\lVert Q\rVert_F^2$ minus the energy on the two erased axes, where $H$ is half the Frobenius Gram matrix. This binds the coordinate calculation to the physical readout.

For erased printed axes 1 and 2, `ico_first_erased_pair_defect_sos` expresses that defect as a sum of four nonnegative squares. `ico_first_erased_pair_four_retained_min_sensitivity` proves the retained $2/5$ lower bound and exhibits a positive-norm tensor attaining it. The generic `ico_four_retained_energy_eq_defect` and `ico_four_retained_min_of_defect_certificate` connect any two-axis defect certificate to its actual retained readings and a sharp witness.

`IcosahedralFourPlaneSameFamily.lean` verifies a cyclic relabeling of the STF coordinates and all six plane energies. It transports the first pair's nonnegative defect to erased printed pairs (3,4) and (5,6), and checks separate positive-norm zero witnesses.

For a representative cross-family erasure, printed axes (1,3), `IcosahedralFourPlaneCross.lean` checks **each entry** of its five-by-five defect matrix against the actual plane information matrices. Four explicit rank-one terms then reproduce that matrix exactly, giving a sum of four squares with positive rational weights. Lean checks a concrete zero-defect tensor with Frobenius square $640$. This proves the sharp $2/5$ value for that pair without importing the Python factorization.

`IcosahedralFourPlaneAllPairs.lean` proves that cyclic coordinate relabeling and a coordinate sign flip preserve the physical defect and Frobenius norm. The inverse coordinate maps transport a positive-norm zero witness as well as the lower bound. Those two symmetries and pair reversal cover the other eleven cross-family pairs; Lean checks the finite case split for every ordered distinct pair. `ico_all_four_retained_min_sensitivity` is the **universal sharp $2/5$ four-retained theorem**.

`tools/pub06_four_plane_exact.py` independently uses rational pairs $a+b\sqrt5$ to check all fifteen defect matrices. For each erased pair, exact $LDL^T$ reconstruction has nonnegative diagonal entries and one zero pivot. The program also verifies a nonzero null vector, its positive Frobenius square and equality at retained sensitivity $2/5$. The full matrices and witnesses are in `verification/computations/PUB06-four-plane-exact.json`. This is a separate exact arithmetic cross-check; Lean proves the same four-retained claim through its own matrix and symmetry certificates, without certifying the Python algorithm itself.

### All retained subsets

`tools/pub06_erasure_spectra.py` constructs the six source axes and five Frobenius-orthonormal STF basis matrices independently of Lean. For each axis it forms the actual tangent-projection reading matrix, then enumerates every nonempty retained subset. Its 63 float64 spectra agree with the printed worst-minimum table to a maximum absolute residual of $2.78\times10^{-16}$. The full $k=3,4,5,6$ spectral patterns agree to $7.77\times10^{-16}$. Inputs, every subset spectrum, source hash and numerical limits are recorded in `verification/computations/PUB06-erasure-subsets.json`.

The float64 enumeration is a numerical cross-check. Lean proves the one- and two-retained zero eigenvalue and the sharp worst-three-retained $3/5-1/\sqrt5$, four-retained $2/5$, five-retained $7/10$ and six-retained $6/5$ values as **physical information-operator eigenvalues**. `ico_retained_sharp_rayleigh_is_eigenvalue` proves a general bridge: for this symmetric physical operator, a positive-norm tensor attaining a universal Rayleigh lower bound solves its eigenvector equation. `ico_all_recoverable_eigenvalues_lower` proves no eigenvalue of any recoverable retained subset lies below its row's coefficient; exact witnesses attain each row. `ico_worst_information_eigenvalue_table` assembles the complete worst-subset statement, and `ico_worst_retained_minimum_source_table` checks the six printed constants, including the $3/5-1/\sqrt5$ radical identity. The complete five-eigenvalue spectrum of each triple is checked in the separate [[PUB06 - Triple orientation classes proof|supporting proof]].

## Recomputed least-squares inverse and error bound

`IcosahedralLeastSquares.lean` constructs the linear information operator from the **actual retained tangent readouts** and proves its Frobenius pairing equals the summed reading pairing. The exact lower bounds above make that operator invertible whenever at least three axes remain. The inverse is recomputed for each chosen subset; it is not the six-axis formula applied to zero-filled data.

For retained tangent-plane error vectors $e_i$, the inverse applied to their adjoint sum gives a correction $D$. `icoRetainedLeastSquaresEstimator` is defined solely from the selected noisy readings; `ico_retained_estimator_noisy_eq` proves it equals $Q+D$ in the data model. Lean proves its normal equation and that it minimizes the squared residual among **all** STF tensors. Cauchy–Schwarz on the retained vector components then gives

$$
\lVert D\rVert_F\le
\frac{\lVert e\rVert_{\mathrm{retained}}}
{\sqrt{\lambda_{\min}^{\mathrm{worst}}(k)}}
\quad (k=3,4,5,6).
$$

The Lean theorem `ico_retained_estimator_error_bound` states this for the data-only estimator with square roots of the exact Frobenius and Euclidean squared norms; `ico_retained_estimator_least_squares` proves minimization. Errors are tangent vectors because the normalized plane-turn records live in tangent planes. The result concerns the exact linear model, not physical calibration or observational validation. `ico_corollary_5_2` packages the complete numbered statement.

Integrated Lean entry point: `Continuance.lean` imports the erasure, four-retained, three-retained, small-retained, least-squares and retained-eigenvalue proof modules. The current verifier receipt records the build, source binding and transitive axiom audit. Real observational noise and independent specialist review remain separate.
