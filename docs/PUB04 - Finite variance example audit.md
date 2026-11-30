# PUB04 — finite label-mixing variance example

**Source:** current working PUB04 `paper.tex`, lines 366–406. **Evidence level:** source-hashed finite model calculation, separately from the Lean theorem for continuous class allocation. The numbers below describe synthetic source responses, not observed readout noise.

[[PUB04 - Proof Package|Numbered results]] · [[PUB04 - Class allocation and covariance proof|General allocation theorem]] · [[PUB04 - Unnumbered assertions inventory|Source-line map]]

At $R=0.2$ the paper gives equal-sign-count coefficients $M\operatorname{Var}(\widehat F_{58})\approx2.23165$ for the balanced pair and $0.0371905$ for the optimal cancelling pair. Instrumental noise is set to zero. The relevant finite calculation is

$$
M\operatorname{Var}(\widehat F_{58})
=\frac{2}{D_{58}^{,2}}\left[\operatorname{Var}_{p^+}(Y_s)+\operatorname{Var}_{p^-}(Y_s)\right],
\qquad
\operatorname{Var}_{p}(Y_s)=\sum_s p_s(Y_s-\bar Y_p)^2.
$$

`tools/check_pub04_variance_example.py` reconstructs the five class populations from all **240** saved exact doubled root coordinates, reads the exact projector table and rational pair preparations, and recomputes the two finite-depth pinning attenuations with `Fraction`. It then evaluates the printed finite-source exponential and uniform-ball factors at **80 decimal digits** and calculates both variances independently of the supplied `filtering.py` variance function. It checks the saved endpoint values and the displayed rounding. The two coefficients are **2.231654346626…** and **0.037190464014…** at the shown precision; their ratio is about **60.0061**, rather than the square of the contrast gain. The full precision values and source/input hashes are in `verification/computations/PUB04-variance-example.json`, and `tools/verify.py` reruns the check.

The variance formula for independent class means and the continuous optimum remain [[PUB04 - Class allocation and covariance proof|Lean checked]] under their assumptions. This finite example uses high-precision numerical exponentials, not an interval certificate or a universal theorem about every readout distribution. Physical preparation and instrument variances remain external.
