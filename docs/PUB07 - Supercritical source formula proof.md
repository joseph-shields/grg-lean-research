# PUB07 — supercritical source formula

**Source:** Section 4.1, “An explicit check away from the threshold,” Eq. (20). The exact Lean file is `Continuance/ReciprocalRadiation/SupercriticalHyperbolicBinding.lean`.

**Status:** Lean checks that the paper's hyperbolic squared-radius formula is exactly the exponential branch already used to prove Proposition 4.1, with the bang time made explicit. The equality holds for positive $m,k,\Lambda$; the expanding full-history interpretation uses the strict threshold $m\Lambda>9k^2/4$.

The paper sets $E=3k/(2\Lambda)$, $H=\sqrt{\Lambda/3}$, $r=4m\Lambda/(9k^2)$, $q=\sqrt r$ and $u=2H(t-t_B)$, then writes

$$
x(t)=a^2(t)=E(1-\cosh u+q\sinh u).
$$

For positive parameters, Lean proves the exact positive-root identity

$$
q=\frac{2\sqrt{m\Lambda}}{3k}.
$$

It also proves $r>1$ under the strict threshold. Expanding the hyperbolic functions gives

$$
x(t)=E+\frac{E(q-1)}2e^u-\frac{E(q+1)}2e^{-u}.
$$

The growing and decaying coefficients are proved equal to the checked branch's

$$
A=\frac{\sqrt{m\Lambda}-3k/2}{2\Lambda},\qquad
B=\frac{\sqrt{m\Lambda}+3k/2}{2\Lambda}.
$$

Thus the Lean theorem `supercritical_source_hyperbolic_eq_exponential` states, for every real $t_B,t$,

$$
x_{\rm source}(t;t_B)=E+A e^{2H(t-t_B)}-B e^{-2H(t-t_B)}.
$$

The separate [[PUB07 - Endpoint criterion proof|endpoint proof]] checks the positive expanding branch and both physical Friedmann equations after the bang under the strict threshold. This formula equality binds the paper's notation to that proof; it does not add an assumption about other cosmological metrics or about uniqueness of arbitrary solutions.

[[PUB07 - Proof Package|PUB07 package]] · [[PUB07 - A Global Consistency Test for Reciprocal Radiation Cosmologies|Working paper]].
