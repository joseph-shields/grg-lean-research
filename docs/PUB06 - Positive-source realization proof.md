# PUB06 — positive-source realization

**Lemma 2.2 is Lean checked for the manuscript's continuous spherical density.** Lean proves strict positivity under the printed spectral-norm condition, fixed mass, zero dipole, and the exact quadrupole coefficient. A separate finite positive source gives an independent construction.

[[PUB06 - Quadrupole Recovery from Orbital Precession#Lemma 2.2 — Positive-source realization|Source lemma]] · [[PUB06 - Proof Package|Paper proof map]].

## Finite construction

Take nine unit directions: the three coordinate axes and, for each pair of axes, the two normalized sum and difference directions. Put equal masses at the two antipodal points of each direction on a sphere of radius $R>0$. If the pair's total mass is $w_k$, each point has mass $w_k/2$.

For a symmetric trace-free $A$, total mass $M>0$, and amplitude $\epsilon$, set $K=2M\epsilon/15$. The three axis-pair weights are $M/9+K A_{ii}$. The two diagonal-pair weights for axes $i<j$ are $M/9+K A_{ij}$ and $M/9-K A_{ij}$. The nine unperturbed weights $M/9$ have an isotropic second moment. The signed changes give the five entries of $A$ exactly.

Lean proves each direction has unit length, hence each point lies at radius $R$. Antipodal equality cancels the dipole pair by pair. Trace freedom makes the total pair mass $M$. With

$$Q=GR^2\sum_{k=1}^{9}w_k\left(d_kd_k^T-\frac I3\right),$$

the exact finite sum is

$$Q=GR^2 K A=\frac{2GMR^2\epsilon}{15}A.$$

The Lean theorem `finite_positive_source_local` supplies an explicit open amplitude neighborhood. Writing $B=\sum_{i,j}|A_{ij}|$, it takes $\delta=1/[2(1+B)]>0$. For every $|\epsilon|<\delta$, all 18 point masses are strictly positive; the mass, dipole and moment identities hold. This is a concrete finite proof of the lemma's existential source claim when a positive mass distribution may be atomic.

## Continuous spherical density

The manuscript chooses mass per solid angle,

$$\sigma(n)=\frac{M}{4\pi}[1+\epsilon n^T A n],$$

where $n=(\sin\theta\cos\phi,\sin\theta\sin\phi,\cos\theta)$ and $d\Omega=\sin\theta\,d\phi\,d\theta$ for $0\leq\theta\leq\pi$ and $0\leq\phi\leq2\pi$. Lean defines this two-dimensional coordinate integral directly. It proves that $n$ is a unit vector and that the total solid angle is $4\pi$.

The exact coordinate integrals give

$$\int n_i n_j\,d\Omega=\frac{4\pi}{3}\delta_{ij},\qquad
\int n_i n_j n_k\,d\Omega=0,$$

and the complete fourth-order identity

$$\int n_i n_j n_k n_l\,d\Omega
=\frac{4\pi}{15}(\delta_{ij}\delta_{kl}+\delta_{ik}\delta_{jl}+\delta_{il}\delta_{jk}).$$

The fourth identity covers every choice of the four indices. Contracting it with a symmetric trace-free $A$ gives $\int(n^TAn)(n_i n_j-\delta_{ij}/3)\,d\Omega=(8\pi/15)A_{ij}$. Lean uses the same density as the manuscript to prove total mass $M$, zero dipole, and

$$Q_{ij}=GR^2\int\sigma(n)(n_i n_j-\delta_{ij}/3)\,d\Omega
=\frac{2GMR^2\epsilon}{15}A_{ij}.$$

For every unit $n$, Lean proves $|n^TAn|\leq\lVert A\rVert_2$ using the Euclidean inner-product bound and the matrix operator norm. Hence the printed condition $|\epsilon|\lVert A\rVert_2<1$ makes $\sigma(n)$ strictly positive when $M>0$. The theorem `continuous_positive_source_local` gives the explicit sufficient neighborhood $|\epsilon|<1/(1+\lVert A\rVert_2)$ for every symmetric trace-free $A$.

The coordinate $d\Omega$ is explicit; equivalence to a separately defined spherical Haar measure is not asserted. The paper uses $d\Omega$ in its standard polar-coordinate sense, so this is the literal integral calculation needed here. The result constructs an exterior moment; it does not assert hydrostatic equilibrium or observational validation.

## Lean evidence

`Continuance/OrbitalQuadrupole/PositiveSource.lean` contains the finite construction. `ContinuousSphere.lean` contains the exact solid-angle moments. `ContinuousSource.lean` proves surface-integral linearity, the density's mass and dipole identities, fourth-moment contraction, the matrix operator-norm bound, and the assembled `continuous_positive_source_realization` and `continuous_positive_source_local` theorems. The build and transitive axiom audit are recorded in `verification/current-proof-receipt.json`.

## Scope boundary

The proof establishes the source density and its exterior moment in the exact mathematical model. Material equilibrium, noisy measurements and independent physical review are separate work.
