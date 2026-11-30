# PUB05 — free first-spin readout class

**Result:** [[PUB05 - Two-Spin State Reconstruction from One-Spin Readout#Proposition 3.1 — Complete free-readout class|Proposition 3.1]].
**Formal status:** Lean checked against the numbered source statement. The five modules `FreeClass.lean`, `SwapHamiltonian.lean`, `DensityTrace.lean`, `PositiveWitness.lean` and `BlochCompleteness.lean` establish the coordinate, operator, trace, physical-state and hidden-direction parts. `SwapExponential.lean` proves the Hamiltonian exponential, cancellation of its global phase, and the complete classification for nonnegative elapsed times.

## What a free history contains

Write $a,b\in\mathbb R^3$ for the two marginal Bloch vectors and $T\in\mathbb R^{3\times3}$ for the correlations. The manuscript defines the oriented antisymmetric record

$$c(T)=\tfrac12(T_{zy}-T_{yz},\ T_{xz}-T_{zx},\ T_{yx}-T_{xy}).$$

`orientedCorrelation` uses exactly this sign and index order. The source's history map is represented by `freeHistory`:

$$a(\tau)=\frac{1+\cos\tau}{2}a+
\frac{1-\cos\tau}{2}b+\sin\tau\,c(T).$$

Lean checks directly that the phases $0,\pi,\pi/2$ return $a$, $b$, and $(a+b)/2+c(T)$ respectively. `free_history_three_phase_inverse` gives the exact inverse for $c(T)$. `free_history_equal_iff` proves two such histories agree at **every** phase exactly when their $a,b,c(T)$ agree. The use of all phases in the forward direction is stronger than needed; those three suffice.

## The hidden six coordinates

`oriented_correlation_zero_iff_symmetric` proves $c(T)=0$ exactly when $T^T=T$. `oriented_correlation_equal_iff_symmetric_difference` and `free_history_equal_iff_symmetric_difference` therefore identify the unobserved linear correlation changes as symmetric matrices, once the marginals agree.

`symmetricFromSix` builds every symmetric $3\times3$ matrix from the three diagonal and three upper-triangle entries. `symmetricCoordinates` recovers those six entries, and Lean proves the two maps undo each other on symmetric matrices. This is the explicit six-parameter description of the hidden sector.

## Exact four-dimensional operator algebra

The second Lean module uses the standard complex Pauli matrices in the ordered two-spin computational basis. It proves $S^2=I_4$ and

$$\sigma_x\otimes\sigma_x+\sigma_y\otimes\sigma_y+\sigma_z\otimes\sigma_z=2S-I_4.$$

Thus its `exchangeHamiltonian A` is exactly $AS/2-AI_4/4$ for any real $A$, including the manuscript's $A>0$ case. Lean also checks $S^\dagger=S$ and $U(\theta)^\dagger U(\theta)=I_4$ for $U(\theta)=\cos\theta\,I_4-i\sin\theta\,S$. Here $\theta=\tau/2$ matches the manuscript's phase.

`SwapExponential.lean` diagonalizes $S$ with eigenvalues $+1,+1,-1,+1$ using an explicit invertible change of basis. Applying Mathlib's matrix-exponential rules and the scalar sine/cosine identities gives $\exp(-i\theta S)=U(\theta)$. The scalar identity part of $H$ then yields the exact physical-time relation

$$\exp(-itH/\hbar)=e^{i\tau/4}U(\tau/2),\qquad \tau=At/\hbar.$$

The factor $e^{i\tau/4}$ has unit modulus. `imaginary_global_phase_cancels` proves it cancels from $V^\dagger O V$ for every two-spin observable $O$. Thus the phase-stripped calculation below is the same physical readout under the source Hamiltonian.

For **any** complex $2\times2$ observable $M$, `swap_conjugates_first_slot` proves $S(M\otimes I)S=I\otimes M$. `evolved_first_slot` then proves the exact operator identity

$$U^\dagger(M\otimes I)U=\cos^2\theta(M\otimes I)+\sin^2\theta(I\otimes M)+i\cos\theta\sin\theta[S,M\otimes I].$$

This is the operator expansion in the manuscript's proof before taking an expectation. Its last term has the printed commutator sign.

The trace module defines the three Pauli labels and their two-slot products. Lean checks $\operatorname{tr}(\sigma_i)=0$, $\operatorname{tr}(\sigma_i\otimes I_2)=0$ and the exact orthogonality $\operatorname{tr}(\sigma_i\sigma_j)=2\delta_{ij}$. The Kronecker trace law then gives $\operatorname{tr}[(\sigma_i\otimes\sigma_j)(\sigma_k\otimes\sigma_l)]=4\delta_{ik}\delta_{jl}$. It also proves that every two-spin correlation basis term has zero trace pairing with a first- or second-spin Pauli observable. These facts isolate the marginal and correlation coefficients before the swap commutator is evaluated.

`orientedCommutator` records the three antisymmetric Pauli pairs in the source's sign convention. `swap_commutator_pauli` proves its equality to $i[S,\sigma_i\otimes I]$ for all three axes. The proof reduces the operator equality to small scalar entry identities. An earlier direct full-matrix tactic exceeded 3 GiB and was stopped; it is not part of the accepted proof.

## Matrix expectation and physical witnesses

`blochDensity a b T` is the source's quarter-scaled $4\times4$ Bloch expansion. Lean proves it is Hermitian and has trace one for all real coefficients; positivity is an additional condition. Pauli trace pairings recover each $a_i$, $b_i$ and $T_{ij}$. The commutator expectation is exactly $2c_i(T)$, so `bloch_density_evolved_trace_free_history` proves, for every real phase and every axis,

$$\operatorname{tr}\!\left[\rho\,U(\tau/2)^\dagger(\sigma_i\otimes I_2)U(\tau/2)\right]
=\frac{1+\cos\tau}{2}a_i+\frac{1-\cos\tau}{2}b_i+\sin\tau\,c_i(T).$$

The proof uses the operator identity above and half-angle formulas. It starts with the actual complex matrix trace, rather than assuming the displayed history as an input.

`BlochCompleteness.lean` removes the restriction to matrices already presented in Bloch form. It proves the identity and three Pauli matrices form the two-by-two complex basis, then uses trace orthogonality and dimension to prove their sixteen tensor products form a basis of all complex $4\times4$ matrices. The trace pairings recover each coefficient. For a Hermitian matrix, each such pairing is real; for trace one, the identity coefficient is one. Thus every positive unit-trace physical matrix has exactly the real Bloch expansion used above. `physical_state_hamiltonian_history` applies the displayed formula to every such matrix under the actual Hamiltonian exponential. `physical_hamiltonian_history_equal_iff` proves, for $A>0$ and $\hbar>0$, that two physical states have the same first-spin record at **every nonnegative elapsed time** exactly when their two marginals agree and their correlation difference is symmetric. The necessary direction uses the attainable times $0$, $\pi\hbar/A$ and $\pi\hbar/(2A)$.

For any real correlation matrix $T$, `correlationWitnessScale` sets

$$\epsilon(T)=\frac{1}{9\left(1+\sum_{i,j}|T_{ij}|\right)}>0.$$

The nine-term average of $I_4+c_{ij}(\sigma_i\otimes\sigma_j)$ is positive semidefinite when every $|c_{ij}|\leq1$: each summand is a nonnegative mixture of $I_4$ and one of the positive matrices $I_4\pm\sigma_i\otimes\sigma_j$. Lean proves this average, divided by four, equals $\rho(0,0,\epsilon T)$. It also proves the state has trace one. For every nonzero symmetric $T$, `symmetric_hidden_direction_hamiltonian_witnesses` gives the maximally mixed state and $\rho(0,0,\epsilon T)$ as distinct positive unit-trace matrices with identical first-spin matrix traces under the actual Hamiltonian at **every nonnegative time**. The states are distinct because their Pauli-pair expectations recover $T$ entry by entry.

## Scope of this proof

This completes the source's Proposition 3.1 for positive unit-trace two-spin states, positive coupling $A$, positive $\hbar$ and nonnegative elapsed time. The exact Python checks are separate computational evidence. Other numbered PUB05 results, independent specialist review, apparatus validation and a full manuscript language audit remain separate work.

[[PUB05 - Proof Package|PUB05 package]] · [[Proof standard|Evidence labels]]
