# PUB05 Section 9 — product stationarity and singlet preparation

**Status: Lean checked for the explicit physical preparation model.** This is an unnumbered supporting example, registered separately from the ten numbered results.

## State and domain

The frozen source is `sources/PUB05/source/paper.tex`, lines 357–363. The population parameters must satisfy $u,r\geq0$ and $u+r=1$; the phase $\gamma$ and rotation angle $\theta$ are arbitrary real values. Lean makes this population domain explicit.

The one-spin state is

$$
\chi=\begin{pmatrix}\sqrt u\\e^{i\gamma}\sqrt r\end{pmatrix}.
$$

The two-spin vector is $\psi=\chi\otimes\chi$, and its density matrix is $\rho=\psi\psi^\dagger$. Lean derives the component squared norms $u,r$, proves the tensor density positive semidefinite and proves its trace is one.

## Symmetric sector and exact stationarity

For an arbitrary complex spinor $a$, the identical product has swap eigenvalue $+1$:

$$
\mathsf S(a\otimes a)=a\otimes a.
$$

The corresponding density satisfies $\mathsf S\rho=\rho=\rho\mathsf S$. It has zero component in the antisymmetric sector, so it lies in the triplet sector.

The checked exchange evolution is a linear combination of $I$ and $\mathsf S$. On this symmetric vector it multiplies by a scalar phase. Lean proves that phase cancels from the density conjugation, giving $U\rho U^\dagger=\rho$ for every evolution phase. It then uses the exact Hamiltonian-exponential identity to prove stationarity under the actual source exchange Hamiltonian, including its additional global phase.

## Local z gate and singlet projector

The one-spin gate is

$$
V_z(\theta)=\begin{pmatrix}
\cos(\theta/2)-i\sin(\theta/2)&0\\
0&\cos(\theta/2)+i\sin(\theta/2)
\end{pmatrix}.
$$

Lean checks that this agrees with the source formula $\cos(\theta/2)I-i\sin(\theta/2)\sigma_z$ and is unitary. Applying it only to the first spin produces the vector $(V_z\chi)\otimes\chi$. The vector and density descriptions are proved equal to the actual first-spin matrix preparation. The prepared density remains positive and trace one.

The antisymmetric projector is

$$
P_S=\frac{I-\mathsf S}{2}.
$$

Lean proves it Hermitian, idempotent and positive semidefinite.

## Exact probability

For arbitrary spinors $a,b$, the projector trace is

$$
\operatorname{tr}\bigl(|a\otimes b\rangle\langle a\otimes b|P_S\bigr)
=\frac{|a_0b_1-a_1b_0|^2}{2}.
$$

A two-component norm identity also gives

$$
\frac{\|a\|^2\|b\|^2-|\langle b,a\rangle|^2}{2}.
$$

For $a=V_z\chi$, $b=\chi$, both norms are one. This yields the first displayed source formula,

$$
p_S=\frac{1-|\langle\chi,V_z\chi\rangle|^2}{2}.
$$

The antisymmetric amplitude simplifies to $-2i\sin(\theta/2)\chi_0\chi_1$. Taking its squared modulus gives

$$
p_S=2ur\sin^2(\theta/2).
$$

Lean derives this identity for the actual prepared density. It also proves $0\leq p_S\leq1/2$. At a half-turn, $\sin^2(\pi/2)=1$, so $p_S=2ur$.

## Golden population and decimal certificate

The illustrative choice is $r=1/(2\varphi)$ and $u=1-r$, with $\varphi=(1+\sqrt5)/2$. Lean checks that these are admissible populations and obtains

$$
r=\frac{\sqrt5-1}{4},\qquad p_S=\frac{3\sqrt5-5}{4}.
$$

The printed decimal has a rational certificate:

$$
0.42705098305<p_S<0.42705098315.
$$

The bounds follow from rational lower and upper bounds on $\sqrt5$ and are checked by Lean's kernel. They justify rounding to the source's $0.4270509831$.

This population is an input to an illustrative preparation. The calculation does not derive an atomic frequency or an independent tomography theorem.

## Proof files and navigation

The Lean source is `Continuance/SpinReadout/SingletPreparation.lean`. The assembled physical example is `source_singlet_preparation_theorem`; the source overlap formula, half-turn value and decimal interval have separate named declarations. The Hamiltonian stationarity theorem is `identical_product_hamiltonian_stationary`.

[[PUB05 - Supporting claims and evidence|Supporting-claim map]] · [[PUB05 - Proof Package|Numbered results and source contract]].
