# PUB05 Proposition 8.1 — linear consistency and residual covariance

**Status: Lean checked for the exact eighteen-mean source design.** Lean binds the extra physical measurements to their rational matrix, proves the residual rank and exact kernel, states physical consistency as an equivalence for positive trace-one density matrices, and derives residual covariance from finite expectations.

## The three extra measurements

The frozen statement is `sources/PUB05/source/paper.tex`, lines 332–349. The first fifteen means and their exact inverse $K=M^{-1}$ are checked in [[PUB05 - Explicit fifteen-mean inverse proof|Theorem 5.1]]. The three extra means use the same pre-rotation settings, all at exchange phase $\pi/2$:

| Extra coordinate | Preparation and measured axis | Mean in the source Bloch coordinates |
|---|---|---|
| 1 | $R_y$, then $z$ | $(-a_x+b_z+T_{yx}-T_{zy})/2$ |
| 2 | $R_z$, then $x$ | $(-a_y+b_x-T_{xz}+T_{zy})/2$ |
| 3 | $R_z$, then $y$ | $(a_x+b_y-T_{yz}-T_{zx})/2$ |

Lean derives each expression from the actual quarter-turn history and identifies its row in the exact $3\times15$ rational matrix $E$. The three rows appear in precisely this order. The exact negative block $-EK$ also matches the supplied consistency CSV; its rational coefficients are checked by Lean's kernel.

## Model and residual

Write the eighteen data entries as $z=(y,e)$, where $y$ contains the original fifteen means and $e$ the extra three. The model and residual matrices are

$$
\widetilde M=\begin{pmatrix}M\\E\end{pmatrix},\qquad
C=\begin{pmatrix}-EK&I_3\end{pmatrix}.
$$

Consequently,

$$
r=Cz=e-EKy.
$$

The Lean index labels each entry as either an original mean or an extra mean. This preserves the block order without using an unlabeled eighteen-coordinate vector internally.

## Rank and exact consistency

Every model vector is annihilated by the residual:

$$
C\widetilde M=-EKM+E=0.
$$

The identity block makes $C$ surjective: the input $(0,r)$ has residual $r$. Its rank is therefore exactly three. The model map is injective because its first fifteen rows are $M$, which is invertible; its rank is fifteen.

The kernel equality has a constructive proof. If $Cz=0$, then $e=EKy$. Set $v=Ky$. The inverse identities give $Mv=y$, and the residual equality gives $Ev=e$, so $\widetilde Mv=z$. Conversely, every such model vector has zero residual. Thus Lean proves

$$
\ker C=\operatorname{col}(\widetilde M),\qquad
Cz=0\ \Longleftrightarrow\ \exists v\in\mathbb R^{15}:\widetilde Mv=z.
$$

## Physical consistency

An unrestricted real coordinate vector can reconstruct a Hermitian trace-one matrix that fails positivity. Lean proves the stronger physical equivalence:

$$
\begin{aligned}
&\exists\rho\succeq0,\ \operatorname{tr}\rho=1:
\text{the actual eighteen physical means of }\rho\text{ equal }z\\
&\quad\Longleftrightarrow\quad Cz=0\ \text{ and }\rho(Ky)\succeq0.
\end{aligned}
$$

The forward direction uses the complete Pauli coordinate decoder. The reverse direction takes the recovered positive trace-one matrix itself and proves its physical histories produce all eighteen given entries. Positivity is the remaining physical condition; Hermiticity and unit trace already follow from the source coordinate construction.

## Residual covariance from finite expectations

For finite observation data $Z$, define their mean and covariance by actual finite expectations:

$$
\mu=\mathbb E Z,\qquad
\Sigma_{ij}=\mathbb E[(Z_i-\mu_i)(Z_j-\mu_j)].
$$

Linearity of finite expectation gives $\mathbb E(CZ)=C\mu$. Expanding the centered residual entry by entry gives

$$
\operatorname{Cov}(CZ)=C\Sigma C^T.
$$

Lean proves this transformation for arbitrary observation functions on the finite shot space. It also constructs the explicit independent binary-shot experiment for all eighteen configurations: positive integer shot counts, physical means in $[-1,1]$, nonnegative product probabilities with total mass one, unbiased sample means, and expected residual zero for an ideal physical model state. Here $\Sigma$ is the covariance of those sample means, rather than an assumed surrogate distribution. The binary probability construction is explained in [[PUB05 - Minimax allocation proof|Proposition 7.3]].

## Scope and proof files

A residual detects departure from the specified model column space. Any shift $\widetilde M\Delta v$ leaves the residual unchanged, which Lean checks separately. A zero residual does not certify the controls or every possible source of error. The positivity equivalence checks whether the data admit a physical state within this exact model.

The Lean sources are `Continuance/SpinReadout/Consistency.lean` and `ConsistencyShots.lean`. The assembled declaration is `source_complete_consistency_theorem`. The physical criterion is `source_physical_consistency_iff`; the actual eighteen-shot covariance is `source_extended_shot_residual_covariance`. Computational source checks and formal proofs provide evidence for this model; experimental validation remains separate.
