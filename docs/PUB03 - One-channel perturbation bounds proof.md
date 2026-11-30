# PUB03 — one-channel perturbation bounds

**Result:** [[PUB03 - Tidal Reconstruction from Distance Histories#Proposition 8.1 — Two useful one-channel bounds|Proposition 8.1]].
**Formal status:** Lean checked. Both stated bounds hold for **each ordered tidal eigenvalue**, counting multiplicity, under the source symmetry and error hypotheses.

## Data and the matrix being perturbed

Fix a positive-definite Gram matrix $G$, symmetric $H$ and $K$, and skew $W$. Write

$$B_W=\tfrac14(H-W)G^{-1}(H+W)-\tfrac12K,\qquad
J=G^{-1/2},\qquad T_W=JB_WJ.$$

Lean's $J$ is the canonical positive square root of $G^{-1}$. All matrix norms on this page use the Euclidean operator norm, which is the manuscript's spectral norm. The scalar $\mu$ is **the minimum of the real eigenvalues of $G$**, not an independent conditioning assumption. Lean proves $\mu>0$ and

$$\|G^{-1}\|\leq\frac1\mu,\qquad
\|J\|^2=\|G^{-1}\|.$$

The norm bound follows by applying the continuous functional calculus to $x\mapsto x^{-1}$ on the positive spectrum of $G$.

## Change only $K$

For a symmetric error $E$, Lean expands the source definition rather than assigning a new tide:

$$T_W(G,H,K+E,W)-T_W(G,H,K,W)=-\tfrac12JEJ.$$

Submultiplicativity gives

$$\|T_W(G,H,K+E,W)-T_W(G,H,K,W)\|
 \leq \frac{\|E\|}{2\mu}.$$

No error budget is required for this channel.

## Change only $W$

For a skew error $E$, put $M=H+W$. The exact material-form difference is

$$B_{W+E}-B_W
 =\tfrac14\bigl(M^TG^{-1}E+E^TG^{-1}M+E^TG^{-1}E\bigr).$$

Lean proves the equivalent expansion using $(H-W)$ and the skew signs. Triangle inequality and submultiplicativity then give, whenever $\|E\|\leq\epsilon$,

$$\|T_W(G,H,K,W+E)-T_W(G,H,K,W)\|
 \leq
 \frac{2(\|H\|+\|W\|)\epsilon+\epsilon^2}{4\mu^2}.$$

The result uses the same unperturbed $G,H,K$ in both terms. Lean also checks that the base and perturbed reconstructed matrices are symmetric under the source's symmetric and skew input hypotheses.

## Why the ordered bounds follow

Order the eigenvalues of symmetric $A$ and $B$ in decreasing order, counting multiplicity: $\lambda_1\geq\cdots\geq\lambda_d$. For a fixed index $i$, let $U_i$ be the span of the first $i$ orthonormal eigenvectors of $A$, and $V_i$ the span of the last $d-i+1$ orthonormal eigenvectors of $B$. Their dimensions sum to $d+1$, so Lean constructs a nonzero vector $v$ in $U_i\cap V_i$. The spectral expansions give

$$\lambda_i(A)\,\|v\|^2\leq\langle Av,v\rangle,\qquad
\langle Bv,v\rangle\leq\lambda_i(B)\,\|v\|^2.$$

Lean also proves $|R_A(v)-R_B(v)|\leq\|A-B\|$ for the Rayleigh quotients. Dividing by $\|v\|^2>0$ gives $\lambda_i(A)-\lambda_i(B)\leq\|A-B\|$. Swapping $A$ and $B$ proves

$$|\lambda_i(A)-\lambda_i(B)|\leq\|A-B\|.$$

The Lean proof uses the real symmetric matrices' ordered orthonormal eigenbases and the Euclidean operator norm. It applies this inequality to the two checked matrix changes above. The source hypotheses make both the base and perturbed tides Hermitian, so the result covers every index, including repeated eigenvalues:

$$|\lambda_i(T_{W+E})-\lambda_i(T_W)|
 \leq\frac{2(\|H\|+\|W\|)\epsilon+\epsilon^2}{4\mu^2},\qquad
|\lambda_i(T_{K+E})-\lambda_i(T_K)|
 \leq\frac{\|E\|}{2\mu}.$$

The checked declarations are in Continuance/TidalReconstruction/OneChannelBounds.lean and Continuance/TidalReconstruction/SpectralPerturbation.lean. The claim registry binds the source clauses to the final Lean theorems. The supplied numerical methods 22–23 remain finite supporting tests; the general bounds rest on the analytic proof.

[[PUB03 - Proof Package|PUB03 package]] · [[Proof standard|Evidence labels]]
