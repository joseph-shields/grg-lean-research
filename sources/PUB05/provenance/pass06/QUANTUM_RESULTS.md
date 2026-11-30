---
title: "Continuance — Quantum Pass 06"
subtitle: "The atomic relation, its readable state, and the environment that remains"
author: "Joseph Shields · analytical work with Astra"
date: "10 October 2026 · Working version 0.1"
---

# Results of this pass

The previous passes identified distinctions that an interaction makes physically active. This pass follows that construction into a real atomic effective Hamiltonian and the already specified quantum realization of the copy channel.

**An atomic interaction reads correlations absent from both individual spins.** The ground-manifold hydrogen hyperfine Hamiltonian supplies a definite exchange evolution. Its electron-only future readouts depend on nine real state combinations. Six additional symmetric correlations remain invisible to this particular experiment. Controlled local rotations expose them, giving a complete two-spin reconstruction from fifteen scalar mean measurements across four preparation settings.

**Four fixed local preparation settings are necessary in the stated protocol class.** Three settings leave at least one physical state distinction invisible, even when the complete electron spin history is available after every preparation. An explicit fifteen-readout construction with the identity and three orthogonal quarter-turns attains full recovery. This is a task-specific minimality result, not a universal minimum for every tomography protocol.

**The old golden spin weights acquire an explicit preparation map.** Two identical spinors lie entirely in the degenerate triplet and remain stationary under isotropic hyperfine exchange. Applying one specified relative half-turn places exactly the mixed weight $2ur$ in the singlet. The interaction then produces a measurable relative-phase response, without fitting a population or identifying the golden number with an atomic frequency.

**The quantum update requires a physical environmental continuation.** A fresh environment and a reused environment implement the identical first-step copy channel, yet have different second steps. A specified partial-reset model gives an exact two-component recurrence. The second tick identifies its reset probability; the third tick must satisfy an additional parameter-eliminated identity.

These calculations use established exchange, tomography and repeated-interaction mathematics. They are source-linked working derivations with explicit assumptions and independent computations, not claims of historical priority or new experimental data.

# 1. Recovered sources and completed source work

The original **Relational Information Time v1.1** archive was recovered and its unchanged `verify.py` executed. All **216 source-defined checks passed**. The replay retains its exact copy instrument, Pauli/Dirac algebra, radial quantization, fine/hyperfine ratios, and one-anchor spectral benchmark. Its early title field still says version 1.0; the archive README and added sections identify the v1.1 content. Neither the title nor the scientific source has been edited. [S1]

The earlier **One Hydrogen Atom** monograph distinguishes its $S^3$ orbital representation from its then-unsupplied radial interaction. The later Relational Information Time manuscript actually derives the full point-nucleus Dirac--Coulomb spectrum from its specified physical operator. Thus the earlier radial status is historical, not an accurate description of everything later completed. Charge, masses, nuclear structure and physical coupling selection remain explicitly assigned to their corresponding source problems. The alternative screened source Hamiltonian developed in Pass04 must not silently replace the Coulomb Hamiltonian in a calculation that assumes exact Coulomb symmetry. [S1, S2]

The original **hydrogen lattice mode archive** was also recovered. Its node tables, singular values and results survive. However, `run_hydrogen_lattice_test.py` contains only comments asking for the earlier execution code; it is not an executable reproduction. This pass supplies a separate, independent reproducer based on the spherical-harmonic addition kernel. It reproduces all **18 archived lattice/level ranks** and their largest eigenvalues within the declared tolerance. This is not reported as an original-script replay. [S3]

The Four-View Clock's one-step channel and distinction between an instrument record and an unconditioned channel remain inherited results. Its 22-check suite was already replayed in Pass05 and is not counted as a new replay here. [S4]

# 2. The physical object: two coupled atomic spins

Restrict a hydrogen atom to one specified $nS$ orbital manifold. Treat orbital and nuclear structure through the supplied effective hyperfine coefficient $A>0$. Neglect external fields, dissipation and orbital changes during the free evolution. The physical ground-state hyperfine splitting arises from electron/proton magnetic interaction; the effective contact Hamiltonian is the one already derived in the atomic source. [S1, P1]

For electron and proton Pauli operators, the interaction is

\[
 H=\frac A4\sum_{i=x,y,z}\sigma_i\otimes\sigma_i
   =\frac A2\mathsf S-\frac A4I,\qquad
 \tau=\frac{At}{\hbar}. \tag{1}
\]

$\mathsf S$ exchanges the two spin factors, $\mathsf S^2=I$. It is a mathematical exchange of state slots; it does not exchange electron and proton identities or locations. Up to a global phase,

\[
 U(\tau)=\cos(\tau/2)I-i\sin(\tau/2)\mathsf S. \tag{2}
\]

The singlet energy is $-3A/4$ and the triplet energy is $A/4$. Their energy gap is $A$. Consequently every time used below is set by the same coupling. No fresh phase rate is fitted to an individual readout. Partial-swap dynamics and spin-exchange tomography have established antecedents. [P2, P3]

The initial two-spin density matrix is allowed to be arbitrary, including entangled and mixed states:

\[
 \rho=\frac14\left[I+\sum_i a_i\sigma_i\otimes I+
 \sum_i b_iI\otimes\sigma_i+
 \sum_{ij}T_{ij}\sigma_i\otimes\sigma_j\right]. \tag{3}
\]

All coefficients are real expectation values. The vectors $a,b$ describe the individual spin states; the nine entries of $T$ carry their joint correlations. Positivity constrains the allowed fifteen-dimensional body of coefficients but does not remove dimensions near the maximally mixed state.

Every recorded mean in this note is estimated on independently, identically prepared copies of the initial state. A sequence of destructive measurements on one atom is a different experiment.

# 3. What the atomic interaction can read without extra controls

Define the oriented correlation vector

\[
 c=\frac12(T_{zy}-T_{yz},\ T_{xz}-T_{zx},\ T_{yx}-T_{xy}). \tag{4}
\]

This is the antisymmetric part of the spin-correlation tensor in the declared axes. It is not the primitive involution called Anti-Symmetry elsewhere in Continuance.

## Theorem Q06-1 — Complete free electron-readout state

For (1), the electron Bloch vector is exactly

\[
 a(\tau)=\frac{1+\cos\tau}{2}a+
          \frac{1-\cos\tau}{2}b+
          \sin\tau\,c. \tag{5}
\]

For the task consisting of all single-electron spin means at all free-evolution times, $(a,b,c)$ is a sufficient and minimal linear real state description: nine state combinations. The unmeasured sector is precisely the six-dimensional symmetric part of $T$.

**Proof.** Expand $U^\dagger(\sigma_i\otimes I)U$ using (2), $\mathsf S(\sigma_i\otimes I)\mathsf S=I\otimes\sigma_i$, and the Pauli product identities. The commutator supplies (4); its sign is fixed, for example, by

\[
 \frac{d}{d\tau}\langle\sigma_z\otimes I\rangle\big|_0
   =\frac{T_{yx}-T_{xy}}2. \tag{6}
\]

This proves sufficiency. Conversely, the three phases $0,\pi/2,\pi$ recover

\[
 a=a(0),\quad b=a(\pi),\quad
 c=a(\pi/2)-\frac{a(0)+a(\pi)}2. \tag{7}
\]

Thus identical complete outputs force equality of all nine combinations. Symmetric changes in $T$ change none of the outputs. Small perturbations in any such direction around $I/4$ are positive density matrices, so their invisibility is physically realizable within the state space. ∎

This is a task-relative conclusion. An independent energy measurement or joint spin measurement enlarges the task and can expose additional information.

## A pair with the same local states and energy but opposite futures

Take

\[
 |\psi_\pm\rangle=\frac{|\uparrow\downarrow\rangle
                    \pm i|\downarrow\uparrow\rangle}{\sqrt2}. \tag{8}
\]

Both spins individually have density matrix $I/2$. Both joint states have mean energy $-A/4$, equal singlet/triplet populations, and zero total polarization. Nevertheless,

\[
 \langle\sigma_z^{e}\rangle_\pm=\pm\sin\tau,
 \qquad
 \langle\sigma_z^{p}\rangle_\pm=\mp\sin\tau. \tag{9}
\]

The individual polarizations cancel in their sum while changing separately. The difference is the joint phase recorded by $c_z=\pm1$. It is not a force or probability selected after the calculation; it enters the supplied Hamiltonian evolution through (6).

![Calculated spin responses from (8). No laboratory data; the two preparations share both marginal density matrices and mean energy.](figures/opposite_spin_response.png)

# 4. Local preparation makes the missing correlations readable

Allow a known unitary rotation of the electron before the free interval, leaving the proton unchanged. If its ordinary three-dimensional rotation matrix is $R$, then

\[
 a\mapsto Ra,\qquad b\mapsto b,\qquad T\mapsto RT. \tag{10}
\]

The free electron record now also determines $c(RT)$. This specifies exactly how the new operation changes the sufficient state.

## Theorem Q06-2 — Four-setting minimum for the specified protocol

Consider full electron-vector histories following a finite collection of fixed electron-only pre-rotations, with otherwise only the free exchange (1). Four such preparation settings suffice for arbitrary two-spin state recovery, and fewer than four never suffice. A construction is identity plus quarter-turns about three independent axes.

For identity and successively added quarter-turns about $x,y,z$, the number of distinguishable real state combinations is

\[
 \boxed{9\ \longrightarrow\ 12\ \longrightarrow\ 14\ \longrightarrow\ 15.} \tag{11}
\]

**Proof of the obstruction.** After taking the first preparation as the coordinate reference, its invisible correlation change is a real symmetric matrix $S$. A later rotation hides it exactly when

\[
 RS=(RS)^T=SR^T. \tag{12}
\]

Any two rotation axes lie in some plane. Let $n$ be a unit normal to that plane and set

\[
 S=I-2nn^T. \tag{13}
\]

This nonzero symmetric matrix obeys (12) for rotations about either axis, at any angle. Thus the first setting and at most two additional settings always share an invisible direction. The corresponding traceless Hermitian perturbation $\sum S_{ij}\sigma_i\otimes\sigma_j$ gives two distinct positive states when added with sufficiently small opposite signs to $I/4$. No estimator can distinguish that pair using the stated records.

**Proof of sufficiency.** For a rotation about a unit vector $n$ through an angle other than a multiple of $\pi$, writing (12) in the axis-plus-plane basis forces the mixed axis/plane entries of $S$ to vanish and the plane trace to vanish. Equivalently,

\[
 Sn=(\operatorname{tr}S)n. \tag{14}
\]

For three linearly independent axes, (14) forces $S=sI$ with $s=\operatorname{tr}S=3s$, hence $S=0$. No invisible correlation remains. One such rotation imposes three independent constraints on the six-dimensional symmetric sector; two nonparallel axes leave just the reflection direction (13); three independent axes leave none. Together with the nine free combinations this proves (11). ∎

The theorem does not cover arbitrary pulse trains during evolution, joint detectors, ancillas, or restricted families of pure states. Those are different protocol classes and may have different minima. Half-turns about all three axes alone are not the sufficiency construction: the nonzero sine condition matters.

## Fifteen scalar means, not an infinite movie

A full continuous history is unnecessary. Let $m_R$ be the electron vector at $\tau=\pi/2$ after preparation $R$. Identity data at $0,\pi,\pi/2$ give $a,b,c$. Define

\[
 d_R=m_R-\frac{Ra+b}{2}=c(RT). \tag{15}
\]

In addition to those nine identity means, retain all three components of $d_{R_x}$, the $x,y$ components of $d_{R_y}$, and the $z$ component of $d_{R_z}$. Write these six quantities as

\[
 (u_x,u_y,u_z),\quad(v_x,v_y),\quad w_z. \tag{16}
\]

The diagonal correlations follow:

\[
 T_{xx}=v_y+w_z-u_x,\quad
 T_{yy}=u_x+w_z-v_y,\quad
 T_{zz}=u_x+v_y-w_z. \tag{17}
\]

Writing $s_{ij}=(T_{ij}+T_{ji})/2$, the remaining symmetric terms are

\[
 \begin{aligned}
 s_{xz}&=u_y-u_z+c_z,\\
 s_{xy}&=c_y-u_y-u_z,\\
 s_{yz}&=-2v_x-s_{xy}+c_z+c_x.
 \end{aligned} \tag{18}
\]

Equation (4) then separates every ordered pair. For example $T_{xy}=s_{xy}-c_z$ and $T_{yx}=s_{xy}+c_z$. Substitution proves the reconstruction directly.

The fifteen original measured means $y$ depend linearly on the fifteen coefficients $v$ in (3): $y=\mathcal Mv$. The saved exact matrix satisfies

\[
 \det\mathcal M=-1/128,\qquad
 \|\mathcal M^{-1}\|_F^2=131/2. \tag{19}
\]

Its numerical condition number is about $9.3191$. Removing any one of these scalar rows leaves rank fourteen. Fifteen linear means are necessary for an arbitrary full-dimensional two-spin state, independently of this particular schedule. The four *preparation settings* should not be confused with fifteen *scalar expectation measurements* or with the number of repeated atom preparations used to estimate a mean.

# 5. Noise, calibration and an executable error budget

No reconstruction is declared accurate merely because its noiseless matrix is invertible. If every measured mean has error at most $\epsilon$, then

\[
 D_{\rm tr}(\widehat\rho,\rho)
 \leq\frac{\sqrt{15}\,\epsilon}{2\,s_{\min}(\mathcal M)},
 \qquad s_{\min}(\mathcal M)\simeq0.1913898344. \tag{20}
\]

Here $D_{\rm tr}=\|\widehat\rho-\rho\|_1/2$. The norm inequality applies even if the raw linear estimate is not positive; calling that estimate a physical state requires positivity enforcement or a justified uncertainty description.

**Proof.** Pauli orthogonality gives $\|\Delta\rho\|_F=\|\Delta v\|_2/2$. In dimension four, $\|\Delta\rho\|_1/2\leq\|\Delta\rho\|_F$. Combine this with $\Delta v=\mathcal M^{-1}\Delta y$ and $\|\Delta y\|_2\leq\sqrt{15}\epsilon$. ∎

For $N$ independent $\pm1$ shots per scalar setting, the exact coefficient covariance of the unbiased linear estimate is

\[
 \operatorname{Cov}(\widehat v)=\frac1N\mathcal M^{-1}
 \operatorname{diag}(1-y_i^2)\mathcal M^{-T}. \tag{21}
\]

The code compares this with 12,000 independently generated shot batches. Its covariance relative error was approximately 1.90 percent in that finite validation, not a claimed experimental uncertainty.

The physical implementation must supply electron-selective calibrated rotations, known exchange duration, reproducible state preparations and electron readout axes. Isotropic zero-field evolution is used during the free interval; realizing the selective controls may require temporarily applied fields or calibrated composite operations. No pulse apparatus is claimed to have been constructed. A control with unmodelled $0.03$-radian rotation and $0.02$ exchange-phase errors visibly biases the ideal inversion; using its actual calibrated measurement matrix restores noiseless recovery.

# 6. The golden spin preparation: what already occupies the atom

The earlier source's spin-1 representation starts from identical spinors

\[
 |\chi\rangle=\sqrt u|\uparrow\rangle+e^{i\gamma}\sqrt r|\downarrow\rangle,
 \quad u+r=1. \tag{22}
\]

Their product lies wholly in the symmetric triplet, with weights $(u^2,2ur,r^2)$. That algebra was already established; nature's automatic preparation of this state was not asserted. [S1, S5]

## Proposition Q06-3 — An explicit local operation routes the mixed weight

Under (1), $|\chi\rangle\otimes|\chi\rangle$ is stationary as a density matrix: all triplet components have the same energy. It does not by itself provide a running singlet--triplet clock.

Apply an electron-only rotation about the stated $z$ axis through angle $\vartheta$. The resulting singlet probability is exactly

\[
 \boxed{p_S=2ur\sin^2(\vartheta/2).} \tag{23}
\]

In particular an electron half-turn gives $p_S=2ur=W_B$.

**Proof.** A product $|\alpha\rangle\otimes|\beta\rangle$ has singlet weight $(1-|\langle\alpha|\beta\rangle|^2)/2$, by the antisymmetric projector $(I-\mathsf S)/2$. Here

\[
 |\langle\chi|R_z(\vartheta)|\chi\rangle|^2
 =1-4ur\sin^2(\vartheta/2),
\]

which proves (23). For the initial identical product the antisymmetric projection vanishes and the Hamiltonian acts as $A/4$. ∎

For $\gamma=0$ a half-turn, written as $Z$ up to its global phase, gives

\[
 (Z|\chi\rangle)\otimes|\chi\rangle
   =u|T_+\rangle+\sqrt{2ur}|S\rangle-r|T_-\rangle. \tag{24}
\]

Thus the mixed coefficient acquires a definite preparation meaning. With the already selected golden shares $r=(2\varphi)^{-1}$ and $u=1-r$, the singlet weight is approximately $0.4270509831$. Neither $A$ nor the elapsed second is calculated from that probability.

Let $p=2\sqrt{ur}$ and $q=u-r$. For this preparation the electron response is

\[
 a(\tau)=(-p\cos\tau,-pq\sin\tau,q). \tag{25}
\]

The unchanged total $z$ polarization does not prevent relative phase from being read in transverse components. The initial identical spinors have no such exchange oscillation; the specified local operation creates it.

![A local half-turn creates the singlet component and permits relative hyperfine phase to enter the electron readout. The input shares are golden; the physical coupling remains separately supplied.](figures/golden_preparation_response.png)

# 7. A smaller controlled sector makes state sufficiency explicit

On the total-magnetization-zero subspace spanned by $|\uparrow\downarrow\rangle,|\downarrow\uparrow\rangle$, add a known differential Zeeman angular rate $\delta$. Up to a scalar,

\[
 H_0/\hbar=\tfrac12(\Omega\sigma_x+\delta\sigma_z),
 \qquad\Omega=A/\hbar. \tag{26}
\]

For its Bloch vector $(x,y,z)$, the electron $z$ readout obeys

\[
 \dot z=\Omega y,\qquad
 \ddot z=\Omega\delta x-\Omega^2z. \tag{27}
\]

At nonzero known $\Omega\delta$,

\[
 y=\dot z/\Omega,\qquad
 x=(\ddot z+\Omega^2z)/(\Omega\delta). \tag{28}
\]

The observability determinant is $-\Omega^2\delta$. At resonance, only two of the three independent mixed-state combinations are read; the conserved $x$ coordinate remains invisible. This restriction concerns the stated single-axis experiment, not the full protocol in Section 4. Near resonance, the division by $\delta$ exposes a real conditioning cost. Merely declaring full rank at an arbitrarily tiny detuning does not establish practical precision.

# 8. The copy channel and the environment it does not show

The inherited unconditioned copy instrument acts in its eigenmode basis as

\[
 \mathcal E_\lambda
 \begin{pmatrix}a&z\\z^*&1-a\end{pmatrix}
 =\begin{pmatrix}a&\lambda z\\\lambda z^*&1-a\end{pmatrix},
 \qquad\lambda=-\varphi^{-2}. \tag{29}
\]

Its recorded Kraus realization and conditional amplitude/odds relations are already proved in Relational Information Time. In particular conditioning on its zero-outcome record and discarding all outcomes are different operations. [S1, S4]

To study repeated physical interactions, complete its environment isometry to the explicit unitary

\[
 V=P_0\otimes I+P_1\otimes R_\lambda,\qquad
 R_\lambda=\begin{pmatrix}\lambda&\sqrt{1-\lambda^2}\\
 \sqrt{1-\lambda^2}&-\lambda\end{pmatrix}. \tag{30}
\]

The environment starts at $|0\rangle$. Since $R_\lambda^2=I$, $V^2=I$. Tracing the environment after one interaction gives (29) for every system state. An explicit finite-duration Hamiltonian is $H_{SE}=\pi\hbar(I-V)/(2t_C)$, which generates $V$ in time $t_C$. This specifies a gate-level realization, not a unique microscopic coupling or a derived tick duration.

With a freshly reset environment every time, the coherence multiplier after $n$ interactions is $\lambda^n$. With the same environment retained and no intervening dynamics, it is

\[
 m_n=\begin{cases}1,&n\text{ even},\\\lambda,&n\text{ odd}.
 \end{cases} \tag{31}
\]

The two descriptions agree on the complete first-step channel for all input states, not just on one initial trace. They disagree at the second step. Returning coherence is possible because the complete retained unitary reverses; no closed-system information destruction was postulated. This is a concrete instance of the distinction between a one-time channel and an intervention-dependent multitime process in repeated-interaction models. [P2, P4]

# 9. Partial environmental reset: an exact retained-state law

Between interactions apply the specified replacement map

\[
 \mathcal R_p(\rho_{SE})=(1-p)\rho_{SE}
   +p\,\operatorname{Tr}_E(\rho_{SE})\otimes|0\rangle\langle0|,
 \qquad 0\leq p\leq1. \tag{32}
\]

It is a completely positive trace-preserving mixture. The input $p$ is a physical reset parameter, not a golden constant. Reset records are ignored in this readout.

## Theorem Q06-4 — Two-component continuation and identifiable reset

Let $m_n$ be the multiplier of an initially nonzero system coherence after $n$ interactions. For (30)--(32),

\[
 \boxed{m_0=1,\quad m_1=\lambda,\quad
 m_{n+2}=p\lambda m_{n+1}+(1-p)m_n.} \tag{33}
\]

For $p<1$ and $|\lambda|<1$, the sequence requires order two; replacing it with a universal one-step multiplication discards a required state component. At $p=1$ or $|\lambda|=1$, that order can collapse to one.

**Proof.** Let $X_n$ be the environment operator in the system's off-diagonal block, divided by its initial coherence. Set $m_n=\operatorname{Tr}X_n$ and $b_n=\operatorname{Tr}(X_nR_\lambda)$. Reset followed by interaction gives

\[
 X_{n+1}=\big[(1-p)X_n+p m_n|0\rangle\langle0|\big]R_\lambda.
\]

Taking the two traces yields

\[
 \binom{m_{n+1}}{b_{n+1}}=
 \begin{pmatrix}p\lambda&1-p\\1&0\end{pmatrix}
 \binom{m_n}{b_n}. \tag{34}
\]

Thus $b_{n+1}=m_n$, proving (33). Its leading Hankel determinant is

\[
 m_0m_2-m_1^2=(1-p)(1-\lambda^2). \tag{35}
\]

It is nonzero on the claimed order-two domain, excluding an order-one scalar recurrence. The two-component update establishes sufficiency. ∎

This carrier is not the nonnegative integer copy-count matrix of Pass02: it has a signed coefficient and a reset-dependent determinant. Similar notation is not an identification of different physical laws.

![Same first channel, different retained-environment continuations. All curves are calculated from (33) and independently checked by evolving the full system/environment density matrix.](figures/environment_reset.png)

## An extra tick becomes a prediction rather than another fitted parameter

For $|\lambda|<1$,

\[
 \boxed{p=\frac{1-m_2}{1-\lambda^2}.} \tag{36}
\]

The permitted interval is $\lambda^2\leq m_2\leq1$. A value outside it must not be clipped into a nominally successful fit. The third tick then satisfies the denominator-free identity

\[
 \boxed{(1-\lambda^2)(m_3-\lambda)+\lambda(1-m_2)^2=0.} \tag{37}
\]

It follows by substituting (36) into $m_3=\lambda[1-p+p m_2]$. The same recurrence predicts subsequent ticks. It can also use a measured $m_1$ as $\lambda$, separating the first-step channel test from the environmental-continuation test.

A changing reset probability gives a concrete failure control: retaining $p=0.2$ after the first collision and changing to $p=0.8$ after the second violates (37) by approximately $0.0334368540$ at the golden multiplier. Matching the first two ticks does not allow a different third-tick parameter to be silently introduced. Conversely, agreement on three ticks alone does not uniquely identify every possible environmental mechanism; other models can share a finite record.

For uncertain $m_2$ and known $\lambda$, reset uncertainty scales as $|\Delta p|=|\Delta m_2|/(1-\lambda^2)$. At $|\lambda|=1$ the reset parameter is genuinely unidentifiable from these coherences. A zero initial coherence also gives no normalized multiplier readout; a different prepared state is required.

# 10. Quantum future sufficiency is finite in the declared finite model

For a finite-dimensional quantum system, let $\mathcal V$ be the real span of the identity and all admitted measured effects pulled backwards through every allowed evolution/control sequence. Two states have identical admitted probabilities precisely when their difference is orthogonal to $\mathcal V$ in the trace inner product.

**Proof.** Every probability has the form $\operatorname{Tr}(\rho O)$ for a pulled-back effect $O$. Agreement on a spanning basis is equivalent to agreement on all such effects, and failure gives a separating measured probability. Closing the span under the adjoints of the allowed operations proves that it carries all promised futures. ∎

The ambient Hermitian dimension is $d^2$. Starting from finitely specified operations, each strict span increase raises its dimension; once adjoint closure stabilizes, no further finite word creates a new direction. For a supplied time-independent Hamiltonian, powers of its commutator generator and Cayley--Hamilton provide the corresponding finite linear check. This does not make all infinite-dimensional quantum-field problems finite or provide an unknown laboratory Hamiltonian.

For (1) and free electron means, the observable space has dimension ten including identity, leaving nine free state combinations. The fifteen-mean protocol reaches all sixteen Hermitian directions including identity. Thus the source programme's future-retention requirement has a directly executable quantum form. Exchange-based tomography is established methodology; the rank ladder, fixed-setting obstruction and explicit inverse here state exactly the task being checked. [P3]

# 11. Restoring an executable orbital result

The recovered archive contains numerical coordinates for the 24-cell and 600-cell and their $S^3$ harmonic sampling results, but only a comment-only runner. An independent implementation now computes the sampling spectrum without reconstructing the missing chosen polynomial basis.

For normalized surface measure on $S^3$, the degree-$N$ harmonic space has dimension $(N+1)^2$. Its addition kernel is

\[
 K_N(x,y)=(N+1)U_N(x\cdot y),\quad
 U_0(z)=1,\quad U_1(z)=2z,\quad
 U_{N+1}=2zU_N-U_{N-1}. \tag{38}
\]

Here $U_N$ is the Chebyshev polynomial of the second kind, equivalently $C_N^{(1)}$. Rotational invariance makes the reproducing kernel the unique zonal harmonic of degree $N$; its diagonal value is the dimension and $U_N(1)=N+1$, fixing the normalization. This is the standard spherical-harmonic addition construction, not a new orbital dynamics. [P5]

For $m$ equal-weight nodes, the matrix $K_N(x_i,x_j)/m$ is $BB^\dagger$ for the normalized evaluation matrix. Its nonzero eigenvalues equal those of the mode Gram matrix $B^\dagger B$. Thus it recovers the sampling ranks and nonzero spectrum independently of the original basis implementation.

The archived decimal nodes were normalized to unit length in the new calculation; that normalization and the comparison tolerance are recorded. All eighteen degree/lattice cases, $n=1,\ldots,9$, reproduce the recorded sampled ranks. Largest eigenvalues agree within $3\times10^{-10}$. The numerical rank threshold is $10^{-8}$, far below the smallest retained eigenvalues in these tests; it is not advertised as an exact symbolic rank certificate for an arbitrary point set.

The recovered thresholds remain: D4 is exact through $n=3$ with first sampled rank $8$ rather than $16$ at $n=4$; H4 is exact through $n=6$ with first sampled rank $25$ rather than $49$ at $n=7$. The source's spherical-design argument explains its exactness ranges. A concrete cubic harmonic $x_1x_2x_3$ vanishes on all D4 nodes, so at least part of the first failure is visible without numerical rank. [S2, S3]

This repairs reproduction of a meaningful antecedent while leaving the electron's material constitution unasserted. The node count is a sampling count. Neither angular recovery nor spin tomography alone fixes the orbital radial interaction.

# 12. Verification, corrections and completion scope

The fresh suite passed **32 named methods**, each in normal and optimized Python. The normal/optimized repetition is not counted as twice as many methods.

| Check family | Executed scope |
|---|---|
| Original atomic source | 216 unchanged source-defined checks |
| Exchange response | 400 mixed-state/time comparisons |
| Exact tomography | Rational rank ladder and determinant $-1/128$ |
| Full state inverse | 160 pure and mixed initial states |
| Minimality controls | Every one of 15 scalar-row deletions |
| Preparation obstruction | 48 nonparallel two-axis cases plus the general proof |
| Statistical controls | 100 bounded-error trials; 12,000 shot batches |
| Singlet preparation | 95 input-share/phase combinations |
| Retained environments | 121 reset/channel models, 3,751 recorded times |
| Reset inference | 84 two-tick parameter reconstructions |
| Orbital antecedent | 18 archived lattice/level cases independently recomputed |

Maximum fresh density-matrix entry error was $2.12\times10^{-16}$; maximum full-environment/recurrence discrepancy was $1.67\times10^{-15}$ in the stated finite tests. These are numerical implementation residuals, not uncertainty estimates for hydrogen preparation or a physical bath.

One initial development test compared two differently factored but identical SymPy expressions structurally and failed. The test was repaired to simplify their difference; the initial failing log and explanation are preserved. No scientific equation changed in that repair.

**Complete for this pass:** source replay/recovery; the free atomic readout classification; exact four-setting minimum and fifteen-mean inverse; golden mixed-weight state preparation; detuned restricted-state recovery; explicit environment continuation and third-tick test; independent reconstruction of the orbital sampling results; figures, code, source links and verification records.

**Not claimed:** a laboratory realization of the pulse protocol; a derivation of electron/proton masses or hyperfine coefficient from golden shares; universal physical dephasing by the copy channel; full atomic/QED state tomography from two spins; fresh precision spectroscopy; external referee approval or proof-assistant certification. The standalone earlier muon manuscript and wider many-electron/String Mechanics source branches are still distinct source-recovery tasks, not silently covered by this effective two-spin calculation.

The next scheduled pass is **gravity, cosmology and planetary mechanisms**, continuing the source-based response and geometry work rather than redefining the atomic or geometric state to obtain a desired comparison.

# Source and attribution record

**S1.** Joseph Shields, *Relational Information Time: Exact Copy Dynamics, Spinorial Completion, and Atomic Frequency Ratios*, source v1.1, 1 October 2026. Library file `file_00000000c65881fabffc9edbb51a323d`; unchanged archive and fresh replay included. Sections 4, 6--11 and the one-anchor extension support the quantum instrument, physical Hamiltonians, spectral consequences and calibration distinctions.

**S2.** Joseph Shields, *One Hydrogen Atom: The Complete Relational Construction*. Library file `file_000000001ba082308971ddd287412800`; extracted source text included. The earlier orbital/radial status is reconciled with S1, not treated as the last word of the programme.

**S3.** *Hydrogen on D4 and H4: discrete S3 mode test*, 27 July 2026 source archive `file_0000000002d881fa86c163d55dd1bb3f`. Original data and the non-executable runner are preserved; independent kernel reproduction is new to this pass.

**S4.** *Continuance: the four-view retained-depth clock*, 5 October 2026, `file_000000000cc0820ba3a55aaac2a68106`. Its inherited channel and environment conditions are continued here.

**S5.** *UM Golden Angle / Information Bridge Continuation State*, 2 September 2026, `file_00000000d4f48207a57121b92590f95d`, spin-preparation section. An extracted relevant range is included.

**P1.** NIST, *Atomic Spectroscopy: Atomic States, Shells, and Configurations*, subsection Hydrogen and Hydrogen-like Ions. Official physical context for the electron/proton magnetic origin of hydrogen hyperfine splitting. Accessed 10 October 2026. `https://www.nist.gov/pml/atomic-spectroscopy-compendium-basic-ideas-notation-data-and-formulas/atomic-spectroscopy-10`

**P2.** M. Ziman, P. Stelmachovic, V. Buzek, M. Hillery, V. Scarani and N. Gisin, *Quantum homogenization*, arXiv:quant-ph/0110164 (2001); published as *Diluting quantum information: An analysis of information transfer in system-reservoir interactions*, Physical Review A **65**, 042105 (2002). Prior partial-swap and retained-reservoir framework. `https://arxiv.org/abs/quant-ph/0110164`

**P3.** Y.-X. Liu, L. F. Wei and F. Nori, *Quantum tomography for solid state qubits*, Europhysics Letters **67**, 874--880 (2004), arXiv:quant-ph/0402179v3. Prior tomography using Heisenberg and related exchange interactions with spin operations. No priority claim for spin-exchange tomography is made. `https://arxiv.org/abs/quant-ph/0402179`

**P4.** S. Kretschmer, K. Luoma and W. T. Strunz, *Collision model for non-Markovian quantum dynamics*, Physical Review A **94**, 012106 (2016), arXiv:1603.00408. Prior retained-environment and enlarged-state construction; its amplitude-damping model is not claimed identical to the dephasing/reset family derived here. `https://arxiv.org/abs/1603.00408`

**P5.** NIST Digital Library of Mathematical Functions, sections 18.18(ii) and the ultraspherical addition theorem, with the $S^3$ specialization normalized in Section 11. `https://dlmf.nist.gov/18.18` The addition-kernel argument here explicitly fixes dimension and measure; it does not substitute the ordinary two-sphere addition formula for the three-sphere one.

External sources were checked on 10 October 2026. Source-listed atomic tables in the unchanged replay are archival comparison inputs; they are not newly downloaded measurements. No external source PDFs or font files are distributed.
