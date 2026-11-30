# PUB05 — input tolerance and certified projection policy

**Status: mathematical input contract and three source-runtime tolerance certificates Lean checked.** The original source can accept a slightly non-Hermitian matrix. The certificate records that original input and its exact Hermitian part; it does not relabel the original as Hermitian.

[[PUB05 - Proof Package|Paper index]] · [[PUB05 - Runtime projection certificate proof|Runtime checker and nine earlier cases]] · [[PUB05 - Supporting claims and evidence|Supporting evidence map]].

## The correct target for a complex input

For any complex four-by-four matrix $M$, define

$$
H=\frac{M+M^*}{2},\qquad K=\frac{M-M^*}{2}.
$$

Lean proves $H$ is Hermitian, $K^*=-K$ and $M=H+K$. Every Hermitian competitor $Q$ satisfies

$$
\|Q-M\|_F^2=\|Q-H\|_F^2+\|K\|_F^2.
$$

The skew-part contribution is the same for every physical matrix. The exact nearest physical matrix to $M$ is therefore the checked spectral projection of $H$. This holds for arbitrary complex input, without a small-error premise.

The proof uses the actual matrix Frobenius norm and trace expansion. It includes competitors with arbitrary off-diagonal entries.

## Binding the original input to the certificate

The input's real and imaginary entries are interpreted as exact binary rationals. Rational identities bind the certificate's Hermitian target to

$$
H_r=(M_r+M_r^T)/2,\qquad H_i=(M_i-M_i^T)/2.
$$

The tolerance checker proves the original input satisfies

$$
\|M-M^*\|_F\leq10^{-9}.
$$

It also checks the candidate's positive-factor identities, trace one, dual slack and stored-return error budget. For any positive rational requested radius $\epsilon$, the checks imply

$$
\|R-P_*\|_F\leq\epsilon,
$$

where $R$ is the original stored source return and $P_*$ is the exact nearest physical matrix to the original input $M$.

The three records below use $\epsilon=10^{-6}$. The earlier nine exact-Hermitian certificates retain their same $10^{-6}$ bounds and data.

## Source-accepted tolerance observations

The frozen source and NumPy 2.5.3 accept these deliberately non-Hermitian inputs. Every entry, candidate and factor is retained as an exact rational; the kernel checks the input binding and quantitative guarantees.

| Case | Original input modification | Result |
|---|---|---|
| `real_upper` | Add $10^{-10}$ to one upper entry of $I/4$, leaving the lower entry unchanged | Kernel-certified physical candidate and original-return error $\leq10^{-6}$ |
| `imaginary_diagonal` | Add $i10^{-10}$ to one diagonal entry of $I/4$ | Same guarantee |
| `dense_upper` | Add $10^{-10}$ to one upper entry of the recorded dense complex Hermitian input | Same guarantee |

“$10^{-10}$” in this table describes the floating-point value supplied to the run. Its exact binary rational is recorded and used in the proof. The tolerance condition is checked exactly on those recorded entries.

## Retained failures and improved proposal

For `real_upper`, a candidate proposed using the source's original factors failed the requested certificate budget. That is a certificate-budget rejection; it does not establish that the source return has error larger than the requested bound.

A candidate proposed from the Hermitian target passed the same budget. The stored source return is unchanged and remains in the exact distance check. The certificate therefore accounts for the original computation while using a better witness for its bound. Both observations remain in the receipt.

A separate input with an upper perturbation written as $10^{-6}$ is rejected by the source. Lean proves its exact adjoint defect exceeds the declared tolerance, so **no** certificate for that input can satisfy the tolerance checks, regardless of the requested output radius.

## Admission and rejection policy

A result is certified only when all stages pass:

1. The input has four-by-four shape, finite entries and positive requested error radius. The original source accepts the input.
2. The exact recorded input meets the declared domain: exact Hermitian input, or the verified adjoint-defect bound for the tolerance path.
3. Exact rational factor identities, nonnegative weights, physical trace and error budgets pass.
4. The emitted certificate passes Lean's kernel checks and the transitive axiom audit.
5. Fresh source-runtime recomputation matches the checked witness file.

An invalid factor, failed budget, source exception, nonfinite value, mismatched witness or failed kernel gate yields no certified result. The policy does not promise certificate construction succeeds on every possible source input or backend. The exactly physical candidate is distinct from the original numerical return.

## Evidence and working manuscript scope

- `HermitianInputProjection.lean`: decomposition, loss identity and nearest physical matrix for arbitrary complex input.
- `RationalToleranceCertificate.lean`: parameterized checker soundness, exact rational Hermitian-part binding and input-defect bound.
- `GeneratedInputToleranceCertificates.lean`: three admitted source observations and the impossible outside-tolerance certificate.
- `tools/certify_pub05_input_tolerance.py`: fresh source observations, retained failures and witness generation/comparison.
- `verification/computations/PUB05-input-tolerance-certificates.json`: exact data and source/proof/checker/backend identity.

The 0.1c working manuscript and Markdown now state this quantitative certified-admission contract; the registered parent mathematical claim is checked within that scope. An exact ideal projection theorem and a bounded numerical return are different claims. The earlier trace-one failure remains preserved. Unrestricted numerical generator/backend success is not established by these records.
