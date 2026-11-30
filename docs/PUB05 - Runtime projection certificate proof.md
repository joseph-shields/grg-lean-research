# PUB05 — runtime projection certificates

**Status: checker soundness and nine source-runtime certificates Lean checked.** Every recorded return is within $10^{-6}$ in Frobenius norm of the exact nearest physical matrix. Each certificate also supplies an exactly positive trace-one candidate. The input-tolerance contract is checked separately; unrestricted producer/backend success is not claimed.

[[PUB05 - Proof Package|Paper index]] · [[PUB05 - Numerical projection certificates proof|Posterior error theorem]] · [[PUB05 - Supporting claims and evidence|Supporting evidence map]].

## What the checker accepts

The certificate contains exact rational real and imaginary parts for:

- The Hermitian input $A$, stored numerical return $R$ and physical candidate $P$.
- Positive-factor witnesses for $P$ and the dual slack $Z=tI-(A-P)$.
- The real factor weights and the scalar $t$.

For a factor matrix $L=L_r+iL_i$ with nonnegative diagonal weights $d$, positivity follows from $L\operatorname{diag}(d)L^*$. The checker verifies its real and imaginary parts by exact rational matrix identities. It also checks trace one and the quantitative error budgets.

The factorization algorithm and numerical eigensolver propose values. Lean's checks establish the required identities and inequalities for those values. No numerical positivity assertion is trusted as a proof.

## Universal soundness theorem

Write

$$
g=t-\operatorname{Re}\operatorname{Tr}((A-P)P),\qquad
e^2=\|R-P\|_F^2.
$$

The rational checker verifies

$$
g\leq\frac{1}{8\times10^{12}},\qquad
e^2\leq\frac{1}{4\times10^{12}}.
$$

Positive slack and a physical candidate give the posterior bound $\|P-P_*\|_F\leq\sqrt{2g}$. Therefore both terms in

$$
\|R-P_*\|_F\leq\|R-P\|_F+\|P-P_*\|_F
$$

are at most $5\times10^{-7}$. Lean proves

$$
\boxed{\|R-P_*\|_F\leq10^{-6}}.
$$

This soundness theorem applies to **any** rational certificate satisfying the checks. The nine observations below establish that the actual recorded source returns have such certificates. A failed check does not yield a certified result.

## Recorded source runs

All inputs are finite four-by-four matrices that are exactly Hermitian when their binary floating-point entries are interpreted as rationals. The recorded backend is NumPy 2.5.3. Dense cases use seed `20261014`.

| Case | Input and purpose | Kernel result |
|---|---|---|
| `mixed` | Maximally mixed $I/4$ | Physical candidate and distance bound checked |
| `decimal` | Diagonal values written as 0.1, 0.2, 0.3, 0.4; preserves the earlier trace-defect observation | Checked |
| `zero` | Zero input; nearest matrix is full rank | Checked |
| `rank_one` | Diagonal $(2,-1,0,0)$; one active output eigenvalue | Checked |
| `rank_two` | Diagonal $(1,1,-1,-1)$; two active output eigenvalues | Checked |
| `rank_three` | Diagonal $(1/2,1/2,1/2,-1)$; three active output eigenvalues | Checked |
| `dense_complex` | Dense complex Hermitian input | Checked |
| `dense_real` | Dense real symmetric input | Checked |
| `dense_fullrank` | Dense complex perturbation near $I/4$ | Checked |

The candidate is constructed by exactly interpreting the proposed numerical columns and nonnegative weights, reconstructing their weighted matrix, and normalizing its positive trace. Exact rational LDL factors certify candidate and slack positivity. The checker includes the distance between the original stored return and this exact candidate, so final numerical matrix multiplication is included in the recorded bound.

The stored return itself is not asserted exactly physical. The previous [[PUB05 - Numerical projection certificates proof#An observed source rounding case|trace-one failure]] remains valid. The certificate's physical candidate and the original return are distinct artifacts.

## Source binding and verification

`tools/certify_pub05_projection.py` freshly calls the frozen source routine and records all input/output/candidate/factor entries as exact rationals. It emits `GeneratedProjectionCertificates.lean`, whose nine checks use `decide +kernel`. Each checked case then instantiates the universal soundness theorem.

The `--verify` mode regenerates the expected witness text in memory and compares it with the existing file. It preserves the checked proof source. The full verifier first builds and audits the proofs, then freshly recomputes the source runs and matches their rational certificates. The current receipt records this kernel gate, source identity and all case data.

Artifacts:

- `verification/computations/PUB05-projection-certificates.json`: exact data, source/proof/checker hashes and backend identity.
- `Continuance/SpinReadout/RationalComplexMatrix.lean`: proved rational-to-complex matrix transport and positive-factor algebra.
- `Continuance/SpinReadout/RationalProjectionCertificate.lean`: rational checks and `source_rational_projection_certificate_sound`.
- `Continuance/SpinReadout/GeneratedProjectionCertificates.lean`: nine kernel checks and nine concrete physical/error guarantees.

## Remaining numerical scope

These records certify the listed inputs. General soundness certifies any subsequently verified certificate. It does not prove that the generator succeeds for every source input or numerical backend.

The earlier nine records use exact Hermitian inputs. [[PUB05 - Hermitian input tolerance proof|The tolerance proof]] now establishes the arbitrary-complex input decomposition, exact Hermitian target binding and three additional source-accepted tolerance certificates. It also records source/certificate rejections and an explicit admission policy. The 0.1c working manuscript matches the checked contract. Physical validation and independent review remain separate gates; unrestricted backend success is not claimed.
