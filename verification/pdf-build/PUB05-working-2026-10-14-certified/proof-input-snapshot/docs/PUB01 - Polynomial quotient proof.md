# PUB01 — polynomial quotient proof

**Result:** Proposition 10, “Continuation by multiplication”.

**Scope:** any commutative ring $R$; the manuscript uses $R=\mathbb Z$.

## Claim in plain language

A pair of numbers can represent one element of a polynomial quotient.
Multiplying that element by $t$ performs exactly one recurrence step.
The representation is unique, and the step can be reversed.

## Definitions

| Symbol | Meaning |
| --- | --- |
| $\kappa$ | Fixed recurrence coefficient in $R$ |
| $(a,f)$ | Two retained coordinates in $R$ |
| $t$ | The quotient's generator, satisfying $t^2=\kappa t+1$ |
| $U_\kappa$ | Update $(a,f)\mapsto(f,a+\kappa f)$ |
| $A_n$ | Recurrence with $A_0=0$, $A_1=1$, $A_{n+2}=\kappa A_{n+1}+A_n$ |

The quotient identifies polynomials whose difference is a multiple of
$t^2-\kappa t-1$. In Lean, this quotient is `AdjoinRoot (quadraticPolynomial κ)`.

## Step 1 — identify the quotient with coordinate pairs

The quadratic algebra has coordinates $(a,f)$ and generator $\omega=(0,1)$.
Its generator satisfies $\omega^2=1+\kappa\omega$.

There are two algebra maps: one sends $t$ to $\omega$; the other sends
$\omega$ to $t$. Both preserve the coefficients in $R$.
Their compositions fix the generators and coefficients, so both compositions
are the identity. The maps therefore form an algebra isomorphism.

Consequently, every quotient element has exactly one expression $a+ft$.
This proves existence and uniqueness; uniqueness is not assumed as a coordinate convention.

## Step 2 — compute multiplication

Replacing $t^2$ by $\kappa t+1$ gives

$$(a+ft)(c+gt)=(ac+fg)+(ag+fc+\kappa fg)t.$$

The Lean proof establishes this identity in the actual polynomial quotient.
Setting the first factor to $t$ gives

$$t(a+ft)=f+(a+\kappa f)t.$$

Thus multiplication by $t$ is the update $U_\kappa$.

## Step 3 — reverse the update

The relation gives $t(t-\kappa)=1$. Hence $t$ is invertible, with inverse
$t-\kappa$. In coordinates,

$$U_\kappa^{-1}(a,f)=(f-\kappa a,a).$$

Both compositions are checked. No division in $R$ is needed.

## Step 4 — express any positive number of steps

Induction on $m\ge0$ proves

$$U_\kappa^{m+1}(x)=A_{m+1}U_\kappa(x)+A_mx.$$

Here addition and scalar multiplication act on both coordinates.
Taking $n=m+1$ is exactly the manuscript's operator identity for $n\ge1$.
The Lean statement uses $m+1$ to express the positive exponent without
subtraction on natural numbers.

## Step 5 — track the oriented area

Use the state and its successor as the columns of a two-by-two matrix:

$$Q_\kappa(a,f)=\det\begin{pmatrix}a&f\\f&a+\kappa f\end{pmatrix}
=a^2+\kappa af-f^2.$$

The update matrix has determinant $-1$. Substitution also checks directly that

$$Q_\kappa(U_\kappa x)=-Q_\kappa(x).$$

The determinant is signed. Its absolute magnitude is unchanged.

## Exact Lean correspondence

All names below belong to `Continuance.NumberOcean`.

| Proof step | Checked declaration |
| --- | --- |
| Inverse algebra maps | `quadraticQuotientEquiv` |
| Unique coordinate pair | `quotient_normal_form_exists_unique` |
| Coordinates represent $a+ft$ | `quotient_coordinate_expression` |
| Quotient multiplication formula | `quotient_coordinate_multiplication` |
| Multiplication by $t$ gives the update | `quotient_generator_is_update` |
| Explicit inverse of $t$ | `quotient_generator_inverse` |
| Both coordinate inverses | `reverse_after_continue`, `continue_after_reverse` |
| Operator-power identity | `recurrence_operator_power` |
| Actual successor matrix determinant | `successor_matrix_determinant` |
| Actual update matrix determinant | `recurrence_matrix_determinant` |
| Area changes sign | `oriented_area_changes_sign` |

Formal files: `Continuance/NumberOcean/QuadraticQuotient.lean` and
`Continuance/NumberOcean/QuadraticCarrier.lean`.
The registry and current receipt record the accepted coverage and axiom audit.
The correspondence review is by Codex; independent mathematical review remains open.

[[PUB01 - Quadratic carrier proofs|Coordinate overview]] · [[PUB01 - Dual recovery proof|Two modular readings]] · [[PUB01 - Proof Package|PUB01 index]]
