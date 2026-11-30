# PUB01 — quadratic carrier proofs

**Coverage:** coordinate overview for Proposition 10 and Theorem 11.
Detailed proof correspondence appears in [[PUB01 - Polynomial quotient proof]]
and [[PUB01 - Dual recovery proof]]. Current acceptance is recorded in the package index.

## The retained state

A state is a pair $(a,f)$. Its next state is

$$U_\kappa(a,f)=(f,a+\kappa f).$$

The coefficient and coordinates lie in a commutative ring. This includes
the integers and the modular rings used in the manuscript.

The inverse is immediate:

$$U_\kappa^{-1}(a,f)=(f-\kappa a,a).$$

Substituting either expression into the other recovers both coordinates.
No division is used.

## Repeated updates and oriented area

Define $A_0=0$, $A_1=1$ and $A_{n+2}=\kappa A_{n+1}+A_n$.
Induction gives

$$U_\kappa^{n+1}(a,f)=
\bigl(A_na+A_{n+1}f,\ A_{n+1}a+A_{n+2}f\bigr).$$

The determinant of the state and its successor is

$$Q_\kappa(a,f)=a^2+\kappa af-f^2.$$

Substitution proves $Q_\kappa(U_\kappa(a,f))=-Q_\kappa(a,f)$.

## A scalar reading with a retained coordinate

Assume a root $\beta$ satisfies $\beta^2=\kappa\beta+1$. Define

$$r=a+\beta f,\qquad \gamma=\kappa-\beta.$$

The pair $(r,f)$ recovers the state as $a=r-\beta f$. Its update is

$$r'=\beta r,\qquad f'=r+\gamma f.$$

These identities follow by substitution and the root equation. The retained
coordinate $f$ prevents information loss even when two scalar readings
fail to distinguish the original state.

## Two scalar readings

For $s=a+\gamma f$, subtraction gives $s-r=(\gamma-\beta)f$.
If an inverse $v$ of $\gamma-\beta$ exists, then

$$f=v(s-r),\qquad a=r-\beta f.$$

The inverse formulas are checked under that explicit inverse equation.
The modular gcd criterion and exact number of preimages are proved in
[[PUB01 - Dual recovery proof]].

## Detailed proofs and remaining paper work

- [[PUB01 - Polynomial quotient proof]] proves the unique normal form,
  multiplication, operator-power identity and determinants.
- [[PUB01 - Dual recovery proof]] proves the exact ambiguity count,
  recovery criteria, retained coordinates and worked modular examples.
- Other PUB01 results and supporting claims remain open. The paper index
  distinguishes accepted results from pending formalisation.

Formal file: `Continuance/NumberOcean/QuadraticCarrier.lean`.
The exact checked declarations are listed in the result registry and axiom receipt.

[[PUB01 - Proof Package|Return to PUB01]] · [[Proof standard|Proof and evidence labels]]
