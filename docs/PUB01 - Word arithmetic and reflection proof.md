# PUB01 — word arithmetic, carries and reflection

**Source:** unnumbered material around Proposition 1 in `PUB01/paper.tex`, lines 91–114. **Status:** the printed modulo-21 example, three word equations, retained-state addition and unit-base digitwise complement are Lean checked.

## The modulo-21 carry calculation

Start from state 13. With multipliers 10 then 2, the states are **13 → 4 → 8**, and the quotients are 6 then 0. Reversing the multipliers gives **13 → 5 → 8**, with quotients 1 then 2. Lean checks each state and quotient directly and then checks the paper’s weighted equality

$$2(6)+0=10(1)+2=12.$$

This is one worked instance of Proposition 1’s general quotient-composition law; the example is now bound to its exact source numbers.

## Concatenating words

Let $W_k(r)$ be the integer value of the next $k$ base-$\beta$ digits. Proposition 1’s quotient-composition identity, applied to the multipliers $\beta^k$ and $\beta^\ell$, gives

$$W_{k+\ell}(r)=\beta^\ell W_k(r)+W_\ell(T_{\beta^k}(r)).$$

The first block is shifted left by $\ell$ digit places. Lean proves this for every canonical state and widths, including width zero; the paper’s positive-width use is included.

## Adding two states

Let $v=(r+s)\bmod q$, $h=\lfloor(r+s)/q\rfloor$, and let $c$ be the quotient when the two retained successors are added. Lean proves the exact source identity in an equivalent natural-number form:

$$W_k(v)+\beta^k h=W_k(r)+W_k(s)+c.$$

Moving the $\beta^k h$ term to the right in the integers gives the paper’s displayed equation. This form avoids silently truncating a negative intermediate result in natural-number subtraction. A second theorem proves the retained successor of $v$ is the sum of the two retained successors modulo $q$.

## Reflecting a nonzero state

For $0<r<q$, the source compares the width-$k$ words of $r$ and $q-r$. Their values satisfy

$$W_k(r)+W_k(q-r)=\beta^k-1+\mathbf 1_{q\mid\beta^k r}.$$

Lean proves the boundary correction directly from the addition-wrap identity. When $\gcd(\beta,q)=1$, divisibility by $q$ would force $q\mid r$, impossible for a nonzero canonical state. The indicator then vanishes, so the two word values sum to the all-maximal width-$k$ word. Applying that identity at widths $j$ and $j+1$, then subtracting their common prefixes through the concatenation rule, proves that **each pair of digits at position $j$ sums to $\beta-1$**. Thus the paper’s digitwise-complement sentence is checked, not inferred only from one whole-word sum.

## Exact Lean correspondence

| Printed clause | Checked declaration |
| --- | --- |
| Modulo-21 state paths, individual quotients and weighted 12 | `mod21_carry_paths`; `mod21_carry_quotient_values`; `mod21_carry_quotients` |
| Word concatenation | `word_concatenation` |
| Addition wrap and retained state | `word_addition_source`; `word_addition_successor` |
| Reflection with exact boundary indicator | `reflected_word_source` |
| Unit-base value and digitwise complements | `unit_base_no_reflection_boundary`; `reflected_word_unit_base`; `reflected_digits_unit_base` |

**Code:** `Continuance/NumberOcean/WordArithmetic.lean`. The general proofs use exact quotient–remainder balance; the modulo-21 calculation is closed by exact natural-number evaluation. Independent mathematical review and native Obsidian visual inspection remain open.

[[PUB01 - Supporting claim inventory|Supporting inventory]] · [[PUB01 - Quotient and remainder proofs|Proposition 1]] · [[PUB01 - Proof Package|PUB01 result map]] · [[00 - Proof Packages|All packages]]
