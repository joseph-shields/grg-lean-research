# PUB06 — triple orientation classes

**Source:** the PUB06 supplement, “The two three-plane classes,” following the numbered erasure Corollary 5.2.

**Status:** The twenty actual icosahedral triples, their two sign classes, and the source Gram determinant formula are Lean checked. The supplement's full characteristic polynomials and all five eigenvalues for both classes remain exact computational evidence and are **not yet Lean checked**. This page records supporting work; it does not change the already checked numbered corollary.

## The finite classification

`icoTripleAxes` lists all twenty triples of the six printed normalized axes. `ico_triple_axes_match_subset` proves that each row equals the corresponding retained subset in the existing theorem, and `ico_triple_axis_injective` checks the three axes are distinct. `icoNegativeTriple` lists the ten triples with negative orientation product; `ico_negative_triple_card` proves its size is ten, leaving ten positive triples.

For ordered unit axes $a,b,c$, define the orientation product

$$
\tau(a,b,c)=(a\cdot b)(b\cdot c)(c\cdot a).
$$

Reversing any single axis flips two factors, so the product is unchanged. Lean computes the dot products from the actual source-normal coordinates and proves, for every table row,

$$
\tau=\begin{cases}
-\sqrt5/25,&\text{negative class},\\
+\sqrt5/25,&\text{positive class}.
\end{cases}
$$

The proof uses the already checked $\|a\|=1$, $\texttt{icoSmall}\,\texttt{icoLarge}=\sqrt5/5$, and $\texttt{icoLarge}^2-\texttt{icoSmall}^2=\sqrt5/5$. It is finite symbolic arithmetic, with no floating-point sign tests.

## Gram determinant

`ico_triple_gram_determinant` expands the determinant of the **actual** three-vector Gram matrix. Its three diagonal entries are one; each off-diagonal square is $1/5$; the remaining term is twice the orientation product. `ico_triple_gram_source_formula` then proves the supplement's exact expression

$$
\det\operatorname{Gram}(a,b,c)
=\frac25+s\frac{2}{5\sqrt5},\qquad s\in\{-1,+1\}.
$$

This checks the axis geometry used to divide the triples into classes. It does not yet show that the information operator has the characteristic polynomial printed in the supplement. The independent exact Python certificate at `verification/computations/PUB06-three-plane-exact.json` verifies all twenty polynomials over $\mathbb Q(\sqrt5)$, but remains a separate computational check until its source-to-Lean matrix equality and determinant factorization are formalized.

**Next proof step:** represent the actual five-dimensional retained information matrix in a Frobenius-orthonormal coordinate basis, prove the two representative characteristic polynomials in Lean, then transport or finitely check the result for all twenty rows.

[[PUB06 - Orbit-record erasure proof|Numbered erasure theorem]] · [[PUB06 - Proof Package|PUB06 package]].
