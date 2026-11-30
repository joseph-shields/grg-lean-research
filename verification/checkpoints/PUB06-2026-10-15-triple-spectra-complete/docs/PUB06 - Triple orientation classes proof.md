# PUB06 — triple orientation classes

**Source:** the PUB06 supplement, “The two three-plane classes,” following the numbered erasure Corollary 5.2.

**Status:** The twenty actual icosahedral triples, their two sign classes, the source Gram determinant, and the complete five-dimensional characteristic polynomial for every triple are Lean checked. This is supporting work for the already checked numbered erasure corollary. It is an exact statement about the printed axes and ideal tangent-readout model.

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

## From readings to the five-dimensional operator

Write an STF tensor as $Q(q)$ using the five source coordinates $q$. They are not an orthonormal basis: the Frobenius form is $q^TFq$, where

$$
F=\begin{pmatrix}2&1&0&0&0\\1&2&0&0&0\\0&0&2&0&0\\0&0&0&2&0\\0&0&0&0&2\end{pmatrix},\qquad \det F=24.
$$

For three axes $i,j,k$, let $G_{ijk}$ be the sum of their actual plane-information matrices. `ico_three_information_is_actual_readout` proves $q^TG_{ijk}q$ is exactly the sum of the three squared tangent readings; `ico_frobenius_gram_quadratic` proves $q^TFq=\|Q(q)\|_F^2$. Since $F$ is invertible, the coordinate information operator is $A_{ijk}=F^{-1}G_{ijk}$. Lean proves its characteristic determinant is

$$
\det(zI-A_{ijk})=\frac{\det(zF-G_{ijk})}{\det F}.
$$

This change of coordinates connects the source's Frobenius-orthonormal information matrix to the existing unnormalized STF coordinates. No numerical diagonalization is used.

## Exact factorization and all twenty triples

`ico_negative_information_matrix`, `ico_positive_information_matrix`, and the two `other` matrix lemmas derive $G$ entry by entry from the printed golden-coordinate normals for triples $(1,2,3)$, $(1,3,5)$, $(1,2,5)$ and $(1,3,6)$. Lean expands each $5\times5$ determinant and proves the same class-dependent factorization:

$$
\det(zI-A)=
\left(z-\frac35-\frac{s\sqrt5}{5}\right)
\left[z^2+\left(-\frac65+\frac{s\sqrt5}{10}\right)z
 +\frac3{10}-\frac{3s\sqrt5}{50}\right]^2,
\qquad s\in\{-1,+1\}.
$$

The coordinate cycle and $z$-flip map the actual printed axes to one another. `ico_cycle_frobenius_congruence` and `ico_flip_frobenius_congruence` preserve $F$; the corresponding plane-information congruences preserve $G$ and have determinant-one coordinate maps. Thus they preserve $\det(zF-G)/\det F$. Four seed triples and these two checked transports cover all twenty source-table rows. `ico_all_triple_actual_characteristic` states the result for each row's **named axes**, after proving that the transported set and ordered source triple have the same information sum.

The root identity `ico_triple_source_factor_roots` gives one simple root $3/5+s\sqrt5/5$ and two doubled roots $3/5-s\sqrt5/20\pm\sqrt{29}/20$. `ico_all_triple_coordinate_characteristic_factorization` attaches that identity to the actual coordinate information operator for every source row. This proves the printed algebraic spectrum, including multiplicities. The separate exact-arithmetic Python certificate at `verification/computations/PUB06-three-plane-exact.json` is a cross-check, not a premise of the Lean proof.

[[PUB06 - Orbit-record erasure proof|Numbered erasure theorem]] · [[PUB06 - Proof Package|PUB06 package]].
