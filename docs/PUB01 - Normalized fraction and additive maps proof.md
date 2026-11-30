# PUB01 — normalized fraction and additive maps

**Source:** frozen PUB01 paper.tex, lines 233–239. **Status:** the normalized update, scaling, divisor projection and additive-map classification/count are Lean checked. The rational fraction coordinate and the residue state are kept as separate types.

## The fraction coordinate

For a canonical remainder $0\le r<q$ with $q>0$, define $x=r/q$ as a rational number. Lean proves $0\le x<1$, so this is the standard representative of its class in $\mathbb Q/\mathbb Z$. Two rational coordinates have the same fractional part exactly when their difference is an integer (rational_fraction_class_iff).

The digit and next normalized state are exactly

$$d=\lfloor\beta x\rfloor=\left\lfloor\frac{\beta r}{q}\right\rfloor,\qquad
x'=\operatorname{fract}(\beta x)
=\beta x-\lfloor\beta x\rfloor
=\frac{(\beta r\bmod q)}{q}.$$

The declarations normalized_digit and normalized_update use Mathlib's rational floor and fractional-part identities. They connect the actual integer quotient/remainder engine to the normalized rational coordinate; neither equation is inferred from similar-looking digit strings.

## Scaling and divisor reduction

For $t>0$, replacing $(r,q)$ by $(tr,tq)$ leaves $r/q$ unchanged. Lean also proves the stronger trajectory statements for **every** step $n$:

$$r_n^{(tq)}=t\,r_n^{(q)},\qquad d_n^{(tq)}=d_n^{(q)}.$$

These are normalized_scale, scaled_remainder_path and scaled_digit_stream. The individual one-step quotient and remainder identities are checked separately.

If a positive divisor $h$ divides $q$, reducing a state modulo $h$ is the ring homomorphism $\mathbb Z/q\mathbb Z\to\mathbb Z/h\mathbb Z$. divisor_projection_on_remainder identifies its output with the canonical remainder; divisor_projection_commutes proves it intertwines multiplication by the base. On normalized fractions the same projection is

$$\frac{r\bmod h}{h}
=\operatorname{fract}\!\left(\frac qh\frac rq\right).$$

This is divisor_fraction_projection. It generally changes the fraction: the checked witness $r=1$, $q=6$, $h=3$ sends $1/6$ to $1/3$. A divisor projection is therefore a state factor, not a replacement of the original fraction by an equal rational value.

## Every additive map and its count

Let $F:\mathbb Z/q\mathbb Z\to\mathbb Z/h\mathbb Z$ be additive and put $u=F(1)$. Lean proves for every canonical state $r$ that

$$F(r)=ur\pmod h.$$

The value $u$ is allowed exactly when $q u=0\pmod h$, equivalently $h\mid q\,u_{\mathrm{val}}$. additiveMapImageEquiv is an actual equivalence between additive maps and these allowed values: it constructs a map from each allowed $u$ with Mathlib's quotient lift and proves the two directions inverse.

The allowed values are the kernel of multiplication by $q$ on $\mathbb Z/h\mathbb Z$. The checked scalar-kernel theorem counts that kernel as

$$\#\operatorname{Hom}_{\mathrm{add}}(\mathbb Z/q\mathbb Z,\mathbb Z/h\mathbb Z)
=\gcd(q,h).$$

This is additive_map_count. additive_map_commutes_integer_multiplier proves that **every** such map commutes with multiplication by any common integer multiplier, including negative ones. The count assumes $h>0$; the source's positive moduli satisfy it.

| Source clause | Checked Lean declaration |
| --- | --- |
| Rational class and canonical coordinate | normalizedFraction; normalized_fraction_mem_Ico; normalized_fraction_canonical; rational_fraction_class_iff |
| Fractional-part update and digit floor | normalized_update; normalized_digit |
| Common scaling and all-step paths | normalized_scale; scaled_successor; scaled_digit; scaled_remainder_path; scaled_digit_stream |
| Divisor state projection and changed fraction | divisor_projection_on_remainder; divisor_projection_commutes; divisor_fraction_projection; divisor_projection_changes_fraction_example |
| Scalar form, well-definedness and count | additiveMapImageEquiv; additive_map_canonical_formula; additive_image_condition_iff_dvd; additive_map_count |
| All common integer multipliers | additive_map_commutes_integer_multiplier |

**Code:** Continuance/NumberOcean/FractionMaps.lean. The proof uses exact rational and finite-group identities, with no simulation. Independent mathematical review and native Obsidian visual inspection remain open.

[[PUB01 - Supporting claim inventory|Supporting inventory]] · [[PUB01 - Proof Package|PUB01 result map]]
