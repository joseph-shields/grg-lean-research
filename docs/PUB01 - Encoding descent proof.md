# PUB01 — when an encoding supports exact updates

**Source:** the unnumbered fixed-encoding paragraph after `eq:lift`, `PUB01/paper.tex`, lines 322–326. **Status:** the update and readout criteria, finite compositions, and a precise optional-update admissibility contract are Lean checked.

## The exact condition

Let $E:X\to Y$ encode a state, and let $U_a:X\to X$ be an update for each action $a$. An update on the **attained image** $E(X)$ must send $E(x)$ to $E(U_a(x))$. This assignment is well-defined exactly when

$$E(x)=E(y)\quad\Longrightarrow\quad E(U_a(x))=E(U_a(y))$$

for every action and pair of states. Necessity follows by applying one image update to the common encoded input. For sufficiency, choose any state representing an attained encoded value, update it, and encode the result. The condition makes the answer independent of the representative. Lean proves both directions and constructs the induced map on $E(X)$, including an empty image when $X$ is empty.

A readout $O_j$ descends by the same argument exactly when $E(x)=E(y)$ implies $O_j(x)=O_j(y)$. The induced readout is defined only on attained encoded states, as the source says.

If the update condition holds for each generator, Lean applies the checked `run` recursion to show that encoding commutes with **every finite action sequence**, including the empty one. This makes the ordered-composition claim explicit.

## Partial updates and admissibility

For a partial update represented as $U:X\to\operatorname{Option}(X)$, the exact image-level condition is equality of the optional encoded outputs whenever $E(x)=E(y)$. Lean proves that this is equivalent to two concrete requirements:

1. Equivalent states agree on whether the update is available.
2. When it is available at both, the resulting encoded states agree.

The first requirement is the paper’s admissibility caveat stated as a domain condition. The partial result uses this explicit `Option` model; no claim is made about another unstated partial-update convention.

## Exact Lean correspondence

| Source clause | Checked declaration |
| --- | --- |
| Attained encoded space and state embedding | `EncodingImage`; `imageState` |
| Update exists iff its output is constant on encoding fibres | `UpdateFibreCondition`; `ExactImageUpdate`; `induced_image_update_spec`; `exact_image_update_iff_fibre_condition` |
| Readout has the analogous fibre criterion | `ReadoutFibreCondition`; `ExactImageReadout`; `exact_image_readout_iff_fibre_condition` |
| Every finite ordered composition commutes with encoding | `induced_image_updates_preserve_sequences` |
| Partial update preserves admissibility and encoded outputs | `PartialUpdateFibreCondition`; `exact_image_partial_update_iff_fibre_condition`; `partial_update_fibre_condition_iff_domain_and_output` |

**Code:** `Continuance/NumberOcean/EncodingDescent.lean`. The proof uses representative choice to construct an image map from the fibre condition; it is an existence proof, not an executable lookup table. Independent mathematical review remains open.

[[PUB01 - Proof Package|PUB01 result map]] · [[PUB01 - Finite word-history lift proof|Compatible histories]] · [[PUB01 - Future equivalence proof|Theorem 6 proof]] · [[00 - Proof Packages|All proof packages]]
