# Proof and evidence labels

## Formal status

| Label | Meaning |
| --- | --- |
| Pending | The manuscript claim has no accepted formal coverage yet. |
| Partial | Named components have checked proofs; other components remain open. |
| Lean checked | Every component of this particular statement has an accepted proof and a current receipt. |

A paper is complete only when its numbered results, supporting derivations,
algorithms and claimed examples all meet the applicable standard.
The current working inventory contains 66 numbered results and 94 registered supporting claims; all are Lean checked under their stated models. Additional unnumbered derivations or empirical premises may still require inventory and review.

## What a checked proof establishes

Each proof establishes its conclusion under its displayed mathematical
hypotheses. Physical model assumptions remain visible and separate from
empirical validation. A proof package records the relation between the
manuscript's definitions and the Lean definitions.

The Lean kernel checks the compiled proof terms. The transitive axiom audit
allows the usual Lean mathematical foundations: `propext`, `Classical.choice`
and `Quot.sound`. A theorem may use fewer foundations. Unfinished proofs
using `sorryAx`, additional project axioms and proofs relying on native
computation axioms are rejected by the current acceptance rule.

The build receipt identifies the Lean version, dependency versions, source
hashes and audited declarations. It becomes stale when those inputs change.

## Computational evidence

| Label | What it supports |
| --- | --- |
| Exact bounded check | A stated finite input domain, using exact arithmetic. |
| Symbolic check | A specified algebraic expression and the recorded symbolic method. |
| Certified numerical bound | A mathematical enclosure or certificate with its checking method. |
| Numerical simulation | Observed behaviour for stated inputs, tolerances and random seeds. |
| Archived receipt | A historical run supplied with the source edition. |

Simulations and successful bounded tests do not establish an unrestricted
universal theorem. They can expose errors, test implementations, exhibit
counterexamples and provide independently checked finite certificates.

## Readability requirements

Readability is required for every paper and proof package.

- Give each result a short summary in plain language and its exact mathematical statement.
- Define symbols and technical terms before using them; show assumptions explicitly.
- Use descriptive headings, short paragraphs and numbered proof steps.
- Include worked examples where they clarify the claim or expose a boundary case.
- Link the statement, explanation, Lean declarations and verification evidence.
- Keep proof status and remaining obligations visible beside the result.
- Use impersonal scientific prose; preserve attribution and source provenance.

[[Seven-paper language audit|Current manuscript and proof-note language check]]
records the source and Obsidian reading editions, proof-package notes and the
exact scope of the lexical gate.

## Reading order

Each paper package gives its model, result list, written proofs, formal
correspondence and computational evidence. Symbols are defined before use.
Remaining obligations are listed beside the relevant result.

[[00 - Proof Packages|All seven packages]]
