# PUB02 — base-modulus symbol rate

**Supporting claim:** An injective $m$-reading schedule over
$\mathbb Z/q\mathbb Z$ contains $q^2$ distinct state records and has rate
$2/m$ when information is measured in base-$q$ symbols.

The model fixes $q\ge2$ and the paper's two-register recurrence. A schedule
contains one first-coordinate residue per labelled acquisition time. The
record length is $m=1+\text{length of the lag list}$, so $m\ge1$. The rate
is defined exactly as

$$R_q=\frac{\log_q|\operatorname{im} C_{\mathcal T}|}{m}.$$

This is an information-count ratio for the set of **attained** records. It
does not claim a noisy-channel capacity or a bitrate per unit of elapsed
physical time.

The earlier Lean fibre theorem gives
$|\operatorname{im} C_{\mathcal T}|=q^2/g_{\mathcal T}$ and says the actual
finite-vector record is injective exactly when $g_{\mathcal T}=1$. Thus an
injective schedule has $q^2$ attained words. Since $q>1$,
$\log_q(q^2)=2$, and division by the positive reading count gives
$R_q=2/m$. The result includes the precise $q\ge2$ condition: at $q=1$,
base-$q$ logarithmic information would not have this meaning.

| Lean declaration | Role |
| --- | --- |
| `scheduleSymbolRate` | Defines $R_q$ from the cardinality of the actual attained range |
| `injective_schedule_image_card` | Derives $q^2$ attained words from injectivity |
| `injective_schedule_symbol_rate` | Proves the exact $2/m$ identity |

The declarations are in `Continuance/ScheduledRecovery/Rate.lean`. They
depend on the already checked `vector_schedule_injective_iff` and
`vector_schedule_image_card`; the logarithm step uses standard Mathlib
identities. The full build and transitive axiom audit are in
`verification/current-proof-receipt.json`.

[[PUB02 - Proof Package|PUB02 results]] · [[PUB02 - Supporting claims and evidence|Other supporting claims]] · [[Proof standard|Evidence labels]]
