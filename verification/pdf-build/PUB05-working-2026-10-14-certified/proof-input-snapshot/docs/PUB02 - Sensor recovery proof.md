# PUB02 — sensor recovery proof

**Result:** Proposition 3.1, “Sensor obstruction and coordinate equivalence”.

## Claim in plain language

A scalar sensor can be inadequate even when the underlying state update is
reversible. Two consecutive readings determine whether this sensor can ever
recover the full state. If they cannot, waiting longer or taking more readings
with the same sensor cannot repair the lost information.

If the sensor passes this test, an invertible change of state coordinates
turns its readings into the first-coordinate readings used elsewhere in PUB02.
Every scheduled record, compatible-state count and separation property then
transfers through that same change of coordinates.

## Definitions and assumptions

| Symbol | Meaning |
| --- | --- |
| $q$ | Positive integer modulus; the manuscript takes $q\ge2$ |
| $R_q$ | The modular ring $\mathbb Z/q\mathbb Z$ |
| $x=(a,f)$ | The two-register initial state in $R_q^2$ |
| $\kappa$ | Fixed recurrence coefficient; the manuscript takes an integer $\kappa\ge1$ |
| $U$ | Update $(a,f)\mapsto(f,a+\kappa f)$ |
| $\ell=(u,v)$ | Fixed sensor, with scalar reading $\ell x=ua+vf$ |
| $t$ | Nonnegative integer counting state updates |
| $B_\ell$ | Coordinate map giving the readings at times zero and one |
| $\Delta_\ell$ | Determinant $u^2+\kappa uv-v^2$ in $R_q$ |

A **unit** is a residue with a multiplicative inverse. In $R_q$, being a unit
is equivalent to being coprime to $q$. For the gcd, Lean uses the canonical
integer representative of $\Delta_\ell$. Adding a multiple of $q$ to a
representative does not change that gcd.

The proof does not require $q$ to be prime or a quadratic root to exist.
Matrix and temporal identities hold over any commutative ring. Finite-modulus
arguments require $q\ne0$. Scheduled-record formulas use a natural recurrence
coefficient, which includes the manuscript's stated integer domain.

## Step 1 — retain the first two readings

The coordinate map is the actual matrix

$$
B_\ell=\begin{pmatrix}u&v\\v&u+\kappa v\end{pmatrix}.
$$

Its action is exactly $(\ell x,\ell Ux)$. Lean checks both that action and
its determinant

$$\det B_\ell=u^2+\kappa uv-v^2=\Delta_\ell.$$

Writing $A_0=0$, $A_1=1$ and $A_{n+2}=\kappa A_{n+1}+A_n$, every later
reading satisfies

$$\ell U^{n+1}x=A_{n+1}\ell Ux+A_n\ell x.$$

Thus two states have the same complete history exactly when their two
retained readings agree. This statement covers every nonnegative update
index; it is not a finite enumeration of times.

## Step 2 — prove the exact invertibility test

If $\Delta_\ell$ is a unit, a pair of readings $(r,s)$ has the inverse

$$
a=\Delta_\ell^{-1}\bigl((u+\kappa v)r-vs\bigr),\qquad
f=\Delta_\ell^{-1}(-vr+us).
$$

Lean verifies both compositions: restoring an original state and returning
an arbitrary supplied pair of readings.

For the converse, suppose the coordinate map is injective. Its domain and
codomain are the same finite state set, so it is surjective. Choose preimages
of $(1,0)$ and $(0,1)$ and place them in the columns of a matrix $C$.
Then $B_\ell C=I$. Taking determinants gives

$$\det(B_\ell)\det(C)=1.$$

Therefore $\Delta_\ell$ is a unit. This argument works over a composite
modulus; no field inverse or prime-modulus assumption is introduced.
Together with Step 1, it proves

$$
\text{complete sensor history distinguishes every state}
\quad\Longleftrightarrow\quad\gcd(q,\Delta_\ell)=1.
$$

The manuscript proves necessity by reduction modulo a shared prime. The
formal proof uses the equivalent finite-state argument above.

## Step 3 — keep the same recurrence

Lean proves $B_\ell=uI+vU$ and the actual matrix identity $B_\ell U=UB_\ell$.
The corresponding coordinate functions commute after any number of updates.
Consequently

$$\ell U^t x=eU^t(B_\ell x),\qquad e=(1,0).$$

The transformed state obeys the same recurrence. Its first-coordinate
reading is precisely the original sensor reading, at the same update index.

## Step 4 — transfer scheduled recovery

Represent a schedule by its first acquisition $t_0$ and a list of later
lags $L$. A later slot reads at $t_0+L_j$. The finite vector has one slot
for the first reading and one for each lag. Lean proves equality of the
entire vectors under $x\mapsto B_\ell x$.

For a unit determinant, this coordinate map is a bijection. Restricting it
to the states compatible with any supplied record gives a fibre bijection,
including empty fibres. The set of attainable record vectors is also identical.
In particular, the existing schedule formulas become

$$
g=\gcd\bigl(q,A_{L_0},\ldots,A_{L_{m-2}}\bigr),\qquad
\text{states per attained record}=g,\qquad
\text{attainable records}=q^2/g.
$$

For one acquisition the lag list is empty and $g=q$. Full scheduled recovery
holds exactly when $g=1$, under the sensor's unit-determinant condition.
The formal inverse first applies the existing integer Bézout schedule
recovery to obtain $B_\ell x$, then applies the sensor-coordinate inverse.

## Step 5 — transfer separation without losing distinctness

A bijection preserves distinct states. Lean proves that **exactly the same
ordered pairs of record vectors** arise from distinct states before and after
the coordinate change. This includes equal record vectors when the schedule
itself is ambiguous.

Therefore any distance computed from those vectors has the same attainable
values, minima and bounds. This establishes the transfer required by
Proposition 3.1. The later separation and error-correction theorems still need
their own formal proofs; this transfer does not mark those results complete.

## Step 6 — prove the universal obstruction

If the determinant is not a unit, the coordinate map is not injective.
Choose distinct states $x,y$ with equal coordinates and put $h=x-y$.
Then $h\ne0$ and $B_\ell h=0$.

For every state $z$, additivity gives $B_\ell(z+h)=B_\ell z$. Step 1 then
shows that $z+h$ and $z$ have the same complete sensor history. Thus no
finite schedule using this sensor alone distinguishes all states. The
failure concerns every state through an invisible nonzero difference.

## Step 7 — inspect the modulo 89 example

Take $q=89$, $\kappa=1$ and $(u,v)=(1,10)$. The determinant is

$$1+10-100=-89=0\pmod{89}.$$

Lean checks that $h=(79,1)$ is nonzero and that $B_\ell h=0$. It then proves
$\ell U^t h=0$ for every $t\ge0$.

The sensor also satisfies $\ell Ux=10\ell x$ for every state. Induction gives

$$\ell U^t x=10^t\ell x.$$

Every later reading is determined by the first scalar reading. Waiting
cannot add an independent reading. The constant modular arithmetic uses
Lean's ordinary decision procedure; the all-time statements have general
proofs.

## Exact Lean correspondence

All declarations below are in `Continuance.ScheduledRecovery`.

| Component | Declaration |
| --- | --- |
| Actual sensor and two-reading coordinates | `sensorReading`, `sensorCoordinates`, `sensor_coordinates_are_two_readings` |
| Actual matrix, determinant and polynomial form | `sensorMatrix`, `sensor_matrix_determinant`, `sensor_matrix_polynomial` |
| Matrix and coordinate commutation | `sensor_matrix_commutes`, `sensor_coordinates_commute`, `sensor_coordinates_iterate` |
| Temporal span and first-coordinate equivalence | `sensor_temporal_span`, `sensor_temporal_coordinate_equivalence` |
| Complete-history equality and injectivity | `sensor_history_eq_iff`, `sensor_history_injective_iff` |
| Explicit inverse in both directions | `restoreSensor`, `restore_sensor_coordinates`, `sensor_restore_coordinates`, `sensorEquiv` |
| Unit necessity, sufficiency and gcd criterion | `sensor_coordinates_unit_of_injective`, `sensor_coordinates_injective_iff_unit`, `sensor_history_injective_iff_gcd` |
| Finite vectors at actual acquisition indices | `sensorSchedule`, `sensor_schedule_coordinate_equivalence` |
| Every supplied fibre and attained record set | `sensorFibreEquiv`, `sensor_schedule_range` |
| Exact ambiguity, image and recovery criteria | `sensor_schedule_fibre_card`, `sensor_schedule_image_card`, `sensor_schedule_injective_iff` |
| Explicit schedule inverse followed by sensor inverse | `recover_sensor_schedule_from_bezout` |
| All record pairs from distinct states | `sensor_distinct_record_pairs` |
| Universal invisible difference and schedule failure | `sensor_nonunit_invisible_difference`, `sensor_nonunit_no_schedule` |
| Modulo 89 determinant and invisible coordinates | `modulo89_sensor_determinant`, `modulo89_sensor_invisible_coordinates` |
| Modulo 89 all-time invisibility and eigen-reading | `modulo89_sensor_invisible_all_times`, `modulo89_sensor_eigen_reading`, `modulo89_sensor_history_formula` |

Formal file: `Continuance/ScheduledRecovery/Sensors.lean`.
Acceptance requires the current build, complete transitive axiom audit and
reviewed manuscript correspondence. Independent mathematical review remains open.

[[PUB02 - Scheduled recovery proof|Scheduled recovery]] · [[PUB02 - Recurrence and sampling proof|Recurrence identities]] · [[PUB02 - Proof Package|PUB02 index]]
