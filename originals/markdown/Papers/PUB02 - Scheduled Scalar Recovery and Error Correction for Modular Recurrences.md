---
title: "Scheduled Scalar Recovery and Error Correction for Modular Recurrences"
paper_id: PUB02
author: Joseph Shields
version: "0.1"
date: 2026-10-11
content_type: scientific-manuscript
status: author-review
tags: [continuance, scientific-paper, pub02]
---

# Scheduled Scalar Recovery and Error Correction for Modular Recurrences

*Fibre Counts, Acquisition Design and Sharp Damage Bounds*

## Abstract
A reversible two-coordinate recurrence need not be recoverable from an arbitrarily sampled scalar output. We study the rule $(a,f)\mapsto(f,a+\kappa f)$ over $\mathbb Z/q\mathbb Z$, for every integer $\kappa\geq1$ and $q\geq2$. For a known finite acquisition schedule, we give the exact number of initial states compatible with an attained record and an explicit inverse when that number is one. We then compute the minimum Hamming separation between records of distinct initial states. It depends only on the prime divisors of $q$ and the occupancy of sampling times modulo their recurrence ranks of apparition. Consecutive acquisition times attain the largest possible worst-case separation among schedules of the same cardinality for the fixed sensor. The resulting substitution-and-erasure guarantee is sharp. A modulo-30 example uses three readings that jointly recover all states although every pair is ambiguous; nine consecutive readings correct any two symbol substitutions. We also characterize sensors whose missing information cannot be repaired by timing. The proofs combine classical congruence, observability and coding arguments into a schedule-specific classification, accompanied by exact reference software and reproducible checks.

**Keywords:** modular recurrence; sampled observability; composite modulus; rank of apparition; Hamming distance; error correction.

## The question posed by a damaged record
A device keeps two integer registers. At each update it moves the second register into the first and replaces the second by the sum of the two old values, with all arithmetic reduced modulo 30. Only the first register is recorded. Starting from $(7,11)$, nine consecutive readings are 

$$
(7,11,18,29,17,16,3,19,22).\tag{1}
$$
^eq-opening

 Suppose the recorder instead returns 

$$
(7,11,1,29,17,16,10,19,22).\tag{2}
$$
^eq-damaged

 The third and seventh entries have changed. Given the update rule, the time labels and the promise of at most two substitutions, the original pair is still uniquely recoverable. The reason is not that these particular numbers look like a familiar sequence. Every two distinct starting pairs produce nine-reading records differing in at least six positions.

A different acquisition schedule can fail even without corrupted data. Reading the same first register every five updates leaves five initial pairs compatible with every attainable record, however long that record becomes. One additional reading at time six removes the ambiguity. The question is therefore not just how long to record, but which state distinctions the selected times can separate.

This paper answers that question for an invertible rank-two modular recurrence. The state count, the exact inverse and the damage tolerance will all be calculated from the same sampling rows. We distinguish a *schedule defect*, which a changed acquisition time can repair, from a *sensor defect*, which persists through the sensor's entire output history.

### Relation to established work
Observability over a commutative ring is formulated through injectivity of the observability map, rather than by treating every nonzero scalar as invertible [[#^ref-hermida2021|Hermida-Alonso et al. (2021), Definition 3.1]]. Data-loss observability similarly retains the actual measurement schedule; Jungers, Heemels and Kundu study admissible dropout sequences and their sampled observability matrices [[#^ref-jungers2016|Jungers et al. (2016), Sections II--III]]. Here the state space is finite and the dynamics fixed. We seek exact fibre cardinalities and symbol-separation formulas for each supplied schedule, not a general dropout-automaton decision procedure.

Fibonacci-based error-correcting codes also precede this work. Koroglu, Ozbek and Siap construct dimension-two cyclic codes from Fibonacci polynomials and calculate their distances and weight distributions in specified prime-field regimes [[#^ref-koroglu2017|Koroglu et al. (2017), Section 2]]. Their complete-period cases overlap our construction; the correspondence is made explicit in Section 5.3. We do not claim the first use of Fibonacci recurrences for coding.

The rank of apparition is classical modular-recurrence terminology [[#^ref-vinson1963|Vinson (1963), p. 37]], and the conversion from minimum Hamming distance to error-and-erasure correction is standard [[#^ref-grs2014|Guruswami et al. (2014), Proposition 1.4.1 and Exercise 1.8]]. Our contribution is an explicit joint classification for this recurrence family with arbitrary labelled schedules, composite moduli, state ambiguity and a fixed-sensor scheduling optimum. All mathematical steps needed for that classification are proved below. The intended claim is this construction and synthesis, not priority over the underlying observability or coding principles.

The problem developed from the Number Ocean study of retained remainders and scalar readings [[#^ref-shields2026ocean|Shields (2026)]], with the scheduled-recovery arguments first recorded in an unpublished research note [[#^ref-shields2026pass|Shields (2026), Sections 2--4]]. The present paper is self-contained. In particular, the measured symbols here are modular coordinates of a two-register state, not the quotient digits of long division.

## Dynamics and exact scheduled recovery
Fix integers $q\geq2$ and $\kappa\geq1$. Write $R_q=\mathbb{Z}/q\mathbb{Z}$ and let 

$$
x=\binom af\in R_q^2,\qquad
 U=U_\kappa=\begin{pmatrix}0&1\\1&\kappa\end{pmatrix}.\tag{3}
$$
^eq-update

 The inverse exists over every admitted modulus because 

$$
\det U=-1,\qquad U^{-1}=\begin{pmatrix}-\kappa&1\\1&0\end{pmatrix}.\tag{4}
$$
^eq-inverseU

 Thus the complete state has a unique predecessor. A scalar observation can nevertheless identify several states.

The first-coordinate sensor is the row $e=(1,0)$. An acquisition schedule is a nonempty ordered list of distinct nonnegative integers 

$$
\mathcal{T}=(t_0,\ldots,t_{m-1}),\qquad t_0<\cdots<t_{m-1}.
$$

 Its record is 

$$
\mathcal{C}_{\mathcal{T}}(x)=(eU^{t_0}x,\ldots,eU^{t_{m-1}}x)\in R_q^m.\tag{6}
$$
^eq-record

 The indices are known update counts. No duration in seconds is assigned to an update. A permutation of the list only permutes the output coordinates, so the increasing convention loses no information.

Define the integer sequence 

$$
A_0=0,\quad A_1=1,\quad A_{n+1}=\kappa A_n+A_{n-1}\quad(n\geq1).\tag{7}
$$
^eq-sequence

 At $\kappa=1$ this is the Fibonacci sequence. Integer gcds below use the unreduced $A_n$; implementations may reduce $A_n$ modulo $q$ before taking a gcd with $q$.

#### Lemma 2.1 --- Recurrence and sampling identities
For $n\geq1$, 

$$
U^n=A_nU+A_{n-1}I
 =\begin{pmatrix}A_{n-1}&A_n\\A_n&A_{n+1}\end{pmatrix}.\tag{8}
$$
^eq-powers

 For $j>i\geq0$, 

$$
\det\begin{pmatrix}eU^i\\eU^j\end{pmatrix}=(-1)^iA_{j-i}.\tag{9}
$$
^eq-determinant

 The sequence is strongly divisible: 

$$
\gcd(A_r,A_s)=A_{\gcd(r,s)}\qquad(r,s\geq0),\tag{10}
$$
^eq-strong

 where $\gcd(0,0)=0$.

**Proof.** The identity $U^2=\kappa U+I$ and induction give [[#^eq-powers|Eq. (8)]]. Factoring $U^i$ from the right of the two-row matrix leaves first row $e$ and second row $eU^{j-i}$; their determinant is $A_{j-i}$. Multiplication by $\det U^i=(-1)^i$ proves [[#^eq-determinant|Eq. (9)]], including $i=0$.

Adjacent sequence terms are coprime, since $\gcd(A_{n+1},A_n)=\gcd(A_{n-1},A_n)$ and $\gcd(A_1,A_0)=1$. Matrix multiplication in [[#^eq-powers|Eq. (8)]] gives 

$$
A_{r+s}=A_rA_{s+1}+A_{r-1}A_s\qquad(r,s\geq1).\tag{11}
$$
^eq-addition

 Consequently $\gcd(A_{r+s},A_s)=\gcd(A_r,A_s)$, because $A_{s+1}$ is coprime to $A_s$. The Euclidean algorithm on the indices now reduces the gcd to $\gcd(A_d,A_0)=A_d$, where $d=\gcd(r,s)$. The zero-index cases follow directly.

The determinant answers the two-reading problem: the pair is invertible exactly when $\gcd(q,A_{j-i})=1$. Over a composite modulus, however, failure of every two-reading inverse does not imply failure of a larger joint record. The next result counts the common ambiguity directly.

#### Theorem 2.2 --- Scheduled fibres and recovery
Put 

$$
g_{\mathcal{T}}=\gcd\bigl(q,A_{t_1-t_0},\ldots,A_{t_{m-1}-t_0}\bigr),\tag{12}
$$
^eq-fibregcd

 with $g_{\mathcal{T}}=q$ when $m=1$. Every attained record has exactly $g_{\mathcal{T}}$ preimages in $R_q^2$, and 

$$
|\operatorname{im}\mathcal{C}_{\mathcal{T}}|=q^2/g_{\mathcal{T}}.\tag{13}
$$
^eq-imagecount

 Thus the schedule recovers the full initial state if and only if $g_{\mathcal{T}}=1$. In that case the inverse is obtained by one integer Bézout combination followed by $U^{-t_0}$.

**Proof.** Move the state to the earliest sample using the bijection $U^{t_0}$. Two states with equal first reading differ there by $(0,h)^T$. Equality at the later readings is therefore equivalent to 

$$
A_{t_i-t_0}h=0\pmod q\quad(1\leq i<m).\tag{14}
$$
^eq-kernelcongruences

 Bézout's identity shows that these conditions are equivalent to $g_{\mathcal{T}} h=0\pmod q$. Since $g_{\mathcal{T}}$ divides $q$, the solutions are the $g_{\mathcal{T}}$ multiples of $q/g_{\mathcal{T}}$ in $R_q$. The record map is additive, so every nonempty fibre is a translate of this kernel. This proves both counts.

For the inverse, set $h_i=t_i-t_0$ and write the earliest state as $(a_0,f_0)^T$. Its first coordinate is $a_0=y_{t_0}$. Equation [[#^eq-powers|Eq. (8)]] gives 

$$
b_i:=y_{t_i}-A_{h_i-1}a_0=A_{h_i}f_0\pmod q.\tag{15}
$$
^eq-recoveryrhs

 When $g_{\mathcal{T}}=1$, choose integers $c_0,c_1,\ldots,c_{m-1}$ satisfying 

$$
c_0q+\sum_{i=1}^{m-1}c_iA_{h_i}=1.
$$

 Then 

$$
f_0=\sum_{i=1}^{m-1}c_i b_i\pmod q,\qquad
 x=U^{-t_0}\binom{a_0}{f_0}.\tag{17}
$$
^eq-bezoutinverse

 Substitution in every recorded coordinate checks consistency. Injectivity guarantees uniqueness only for an attained record; it does not make every vector in $R_q^m$ attainable.

#### Corollary 2.3 --- One lag controls the fibre
For $m\geq2$, let $d=\gcd(t_1-t_0,\ldots,t_{m-1}-t_0)$. Then 

$$
g_{\mathcal{T}}=\gcd(q,A_d).\tag{18}
$$
^eq-lag

 In particular, the uniform schedule $t_0,t_0+h,\ldots,t_0+(m-1)h$ has $\gcd(q,A_h)$ states in each attained fibre for every $m\geq2$.

**Proof.** Apply [[#^eq-strong|Eq. (10)]] repeatedly to [[#^eq-fibregcd|Eq. (12)]]. In the uniform case the gcd of the positive lags is $h$.

### Three readings with no invertible pair
For $q=30$, $\kappa=1$ and $\mathcal{T}=(0,3,8)$, 

$$
y_0=a,\qquad y_3=a+2f,\qquad y_8=13a+21f\pmod{30}.
$$

 The two-reading lags are $3$, $8$ and $5$, giving kernel sizes $2$, $3$ and $5$. Their common kernel is nevertheless trivial, because $\gcd(30,2,21)=1$.


  Times retained     States per attained record   Distinct records
  ---------------- ---------------------------- ------------------
  $0,3$                                       2                450
  $0,8$                                       3                300
  $3,8$                                       5                180
  $0,3,8$                                     1                900

  : Exact fibre counts for one two-register machine modulo 30. Each two-reading map is non-injective, but their combined record recovers every state.

Using $21-10\cdot2=1$ in [[#^eq-bezoutinverse|Eq. (17)]] yields 

$$
\boxed{a=y_0,\qquad f=y_8-10y_3-3y_0\pmod{30}.}\tag{20}
$$
^eq-tripleinverse

 The record $(7,29,22)$ gives $f=22-290-21\equiv11\pmod{30}$. The information is joint: no individual two-reading determinant is a unit, but the determinants have no shared prime obstruction.

### A sampling plateau and its repair

Since $A_5=5$, a five-step schedule modulo 30 leaves five states unresolved. Appending time six makes the positive lag gcd equal to one, so the joint fibre has size $\gcd(30,A_1)=1$. Figure 1 distinguishes additional samples of the same unresolved relation from a sample that removes it.

![[Figures/PUB02-sampling_ambiguity.png]]

*Figure caption:* Exact compatible-state counts. The first schedule reads at $0,5,10,\ldots$. The second begins at $0,5,6$ and then adds later multiples of five. Both counts are functions of the recorded indices, not noisy estimates. The changed third acquisition removes the five-state plateau.


## When the sensor itself is insufficient
A poor schedule is not the only way to lose the state. Let a general fixed sensor be $\ell=(u,v)$ over $R_q$, and consider all readings $\ell U^t x$. Its first two temporal rows form 

$$
B_\ell=\begin{pmatrix}u&v\\v&u+\kappa v\end{pmatrix},\qquad
 \Delta_\ell=\det B_\ell=u^2+\kappa uv-v^2.\tag{21}
$$
^eq-sensor


#### Proposition 3.1 --- Sensor obstruction and coordinate equivalence
The full temporal output of $\ell$ distinguishes every state if and only if $\gcd(q,\Delta_\ell)=1$. When this condition holds, the coordinate change $x\mapsto B_\ell x$ converts the sensor's record into the first-coordinate record of the same recurrence. Every fibre and separation result in this paper therefore applies unchanged to such a sensor. When the condition fails, no acquisition schedule using that sensor alone recovers all states.

**Proof.** Cayley--Hamilton, or [[#^eq-powers|Eq. (8)]], puts every temporal row in the span of $\ell$ and $\ell U$. If $\Delta_\ell$ is a unit, their two readings give an inverse. Moreover $B_\ell=uI+vU$, so $B_\ell U=UB_\ell$ and its first row is $\ell$. Hence $eU^t B_\ell x=\ell U^t x$ for every $t$, proving the record equivalence.

If $\Delta_\ell$ is not a unit, choose a prime $p$ dividing both $q$ and $\Delta_\ell$. The reduction of $B_\ell$ over $\mathbb{F}_p$ has a nonzero kernel vector $z$. Lift it to the nonzero vector $h=(q/p)z$ modulo $q$. Both $\ell h$ and $\ell Uh$ vanish modulo $q$, and so do all later readings. Thus $x$ and $x+h$ remain indistinguishable for every $x$.

For example, modulo 89 the sensor $(1,10)$ has determinant $1+10-100=-89$. It is an eigen-reading: $\ell U=10\ell$. Every later value is determined by the first scalar value alone. The nonzero state difference $(79,1)$ is invisible at all times. Altering the waiting time cannot repair this sensor; a further independent reading is required.

The change-of-coordinates statement is also useful positively. The schedule results do not depend on the first register having a privileged name. They depend on choosing a sensor whose two consecutive temporal rows form a basis over the actual residue ring.

## Exact separation of complete records
For $v\in R_q^m$, let $\operatorname{wt}(v)$ be the number of nonzero entries. The minimum separation between records of distinct states is 

$$
d_{\mathcal{T}}=\min_{x\ne x'}\operatorname{wt}\bigl(\mathcal{C}_{\mathcal{T}}(x)-\mathcal{C}_{\mathcal{T}}(x')\bigr)
       =\min_{h\ne0}\operatorname{wt}\bigl(\mathcal{C}_{\mathcal{T}}(h)\bigr).\tag{22}
$$
^eq-statedistance

 If the schedule is injective, this is the usual minimum Hamming distance of its code. If it is not, we keep $d_{\mathcal{T}}=0$. Removing duplicate codewords before measuring distance would hide the failure to recover the original state.

### The prime-field sampling classes

For a prime $p\mid q$, define 

$$
z_\kappa(p)=\min\{n\geq1:A_n\equiv0\pmod p\}.\tag{23}
$$
^eq-rank

 This rank is a period of the *projective sampling row*, not necessarily the period of the full state. The distinction is what makes the distance calculation short.

#### Lemma 4.1 --- Sampling directions over a prime field
The rank $z=z_\kappa(p)$ exists, satisfies $2\leq z\leq p+1$, and has the following properties: 

$$
A_n=0\pmod p\quad\Longleftrightarrow\quad z\mid n,\tag{24}
$$
^eq-zeroindices

 and two nonzero rows $eU^i,eU^j$ are proportional over $\mathbb{F}_p$ exactly when $i\equiv j\pmod z$.

**Proof.** Right multiplication by $U$ permutes the $p+1$ one-dimensional subspaces of $\mathbb{F}_p^2$. The line through $e$ therefore lies on a cycle of length at most $p+1$. By [[#^eq-powers|Eq. (8)]], its first return occurs exactly when $A_n=0$ modulo $p$. It cannot occur at $n=1$, since $A_1=1$.

At that first return, $U^z=A_{z-1}I$ modulo $p$, with nonzero scalar $A_{z-1}$. Thus reducing an index modulo $z$ preserves whether $A_n$ vanishes; minimality proves [[#^eq-zeroindices|Eq. (24)]]. Finally [[#^eq-determinant|Eq. (9)]] says that the two rows are dependent precisely when $A_{|j-i|}$ vanishes. Every row is nonzero because $U$ is invertible.

For each residue class $r\bmod z_\kappa(p)$ let 

$$
N_{p,r}(\mathcal{T})=\#\{i:t_i\equiv r\pmod{z_\kappa(p)}\}.\tag{25}
$$
^eq-buckets

 These counts have a geometric interpretation. Over $\mathbb{F}_p$, a nonzero state difference has a one-dimensional annihilator among the sensor rows. It is invisible at all times in one sampling-direction class, and nowhere else among the classes that occur.

#### Lemma 4.2 --- Reduction of minimum support to primes
Let $M$ be any matrix over $R_q$. Then 

$$
\min_{h\in R_q^2\setminus\{0\}}\operatorname{wt}(Mh)
 =\min_{p\mid q}\ \min_{z\in\mathbb{F}_p^2\setminus\{0\}}\operatorname{wt}(M_pz),\tag{26}
$$
^eq-primereduction

 where $M_p$ is the reduction of $M$ modulo $p$.

**Proof.** A nonzero $h\in R_q^2$ has additive order $N>1$, with $N\mid q$. Choose a prime $p\mid N$. Then $h'=(N/p)h$ is nonzero of order $p$. Multiplication cannot introduce a nonzero output coordinate where $Mh$ was zero, so $\operatorname{wt}(Mh')\leq\operatorname{wt}(Mh)$.

Every order-$p$ vector in $R_q^2$ is $(q/p)z$ for a nonzero $z\in\mathbb{F}_p^2$. For an integer representative $a$, $q\mid(q/p)a$ holds precisely when $p\mid a$. The supports of $Mh'$ and $M_pz$ therefore agree. This proves that the left minimum is no smaller than the right one. Conversely each nonzero $z$ lifts in this manner to a nonzero $h'$, with identical support, proving the reverse inequality.

#### Theorem 4.3 --- Schedule-dependent state separation
For every admitted modulus and schedule, 

$$
\boxed{d_{\mathcal{T}}=m-\max_{p\mid q}\ \max_{r\bmod z_\kappa(p)}N_{p,r}(\mathcal{T}).}\tag{27}
$$
^eq-distanceformula

 A nonzero state difference attaining this value can be constructed from any largest sampling class.

**Proof.** First take $q=p$ prime. A nonzero column vector annihilates exactly one projective row direction. By Lemma [[#lemma-4.1-sampling-directions-over-a-prime-field|Lemma 4.1 — Sampling directions over a prime field]], that direction, if sampled, consists of one time-residue class modulo $z_\kappa(p)$. At most $\max_rN_{p,r}$ readings can vanish. A column perpendicular to a row in a largest class attains that count. Thus the prime-field minimum weight is $m-\max_rN_{p,r}$.

For general $q$, apply Lemma [[#lemma-4.2-reduction-of-minimum-support-to-primes|Lemma 4.2 — Reduction of minimum support to primes]] to the sampling matrix. Minimizing the prime-field weights gives [[#^eq-distanceformula|Eq. (27)]]. Explicitly choose a prime and class attaining the largest count, choose a time $t$ in that class, and write $eU^t=(u,v)$ modulo $p$. Then 

$$
h=\frac qp\binom v{-u}\pmod q\tag{28}
$$
^eq-witness

 is nonzero and has exactly the required zero coordinates.

This proof does not require the characteristic polynomial to split, have distinct roots, or be irreducible. Primes dividing $\kappa^2+4$, including the repeated-root Fibonacci prime 5, are covered directly.

#### Corollary 4.4 --- Prime powers affect counts, not the weakest separation
For a fixed $\kappa$ and schedule, $d_{\mathcal{T}}$ depends on $q$ only through its prime divisors. In particular, 

$$
d_{\mathcal{T}}(q)=d_{\mathcal{T}}(\operatorname{rad}(q)),\qquad \operatorname{rad}(q)=\prod_{p\mid q}p.
$$

 The fibre cardinality need not have this invariance.

**Proof.** The distance statement follows from [[#^eq-distanceformula|Eq. (27)]]. For the count distinction, at $\kappa=1$ and times $(0,25)$ one has $A_{25}=75025$. The fibre sizes modulo 5 and 25 are respectively 5 and 25, although both state separations are zero.

There is no conflict between the two theorems. The fibre asks *how many* differences are invisible. The distance asks how few output coordinates can separate any nonzero difference from zero. Prime powers enlarge some invisible sets; an order-$p$ difference already attains the weakest support.

## Acquisition design and sharp damage bounds
Let $z_{\min}=\min_{p\mid q}z_\kappa(p)$. A schedule designer can choose time indices, but in this section cannot change the update, the modulus or the fixed scalar sensor. All schedules being compared have the same number $m$ of distinct readings.

#### Theorem 5.1 --- Optimal worst-case schedule
Every such schedule satisfies 

$$
d_{\mathcal{T}}\leq m-\left\lceil\frac{m}{z_{\min}}\right\rceil.\tag{30}
$$
^eq-optimal

 Any $m$ consecutive acquisition times attain equality.

**Proof.** At a prime with rank $z_{\min}$, the $m$ indices occupy $z_{\min}$ residue classes. At least one class has $\lceil m/z_{\min}\rceil$ members. The distance theorem gives the upper bound.

Consecutive integers place at most $\lceil m/z_\kappa(p)\rceil$ indices in any class for each prime $p$. The largest of these ceilings is $\lceil m/z_{\min}\rceil$. Substitution in [[#^eq-distanceformula|Eq. (27)]] proves attainment. A common time shift only relabels the classes.

#### Corollary 5.2 --- Characterization of all optimal schedules
A schedule attains [[#^eq-optimal|Eq. (30)]] if and only if 

$$
N_{p,r}(\mathcal{T})\leq\left\lceil\frac{m}{z_{\min}}\right\rceil
 \quad\text{for every }p\mid q\text{ and every class }r.\tag{31}
$$
^eq-alloptimal


**Proof.** The distance theorem gives sufficiency. At a prime of minimum rank the pigeonhole bound prevents the maximum occupancy from being smaller than the displayed ceiling, so equality of the distance forces every occupancy to be no larger.

Consecutive sampling is therefore an optimum, not a uniquely selected schedule. The comparison is also narrower than optimization over all codes of length $m$ over an alphabet of size $q$. It concerns codes obtainable from this fixed dynamical sensor. For an injective schedule the record contains $q^2$ states, giving rate $2/m$ in base-$q$ symbols. Increasing $m$ increases robustness but not the amount of initial-state information.

### From separation to correction

A substitution replaces a recorded residue by an arbitrary residue at an unknown position. An erasure removes a reading but retains its time label. Let $\varepsilon\geq0$ be the maximum number of substitutions and $s\in\{0,\ldots,m\}$ the number of erasures. The standard coding bound now becomes an exact statement about initial-state reconstruction [[#^ref-grs2014|Guruswami et al. (2014), Proposition 1.4.1 and Exercise 1.8]].

#### Theorem 5.3 --- Sharp substitution-and-erasure guarantee
Uniform recovery of every initial state from every allowed damaged record is possible if and only if 

$$
\boxed{2\varepsilon+s<d_{\mathcal{T}}.}\tag{32}
$$
^eq-damage

 When $d_{\mathcal{T}}=0$, uniform recovery is impossible even without damage.

**Proof.** Suppose two distinct states both fit the received, non-erased positions with at most $\varepsilon$ disagreements. Outside the erasures their records can differ in at most $2\varepsilon$ positions, and the $s$ erased positions add at most $s$. Their total separation is at most $2\varepsilon+s$, contrary to [[#^eq-damage|Eq. (32)]].

Conversely choose two states attaining separation $d_{\mathcal{T}}>0$. Erase $\min(s,d_{\mathcal{T}})$ of their differing positions and, if necessary, choose the remaining erasures among agreeing positions. At most $d_{\mathcal{T}}-s$ differences remain when $s<d_{\mathcal{T}}$, and none when $s\geq d_{\mathcal{T}}$. If $2\varepsilon+s\geq d_{\mathcal{T}}$, split the remaining differing positions into two sets of at most $\varepsilon$ each. Form a received word that takes one candidate's values on the first set and the other candidate's values on the second. It fits both candidates within budget. If $d_{\mathcal{T}}=0$, the two states already have the same record.

For erasures at specified positions, one can do better than a worst-case count: remove those indices and apply Theorem [[#theorem-2.2-scheduled-fibres-and-recovery|Theorem 2.2 — Scheduled fibres and recovery]] to the surviving schedule. The uniform bound is sharp over *all* locations; a particular pattern beyond that bound may still be recoverable.

### The nine-reading modulo-30 example
For $\kappa=1$ the prime ranks for $q=30$ are 

$$
z_1(2)=3,\qquad z_1(3)=4,\qquad z_1(5)=5.
$$

 Nine consecutive samples thus have 

$$
d_{\mathcal{T}}=9-\lceil9/3\rceil=6.
$$

 They recover every initial pair after any two substitutions, any five erasures, or one substitution and three erasures. In particular the damaged word [[#^eq-damaged|Eq. (2)]] uniquely recovers $(7,11)$; Figure 2 shows the actual values.

![[Figures/PUB02-corrupted_record.png]]

*Figure caption:* The original first-register record and the received record in equations [[#^eq-opening|Eq. (1)]]--[[#^eq-damaged|Eq. (2)]]. Open circles show the values regenerated from the uniquely recovered initial state. Time labels 2 and 6 contain the two substitutions. All values are exact residues modulo 30; lines only connect the discrete readings.


The guarantee cannot be strengthened uniformly to three substitutions. The difference state $(0,15)$ has the record 

$$
(0,15,15,0,15,15,0,15,15),
$$

 which differs from the zero record at exactly six positions. The received word 

$$
(0,15,15,0,15,0,0,0,0)
$$

 is three substitutions away from each of them. Erasing all six differing positions also makes the two initial states indistinguishable. These witnesses certify the failure boundary rather than merely showing that a particular decoder struggles there.

### The complete-period prime-field overlap
At $\kappa=1$ and a prime modulus, taking a complete state period produces the familiar two-dimensional Fibonacci recurrence code. For $p=11$, the first two generator rows in this paper are exactly those displayed by Koroglu, Ozbek and Siap in their Example 2.13 [[#^ref-koroglu2017|Koroglu et al. (2017)]]. Their examples at $p=7$ and $p=19$ likewise provide useful overlap checks. Table 2 records our direct finite reconstructions of those three codes.


    $p$   Length   $z_1(p)$   Distance Nonzero weight counts
  ----- -------- ---------- ---------- -----------------------------------
      7       16          8         14 48 words of weight 14
     11       10         10          9 100 of weight 9; 20 of weight 10
     19       18         18         17 324 of weight 17; 36 of weight 18

  : Recomputed classical complete-period cases. Each code also contains the zero word. These are predecessor comparisons, not additional claims of newly discovered codes.

The general schedule theorem does not require a complete period or a cyclic code, and it does not require $q$ to be prime. Those are the boundaries at which the present inverse problem goes beyond these particular comparison cases. Establishing such a scope difference does not by itself establish historical priority over all recurrence-code literature.

## Reference algorithms and verification
The undamaged inverse first uses extended Euclidean arithmetic to combine the available lags, then checks all supplied readings. For consecutive records, the inexpensive consistency equations are 

$$
y_{j+2}-\kappa y_{j+1}-y_j=0\pmod q.\tag{37}
$$
^eq-syndrome

 They are sufficient as well as necessary: the first two entries select a state and the recurrence fixes every later entry. A failed equation detects inconsistency, but is not alone a substitute for the damaged-record decoder.

For transparency, the reference damage decoder enumerates all $q^2$ initial pairs, counts mismatches at non-erased positions and returns a state only when it is the unique candidate within the requested budget. Its cost is $O(mq^2)$ modular operations after forming the sampling rows. An explicit state-count cap prevents unexpectedly large requests. This is a bounded verification algorithm, not a claim of efficient decoding for large moduli.

The scalar recurrence terms are evaluated by exact fast doubling. For the distance formula, the software factors $q$ by trial division and finds each projective period by at most $p+1$ steps. Those methods are adequate for the supplied examples; no polynomial-time factoring claim is implied.

The dedicated paper suite passes 26 named methods in ordinary and optimized Python. It compares the closed formulas with separately implemented direct iteration, enumerates all states in 621 small-modulus fibre systems, checks minimum support in 621 systems, and checks all candidate schedules in a stated bounded design family. It also verifies every five-erasure location pattern for four modulo-30 states, seeded substitution examples, sharp ambiguity witnesses, sensor failures and invalid-input controls. The supplement gives ranges, counts, commands, source hashes and the source-comparison record. Finite checks validate these implementations and examples; the general theorems rely on the proofs above.

## Scope and conclusion
The update, modulus, sensor and acquisition indices are inputs. An exact inverse within that task does not identify an unknown modulus, repair unlabelled timestamps or recover arbitrary decimal quotient digits. Substitutions are symbolic replacements; Hamming distance does not order their numerical sizes. Analogue noise, lossy quantization, changing sensors and constraints on acquisition cost define different problems.

A unique in-budget candidate is guaranteed to be the true state only when the actual corruption respects the stated budget and the model is the correct one. Outside those conditions, a received word can agree with the record of a different state. The software's refusal of ambiguous or inconsistent requests is useful, but is not a universal test that the real process obeyed the model.

Within the declared setting, the endpoint is exact. The gcd of the sampling lags determines the remaining fibre. A separate determinant decides whether timing can ever repair the chosen sensor. Prime-field sampling classes determine the smallest record separation, and balanced occupancy of those classes characterizes the best schedules. The ordinary error-and-erasure criterion then gives a sharp recovery guarantee for the full initial pair.

The same finite record can therefore be inspected at three levels: what state ambiguity it leaves, how many changes could conceal a different state, and which additional readings remove that ambiguity most effectively. These are distinct questions answered by one explicit sampling construction.

## Availability and assistance
This author-review version is accompanied by the editable manuscript, bibliography, exact reference code, generated data and figures, and a verification supplement. No empirical data were used. The package has no assigned DOI and has not been submitted or publicly released. The unpublished project sources establish provenance; no essential proof requires access to a private Library.

AI assistance (Astra/ChatGPT) was used for source retrieval, mathematical checking, software, drafting and typesetting. Joseph Shields is the proposed sole author; final author review and release approval remain pending. No external peer review or proof-assistant certification is claimed. No funding, affiliation or identifier has been inferred or added on the author's behalf.


## References

- **koroglu2017** — Mehmet E. Koroglu, Ibrahim Ozbek, Irfan Siap. **Optimal codes from Fibonacci polynomials and secret sharing schemes**. *Arabian Journal of Mathematics*. 6, 297-308. 2017. [DOI](https://doi.org/10.1007/s40065-017-0171-7).
^ref-koroglu2017
- **hermida2021** — José Ángel Hermida-Alonso, Miguel V. Carriegos, Andrés Sáez-Schwedt, Tomás Sánchez-Giralda. **On the regulator problem for linear systems over rings and algebras**. *Open Mathematics*. 19, (1), 101-110. 2021. [DOI](https://doi.org/10.1515/math-2021-0002).
^ref-hermida2021
- **jungers2016** — Raphael M. Jungers, W. P. M. H. Heemels, Atreyee Kundu. **Observability and controllability analysis of linear systems subject to data losses**. 2016. [Source](https://arxiv.org/abs/1609.05840).
^ref-jungers2016
- **vinson1963** — John Vinson. **The relation of the period modulo m to the rank of apparition of m in the Fibonacci sequence**. *The Fibonacci Quarterly*. 1, (2), 37-46. 1963. [DOI](https://doi.org/10.1080/00150517.1963.12431578).
^ref-vinson1963
- **grs2014** — Venkatesan Guruswami, Atri Rudra, Madhu Sudan. **Essential coding theory: The fundamental question**. 2014. [Source](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/chapters/chap1.pdf).
^ref-grs2014
- **shields2026ocean** — Joseph Shields. **Number ocean: A quotient–remainder engine for dynamics, recurrence and recovery**. 2026.
^ref-shields2026ocean
- **shields2026pass** — Joseph Shields. **Arithmetic readouts, damaged records and fixed histories**. 2026.
^ref-shields2026pass
---

**Related notes:** [[PUB02 - Verification Supplement]] · [[00 - Papers Index]]
