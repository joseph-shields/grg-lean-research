---
title: "NUMBER OCEAN | LAWS OF INTEGER CONTINUATION"
subtitle: "A proof-first atlas of state, remainder, cycles, mirrors, carries, recurrence and recovery"
author: "Independent pre-Continuance mathematical investigation"
date: "10 October 2026"
geometry: margin=0.82in
fontsize: 10pt
colorlinks: true
linkcolor: blue
urlcolor: blue
header-includes:
  - \usepackage{float}
  - \usepackage{booktabs}
  - \usepackage{longtable}
  - \setlength{\emergencystretch}{3em}
---

# A law book hidden in long division

**Research status: Number Ocean pre-update investigation, v0.4.** This document is independent of *Continuance Illustrated Reader Edition 1.9*, which has **not** been modified. It resumes the 10 October 2026 v0.3 research handoff, completes an enlarged G1 state-space survey, and presents exact structural laws together with bounded computational evidence.

> **Main finding.** One elementary integer operation supports a rich, highly structured arithmetic world. Addition and carries, multiplication and composition, reversals, state merging, orbit decompositions, affine symmetries, polynomial recurrences, finite word languages, base transformations, and spectral constraints are different views of the *same* quotient-and-remainder mechanism. The laws can be deduced without first selecting $\pi$, $\varphi$, or any desired special sequence.

## Read this as an exploration, not a sequence of chosen targets

Start with positive integers $b\ge2$, $q\ge2$, and a remainder $r\in\{0,\dots,q-1\}$. The symbols have simple jobs:

| Symbol | What it is | What it does |
|:--|:--|:--|
| $b$ | Counting base or multiplier | Sets the next division step |
| $q$ | Positive integer denominator/modulus | Establishes the remainder range |
| $r$ | Current retained integer state | Carries the unresolved part forward |
| $d$ | Whole-number quotient, $\lfloor br/q\rfloor$ | The emitted numeral |
| $r'$ | New remainder, $br\bmod q$ | Retained state after emission |
| $B=b^k$ | $k$-digit grouping scale | Lets a whole word be processed at once |
| $W_k(r)$ | Emitted $k$-digit word (an integer) | What the current state makes visible |
| $T_a(r)$ | Multiply by $a$, reduce modulo $q$ | Transformation of the retained state |

The unique Euclidean division identity is

$$\boxed{br=qd+r',\qquad 0\le d<b,\quad 0\le r'<q.}$$

Everything below is a consequence of this identity, elementary integer arithmetic, and the explicitly defined operations under examination. Its power is that *each proposed seam can be proved or disproved for an entire family* instead of being judged by one visually striking fraction.

## The complete map at a glance

| Layer | Exact structural law | What can be investigated |
|:--|:--|:--|
| **Composition** | $T_aT_b=T_{ab}=T_bT_a$ | Multi-direction counting paths |
| **Carry** | Product and sum quotients have explicit carry laws | How visible groups join |
| **Reflection** | $T_a(-r)=-T_a(r)$ | Internal versus external mirror cycles |
| **Merging** | $T_b^n(r)=T_b^n(s)\iff q\mid b^n(r-s)$ | When two histories converge |
| **Surviving states** | $|\operatorname{im}T_b^n|=q/\gcd(q,b^n)$ | Exact rate of state loss |
| **Orbit shells** | $\varphi(m)/\operatorname{ord}_m(b)$ cycles of length $\operatorname{ord}_m(b)$ | Entire graph classification |
| **Word recovery** | $W_k$ distinguishes every state exactly when $b^k\ge q$ | How detail reveals hidden structure |
| **Symmetry group** | $\varphi(q)\gcd(q,b-1)$ affine commuting permutations | Internal arithmetic symmetries |
| **Recurrences** | $q\mid P(b)\Rightarrow P(T_b)=0$ | All manner of built-in integer series |
| **Cycle subdivision** | Grouping $h$ steps changes period $L$ to $L/\gcd(L,h)$ | Multiscale structure |
| **Harmonic parity** | Exact half-turn complement kills every even Fourier harmonic | Spectral relationships |
| **Word universality** | Every finite cyclic word has a rational encoding | Complete finite pattern languages |

---

# I. The local laws: transformation and carry

## Law 1 — Every multiplication has a unique quotient and retained state

For any positive integer multiplier $a$, define

$$D_a(r)=\left\lfloor\frac{ar}{q}\right\rfloor,\qquad T_a(r)=ar-qD_a(r)=ar\bmod q.$$

Thus $ar=qD_a(r)+T_a(r)$. This is not restricted to one decimal digit; $a$ can be an arbitrary whole-number multiplier. With $a=b^k$, it prints a complete $k$-digit word.

## Law 2 — Multiplication steps commute, and their *quotients* obey a carry law

Do $b$ first and $a$ second:

$$abr=a\bigl[qD_b(r)+T_b(r)\bigr]
  =q\bigl[aD_b(r)+D_a(T_b(r))\bigr]+T_a(T_b(r)).$$

Uniqueness of quotient and remainder now forces

$$\boxed{T_a(T_b(r))=T_b(T_a(r))=T_{ab}(r)}$$

and the **quotient cocycle**

$$\boxed{D_{ab}(r)=aD_b(r)+D_a(T_b(r))
=bD_a(r)+D_b(T_a(r)).}$$

This is a complete description of the two paths, including the carries that make their printed outputs agree. It extends to any number of consecutive multipliers by associativity.

**Numerical witness:** $q=21$, $r=13$, multipliers $2$ and $10$. One path is $13\xrightarrow{10}4\xrightarrow{2}8$; the other is $13\xrightarrow{2}5\xrightarrow{10}8$. Their aggregate quotient is equally $2(6)+0=10(1)+2=12$.

![Two ways through the same arithmetic square; the retained state and aggregate quotient coincide.](figures/04_cross_base_square.png){width=92%}

## Law 3 — Whole words concatenate exactly

Let $B=b^k$. The single grouped step is

$$\boxed{W_k(r)=\left\lfloor\frac{Br}{q}\right\rfloor,\qquad T_B(r)=Br\bmod q.}$$

If a block of $k$ digits is followed by a block of $\ell$ digits, then

$$\boxed{W_{k+\ell}(r)=b^\ell W_k(r)+W_\ell(T_{b^k}(r)).}$$

That is the rigorous statement of attaching one printed integer group to the next. No intermediate digits need to be generated to establish the identity.

## Law 4 — Addition also has a carry transform

Take two remainders $r,s$ and their combined remainder $v=(r+s)\bmod q$. Write

$$h=\left\lfloor\frac{r+s}{q}\right\rfloor,\quad
c=\left\lfloor\frac{T_B(r)+T_B(s)}q\right\rfloor.$$

Then the integer word of the combined state is

$$\boxed{W_k(v)=W_k(r)+W_k(s)-Bh+c,}$$

while its next remainder is

$$\boxed{T_B(v)=\bigl(T_B(r)+T_B(s)\bigr)\bmod q.}$$

The apparent discontinuity of decimal or binary carries is therefore governed by an exact additive arithmetic law. Together, Laws 2–4 give the Number Ocean both **multiplicative** and **additive** composition.

---

# II. Reversal, merging, and the structure of every orbit

## Law 5 — Every state has a mirror, but the mirror may be in another cycle

The additive mirror of $r$ is $-r\pmod q$, represented by $q-r$ when $0<r<q$. Every multiplier commutes with the mirror:

$$\boxed{T_a(-r)=-T_a(r)\pmod q.}$$

For a complete group of $k$ base-$b$ digits, with $B=b^k$, the **precise** complementary-word law is

$$\boxed{W_k(r)+W_k(q-r)=B-1+\mathbf1_{\{q\mid Br\}}.}$$

So the two words add to $B-1$ when $Br$ is not divisible by $q$, but to $B$ exactly at a terminating/divisibility boundary. In particular, with $\gcd(b,q)=1$ and $0<r<q$, the pair sums to $B-1$. Keeping this exceptional case matters; it is the exact seam between ordinary complement and zero-remainder behaviour.

## Law 6 — A reversal is internal precisely when the orbit reaches $-1$

For $\gcd(b,q)=1$, the nonzero unit states advance by reversible multiplication. The orbit of $1$ reaches its mirror $q-1$ precisely when

$$\boxed{b^n\equiv-1\pmod q\quad\text{for some }n.}$$

If $L=\operatorname{ord}_q(b)$, this is equivalent to $L$ being even **and** $b^{L/2}\equiv-1\pmod q$. Even period alone does not suffice.

**Exact counterexample:** modulo $15$, base $2$ has order $4$, but $2^2=4\not\equiv14\pmod{15}$. Its mirror belongs to another four-state cycle. Base $7$ also has period four and also fails to reach $14$ alone. **Yet $2\cdot7\equiv-1\pmod{15}$**: taking one step in each of the two commuting directions reaches the mirror. A mirror inaccessible under either one-direction orbit can be accessible under the joint two-direction action.

This is the Number Ocean's **multi-path mirror law**: for two unit multipliers $a,b$, internal reachability in the combined action means $-1\in\langle a,b\rangle\subseteq (\mathbb Z/q\mathbb Z)^\times$; single-base reachability asks whether $-1$ lies in the smaller cyclic subgroup generated by that base alone.

## Law 7 — Two different retained states merge only at a precisely specified divisor

For any two states,

$$\boxed{T_b^n(r)=T_b^n(s)\iff q\mid b^n(r-s).}$$

Proof: subtract their remainder identities modulo $q$. The difference evolves as $b^n(r-s)$, and it becomes zero exactly when the denominator divides it.

The total number of distinct states still represented after $n$ steps is

$$\boxed{|\operatorname{im}T_b^n|=\frac{q}{\gcd(q,b^n)}.}$$

**Example:** $q=12$, $b=10$. The complete state space has $12\to6\to3\to3\to\cdots$ surviving values. It does not merely *look* compressed; states have actually converged to the same remainder.

## Law 8 — Every denominator splits into a transient part and a permanent cycling part

Factor $q=\prod p^{\alpha_p}$. Split it into

$$q=q_{\rm tr}\,q_{\rm cyc},$$

where $q_{\rm tr}$ contains all complete prime powers $p^{\alpha_p}$ for primes $p$ dividing $b$, and $\gcd(q_{\rm cyc},b)=1$. Then all trajectories enter the eventual cycling image after exactly at most

$$\boxed{h=\max_{p\mid\gcd(b,q)}\left\lceil\frac{v_p(q)}{v_p(b)}\right\rceil}$$

steps (take $h=0$ when the maximum is over an empty set). The eventual image has **exactly $q_{\rm cyc}$ states**. Restricted to those states, multiplication by $b$ is a permutation.

A pair can ever merge only if $q_{\rm cyc}\mid(r-s)$. Once this holds, the remaining prime-power valuations determine its exact first merging step. Thus the temporary pathways and permanent cycles are not separate mysteries; they are dictated by prime-factor structure.

## Law 9 — For reversible bases, the entire graph splits into exactly countable gcd shells

If $\gcd(b,q)=1$, every state retains its gcd class:

$$\gcd(T_b(r),q)=\gcd(r,q).$$

For each divisor $m\mid q$, the states with $q/\gcd(r,q)=m$ form a shell containing $\varphi(m)$ states. Each orbit has length $\operatorname{ord}_m(b)$, so

$$\boxed{\#\text{ orbits in shell }m=
\frac{\varphi(m)}{\operatorname{ord}_m(b)}.}$$

Here $\varphi$ is Euler's totient (the number of positive integers up to $m$ coprime to $m$), and $\operatorname{ord}_m(b)$ is the smallest positive power that brings $b$ back to $1$ modulo $m$. For $m=1$ take the orbit length as $1$.

At $q=21$, $b=10$, this gives one fixed zero state, two one-state cycles in the $m=3$ shell, one six-state orbit in the $m=7$ shell, and two six-state orbits in the $m=21$ shell. That is **all 21 states and their complete graph decomposition**, without tracing them one by one.

## The measured phase atlas

We exhaustively classified $q=3,\dots,600$ for each base below: **3,588 base/modulus pairs**, with disjoint classes. The entries are bounded enumerations generated by the accompanying code; the classification conditions themselves are exact.

| Base | Internal mirror | Even-order, mirror external | Odd-order, mirror external | Noninvertible/merging | Total |
|---:|---:|---:|---:|---:|---:|
| 2 | 120 | 139 | 40 | 299 | 598 |
| 3 | 150 | 178 | 70 | 200 | 598 |
| 5 | 171 | 227 | 80 | 120 | 598 |
| 10 | 91 | 87 | 61 | 359 | 598 |
| 12 | 93 | 66 | 40 | 399 | 598 |
| 16 | 11 | 19 | 269 | 299 | 598 |
| **Total** | **636** | **716** | **560** | **1,676** | **3,588** |

![Bounded, exhaustive modulus classification.](figures/01_base_regime_atlas.png){width=95%}

This immediately reveals a property that a single decimal view hides: changing the base changes the accessibility of mirror paths and may turn cycles into merging graphs, although all of these changes follow known divisibility conditions.

---

# III. Visibility: what the number prints versus what the state retains

## Law 10 — The exact recovery boundary is $b^k\ge q$

Given a current remainder, print $k$ digits:

$$W_k(r)=\left\lfloor\frac{b^k r}{q}\right\rfloor.$$

Across **all $q$ possible remainders**, this map is injective if and only if $b^k\ge q$. Necessity follows because fewer than $q$ possible words cannot label $q$ states. Sufficiency follows because adjacent remainders then have pre-floor images separated by at least one.

Where injective, recover the state using only its word and the known base and modulus:

$$\boxed{r=\left\lceil\frac{qW_k(r)}{b^k}\right\rceil.}$$

Even when the word alone is ambiguous, the *pair* $(W_k(r),T_{b^k}(r))$ uniquely identifies its predecessor because

$$\boxed{r=\frac{qW_k(r)+T_{b^k}(r)}{b^k}.}$$

The printed integer and retained continuation therefore carry complementary pieces of the exact division identity.

## Law 11 — The word counts form an exact, almost-uniform partition

For any candidate group value $w\in\{0,\dots,b^k-1\}$, the number of remainders printing $w$ is

$$\boxed{C(w)=\left\lceil\frac{(w+1)q}{b^k}\right\rceil-
\left\lceil\frac{wq}{b^k}\right\rceil.}$$

Consequently every full-state count differs from every other by at most one. If $b^k\le q$, every possible printed integer appears; if $b^k\ge q$, all states print distinct integers and some words are unused when strict inequality holds.

This count is for the **entire remainder space**, not necessarily an individual selected orbit. Orbit-restricted counts are obtained by applying the same interval test to the orbit's state set.

## Law 12 — Printed groups can hide different *future* outputs

A directed word-transition graph has printed integers as vertices, and one directed edge for each state according to

$$W_k(r)\longrightarrow W_k(T_{b^k}(r)).$$

Two different states may share the same present word but lead to different next words. For instance, at decimal modulus $843$, remainders $179$ and $185$ both print **21**, yet their next two-digit groups are **23** and **94**. Reading three digits separates their present outputs: **212** versus **219**.

For the **1,552-state unit orbit modulo 1553**, the completed transition-graph experiment found:

| Group size | Distinct printed vertices | Distinct directed edges | Vertices with multiple next words |
|---:|---:|---:|---:|
| 1 decimal digit | 10 | 100 | 10 |
| 2 decimal digits | 100 | 1,552 | 100 |
| 3 decimal digits | 1,000 | 1,552 | 552 |
| 4 decimal digits | 1,552 | 1,552 | 0 |

A one-digit readout has all hundred possible directed digit pairs despite the underlying motion being fully deterministic. Four digits resolve the entire state, making the word graph deterministic. **Apparent branching can be produced by projection of a deterministic integer state**, rather than by uncertainty in the evolution itself.

![The recovery boundary is different for each chosen orbit; the global $q$-state bound is only one criterion.](figures/02_orbit_recovery_frontier.png){width=95%}

---

# IV. The Number Ocean's natural transformations

## Law 13 — Divisor reductions are exact factor maps

If $d\mid q$, simply reduce any state modulo $d$. The resulting smaller machine preserves every step:

$$\boxed{(br\bmod q)\bmod d=b(r\bmod d)\bmod d.}$$

The large remainder graph therefore projects onto the smaller one. Conversely the Chinese remainder theorem reconstructs a state modulo a product of coprime prime-power moduli from its component states. The Ocean is a **lattice of compatible finite dynamical systems**, not merely a disconnected list of fractions.

## Law 14 — Rewriting the same fraction cannot change its digit stream

For any positive integer $t$, replace $r/q$ with $(tr)/(tq)$. Division gives

$$\boxed{W_k^{(tq)}(tr)=W_k^{(q)}(r),\qquad
T_{b^k}^{(tq)}(tr)=t\,T_{b^k}^{(q)}(r).}$$

The printed words are exactly unchanged; the retained integer states are rescaled. This separates a mathematical relationship from one particular integer-coordinate description of it.

## Law 15 — A whole family of bases gives the *same remainder dynamics*

Fix $q$. If the base changes from $b$ to $b'=b+tq$, then

$$\boxed{T_{b'}(r)=T_b(r)}$$

for every state. All orbit paths, periods, and mirror reachability agree, even though the printed digits change. For a single multiplication,

$$D_{b'}(r)=D_b(r)+tr.$$

For a $k$-digit block, the correction is $r((b+tq)^k-b^k)/q$. This is a precise **base-congruence transformation family**: different numeral bases may carry exactly the same internal state dynamics.

## Law 16 — All commuting affine transformations can be counted

Let an affine map be $F(r)=ur+v\pmod q$. It commutes with $T_b$ exactly when

$$\boxed{(b-1)v\equiv0\pmod q.}$$

When $\gcd(u,q)=1$, $F$ is a permutation of all states. The total number of such commuting affine permutations is

$$\boxed{\varphi(q)\gcd(q,b-1).}$$

For decimal base 10 and $q=99$, there are **540** commuting affine permutations. Nine pure translations are allowed: $v=0,11,22,\dots,88$; the other factor comes from the $\varphi(99)=60$ invertible multipliers. This gives an exact **symmetry inventory** for each arithmetic state machine.

## Law 17 — Regrouping digits divides periods in a predictable way

Suppose a state has fundamental period $L$ under a one-digit map $T_b$. Group $h$ individual steps into one step $T_{b^h}$. Then

$$\boxed{L_h=\frac{L}{\gcd(L,h)}.}$$

The original length-$L$ cycle splits into $\gcd(L,h)$ separate cycles under the $h$-step map. The example $b=2$, $q=65$ has $L=12$; reading four-bit steps creates **four three-step cycles**. Resolution changes the visible trajectory and its period without changing the underlying integer state set.

---

# V. The hidden series: polynomial laws already inside the Ocean

## Law 18 — The whole remainder series is governed by modular polynomial identities

For a fixed starting remainder,

$$r_n=b^nr_0\bmod q.$$

Take **any integer polynomial**

$$P(x)=x^d-c_{d-1}x^{d-1}-\cdots-c_1x-c_0.$$

If $q\mid P(b)$, multiplication by $P(b)$ vanishes modulo $q$, and **every** starting remainder necessarily satisfies

$$\boxed{r_{n+d}\equiv\sum_{j=0}^{d-1}c_jr_{n+j}\pmod q.}$$

The converse also holds if this recurrence is required for **all** starting states, because choosing $r_0=1$, $n=0$ recovers $P(b)\equiv0\pmod q$. Hence this is a necessary-and-sufficient resonance law.

### The two-slot family emerges without selecting a special constant

Set $P(x)=x^2-kx-1$. At base ten, every divisor of $99-10k$ supplies a valid two-slot recurrence:

| $k$ | Chosen admissible divisor $q$ | Exactly forced state law |
|---:|---:|:--|
| 0 | 99 | $r_{n+2}=r_n\pmod{99}$ |
| 1 | 89 | $r_{n+2}=r_{n+1}+r_n\pmod{89}$ |
| 2 | 79 | $r_{n+2}=2r_{n+1}+r_n\pmod{79}$ |
| 3 | 69 | $r_{n+2}=3r_{n+1}+r_n\pmod{69}$ |

For the base-10, modulo-89 example, the remainder series from $r_0=1$ starts

$$1,\ 10,\ 11,\ 21,\ 32,\ 53,\ 85,\ 49,\ 45,\ldots$$

and $1+10=11$, $10+11=21$, $11+21=32$, all modulo 89. It is both a decimal remainder sequence and an exact Fibonacci-type modular recurrence.

### A genuinely different three-step relation appears

At base 10, $P(x)=x^3-x-1$ has $P(10)=989=23\cdot43$. Hence for **every** remainder modulo 43,

$$\boxed{r_{n+3}\equiv r_{n+1}+r_n\pmod{43}.}$$

From $r_0=1$ the states start

$$1,\ 10,\ 14,\ 11,\ 24,\ 25,\ 35,\ 6,\ldots$$

with $11=10+1$, $24=14+10$, $25=11+14$, $35=24+11$ (all modulo 43). This is an exact **lagged third-order recurrence**, obtained by divisor analysis of the counting multiplier.

**Survey:** the accompanying bounded search enumerated polynomial coefficient vectors containing only $0$ and $1$, degrees 2–5, bases $2,3,5,10$, and qualifying divisors up to 600. It recorded **1,423 matching (base, polynomial, modulus) rows**. These may contain repeated moduli or related identities; the meaningful unit is the explicit polynomial–modulus relationship, not a count of independent natural laws.

## Law 19 — Denominators near a grouping scale have a simple exact normal form

Fix $B=b^k$ and a small positive integer $h$. For $q=B-h$,

$$\boxed{W_k(r)=r+\left\lfloor\frac{hr}{q}\right\rfloor,
\qquad T_B(r)=hr\bmod q.}$$

For $q=B+h$,

$$\boxed{W_k(r)=r-\left\lceil\frac{hr}{q}\right\rceil,
\qquad T_B(r)=-hr\bmod q.}$$

Thus *all* near-neighbour denominators are controlled by the small multiplier $h$, not simply those at $B\pm1$. The special trinity at $q=99,100,101$ for $B=100$ follows as a boundary case: fixed state, absorption, and mirror reversal.

![Changing only the denominator across 99, 100, 101 changes the two-digit state dynamics between three distinct regimes.](figures/06_neighboring_denominators.png){width=93%}

---

# VI. Structural constraints on the printed sequences

## Law 20 — A modular half-turn forces missing Fourier harmonics

Suppose a pure periodic digit orbit has even length $L$ and its second half is the exact state mirror of the first:

$$r_{n+L/2}\equiv-r_n\pmod q.$$

For a unit base $b$, digit complement gives $d_{n+L/2}=b-1-d_n$. Centre the digits around their midvalue: $x_n=d_n-(b-1)/2$. Then

$$x_{n+L/2}=-x_n.$$

The discrete Fourier coefficient at harmonic $j$ consequently contains the factor $1-(-1)^j$. **Every even-indexed harmonic vanishes exactly**:

$$\boxed{\widehat x_j=0\quad\text{for even }j.}$$

The digits also have exactly symmetric complementary counts and arithmetic mean $(b-1)/2$. As a witness, binary $1/65$ has a 12-bit fundamental cycle and a mirror half-turn after six steps; its centred spectrum has zero even harmonics. Binary $1/15$, despite having an even cycle length, lacks the required mirror and does not obey this constraint.

![The even Fourier harmonics vanish for the exact mirror-paired binary cycle.](figures/03_halfturn_harmonics.png){width=94%}

This is a direct arithmetic-to-spectral theorem. It does not require inserting a sinusoidal dynamics: the spectral selection rule follows from the integer sequence's own half-turn relationship.

## Law 21 — Any finite repeating word can be encoded by a rational state

Take a base-$b$ digit string of length $k$, represented as the padded integer $W$ with $0\le W<b^k-1$. Then

$$\boxed{\frac{W}{b^k-1}=0.\overline{(\text{the $k$-digit word }W)}{}_b.}$$

The fraction may reduce to a smaller denominator and its *minimal* period may divide $k$, but its chosen $k$-digit word repeats exactly. Thus **every finite cyclic digital pattern is present somewhere in the rational Number Ocean**.

An especially complete example is a **de Bruijn cycle** of order $m$: a cyclic string of length $b^m$ containing every possible $m$-digit word exactly once. Encoding the string as $W/(b^{b^m}-1)$ makes a rational-state realization of this perfect local coverage.

For binary order 4, the explicit string is

$$\mathtt{0000100110101111}$$

and it is generated by $2479/65535$ in binary. All **16 different four-bit words** appear exactly once as a cyclic sliding window. Order 3 gives the earlier example $23/255=0.\overline{00010111}_2$.

![Every four-bit word occurs once in a deterministic sixteen-bit rational cycle.](figures/05_debruijn_complete_word_space.png){width=94%}

This provides a precise bridge to finite-state coding, symbolic dynamics, and complete local pattern coverage. It is also a valuable research control: because a rational cycle can encode any finite cyclic pattern, the *specific invariants and selection conditions* of a pattern are more informative than its mere appearance.

## Law 22 — Integral fraction-coordinate transformations preserve primitivity and oriented adjacency

Take an integer numerator-denominator pair $v=(p,q)^T$, and an integer $2\times2$ matrix $A$ with determinant $\pm1$ (a unimodular matrix). Then

$$\boxed{\gcd(Av)=\gcd(v)}.$$

For any two pairs $u,v$, the determinant is transported by

$$\boxed{\det(Au,Av)=\det(A)\det(u,v).}$$

Consequently the adjacent-fraction condition $|ps-qr|=1$ is preserved under unimodular changes of integer coordinates. The Euclidean algorithm and continued-fraction matrices belong to this same integral transformation family. This gives a rigorous connection from raw numerator/denominator relationships to the oriented integer geometry of rational approximants—before naming any particular irrational target.

---

# VI-B. What the fraction machine generates beyond a single cycle

## Law 23 — Every rational digit stream has a rational generating function

Take any rational fraction in base $b$. Its remainder history is a finite transient of length $t$ followed by a repeating cycle of length $L$. Write the transient digits as $d_1,\ldots,d_t$ and one complete periodic block as $e_1,\ldots,e_L$. Its **formal digit series** is necessarily

$$\boxed{G(z)=\sum_{j=1}^{t}d_jz^j+z^t\frac{\sum_{j=1}^{L}e_jz^j}{1-z^L}.}$$

The actual fractional value is $G(1/b)$. This follows because the cyclic block repeats at exponents spaced by $L$, so its contribution is a geometric series. In the purely periodic case, if one full $k$-digit block has numerical value $W$, the series reduces to $W/(b^k-1)$. Thus periodic digits, rational numbers and rational generating functions are three exact descriptions of the same remainder orbit.

For example, $1/21=0.\overline{047619}$ in decimal, because $47619/(10^6-1)=1/21$. Its digit series is the rational function

$$G(z)=\frac{4z^2+7z^3+6z^4+z^5+9z^6}{1-z^6}.$$

## Law 24 — Every complete finite word space has a rational cycle

Law 21 says an arbitrary repeating word has a rational carrier. There is a stronger **universal family**, not just the individual binary examples: for every base $b\ge2$ and word length $m\ge1$, some rational fraction has fundamental digit period $b^m$ and contains each of the $b^m$ possible length-$m$ words **exactly once as a cyclic window**.

To construct it, make a directed graph whose vertices are the length-$(m-1)$ words. Each $m$-word gives one directed edge from its first $m-1$ symbols to its last $m-1$ symbols. Every vertex has exactly $b$ incoming and $b$ outgoing edges, and the graph is strongly connected, so it admits an Eulerian cycle. Reading the cyclic edge labels produces a *de Bruijn sequence* of length $b^m$. Encode that integer word $W$ as $W/(b^{b^m}-1)$ using Law 21. All $m$-windows are unique, which also forces the period to have its full length $b^m$.

The code constructs and independently checks binary orders 2–5 and ternary orders 2–3. For binary order 5 the explicit carrier is the 32-bit word `00000100011001010011101011011111` repeated in the fraction $73743071/4294967295$; its cyclic five-bit windows are all 32 possible patterns, each once. This is complete pattern coverage, generated by a small deterministic rational-state machine.

## Law 25 — Fraction adjacency and the mediant generate a complete rational tree

Represent a fraction by its integer pair $(p,q)$. Two positive-denominator fractions $p/q$ and $u/v$ are *unimodular neighbours* when $|pv-qu|=1$. Their mediant $(p+u)/(q+v)$ lies strictly between them if $p/q<u/v$, is reduced, and remains a unimodular neighbour of **both** parents: the same determinant is preserved after adding the parent numerator and denominator.

Beginning from bounding directions $0/1$ and $1/0$, repeat this mediant operation on adjacent fractions. Every positive reduced rational appears **exactly once** in the resulting Stern–Brocot tree. The uniqueness can be established by reversing the construction using the subtractive Euclidean algorithm on the primitive numerator and denominator pair. The two-dimensional fraction grid thus has a natural exact traversal that does not begin with a named real constant.

## Law 26 — Continued fractions are a variable integer-matrix recurrence

For a rational $p/q$, Euclidean division produces a finite sequence of integer quotients $a_0,a_1,\ldots,a_n$. The corresponding matrix at one quotient is

$$\boxed{M(a)=\begin{pmatrix}a&1\\1&0\end{pmatrix},\quad \det M(a)=-1.}$$

The product of such matrices constructs the successive rational convergents $P_j/Q_j$, whose numerators and denominators obey

$$P_j=a_jP_{j-1}+P_{j-2},\qquad Q_j=a_jQ_{j-1}+Q_{j-2}.$$

The oriented cross-determinant is forced to alternate:

$$\boxed{P_jQ_{j-1}-P_{j-1}Q_j=(-1)^{j+1}.}$$

This follows simply from multiplying determinant $-1$ matrices. It supplies another natural sequence law inside the rational number lattice. The earlier two-slot copy matrix $U_\lambda=\left(\begin{smallmatrix}0&1\\1&\lambda\end{smallmatrix}\right)$ is conjugate to $M(\lambda)$ by swapping the two coordinates. Constant quotient schedules and variable quotient schedules are thus related members of a larger integer-matrix family; there is no need to select $\pi$ or $\varphi$ to see the relationship.

## Law 27 — Infinite nested number words explain the rational/irrational frontier

Each length-$k$ base-$b$ word with integer value $w$ identifies the interval

$$\boxed{\left[\frac{w}{b^k},\frac{w+1}{b^k}\right)}$$

inside $[0,1)$. Adding a digit refines that interval into one of $b$ smaller intervals. A consistent infinite sequence of such refinements determines one limiting real number under the usual completion of the rational number line (with the canonical greedy convention at the duplicated terminating endpoints).

The resulting number is **rational if and only if its canonical digit sequence is eventually periodic**. One direction follows from finite-state remainder repetition; the other follows from Law 23's geometric-series evaluation. So irrationality is not a mysterious region inside a finite rational grid. It is the exact distinction between eventually periodic and non-eventually-periodic *infinite* digit paths. Every finite prefix has rational representatives, and only the entire continuing path resolves that difference.

---


# VII. Where the relationships lead

## Three pieces that link a great deal of the Ocean

**A. Multiplication is an exact compositional motion.** Its transformations commute, its aggregate quotient is computable by carry laws, and its cycles can be classified by prime factors. A digit string is just one readout of that motion.

**B. Reflection and return are different questions.** Mirror pairing exists algebraically for every residue; whether an orbit can reach its own mirror is settled by multiplicative subgroup membership and CRT synchronization. Multiple commuting multipliers can gain access to a mirror inaccessible to either alone.

**C. Representation changes what is visible, not necessarily what survives.** Changing bases by multiples of the modulus leaves the internal dynamics untouched. Reducing the denominator gives factor maps. Reading more digits can recover previously indistinguishable states. The same arithmetic gives exact additions, products, modular recurrences, and spectral parity conditions.

The resulting *research object* is not simply a sea of decimal fractions. It is a **network of finite integer-state machines connected by reduction maps, commuting multipliers, coordinate changes, sequence recurrences, and reversible or irreversible state transitions**.

## Next mathematical programme: a larger, integrated stride

Rather than search for another isolated pattern, the next pass should integrate several methods on **the same family of state spaces**:

1. **Symmetry and polynomial atlas together.** For each base/modulus, determine the full affine centralizer, minimal polynomial relations, orbit subgroup and mirror class. Classify when two differently written recurrence laws are manifestations of the same state operator.
2. **Prime-power and CRT tower.** Build the divisor/factor lattice and demonstrate how each level's cycles combine. Characterize exactly when half-turns on individual factors synchronize, clash, or become reachable only under a second multiplier.
3. **Word resolution and harmonic spectrum together.** For each whole orbit, calculate the shortest identifying word, outgoing transition branching, return-time distribution and enforced spectral zeros. Establish which spectral properties follow solely from mirror symmetry and which depend on detailed arithmetic word order.
4. **Unimodular fraction geometry.** Connect whole numerator/denominator transformations to determinant-preserving adjacency, integer word printers and continued-fraction quotient paths without prioritizing a target constant.
5. **Foundational bridge.** Return to the relational fixed point and ask which of these operations are inevitable consequences of distinguishability, comparison, finite-step composition, reversibility and continued state identity. Formalize the implications and countermodels one implication at a time; do not make a book revision first.

The aim of this next programme is a **minimal generator and its entire natural transformation structure**, not an arbitrary list of special numbers.

## Reproducibility, status and source integrity

- **New bounded state-space atlas:** $6\times598=3,588$ base/modulus pairs; $q=3\dots600$, bases $\{2,3,5,10,12,16\}$.
- **Orbit-resolution survey:** all cyclic orbits for coprime base/modulus pairs with $q\le350$ in bases 2 and 10, using exact integer divisions.
- **Graph reproduction:** complete 1,552-state orbit modulo 1553, with one- through four-digit group transitions.
- **Recurrence atlas:** degree-2 through degree-5 monic polynomial tests with $0/1$ coefficients for four bases; 1,423 matching rows (with repeats by polynomial/modulus).
- **Constructive complete-word families:** binary orders 2–5 and ternary orders 2–3, each verified by all cyclic windows.
- **Regression:** 24 Python test methods, covering broad finite integer ranges and including explicit counterexamples, pass in the recovered working environment. Tests supplement, rather than replace, the algebraic proofs written here.
- **Evidence files:** `number_ocean_laws.py`, `test_number_ocean_laws.py`, `data/*.csv`, `data/survey_results.json`, six `figures/*.png`, plus this report. All images here are calculated from the source code.

**Historical reference documents used for continuity:** `Continuance_Complete_New_Chat_Handoff_v0_3_2026-10-10.md`; `Number_Ocean_Integer_Word_Findings.md`; `NUMBER_OCEAN_PI_PHI_REPORT.md`; `Continuance_PreUpdate_Working_Plan_v0_1.md`. They are research predecessors, not files overwritten by this investigation.

**Boundary of the completed result:** The 27 listed laws are exact integer-arithmetic statements (or clearly identified finite scans). Their internal consequences can now be followed and linked systematically. The only deliberately unfinished question for this stage is the *minimality/necessity chain from the relational fixed-point language to the particular mathematical structures*: it requires deriving exactly which operations enter at each logical step and testing alternative constructions. That is the proper next object of study, rather than restarting another isolated calculation.
