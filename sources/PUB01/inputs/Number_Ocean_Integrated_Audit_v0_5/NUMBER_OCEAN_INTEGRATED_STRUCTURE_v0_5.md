---
title: "Number Ocean: One Operator, Many Laws"
subtitle: "Integrated structure, exact proofs, and an independent audit of Lawbook v0.4"
author: "Joseph Shields research programme · analysis by Astra"
date: "10 October 2026 · Working addendum v0.5"
fontsize: 11pt
geometry: margin=0.82in
colorlinks: true
header-includes:
  - \usepackage{float}
  - \floatplacement{figure}{H}
  - \usepackage{fancyhdr}
  - \pagestyle{fancy}
  - \fancyhf{}
  - \fancyhead[L]{Number Ocean | Integrated structure}
  - \fancyhead[R]{v0.5}
  - \fancyfoot[C]{\thepage}
  - \setlength{\headheight}{14pt}
  - \setlength{\emergencystretch}{3em}
---

# What this pass established

**The substantial advance is integration, not another catalogue of examples.** The recurrence laws, return laws, mirror laws, and state-merging laws can all be evaluated by one scalar calculation. The same calculation tells us which states satisfy a rule, and even the exact first step at which a rule becomes true after a transient.

Two other connections close important gaps between the state and its readout. First, a modular recurrence has an exact ordinary-integer carry correction, and that carry correction determines the corresponding law of the printed digits. Second, every full-cycle digit or sliding-word signal is an invertible linear transform of the full retained-remainder signal. Their harmonic amplitudes differ, but their spectral zeros coincide exactly.

There is also a precise distinction between **allowed short transitions** and **allowed complete histories**. In the decimal orbit modulo 1553, every three-digit word occurs, yet most four-digit words do not. A graph that keeps only the printed symbols can admit paths that no retained-state history actually follows.

The existing 24 test methods were rerun successfully. A separate implementation passed 15 additional test methods, independently rechecked the 3,588 saved regime entries and reproduced all 1,423 saved recurrence entries. Twenty-four further symbolic polynomial-gcd checks confirmed the spectral-zero result in selected cycles. Source versions and test scopes are preserved with this addendum. Continuance Edition 1.9 was not opened for modification.

## Objects and notation

| Symbol | Object and job |
|:--|:--|
| $q\ge2$ | Modulus: the retained states are $0,1,\ldots,q-1$ |
| $b\ge2$ | Integer counting multiplier/base |
| $T$ | State update: $T(r)=br\pmod q$ |
| $r_n$ | Canonical remainder after $n$ updates |
| $d_n$ | Next printed digit, $\lfloor br_n/q\rfloor$ |
| $W_k(r)$ | Integer represented by the next $k$ base-$b$ digits |
| $P$ | Integer polynomial, used to compare finitely many update steps |
| $I$ | Identity operation on retained states |
| $E$ | Forward shift on a complete time-indexed sequence |

The source identity remains

$$br_n=q d_n+r_{n+1}.$$

We distinguish two operations carefully: $T$ is multiplication on the finite additive group of remainders; $E$ shifts a sequence of their ordinary integer representatives. Carries connect these two descriptions. This distinction is used constructively below, not as a reason to stop the derivation.

# 1. A complete classification of polynomial state laws

## 1.1 The common evaluation law

Every iterated update satisfies $T^j(r)=b^j r\pmod q$. If

$$P(x)=a_0+a_1x+\cdots+a_dx^d,$$

then adding the corresponding state operations gives

$$\boxed{P(T)(r)=P(b)r\pmod q.} \tag{1}$$

This holds for positive, negative, or zero integer coefficients and for composite as well as prime moduli. No search over initial fractions is required.

**Proof.** Substitute $T^j(r)=b^jr$ into the finite sum and factor out $r$. Reduction modulo $q$ respects both addition and multiplication. Evaluating at $r=1$ also proves the converse:

$$\boxed{P(T)=0\text{ on every state}\quad\Longleftrightarrow\quad q\mid P(b).} \tag{2}$$

This extends v0.4 Law 18 from a recurrence test to a classification of the complete polynomial action.

## 1.2 There is an exact normal form, not just an unlimited list

Polynomial division by the monic linear polynomial $x-b$ gives

$$P(x)=(x-b)H(x)+P(b).$$

Euclidean-divide its integer remainder by $q$, writing $P(b)=qC+\rho$, with $0\le\rho<q$. Therefore

$$\boxed{P(x)=(x-b)H(x)+qC+\rho.} \tag{3}$$

On the state space, both $T-bI$ and $qI$ vanish. Only $\rho I$ remains. This is an exact compression of **every integer-polynomial expression in the update** to one of $q$ scalar actions.

The conventional algebraic statement is

$$\boxed{\ker\bigl(P\mapsto P(b)\bmod q\bigr)=(q,x-b),\qquad
\mathbb Z[x]/(q,x-b)\cong\mathbb Z/q\mathbb Z.} \tag{4}$$

The notation $(q,x-b)$ means all sums $qA(x)+(x-b)B(x)$ of integer polynomials. Equation (3) is an explicit certificate of membership. This is an application of the standard evaluation-homomorphism construction [S1], with the proof specialized here to the Number Ocean.

**Example.** At $b=10$, $q=89$,

$$x^2-x-1=(x-10)(x+9)+89.$$

Substituting the update makes the right-hand side zero modulo 89. Thus the familiar two-step relation is not an independent extra operation; it is another exact expression of the same multiplier. At $q=43$,

$$x^3-x-1=(x-10)(x^2+10x+99)+989,$$

and $989=23\times43$ gives the three-step relation in the same way.

The degree-one relation $T-bI=0$ is always present. Higher-degree low-coefficient recurrences are useful alternative descriptions, not evidence that the scalar remainder machine acquired extra independent state slots. A future notion of the *simplest recurrence* must state a cost, such as coefficient size, number of nonzero terms, or allowed lags; degree alone is already minimized.

## 1.3 The same calculation counts returns, mirrors, and merged states

Let $a=P(b)$ and $g=\gcd(q,a)$. The states satisfying $P(T)(r)=0$ are exactly

$$0,\ \frac qg,\ \frac{2q}g,\ldots,\frac{(g-1)q}g.$$

Consequently

$$\boxed{|\ker P(T)|=\gcd(q,P(b)),\qquad
|\operatorname{im}P(T)|=\frac q{\gcd(q,P(b))}.} \tag{5}$$

**Proof.** Write $q=gq_1$, $a=ga_1$, with $\gcd(q_1,a_1)=1$. Then $q\mid ar$ is equivalent to $q_1\mid r$. Counting those remainders proves the kernel formula; the image has $q/g$ equally sized fibers.

| Polynomial comparison | What its kernel means | Exact number of states |
|:--|:--|:--|
| $P(x)=x^n$ | Has merged into zero after $n$ steps | $\gcd(q,b^n)$ |
| $P(x)=x^n-1$ | Returns after $n$ steps; period divides $n$ | $\gcd(q,b^n-1)$ |
| $P(x)=x^n+1$ | Reaches its additive mirror after $n$ steps | $\gcd(q,b^n+1)$ |
| General $P$ | Satisfies the specified recurrence at this state | $\gcd(q,P(b))$ |

The zero state is included in each count. Mirror counts can also include a fixed self-mirror state when $q$ is even; they should not all be interpreted as nontrivial half-turns.

**What this unifies:** recurrence, reversal, return, and merging are different questions asked of the same polynomial-action law. Their whole-state answers require a gcd, not a new simulation for each case.

# 2. A rule can become exact during the evolution

Equation (1) also answers a deeper question: a recurrence may fail initially but become exact once a transient part of the state has disappeared.

At step $n$, a rule $P$ holds at starting state $r$ precisely when

$$\boxed{q\mid P(b)b^nr.} \tag{6}$$

Once true, it remains true at every subsequent step. Set

$$M=\frac q{\gcd(q,P(b)r)}.$$

The question reduces to $M\mid b^n$. The rule eventually becomes true if and only if every prime dividing $M$ divides $b$. When it does, its exact first valid step is

$$\boxed{n_*=
\max_{p\mid M}\left\lceil\frac{v_p(M)}{v_p(b)}\right\rceil.} \tag{7}$$

Here $v_p(m)$ counts how many factors of the prime $p$ occur in $m$, and the maximum for $M=1$ is zero. If $M$ contains a prime absent from $b$, no such step exists. This is a direct divisibility proof, including the immediate case $P(b)r=0$.

## Exact witness: modulo 178

Keep decimal multiplication and the same polynomial $P(x)=x^2-x-1$. Now $P(10)=89$, but $178\nmid89$. The recurrence is not initially valid on every state.

Start from $r_0=1$:

$$1\longrightarrow10\longrightarrow100\longrightarrow110
\longrightarrow32\longrightarrow142\longrightarrow174\longrightarrow\cdots.$$

| Starting index $n$ | $(r_n,r_{n+1},r_{n+2})$ | $r_{n+2}-r_{n+1}-r_n\pmod{178}$ |
|---:|:--|---:|
| 0 | $(1,10,100)$ | 89 |
| 1 | $(10,100,110)$ | 0 |
| 2 | $(100,110,32)$ | 0 |
| 3 | $(110,32,142)$ | 0 |

After one step, every retained state is even. For any even state, $178$ divides $89r$, so the recurrence holds permanently from then onward. Equivalently, dividing every surviving even state by two identifies the eventual system with the modulo-89 machine.

Equation (7) predicts this before generating the sequence: $M=178/89=2$, and one factor of 10 removes it. For an initially even state, $M=1$ and the rule holds immediately. With $q=267=3\times89$ and initial state 1, $M=3$; multiplying by 10 never removes it, so the same rule never turns on along that orbit.

**This is an integrated emergence law inside the arithmetic:** the prime-factor transient determines the onset of an exact recurrence. The update itself has not changed.

# 3. Two incomplete readings can recover the entire state

One multiplication readout $A(r)=ar\pmod q$ merges $\gcd(q,a)$ states into each output. But several such readouts can retain complementary distinctions.

For multipliers $a_1,\ldots,a_m$, define the joint reading

$$F(r)=(a_1r\bmod q,\ldots,a_mr\bmod q).$$

Then

$$\boxed{|\ker F|=\gcd(q,a_1,\ldots,a_m),\qquad
|\operatorname{im}F|=\frac q{\gcd(q,a_1,\ldots,a_m)}.} \tag{8}$$

In particular, the collection recovers every state exactly if and only if that common gcd is 1.

**Proof.** Two states have identical joint outputs exactly when every $a_i(r-s)$ is divisible by $q$. Prime by prime, the remaining required divisibility of $r-s$ is $q/\gcd(q,a_1,\ldots,a_m)$. Alternatively, Bézout's identity combines the multipliers and $q$ into the common gcd. This gives the same kernel, and all fibers of an additive homomorphism have the same size.

## A complete twelve-state example

At $q=12$, inspect

$$A(r)=3r\pmod{12},\qquad B(r)=4r\pmod{12}.$$

The first reading has only four possible values; the second has only three. Each reading alone loses the state identity. Together,

$$\boxed{r=B(r)-A(r)\pmod{12},} \tag{9}$$

because $4r-3r=r$.

For instance, state 1 gives $(3,4)$ and state 7 gives $(9,4)$. The second reading alone merges them, but the first keeps their difference. All twelve paired outputs are distinct; the exact table is in `data/joint_readout_q12.csv`.

This is a precise mathematical way of saying that **recoverability belongs to the relation among readouts, not just to each readout separately**. The two channels are evaluations of the same starting state. Sequentially applying the multipliers would instead give $12r\equiv0$, a different operation entirely.

# 4. The exact bridge from a modular series to printed digits

A congruence ignores multiples of $q$. The canonical integer representatives do not. Retaining those multiples gives the missing connection between recurrence and digit output.

Suppose the recurrence polynomial is

$$P(x)=x^d-\sum_{j=0}^{d-1}c_jx^j,$$

and the recurrence is valid along the segment being considered. Define its signed wrap-carry

$$C_n=\frac{\sum_{j=0}^{d-1}c_jr_{n+j}-r_{n+d}}q\in\mathbb Z.$$

Then the exact, non-modular integer recurrence is

$$\boxed{r_{n+d}=\sum_{j=0}^{d-1}c_jr_{n+j}-qC_n.} \tag{10}$$

The quotient identity $qd_n=br_n-r_{n+1}$ gives the corresponding exact digit law:

$$\boxed{d_{n+d}-\sum_{j=0}^{d-1}c_jd_{n+j}
=C_{n+1}-bC_n.} \tag{11}$$

**Proof.** Multiply the left-hand side by $q$, substitute $qd_n=br_n-r_{n+1}$ at each index, and collect terms. The result is $b(-qC_n)-(-qC_{n+1})$. Divide by $q$.

In shift notation, $P(E)r=-qC$ and $qd=(b-E)r$, hence $P(E)d=(E-b)C$. This is why a modular recurrence and a finite periodic ordinary-integer signal can coexist: their difference is accounted for exactly by the retained carries.

## Modulo-89 example

Here $c_0=c_1=1$, and the states start

$$1,10,11,21,32,53,85,49,45,5,50,\ldots.$$

Their decimal digits start

$$0,1,1,2,3,5,9,5,5,0,5,\ldots.$$

The digits do not continue as ordinary Fibonacci numbers. Equation (11) explains the deviations exactly:

$$d_{n+2}-d_{n+1}-d_n=C_{n+1}-10C_n.$$

At $n=4$, $C_4=0$, $C_5=1$, so $9-5-3=1$. At $n=5$, $C_5=C_6=1$, so $5-9-5=-9$. Neither discrepancy is unexplained.

The independent audit verified this carry-to-digit identity at **118,593 starting states across all 1,423 saved recurrence rows**. `q89_carry_bridge.csv` records a worked sequence in full.

# 5. All full-cycle spectral zeros survive the readout

The earlier half-cycle result identified one family of missing harmonics. There is a stronger relation that covers **every harmonic and every sliding-word width**.

Take a pure remainder cycle of length $L$. Keep the same one-step index $n$ throughout. The $k$-digit word beginning at each state satisfies the exact integer identity

$$qW_k(r_n)=b^kr_n-r_{n+k},$$

where the index wraps modulo $L$. Use the DFT convention

$$\widehat r_j=\sum_{n=0}^{L-1}r_n e^{-2\pi ijn/L}.$$

A forward circular shift by $k$ multiplies the DFT by $e^{2\pi ijk/L}$ [S2]. Consequently

$$\boxed{\widehat W_{k,j}
=\frac{b^k-e^{2\pi ijk/L}}q\,\widehat r_j.} \tag{12}$$

The prefactor is never zero: $b^k>1$, whereas the complex exponential has modulus 1. Therefore

$$\boxed{\widehat W_{k,j}=0\quad\Longleftrightarrow\quad\widehat r_j=0.} \tag{13}$$

Centering each signal by its own cycle mean removes its DC term and leaves this equivalence unchanged at every other harmonic.

**Interpretation.** The complete digit or sliding-word signal is an invertible linear filter of the complete remainder signal. It can change harmonic amplitude and phase, but it cannot add or remove a harmonic zero. This does not mean that a single current digit determines the current state: a whole-cycle signal and one instantaneous symbol are different amounts of data.

## Exact complement example

For binary $1/65$, the remainder cycle has length 12 and opposite states are six steps apart. The centered state signal has only odd-index harmonics. Equation (13) transports all its zeros to the one-bit, two-bit, three-bit, and longer sliding readouts.

An independent symbolic check represented each centered signal as an integer polynomial and took its gcd with $x^{12}-1$. For the state and each tested word width, the common root factor was exactly

$$x^6-1.$$

These are precisely the even-index twelfth roots. No floating-point threshold was needed for that check. Twenty-four symbolic cycle/width checks passed. A separate 32-case DFT comparison had maximum normalized residual below $7\times10^{-16}$; that is a numerical confirmation of Equation (12), not its proof.

![Same harmonic-zero locations, different magnitudes. Each curve is independently normalized. All words slide over the same one-step cycle; none is a decimated trajectory.](figures/spectral_support_bridge.png){width=94%}

**Sampling condition.** Keeping only every $k$th state is a different operation. It changes the cycle length and can alias frequencies. Equation (12) is for the $k$-digit word at **every** original state, not for discarding intermediate states.

# 6. Short transition graphs can invent impossible histories

The saved report correctly described word-transition edges. The important next distinction is whether an arbitrary chain of those edges still has a single underlying remainder history.

For a word width $k$, joining the edges

$$W_k(r)\longrightarrow W_k(T^k r)$$

after identifying equal printed vertices can allow a path to switch between different hidden states at a shared vertex. Each edge is real, but the whole assembled path need not be.

## An exact four-digit obstruction

The base-10 unit orbit modulo 1553 visits all 1,552 nonzero remainders. Its length-$k$ word count is

$$\boxed{N_k=\min(10^k,1552).} \tag{14}$$

For $10^k<1553$, the intervals defining the printed words each contain a positive remainder, including the first and last intervals. Once $10^k\ge1553$, different remainders have different words. This proves Equation (14) for this full nonzero orbit; it is not asserted for arbitrary selected cycles.

| Consecutive digits | Actual distinct words | Unrestricted possible words |
|---:|---:|---:|
| 1 | 10 | 10 |
| 2 | 100 | 100 |
| 3 | 1,000 | 1,000 |
| 4 | 1,552 | 10,000 |
| 5 | 1,552 | 100,000 |
| 8 | 1,552 | 100,000,000 |

Every three-digit word occurs, including `000`. But the four-digit word `0000` does not. Its bin would require

$$0<r<\frac{1553}{10000},$$

which contains no positive integer. The smallest actual four-digit word is `0006`, emitted at $r=1$.

A one-digit graph with all hundred edges accepts `0000`, because it contains the edge $0\to0$. Even a graph admitting all triples does not eliminate that false four-digit path. Retained-state compatibility is the missing condition.

![The actual word language saturates at the number of retained states. A symbol-only graph can continue to allow exponentially many words that the state machine never generates.](figures/word_language_boundary.png){width=94%}

This is the same distinction studied through finite-block languages and higher-block presentations in symbolic dynamics [S3]. Here it is exposed by direct integer division. For any finite invariant state set $S$, $N_k\le|S|$; hence the asymptotic growth rate $\limsup k^{-1}\log N_k$ is zero. Positive growth inferred from an over-permissive projected graph belongs to that graph, not automatically to the underlying finite machine.

## When is the printed graph itself deterministic?

Let $S$ be a nonempty finite set with $T^k(S)\subseteq S$. The graph on the $k$-digit words is deterministic if and only if $W_k$ is injective on $S$.

**Proof.** Injectivity makes each vertex identify its state and therefore its next word. Conversely, suppose equal current words always lead to equal next words. Repeating the condition makes all future concatenated blocks equal. For sufficiently many blocks, $b^{mk}\ge q$, and the full-state recovery theorem makes that concatenated word injective. The two initial states must therefore have been identical.

This proves that, on an invariant set, genuinely different states cannot be permanently hidden inside a deterministic digit-only quotient of this kind. The new tests checked 5,991 invariant cycle/word partitions.

# 7. Exactly when component mirrors synchronize

The Chinese remainder theorem separates a coprime product of moduli into component state systems [S4]. For a unit multiplier $b$, write $q$ as a product of prime powers $m_i$.

Ignore a factor $m_i=2$, because $+1=-1$ there. For each remaining factor define

$$L_i=\operatorname{ord}_{m_i}(b).$$

First check local mirror reachability:

$$L_i\text{ even},\qquad b^{L_i/2}\equiv-1\pmod{m_i}.$$

When the local condition holds, its mirror times are exactly

$$n\equiv L_i/2\pmod{L_i}.$$

These clocks synchronize globally if and only if their periods contain the same positive power of two:

$$\boxed{v_2(L_1)=\cdots=v_2(L_s)\ge1.} \tag{15}$$

**Necessity.** Write $L_i=2^{s_i}u_i$ with $u_i$ odd. A mirror time is $n=(L_i/2)(2t+1)$, so $v_2(n)=s_i-1$. One integer time cannot have two different valuations.

**Sufficiency.** If all $s_i=s$, let $L=\operatorname{lcm}(L_i)$. Then $L/L_i$ is odd for every component, so $L/2$ is an odd multiple of each local half-period. Every component is at $-1$, and CRT combines them into the global mirror.

For odd prime powers, an even local order already implies the local half-power is $-1$, because the only nonidentity solution of $x^2=1$ is $-1$. Powers of two need the explicit local check; for instance, modulo 8, base 3 has even order 2 but its half-power is 3, not 7.

**Examples.** At base 2, denominator $15=3\times5$ has local periods 2 and 4. Their powers of two disagree, so no global mirror occurs. At base 5, denominator $21=3\times7$ has local periods 2 and 6. Both have exactly one factor of two, so the common six-step cycle reaches its mirror after three steps.

The new implementation agreed with direct orbit enumeration in 1,914 unit base/modulus systems, including the endpoint $q=2$. At $q=2$ the nonzero state is its own mirror at time zero, rather than a nontrivial half-cycle.

# 8. Symmetry depends on which relations are preserved

The 540 count in v0.4 is correct: these are the **affine** permutations $r\mapsto ur+v$ that commute with decimal multiplication modulo 99. There are 60 invertible choices of $u$ and nine allowed fixed shifts $v$.

There are more permutations if we preserve only the update graph and do not require arithmetic to remain affine. For an invertible update with $m_L$ cycles of length $L$, every commuting permutation can permute equal-length cycles and independently rotate each cycle. Thus

$$\boxed{|\operatorname{Cent}(T)|=\prod_L L^{m_L}m_L!.} \tag{16}$$

This is the standard centralizer formula for a permutation; a formal library treatment is available in [S5]. The proof here is the cycle-permutation-and-rotation construction itself.

At base 10 modulo 99, there are nine fixed states and 45 two-state cycles. The full dynamical centralizer is therefore

$$9!\,2^{45}\,45!,$$

whereas the arithmetic affine subgroup has 540 members. This is an extension of the earlier inventory, not a correction of its affine count. Fourteen small-system centralizer counts were also verified by enumerating every permutation.

## Additive translators between different denominators

An additive map $F:\mathbb Z/q\mathbb Z\to\mathbb Z/d\mathbb Z$ is completely determined by $u=F(1)$:

$$F(r)=ur\pmod d.$$

It is well-defined exactly when $d\mid qu$. There are $\gcd(q,d)$ such maps. Every one commutes with every common integer multiplier:

$$F(br)=bF(r).$$

So the additive cross-denominator transformations have a complete finite classification. A map of the state groups does not necessarily preserve the printed fraction or digit stream. Preserving arithmetic motion and preserving the value of a rational fraction are distinct, explicitly testable jobs.

# 9. Putting the denominator descriptions on one shared fraction space

The normalized position

$$x=\frac rq\pmod1$$

removes an arbitrary rescaling of numerator and denominator. The update and output are simply

$$\boxed{x'=bx-\lfloor bx\rfloor,\qquad d=\lfloor bx\rfloor.} \tag{17}$$

Equivalent fractions produce identical normalized trajectories and digit outputs. The finite set of fractions with denominator dividing $q$ is invariant under integer multiplication. Taking all denominators puts all these finite systems inside the additive group of rational numbers modulo integers, conventionally written $\mathbb Q/\mathbb Z$.

There are two useful, different denominator links:

**Same-fraction embedding.** Replacing $(r,q)$ by $(tr,tq)$ leaves $x$ unchanged and preserves every printed digit.

**Divisor projection.** Reducing a remainder modulo $d\mid q$ sends $r/q$ to $(r\bmod d)/d$. In normalized coordinates this is multiplication by $q/d$ modulo 1; it generally changes the fraction. It preserves the state update because integer multiplications commute.

This makes the network in v0.4 precise: it contains value-preserving embeddings as well as information-reducing factor maps. They should be recorded as different edge types in the same atlas.

# 10. Audit record and specific amendments

## 10.1 The supplied files contain two manuscript branches

The standalone Markdown has 22 numbered laws, matching the visible 14-page PDF. The archive named `NUMBER_OCEAN_LAWBOOK_v0_4_COMPLETE_RESEARCH.zip` also contains a 22-law manuscript, but its PDF has 18 pages. The other archive, `Number_Ocean_Lawbook_v0_4_Research.zip`, contains a 27-law manuscript and a 14-page PDF. The five additional sections concern generating functions, universal word cycles, the rational tree, continued fractions, and infinite digit paths.

The two archives contain byte-identical core Python source and test files. The independent audit used the research archive's source, preserved both manuscript branches separately, and did not silently overwrite either. Full sizes and SHA-256 hashes are in `audit/VERSION_INVENTORY.json`. This addendum has its own v0.5 identity rather than pretending the previous files were all identical.

## 10.2 Narrow endpoint corrections

The following clarifications keep statements aligned with their mathematical domains:

* The nontrivial mirror/half-period criterion needs $q>2$. At $q=2$, $-1=1$ and the nonzero state is its own mirror; no even period is required. The old scan already excluded this endpoint.
* The canonical repeated-word encoding $W/(b^k-1)$ is for $0\le W<b^k-1$. The all-$(b-1)$ word is the alternative expansion of 1 and is not the greedy fractional remainder stream of a state in $[0,1)$. Thus “every cyclic word” needs that endpoint convention in prose.
* For arbitrary infinite paths, the closures of the nested digit intervals determine a unique limit. Half-open intervals can have empty intersection for a noncanonical eventually-$(b-1)$ path, such as $0.4999\ldots$. Excluding those alternative expansions, or using interval closures and then choosing the canonical expansion, states the result correctly.

These changes do not affect the verified scans or the main finite-state laws. They belong in a later consolidated v0.4/v0.5 edition rather than being lost as informal chat comments.

## 10.3 Reproducibility scopes

| Check | Executed scope/result |
|:--|:--|
| Supplied tests | 24 methods; all passed |
| New independent tests | 15 methods; all passed |
| Saved base/modulus regimes | All 3,588 entries independently checked |
| Saved recurrence catalogue | All 1,423 entries independently regenerated |
| Polynomial normal forms | 19,602 base/modulus/polynomial cases |
| Polynomial state actions | 74,052 exact evaluations |
| Scalar kernel and image counts | 8,255 multiplier/modulus systems |
| Joint two-channel readings | 31,394 systems |
| CRT mirror condition | 1,914 unit systems |
| Recurrence carries | 118,593 starting states |
| Exact cyclic word/shift identities | 38,324 integer identities |
| Invariant word partitions | 5,991 cycle/width cases |
| DFT transfer | 32 numerical cases; normalized residual $<7\times10^{-16}$ |
| Spectral-zero factors | 24 exact symbolic polynomial-gcd comparisons |
| Full dynamical symmetries | 14 small systems, exhaustive permutations |
| Additive cross-denominator maps | 3,481 source/target modulus pairs |
| Equivalent fraction coordinates | 58,302 cases |
| Exact onset of polynomial rules | 121,134 state cases |

The exact onset-of-rule count is recorded in `data/integrated_test_results.json`, alongside the executable ranges of every test. These are counts of checked instances, not counts of independent discoveries. No randomized test data or target real constants were needed.

## Reproduce the investigation

From the extracted package root:

```bash
python -m unittest discover \
  -s audit/source_research_zip/Number_Ocean_Lawbook_v0_4 \
  -p test_number_ocean_laws.py -v
python code/test_integrated_ocean.py
python code/build_evidence.py
python code/make_figures.py
```

The core exact-arithmetic module uses only Python's standard library. The Fourier confirmation and figures require NumPy and Matplotlib; the additional exact polynomial-gcd checks require SymPy. The PDF was typeset from this Markdown with Pandoc and XeLaTeX. The supplied test logs are already in the package, so reading the findings does not require rerunning anything.

# 11. The larger mathematical picture

The Number Ocean now has several explicit interfaces rather than disconnected patterns:

$$\text{integer update}
\longrightarrow\text{polynomial evaluation}
\longrightarrow\text{gcd kernel and image}
\longrightarrow\text{prime-factor onset and cycles}.$$

The readout side fits the same structure:

$$\text{retained sequence}
\longrightarrow\text{exact carry balance}
\longrightarrow\text{digit/word sequence}
\longrightarrow\text{invertible spectral transfer}.$$

And the relational side has an exact test:

$$\text{several incomplete readings}
\longrightarrow\text{joint gcd condition}
\longrightarrow\text{complete or incomplete state recovery}.$$

**The most useful new conclusion is not that a particular familiar sequence can be found somewhere. It is that we can classify which rules hold, on which states, when they begin to hold, what the readout retains, and which transformations preserve the relationships.** Those questions now have connected proofs and executable answers.

A productive next research object is the network of compatible maps among these descriptions: preserve fraction value, preserve additive structure, preserve the update graph, or preserve every future printed outcome. The different preservation requirements can be compared directly, rather than treating every resemblance as the same kind of equivalence. The existing source and this addendum are the checkpoint for that work.

# References and source provenance

The proof applications and integrations in this addendum are written out above; they are not claims of historical priority for the underlying algebra.

**[S1]** James McKernan, *18.703 Modern Algebra: Polynomial Rings*, MIT OpenCourseWare, Spring 2013. Evaluation homomorphisms and polynomial-ring universal properties. [Official lecture notes](https://ocw.mit.edu/courses/18-703-modern-algebra-spring-2013/5002c8bba6f97a9f750f2aca8b804db7_MIT18_703S13_pra_l_21.pdf).

**[S2]** Alan V. Oppenheim, *Digital Signal Processing, Lecture 9: The Discrete Fourier Transform*, MIT OpenCourseWare. DFT of periodic finite-length sequences and circular-shift properties. [Official lecture notes](https://ocw.mit.edu/courses/res-6-008-digital-signal-processing-spring-2011/5497001e7093fa4f752c71b3fd4e7932_MITRES_6_008S11_lec09.pdf).

**[S3]** Vaughn Climenhaga, *De Bruijn graphs and entropy at finite scales*, 31 March 2015, author's mathematical exposition. Finite-block languages, word-count growth, and graph representations. [Author's exposition](https://vaughnclimenhaga.wordpress.com/2015/03/31/de-bruijn-graphs-and-entropy-at-finite-scales/).

**[S4]** Keith Conrad, *The Chinese Remainder Theorem* and *Orders in Modular Arithmetic*, author-hosted University of Connecticut notes. [CRT](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/crt.pdf) and [orders](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/ordersmodm.pdf).

**[S5]** Mathlib contributors, *Mathlib.GroupTheory.Perm.Centralizer*, official generated documentation. Permutation centralizers and cycle-type structure. [Documentation](https://leanprover-community.github.io/mathlib4_docs/Mathlib/GroupTheory/Perm/Centralizer.html). The formulas here were checked directly; no claim is made that this addendum was compiled in Lean.

**[A1]** User-supplied *Number Ocean Lawbook v0.4* standalone Markdown/PDF and both uploaded research archives. Exact filenames, sizes, hashes, and branch distinctions are preserved in `audit/VERSION_INVENTORY.json`.

**[A2]** New analysis source: `code/integrated_ocean.py`, `code/test_integrated_ocean.py`, `code/build_evidence.py`; worked CSV files, symbolic checks, and execution logs in `data/`.
