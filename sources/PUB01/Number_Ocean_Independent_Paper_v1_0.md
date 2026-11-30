# Number Ocean
## A quotient–remainder engine for dynamics, recurrence and recovery

**Joseph Shields · Independent research · Version 1.0 · 10 October 2026**

Text companion to the 17-page independent paper. The LaTeX source is authoritative for typesetting, numbered equations and vector figures. Figure captions are retained below; diagram geometry is defined in `source/paper.tex`.

**ABSTRACT**

We study the finite integer-state engine defined by $\beta r=qd+r'$, retaining both the emitted quotient and the successor remainder. A common evaluation identity reduces every integer-polynomial state comparison to a scalar residue; gcds then count its kernel and image, while prime valuations determine its exact onset along a trajectory. We derive composition and carry identities, classify cycle and mirror conditions, and characterize recovery from digit blocks and joint readings. Compatible-history and future-equivalence criteria distinguish a sufficient state from a projected symbol graph. On complete periodic trajectories, sliding-word signals are invertible linear transforms of remainder signals, so their spectral zeros coincide. A quadratic extension realizes two-slot recurrence dynamics and gives complementary modular readings, explicit recovery conditions, and a lossless triangular representation when diagonal recovery fails. These results organize classical arithmetic, finite-state and spectral tools into a single proof chain, with self-contained derivations, worked examples and reproducible verification.

::: keyresult
$\beta r=qd+r'$

One operation retains both the visible result and the next state.
:::


**Keywords:** modular dynamics; quotient and remainder; symbolic sequences; polynomial recurrences; exact recovery; quadratic rings.

**Companion material:** verification supplement, executable source, exact tables, bibliography and provenance manifest.

# Introduction and the mathematical object {#sec:intro}

Long division is usually presented as a way to print a fraction. Read as a state process, it also describes how a retained remainder changes, how different histories merge, which patterns recur, and how much of the state can be recovered from an output. The purpose of this paper is to develop those questions together rather than to select a special constant and search for matching digits.

The elementary ingredients are established: linear congruences and polynomial evaluation [1; 2], multiplicative orders and component decompositions [3; 4], future-state equivalence [5], and finite cyclic signal transforms [7]. The contribution here is a self-contained organization of their interfaces: the same residual multiplier classifies many state laws; retained carries connect modular recurrences to digit equations; and a recoverable quadratic carrier relates one-state readings to two-slot dynamics. The earlier working notes supply the research provenance [13; 14].

## State, representative, readout

Fix integers $\beta\ge2$ and $q\ge2$. The state group is $\mathbb Z/q\mathbb Z$; calculations of quotients use its canonical representatives $$X_q=\{0,1,\ldots,q-1\}.$$ Define the update and the emitted digit by $$
T(r)=\beta r\bmod q,\qquad D(r)=\left\lfloor \beta r/q\right\rfloor,\qquad
\beta r=qD(r)+T(r).$$ The sequence $r_{n+1}=T(r_n)$ retains the state, and $d_n=D(r_n)$ prints its next base-$\beta$ digit. An input $p/q$ starts at $r_0=p\bmod q$ after its integer part is removed. A word is always padded to its stated width.

::: {#tab:notation}
  Symbol         Meaning
  -------------- ---------------------------------------------------------------
  $T_a$          State multiplication by the positive integer $a$, modulo $q$.
  $W_k$          Integer value of the next $k$ base-$\beta$ digits.
  $P$            Integer polynomial comparing finitely many state updates.
  $E$            Circular forward shift on a complete periodic sequence.
  $\mathcal E$   An encoding between state descriptions.
  $\kappa$       Parameter in the two-slot rule, never a word width.
  $v_p(m)$       Exponent of the prime $p$ in the positive integer $m$.

  : Notation kept distinct across the interfaces.
:::

The state map $T$ is additive modulo $q$. The quotient is not: choosing an ordinary integer representative introduces carries. Much of the structure below comes from keeping that distinction visible and then reconnecting the two sides exactly.

# Composition, words and carries {#sec:composition}

For a positive integer $a$, let $$D_a(r)=\left\lfloor ar/q\right\rfloor,\qquad T_a(r)=ar-qD_a(r).$$ Euclidean division makes this pair unique. Indeed, two decompositions with remainders in $[0,q)$ would have remainder difference divisible by $q$ and of absolute value less than $q$.

::: {#thm:composition .proposition}
**Proposition 1** (State composition and quotient balance). *For positive integer multipliers $a,b$, $$\begin{aligned}
T_aT_b&=T_{ab}=T_bT_a,\\
D_{ab}(r)&=aD_b(r)+D_a(T_b(r))\notag\\
&=bD_a(r)+D_b(T_a(r)).
\end{aligned}$$*
:::

::: proof
*Proof.* Expand $abr=a[qD_b(r)+T_b(r)]$ and divide the remaining $aT_b(r)$ by $q$. The resulting final remainder is in $[0,q)$. Uniqueness identifies both the aggregate quotient and the final state. Reverse $a,b$ for the second path. ◻
:::

The second identity is a weighted carry, or cocycle, identity. For $q=21$, $r=13$ and multipliers $10,2$, the paths are $13\to4\to8$ and $13\to5\to8$. Their aggregate quotients agree: $2(6)+0=10(1)+2=12$.

## Word concatenation

Set $B=\beta^k$ and $W_k=D_B$. Applying 1 gives $$
W_{k+\ell}(r)=\beta^\ell W_k(r)+W_\ell(T_{\beta^k}(r)).$$ Thus a block can be computed as one integer without printing its intermediate digits. The equality retains the positional weight of its first part.

## Addition and reflection

For $v=(r+s)\bmod q$, define the initial and final wrap counts $$h=\left\lfloor (r+s)/q\right\rfloor,\qquad c=\left\lfloor [T_B(r)+T_B(s)]/q\right\rfloor.$$ Expanding $B(r+s)=B(v+qh)$ in the two ways proves $$
W_k(v)=W_k(r)+W_k(s)-Bh+c.$$ The retained result is $T_B(v)=(T_B(r)+T_B(s))\bmod q$. For $0<r<q$, reflection instead gives $$
W_k(r)+W_k(q-r)=B-1+\mathbf 1_{\{q\mid Br\}}.$$ This follows from $B(q-r)/q=B-Br/q$ and the floor--ceiling identity. The final term records an exact boundary hit. For a unit base, it is zero on every nonzero state; the two words are then digitwise complements.

# One classification for polynomial state laws {#sec:polynomial}

An integer polynomial $P(x)=\sum_{j=0}^d a_jx^j$ defines the additive map $P(T)=\sum_j a_jT^j$. This is a comparison of updates, not a claim that every arbitrary function of the state is polynomial in $T$. The evaluation construction is standard [2 Lemmas 21.3--21.5]; its specialized normal form makes the classification explicit here.

::: {#thm:poly .theorem}
**Theorem 2** (Evaluation, normal form and state counts). *For every $r\in X_q$, $$
P(T)(r)=P(\beta)r\pmod q.$$ Every integer polynomial has a representation $$
P(x)=(x-\beta)H(x)+qC+\rho,\qquad0\le\rho<q,$$ with $H\in\mathbb Z[x]$ and $C\in\mathbb Z$. In particular, $$\ker(P\mapsto P(\beta)\bmod q)=(q,x-\beta).$$ Writing $g=\gcd(q,P(\beta))$ gives $$
\ker P(T)=\{0,q/g,\ldots,(g-1)q/g\},\quad
|\mathop{\mathrm{im}}P(T)|=q/g.$$*
:::

::: proof
*Proof.* Substitute $T^j(r)=\beta^jr\pmod q$ into the polynomial sum. Divide $P$ by the monic polynomial $x-\beta$, and then divide the integer $P(\beta)$ by $q$, obtaining (8). For the kernel, put $q=gq_1$ and $P(\beta)=ga_1$ with $\gcd(q_1,a_1)=1$. Then $q\mid P(\beta)r$ if and only if $q_1\mid r$. There are $g$ such states. Every attained value has a coset of this kernel as its fibre, giving the image size. This is the homogeneous linear-congruence count [1 p. 1]. ◻
:::

  $P(x)$        Condition on a state                 Number satisfying it
  ------------- ------------------------------------ ----------------------
  $x^n$         Has reached zero after $n$ steps     $\gcd(q,\beta^n)$
  $x^n-1$       Returns after $n$ steps              $\gcd(q,\beta^n-1)$
  $x^n+1$       Reaches its additive mirror          $\gcd(q,\beta^n+1)$
  General $P$   Satisfies the specified comparison   $\gcd(q,P(\beta))$

  : Different dynamical questions have the same scalar test.

A return count includes periods dividing $n$, not only exact period $n$. All counts include zero, and mirror counts can include self-mirror fixed states. For example, $$x^2-x-1=(x-10)(x+9)+89.$$ The recurrence $T^2=T+I$ therefore holds on every state modulo $89$. Higher-degree low-coefficient descriptions can be useful, even though the degree-one identity $T-\beta I=0$ is always available.

## Exact onset along a trajectory {#sec:onset}

A comparison can fail initially and become permanently true without changing the update. The disappearing prime factors determine exactly when this happens.

::: {#thm:onset .theorem}
**Theorem 3** (First-valid-step criterion). *For an initial state $r$, set $$M=\frac{q}{\gcd(q,P(\beta)r)}.$$ Then $P(T)(T^n r)=0$ if and only if $M\mid\beta^n$. Such an $n$ exists precisely when every prime dividing $M$ divides $\beta$. When it exists, the first one is $$
n_* =\max_{p\mid M}\left\lceil \frac{v_p(M)}{v_p(\beta)}\right\rceil.$$ The empty maximum is zero. Once the comparison holds, it holds at every later step.*
:::

::: proof
*Proof.* By (7), the condition is $q\mid P(\beta)\beta^nr$. Cancelling the gcd reduces it to $M\mid\beta^n$. For each prime $p\mid M$, this requires $nv_p(\beta)\ge v_p(M)$. The requirements are impossible if one denominator prime is absent from $\beta$; otherwise their least simultaneous solution is (10). Multiplication by $\beta$ preserves the divisibility once established. ◻
:::

<figure id="fig:onset">

<figcaption>The same update enters a subset on which an additional identity is exact. The arrows are arithmetic transitions; their lengths have no metric meaning.</figcaption>
</figure>

For $\beta=10$, $q=178$ and $P(x)=x^2-x-1$, the residual is $89$. At $r_0=1$, $$100-10-1=89\not\equiv0\pmod{178}.$$ After one step every state is even, and $178\mid89r_n$ for $n\ge1$. Thus $r_{n+2}\equiv r_{n+1}+r_n\pmod{178}$ from index 1 onward. Formula (10) predicts this from $M=2$, before computing the sequence.

By contrast, $q=267=3\cdot89$ gives $M=3$ from the same initial state. Multiplication by ten never removes that factor, so the comparison never becomes valid on that orbit. These two cases separate a transiently acquired relation from a relation absent throughout the trajectory.

# Cycles, transients and synchronized mirrors {#sec:cycles}

Multiplicative orders give the periods of unit states [3 §§2--4]. The full space also contains nonunit states and, when $\gcd(\beta,q)>1$, genuine merging.

Write $q=q_{\rm tr}q_{\rm cyc}$ using complete prime-power factors: primes dividing $\beta$ belong to $q_{\rm tr}$; the other primes belong to $q_{\rm cyc}$. The Chinese remainder theorem separates the corresponding components [4 §§2--4]. The first component eventually becomes zero, while multiplication permutes the second. The maximum entry time over all states and the eventual image size are $$
h=\max_{p\mid\gcd(q,\beta)}\left\lceil \frac{v_p(q)}{v_p(\beta)}\right\rceil,
\qquad |X_{\rm eventual}|=q_{\rm cyc}.$$ This follows by applying the divisibility test to each prime power; the empty maximum is zero. More generally, $$T^n(r)=T^n(s)\iff q\mid\beta^n(r-s),\qquad
|\mathop{\mathrm{im}}T^n|=\frac{q}{\gcd(q,\beta^n)}.$$

If $\gcd(\beta,q)=1$, the states with $q/\gcd(r,q)=m$ form a shell of $\varphi(m)$ elements. Writing $r=(q/m)u$ reduces its return test to $\beta^n\equiv1\pmod m$. Hence the shell contains $\varphi(m)/\mathop{\mathrm{ord}}_m(\beta)$ cycles, each of length $\mathop{\mathrm{ord}}_m(\beta)$; use period 1 for $m=1$.

::: {#thm:mirror .theorem}
**Theorem 4** (Synchronization of component mirrors). *Assume $\gcd(\beta,q)=1$ and $q>2$. Factor $q$ into coprime prime powers $m_i$, ignoring a factor $m_i=2$. Suppose every remaining component reaches $-1$, and put $L_i=\mathop{\mathrm{ord}}_{m_i}(\beta)$. A global mirror is reachable if and only if $$
v_2(L_1)=\cdots=v_2(L_s)\ge1.$$ If so, it is reached at $L/2$, where $L=\mathop{\mathrm{lcm}}_i L_i$.*
:::

::: proof
*Proof.* The mirror times in component $i$ are $n\equiv L_i/2\pmod{L_i}$, since $-1$ has order two there. Such times have $v_2(n)=v_2(L_i)-1$, proving necessity. If all valuations agree, $L/L_i$ is odd for every $i$. Therefore $L/2$ is an odd multiple of each local half-period. CRT joins the local $-1$ values into the global mirror. ◻
:::

Local reachability is essential. At odd prime powers it follows from even order, because the only solutions of $x^2=1$ are $\pm1$. For larger powers of two, test the half-power itself: base 3 modulo 8 has order 2 but does not reach 7. The endpoint $q=2$ is self-mirror already.

At base 2 modulo $15=3\cdot5$, local periods 2 and 4 disagree in their powers of two. At base 5 modulo $21=3\cdot7$, periods 2 and 6 agree, giving a mirror after three steps. Nonunit states use their reduced shell modulus.

# Transformations between arithmetic descriptions {#sec:maps}

Different transformations preserve different parts of a fraction's description. Their preservation requirements can be calculated, rather than inferred from similar digit strings.

## A common fraction space

The normalized state $x=r/q\pmod1$ obeys $$
x'=\beta x-\left\lfloor \beta x\right\rfloor,\qquad d=\left\lfloor \beta x\right\rfloor.$$ All rational states lie in $\mathbb Q/\mathbb Z$. Replacing $(r,q)$ by $(tr,tq)$ preserves $x$, its digit stream and the scaled remainder path. By contrast, reducing $r$ modulo a divisor $d\mid q$ commutes with the update but generally changes the fraction. In normalized coordinates that divisor projection is $x\mapsto(q/d)x\pmod1$.

An additive map $F:\mathbb Z/q\mathbb Z\to\mathbb Z/d\mathbb Z$ is determined by $u=F(1)$ and has the form $F(r)=ur\pmod d$. It is well-defined exactly when $d\mid qu$. There are $\gcd(q,d)$ choices, and each commutes with every common integer multiplier. The count is another instance of the linear-congruence calculation [1].

## Arithmetic and graph symmetries

For an affine map $F(r)=ur+v\pmod q$, direct subtraction gives $$FT=TF\iff(\beta-1)v\equiv0\pmod q.$$ It is a permutation if and only if $\gcd(u,q)=1$, so there are $$
\varphi(q)\gcd(q,\beta-1)$$ commuting affine permutations. At base ten modulo 99 this is $60\cdot9=540$.

For an invertible $T$ with $m_L$ cycles of length $L$, the full graph centralizer instead has size $\prod_L L^{m_L}m_L!$. A commuting permutation may rotate each cycle and permute equal-length cycles, and its image of one point fixes the rest of that cycle. This proves the formula. For $q=99$, the inventory is nine fixed states and 45 two-cycles, giving $9!\,2^{45}45!$. The larger count preserves the dynamics but need not preserve affine arithmetic.

## The fraction pair retains orientation

For $v=(p,q)^{\mathsf T}$ and an integer matrix $A$ with $\det A=\pm1$, the integer inverse proves $\gcd(Av)=\gcd(v)$. Also $$\det(Au,Av)=\det(A)\det(u,v).$$ Thus primitive pairs and the adjacent-fraction condition $|ps-qr|=1$ survive. Continued-fraction matrices $M(a)=\left(\begin{smallmatrix}a&1\\1&0\end{smallmatrix}\right)$ give one such family [11]; their products force alternating determinant $(-1)^{n+1}$. These are pair transformations, not generally scalar endomorphisms of one fixed $X_q$. A transformed fraction is evaluated only where its new denominator is nonzero.

# Exact recovery from one or several readings {#sec:recovery}

The quotient can be an incomplete reading even when the retained evolution is deterministic. We first quantify instantaneous recovery, then examine whole future histories.

::: {#thm:recovery .theorem}
**Theorem 5** (Word resolution and joint recovery). *The word map $W_k(r)=\left\lfloor \beta^k r/q\right\rfloor$ is injective on all of $X_q$ if and only if $\beta^k\ge q$. In that regime, an attained word $w$ recovers its state by $$
r=\left\lceil qw/\beta^k\right\rceil.$$ For any width, the word and successor together recover $r$ by $$
r=\frac{qW_k(r)+T^k(r)}{\beta^k}.$$ For simultaneous readings $F(r)=(a_1r,\ldots,a_mr)\bmod q$, let $g=\gcd(q,a_1,\ldots,a_m)$. Then each attained output has $g$ preimages, and $F$ is injective exactly when $g=1$.*
:::

::: proof
*Proof.* If $\beta^k<q$, there are fewer words than states. If $\beta^k\ge q$, adjacent pre-floor values differ by at least one, so their floors differ. For an attained $w$, the inequality $w\le\beta^kr/q<w+1$ and interval width $q/\beta^k\le1$ prove (15). Equation (16) is division itself.

For the joint map, Bézout's identity combines $q,a_1,\ldots,a_m$ to $g$ [1 p. 1]. Thus all $q\mid a_ir$ are equivalent to $q\mid gr$. Its kernel consists of the $g$ multiples of $q/g$. Additivity makes every nonempty fibre a kernel coset. ◻
:::

The number of full-space remainders printing a particular word $w$ is $$
C_k(w)=\left\lceil \frac{(w+1)q}{\beta^k}\right\rceil-\left\lceil \frac{wq}{\beta^k}\right\rceil.$$ This counts the integers in the defining half-open interval, so any two counts differ by at most one. Orbit-restricted counts require intersecting that interval with the actual orbit.

::: keyresult
**Joint views are not successive moves.** Modulo 12, the readings $A(r)=3r$ and $B(r)=4r$ have only four and three values individually. Together they recover every state: $$r=B(r)-A(r)\pmod{12}.$$ Composing the same multipliers instead gives $12r=0\pmod{12}$. The distinction lies in which state each reading acts on.
:::

For decimal modulus 843, states 179 and 185 both print $21$, but their next two-digit blocks are $23$ and $94$. At three digits the present readings become $212$ and $219$. This supplies a concrete witness of hidden, future-relevant state information.

# Future equivalence and compatible histories {#sec:futures}

An encoding is sufficient for a task only when it preserves the task's admitted future comparisons. This is the state-equivalence principle underlying finite automata [5 p. 543, Lemma 2]. We give the deterministic state/readout formulation directly.

::: {#thm:future .theorem}
**Theorem 6** (Coarsest future-sufficient state). *Let $U_a:X\to X$ be total deterministic updates and $O_j$ specified readouts. For a finite word $w$ of update labels, let $U_w$ denote their ordered composition, including $U_{\varnothing}=I$. Define $$
x\sim y\iff O_j(U_wx)=O_j(U_wy)\quad\text{for every }j,w.$$ Then $X/{\sim}$ has well-defined updates $[x]\mapsto[U_ax]$ and readouts $[x]\mapsto O_j(x)$. It is the coarsest partition preserving all the specified future readouts.*
:::

::: proof
*Proof.* Equality of all the listed outputs is an equivalence relation. The empty word preserves present readouts. Prefixing any future word by $a$ proves $x\sim y\Rightarrow U_ax\sim U_ay$, so updates descend. If another exact task encoding identifies $x,y$, all its future outputs agree, and hence (18) holds. It can therefore merge no pair outside $\sim$. ◻
:::

For finite $X$, begin with equal present-readout classes and split whenever successors fall into different classes. Each strict round increases the class count; from $C$ initial classes there are at most $|X|-C$ strict rounds. At the stable partition, induction preserves every word, proving it equals $\sim$. This is the standard refinement idea [6], instantiated here with explicit outputs.

## A finite proposed history must lift

Let $S\subseteq X_q$ satisfy $T^k(S)\subseteq S$. For requested blocks $w_0,\ldots,w_n$, define $$\begin{aligned}
S_0&=\{r\in S:W_k(r)=w_0\},\notag\\
S_{j+1}&=\{T^k(r):r\in S_j,\ W_k(T^k(r))=w_{j+1}\}.
\end{aligned}$$ The word history is realizable exactly when $S_n\ne\varnothing$. Induction shows that each surviving state has a full compatible predecessor chain. The test prevents a projected path from changing hidden states at a shared symbol.

For a fixed encoding $\mathcal E$, an exact update $u$ on its image exists precisely when $$\mathcal Ex=\mathcal Ey\ \Rightarrow\ \mathcal EUx=\mathcal EUy.$$ Then $u(\mathcal Ex)=\mathcal EUx$ is well-defined. The same fibre criterion applies to readouts. If these identities hold for each generator, repeated substitution proves them for every finite composition. Partial updates additionally require preservation of admissibility.

## An exact boundary between local words and whole paths {#sec:language}

A digit-transition graph can contain every local edge while allowing strings that no underlying orbit generates. This distinction belongs to finite-block languages and their graph presentations [9]; the present engine gives a completely explicit arithmetic example.

In base ten modulo 1553, the orbit of 1 visits all 1,552 nonzero states. This orbit property is verified by exact iteration in the accompanying source. Consequently its number of distinct width-$k$ words is $$
N_k=\min(10^k,1552).$$ For $10^k<1553$, each word interval contains a positive remainder, including the first and last intervals. When $10^k\ge1553$, 5 distinguishes every state. These two facts prove (20) from the full-orbit property.

<figure id="fig:language">

<figcaption>Exact word counts from the complete nonzero orbit. The vertical axis is logarithmic. All triples occur; beyond width three the language saturates at the number of retained states.</figcaption>
</figure>

The triple $000$ occurs. The four-digit word $0000$ cannot: it would need an integer $r$ with $0<r<1553/10000$. The smallest actual four-digit word is $0006$. Yet a one-digit graph contains $0\to0$ and therefore admits repeated traversal spelling $0000$. Its edges exist individually, but that assembled path has no compatible state history.

::: {#cor:graph .corollary}
**Corollary 7** (Determinism of the projected block graph). *On a finite invariant set $S$ as above, the graph $W_k(r)\to W_k(T^k r)$ is deterministic if and only if $W_k$ is injective on $S$.*
:::

::: proof
*Proof.* Injectivity fixes the source state and successor word. Conversely, if equal current words always have equal successor words, iteration makes all their concatenated future blocks equal. Choose $m$ with $\beta^{mk}\ge q$. Concatenation and 5 then force the initial states to agree. ◻
:::

In any finite invariant $S$, $N_k\le|S|$, so $\limsup_{k\to\infty}k^{-1}\log N_k=0$. Positive asymptotic growth of an over-permissive graph is not the word growth of this finite carrier.

# From a modular recurrence to printed digits {#sec:carries}

A congruence suppresses complete multiples of $q$; a sequence of ordinary integer representatives must retain them. This is the precise interface between the remainder recurrence and its emitted digits.

Let $$P(x)=x^d-\sum_{j=0}^{d-1}c_jx^j$$ and suppose $P(T)$ vanishes along the trajectory segment under consideration. Define its signed wrap-carry $$
C_n=\frac{\sum_{j=0}^{d-1}c_jr_{n+j}-r_{n+d}}q\in\mathbb Z.$$

::: {#thm:carry .theorem}
**Theorem 8** (Carry-to-digit transfer). *Where the carries at $n$ and $n+1$ are integral, $$\begin{aligned}
r_{n+d}&=\sum_{j=0}^{d-1}c_jr_{n+j}-qC_n,\\
d_{n+d}-\sum_{j=0}^{d-1}c_jd_{n+j}&=C_{n+1}-\beta C_n.
\end{aligned}$$*
:::

::: proof
*Proof.* The first equation is (21). Multiply the left-hand side of (23) by $q$ and substitute $qd_n=\beta r_n-r_{n+1}$ at each index. The result is $\beta(-qC_n)-(-qC_{n+1})$; division by $q$ gives the claim. ◻
:::

For the forward sequence shift $E$, the same calculation is $P(E)r=-qC$ and $qd=(\beta-E)r$, hence $P(E)d=(E-\beta)C$. This uses the ordinary integer sequence, not only its residue class. Linear recurrences and their generating functions have a standard theory [12; 10]; the carry equation specifies exactly how the two descriptions meet here.

## The modulo-89 example

The states and digits from $r_0=1$ begin $$\begin{array}{r*{11}{l}}
r_n:&1&10&11&21&32&53&85&49&45&5&\cdots\\
d_n:&0&1&1&2&3&5&9&5&5&0&\cdots.
\end{array}$$ Because $10^2-10-1=89$, the state recurrence is $r_{n+2}\equiv r_{n+1}+r_n\pmod{89}$. Its visible departures from ordinary two-term addition are not unexplained:

   $n$   $(d_n,d_{n+1},d_{n+2})$   $C_n$   $C_{n+1}$   Both sides of (23)
  ----- ------------------------- ------- ----------- -----------------------------------------------------------------------------------------------------
    4           $(3,5,9)$            0         1                                                       $1$
    5           $(5,9,5)$            1         1                                                      $-9$

  : Two exact carry corrections in the printed series.

The carry sequence is itself computed from the retained states. It is not adjusted after observing the desired digit. The accompanying table retains every input, state, digit, carry and residual used in this example.

# Full-cycle signals and spectral recovery {#sec:spectral}

Fix a pure remainder cycle $r_n$ of length $L$. A sliding word is read at *every* original index, with indices interpreted modulo $L$. The DFT convention is $$\widehat r_j=\sum_{n=0}^{L-1}r_ne^{-2\pi ijn/L}.$$ A forward circular shift multiplies a DFT coefficient by a positive phase exponent [7 pp. 9.1--9.3].

::: {#thm:spectral .theorem}
**Theorem 9** (Invertible sliding-word transfer). *For every $k\ge1$ and harmonic $j$, $$
\widehat W_{k,j}=\frac{\beta^k-e^{2\pi ijk/L}}q\widehat r_j.$$ Consequently $\widehat W_{k,j}=0$ if and only if $\widehat r_j=0$. The linear map between the complete periodic signals has singular values in $$\left[\frac{\beta^k-1}{q},\frac{\beta^k+1}{q}\right],$$ and its Euclidean condition number is at most $(\beta^k+1)/(\beta^k-1)$.*
:::

::: proof
*Proof.* Iterated division gives $qW_k(r_n)=\beta^kr_n-r_{n+k}$. Fourier transformation proves (24). The prefactor never vanishes because $\beta^k>1$, whereas the phase has magnitude one. The normalized DFT is unitary, so the multiplier magnitudes are the singular values. The triangle and reverse-triangle inequalities give the bounds. ◻
:::

<figure id="fig:spectral">

<figcaption>Binary <span class="math inline">1/65</span>: twelve states, with a mirror six steps apart. Each centered signal is independently normalized. All even harmonic indices vanish; an exact polynomial-gcd check confirms the zero factor <span class="math inline"><em>x</em><sup>6</sup> − 1</span>.</figcaption>
</figure>

When $r_{n+L/2}=q-r_n$, centered states and digits have the relation $x_{n+L/2}=-x_n$. Pairing terms in the DFT forces the factor $1-(-1)^j$, eliminating even harmonics. The theorem transports every zero, not only these symmetry-forced ones.

A complete signal contains more data than one instantaneous symbol. For a one-digit cycle its explicit inverse is $$r_n=\frac{q}{\beta^L-1}\sum_{j=0}^{L-1}\beta^{L-1-j}d_{n+j}.$$ Keeping only every $k$th sample is decimation, a different operation; it changes the sampled cycle and may alias frequencies.

# Series, finite languages and continuing words {#sec:series}

Every rational input has finitely many possible remainders, so its trajectory has a transient followed by a cycle. Let the transient digits be $a_1,\ldots,a_t$ and the repeating digits $e_1,\ldots,e_L$. Their formal generating function is $$
G(z)=\sum_{j=1}^{t}a_jz^j+z^t\frac{\sum_{j=1}^{L}e_jz^j}{1-z^L}.$$ Each copy of the cycle is shifted by $L$ positions, so summing the geometric series proves (25). This is the standard generating-function operation [10]. Substituting $z=1/\beta$ gives the fraction. A purely periodic padded word $W$ of width $k$ has value $$
0.\overline{W}_{\beta}=\frac{W}{\beta^k-1}.$$ For canonical fractional remainder streams, $0\le W<\beta^k-1$. The all-maximal word is instead the alternative expansion of 1.

## A complete local language in one rational cycle

Construct a directed graph on all $(m-1)$-digit words. Each $m$-digit word is an edge from its prefix to its suffix. Every vertex has $\beta$ incoming and $\beta$ outgoing edges, and appending the symbols of a target vertex gives a directed route to it. Following unused edges and splicing closed walks therefore gives an Euler circuit. Reading its labels yields a de Bruijn cycle containing every $m$-digit word exactly once. This is the classical graph construction [8; 9].

<figure id="fig:debruijn">

<figcaption>The binary order-three cycle displayed by de Bruijn <span class="citation" data-cites="debruijn"></span>, expressed here as the rational remainder stream <span class="math inline">23/255</span>. The cyclic windows are calculated from the word.</figcaption>
</figure>

A de Bruijn cycle has length $\beta^m$ and no shorter period, since that would repeat a window. Encoding its padded integer $W$ by $W/(\beta^{\beta^m}-1)$ realizes it in the Number Ocean. For binary order four, $2479/65535$ prints $0000100110101111$ and all sixteen four-bit windows.

## What continuing prefixes determine

A width-$k$ prefix $w$ specifies $[w/\beta^k,(w+1)/\beta^k)$. The closures along a consistent infinite digit path are nested with widths tending to zero, hence select one value in the real completion. Endpoints admit dual expansions, resolved by the greedy convention. Eventually periodic paths are exactly the rational ones: finite remainders prove one direction, and (25) proves the other. Subject to the stated endpoint convention, finite cyclic words have rational representations; one fixed finite machine still follows its retained trajectory.

# A quadratic carrier behind scalar readings {#sec:quadratic}

A scalar remainder may express a higher-order recurrence without acquiring extra independent coordinates. To retain an actual two-slot state, use a rank-two arithmetic object instead. The construction is the familiar quotient-ring representation of a recurrence [2; 12], made explicit with its recovery maps.

For $\kappa\in\mathbb Z$, define $$\mathcal A_\kappa=\mathbb Z[t]/(t^2-\kappa t-1).$$ Division by the monic quadratic gives a unique form $a+ft$. Its multiplication is $$
(a+ft)(c+gt)=(ac+fg)+(ag+fc+\kappa fg)t.$$ Uniqueness follows because a nonzero multiple of a monic quadratic cannot have degree less than two.

::: {#thm:quadratic .proposition}
**Proposition 10** (Continuation by multiplication). *Multiplication by $t$ on coefficient pairs is the invertible map $$
U_\kappa(a,f)=(f,a+\kappa f),\qquad
U_\kappa^{-1}(a,f)=(f-\kappa a,a).$$ If $A_0=0$, $A_1=1$ and $A_{n+1}=\kappa A_n+A_{n-1}$, then $$
U_\kappa^n=A_nU_\kappa+A_{n-1}I\qquad(n\ge1).$$ The oriented successor determinant is $$
Q_\kappa(a,f)=\det((a,f),U_\kappa(a,f))=a^2+\kappa af-f^2,$$ and $Q_\kappa(U_\kappa x)=-Q_\kappa(x)$.*
:::

::: proof
*Proof.* Equation (27) gives the update. The identity $t(t-\kappa)=1$ gives its inverse. Induction using $t^2=\kappa t+1$ proves (29). Finally, $\det U_\kappa=-1$, so applying it to both columns of the successor determinant reverses its sign. ◻
:::

At $\kappa=1$, (29) contains the Fibonacci coefficients. For other values it gives the corresponding recurrence family. What is compressed is the repeated operation; the pair itself remains two-dimensional.

## Evaluation into a remainder machine

Evaluation $t\mapsto\beta\pmod q$ is a well-defined ring map precisely when $$
\beta^2-\kappa\beta-1\equiv0\pmod q.$$ Its reading $\Pi_\beta(a,f)=a+\beta f\pmod q$ satisfies $\Pi_\beta U_\kappa=T_\beta\Pi_\beta$, since the discrepancy is $(1+\kappa\beta-\beta^2)f$. Modulo $q$, each scalar reading has $q$ preimages among the $q^2$ pairs. The next page supplies full recovery rather than identifying this projection with its carrier.

## Complementary roots and a lossless retained coordinate {#sec:dual}

Assume (31), and put $\gamma=\kappa-\beta\pmod q$. Then $\gamma$ is a second root and $\beta\gamma=-1$. Both roots are units, even for a composite modulus.

::: {#thm:dual .theorem}
**Theorem 11** (Dual recovery and triangular repair). *Read the pair by $$r=a+\beta f,\qquad s=a+\gamma f\pmod q.$$ Then $r'=\beta r$ and $s'=\gamma s$. Set $\Delta=\gamma-\beta$ and $g=\gcd(q,\Delta)$. Every attained joint reading has exactly $g$ preimages. Full recovery holds exactly when $g=1$, in which case $$
f=\Delta^{-1}(s-r),\qquad a=r-\beta f\pmod q.$$ At every admissible modulus, including $g>1$, the retained coordinates $(r,f)$ instead provide the invertible representation $$
\begin{pmatrix}r'\\f'\end{pmatrix}=
\begin{pmatrix}\beta&0\\1&\gamma\end{pmatrix}
\begin{pmatrix}r\\f\end{pmatrix},\qquad a=r-\beta f\pmod q.$$*
:::

::: proof
*Proof.* Substitute (28) into each reading. A pair is in the joint kernel exactly when $a=-\beta f$ and $\Delta f=0$, giving $g$ choices by the congruence count. Subtraction yields (32) when $\Delta$ is a unit. Retaining $f$ makes the inverse require no division; substitution gives (33), whose determinant is $\beta\gamma=-1$. ◻
:::

Also $rs=Q_\kappa(a,f)$ and $r's'=-rs$, so the signed comparison is recovered in the two readings. Since $\Delta^2\equiv\kappa^2+4\pmod q$, their injectivity is equivalently $\gcd(q,\kappa^2+4)=1$, under the assumed root-existence condition.

<figure id="fig:dual">

<figcaption>A full two-slot carrier recovered by two scalar readings. When the inverse condition fails, <span class="math inline">(<em>r</em>, <em>f</em>)</span> and the triangular rule retain the missing distinction.</figcaption>
</figure>

For $(\kappa,\beta,q)=(1,10,89)$, $\gamma=80$ and $\Delta^{-1}=14$, recovering all $89^2=7,921$ pairs. Modulo 5, the root $\beta=3$ repeats: $\gamma=3$, so $r=s$ gives only five joint outputs. The retained rule $r'=3r$, $f'=r+3f$ still recovers all 25 pairs.

# Verification, provenance and the connection to Continuance {#sec:verification}

The proofs establish the stated families. The computations check implementation, examples and endpoints with separately recorded scopes. For this manuscript, all three inherited suites were rerun: 24 law-book methods, 15 integrated-audit methods and 16 carrier/integration methods. Nine additional publication-specific methods passed in normal and optimized Python execution. Repeating a run is not counted as another method.

  Check                                                Executed scope
  -------------------------------------------------- ----------------
  Distinct test methods across four suites             64, all passed
  Saved regime entries independently rechecked                  3,588
  Saved polynomial--modulus entries regenerated                 1,423
  New simultaneous-root systems / source pairs           152 / 95,192
  Additional complete dual recovery modulo 89             7,921 pairs
  New periodic fraction / generating-series checks              3,822
  Finite future-partition systems                               5,896
  New full-cycle Fourier comparisons                               24
  Exact spectral polynomial-gcd comparisons                         5

  : Fresh execution record for this paper. Complete ranges and acceptance criteria are in the verification supplement.

The fresh Fourier residual was below $8\times10^{-16}$ after normalization; its configured acceptance bound is $2\times10^{-12}$. The modulo-65 zero factors were also checked symbolically, without a floating-point zero threshold. All diagrams and plotted values in this paper are generated from stated equations or exact test data.

## Source lineage and mathematical attribution

The v0.4 source has two manuscript branches, with 22 and 27 listed entries [13]; v0.5 adds the integrated classifications and endpoint repairs [14]. The present paper consolidates their proof chain and the quadratic recovery bridge, rather than treating catalogue entries as independent axioms or claims of historical priority. The bibliography separates classical sources, author-hosted expositions and unpublished research inputs. Public sources were checked on 10 October 2026; the supplement maps citations to the results they support.

## How the companion framework uses the results

Continuance retains objects together with their states, admitted operations, reversals and readouts [15]. The present results supply exact tests for its encodings: an inverse for full recovery, stable fibres for future-task recovery, and compatible lifts for proposed histories. The quadratic carrier supplies a concrete two-slot interface. No knowledge of that framework is required for the arithmetic proofs here.

**Conclusion.** The quotient--remainder identity supports a connected classification of state laws, their onset, their visible outputs and their recoverable representations. Its constructive strength is not merely that a pattern can occur: one can state the transformation, prove which states support it, retain the carry or channel needed for recovery, and execute the same calculation in another faithful description.

**Assistance and review.** Astra assisted with drafting, checks and typesetting. This author-review manuscript has not undergone external peer review.


# References

**[1] Joseph Lee, in collaboration with Abhinav Kumar.** [Linear Congruences, Chinese Remainder Theorem, Algorithms](https://ocw.mit.edu/courses/18-781-theory-of-numbers-spring-2012/resources/mit18_781s12_lec5/). Lecture 5, pp. 1–3. Primary lecture notes.

**[2] James McKernan.** [Polynomial Rings](https://ocw.mit.edu/courses/18-703-modern-algebra-spring-2013/resources/mit18_703s13_pra_l_21/). Lecture 21, Lemmas 21.3–21.5, pp. 1–2. Primary lecture notes.

**[3] Keith Conrad.** [Orders of Units in Modular Arithmetic](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/ordersmodm.pdf). Sections 2–4. Author-hosted notes.

**[4] Keith Conrad.** [The Chinese Remainder Theorem](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/crt.pdf). Sections 2–4. Author-hosted notes.

**[5] Anil Nerode.** [Linear automaton transformations](https://doi.org/10.1090/S0002-9939-1958-0135681-9). Proceedings of the AMS 9(4), 541–544; Lemma 2 on p. 543. Original journal article.

**[6] Chris Terman.** [Finite State Machines](https://ocw.mit.edu/courses/6-004-computation-structures-spring-2017/pages/c6/c6s1/). MIT 6.004, Equivalent States, annotated slides. Primary teaching material.

**[7] Alan V. Oppenheim.** [The Discrete Fourier Transform](https://ocw.mit.edu/courses/res-6-008-digital-signal-processing-spring-2011/5497001e7093fa4f752c71b3fd4e7932_MITRES_6_008S11_lec09.pdf). Digital Signal Processing, Lecture 9, pp. 9.1–9.3. Primary lecture notes.

**[8] N. G. de Bruijn.** [A combinatorial problem](https://research.tue.nl/en/publications/a-combinatorial-problem/). 49(7), 758–764; order-three binary example p. 758. Original journal article.

**[9] Vaughn Climenhaga.** [De Bruijn graphs and entropy at finite scales](https://vaughnclimenhaga.wordpress.com/2015/03/31/de-bruijn-graphs-and-entropy-at-finite-scales/). 31 March 2015. Author mathematical exposition.

**[10] Joseph Lee, in collaboration with Abhinav Kumar.** [Generating Functions](https://ocw.mit.edu/courses/18-781-theory-of-numbers-spring-2012/resources/mit18_781s12_lec16/). Lecture 16, pp. 1–3. Primary lecture notes.

**[11] Joseph Lee, in collaboration with Abhinav Kumar.** [Continued Fractions I](https://ocw.mit.edu/courses/18-781-theory-of-numbers-spring-2012/resources/mit18_781s12_lec18/). Lecture 18. Primary lecture notes.

**[12] Joseph Lee, in collaboration with Abhinav Kumar.** [Linear Recurrences](https://ocw.mit.edu/courses/18-781-theory-of-numbers-spring-2012/resources/mit18_781s12_lec15/). Lecture 15, pp. 4–5. Primary lecture notes.

**[13] Joseph Shields.** Number Ocean: Laws of Integer Continuation. v0.4, 10 October 2026, 22- and 27-entry branches. Unpublished research source.

**[14] Joseph Shields.** Number Ocean: One Operator, Many Laws. Integrated structure v0.5, 10 October 2026, sections 1–9. Unpublished research source.

**[15] Joseph Shields.** Continuance: Retained Relational Dynamics. Illustrated Reader Edition 1.10, leaves F1–F26 and K1–K6. Unpublished research source.

