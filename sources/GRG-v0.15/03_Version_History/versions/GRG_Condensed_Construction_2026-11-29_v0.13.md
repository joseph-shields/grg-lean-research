# Generative Relational Geometry
## The governing construction

**Revised structural study draft · v0.13 · 29 November 2026**  
Originating research programme: Joseph Shields. Mathematical exposition and editorial synthesis: ChatGPT.

Companion: [Theorem and Source Atlas v0.13](GRG_Theorem_and_Source_Atlas_2026-11-29_v0.13.md). The eight theorem addresses T1–T8 are stable entry points into the atlas. The paper presents the governing construction; the atlas supplies its detailed derivations and expansion routes.

### Abstract

A description of a whole need not retain the relationships from which it was formed. The governing problem of Generative Relational Geometry is to determine what must remain distinguishable for a construction to continue. Beginning with direction, complementary reflection and the ordered square, we develop quadratic comparison and a criterion for sufficient relational description. Golden recurrence and two equivalent constructions of the E₈ carrier then provide geometric realizations of continuation and symmetry. Return with retained occurrence separates the current configuration from the path that produced it. Ordered comparison and constrained curved transmission extend this principle to geometric response. Parallax, directional recovery, deformation and areal holonomy connect these descriptions to observation and transport. Arithmetic retention exhibits an analogous separation of absorbed contribution, remainder and accumulated cost, including the square-root balance in the archived theta-lift explanation of the Riemann hypothesis. The companion atlas develops the proofs, conditions and corresponding realizations of these constructions.

## 1. The square: whole and difference

The purpose of mathematics, in the language of this programme, is to demonstrate an understanding of motion over bodies. A **body** is a retained relational configuration; **motion** is its transformation. Transmission propagates a relationship, memory retains a distinction through transformation, space is relational extension, and time is the directed order of continuation. A graph describes input–output relationships; iterating a transformation generates a history. The two descriptions need not retain the same information.

Begin with a directed unit displacement and its opposite. In an oriented Euclidean plane choose an equally scaled perpendicular displacement. For instance, take $u=(0,1)$ and $v=(1,0)$. Their opposites complete four axial directions. The transverse Euclidean rule supplies the second axis, and equal scale makes the two axial pairs symmetric.

A triangle establishes polygonal enclosure; a square is the smallest regular polygon with complete opposite pairing about its centre. A regular $n$-gon has an antipodal vertex for each vertex exactly when $n$ is even, and $n=4$ is the first admissible even value. A right-isosceles triangle with vertices $(0,0),(1,0),(1,1)$ reflects across $y=x$ into its complementary half; the two halves form the unit square. Marking a preferred direction of transmission distinguishes the update without changing the equality of the spatial axes. [Atlas N1–N2]

Start with a line divided into two positive, ordered lengths a and b. The endpoints define the whole; the division defines a relationship within it. To make a square, copy the whole length in an equal perpendicular direction in a Euclidean reference. Its side length is s=a+b. The signed difference of the two parts is d=a−b.

A square of side s can be divided into four rectangles of area ab and a central square of side |d|, by placing the four rectangles cyclically. This gives the first governing identity.

**T1 — Whole and retained distinction.**

$$\boxed{s^2=4ab+d^2},\qquad s=a+b,\quad d=a-b.\tag{T1}$$

For example, a=3 and b=1 give 16=12+4. Exchanging the parts leaves both the total area and the residual area unchanged, but changes d from 2 to −2. The residual *area* does not retain the direction of the difference. The signed difference does.

The original ordered division is recovered from

$$a=\frac{s+d}{2},\qquad b=\frac{s-d}{2}.$$

Thus the whole alone is insufficient to recover the division; the whole together with its signed difference is sufficient. This distinction between a preserved whole and its recoverable internal relationships will remain throughout the paper.

The composite direction $u+v$ has a midpoint $(u+v)/2$ and unit bisector $(u+v)/\sqrt2$. Both lie along the same $45^\circ$ ray. Select the two composites sharing forward direction $v$, namely $c_+=v+u$ and $c_-=v-u$. Their sum and difference give

$$\boxed{\frac{c_++c_-}{2}=v,\qquad \frac{c_+-c_-}{2}=u}.\tag{S1}$$

The shared longitudinal contribution and the opposing transverse contribution are both recoverable. The forward reading alone loses the latter if it was not already known. This is the directional form of the distinction established by T1, and leads to the question of what a body must retain. [Atlas N2–N3]

The same comparison extends from lengths to vectors. Let Q(v)=‖v‖² on a real normed vector space whose norm satisfies the parallelogram identity. The inner product is determined by comparing the combined and opposed directions:

$$g(u,v)=\frac{Q(u+v)-Q(u-v)}4.$$

From this comparison, reflection in the hyperplane perpendicular to a nonzero vector v is

$$s_v(u)=u-\frac{2g(u,v)}{Q(v)}v.$$

Reflection removes twice the component along v, reversing it while preserving the perpendicular component and squared length. Quadratic geometry therefore provides comparison, perpendicularity and reflection without requiring separate independent laws for each. [Atlas T1a–c; Pass 56]

## 2. What a description must retain

Suppose a configuration is called x. It may be possible to replace x with a smaller description without changing any reading that matters. The question is not whether that smaller description contains every detail, but whether a later admitted construction can distinguish what was removed.

Let C[x] denote an admitted finite mathematical construction containing x. Its required reading is O_C(C[x]). Include all permitted fixed parameters and tests of whether partial operations are defined.

**T2 — Sufficient relational description.**

$$\boxed{\mathcal R_x(C)=O_C(C[x])}.\tag{T2}$$

Two configurations are equivalent for the declared operations and readings precisely when their profiles agree in every admitted context. This equivalence is a congruence: substitution of one equivalent argument for another preserves every enclosing test. Conversely, any equivalence that preserves the operations and observations must preserve every such context. The profile classes consequently give the coarsest sufficient description for those laws.

For a sequence w of operations, write B_x(w)=O(T_wx), where T_w executes the sequence. If a is the next operation, then

$$B_{T_ax}(w)=B_x(aw),$$

where aw means a followed by w. The description itself advances through its future readings. Its present reading is obtained from the empty sequence. This expresses configuration, comparison and continuation in one operational representation.

If a reduced description contains m distinguishable required-reading classes, recovering the class requires at least ⌈log₂m⌉ binary digits in a fixed-length code; assigning a distinct label to each class attains this bound. If the classes cannot be distinguished by any admitted future reading, the extra distinction is unnecessary.

For a concrete application of S1, fix $v$ and allow $u$ to take $m$ distinct transverse values that the admitted readings distinguish. The forward sum stays fixed while the difference recovers the chosen value. The complete description therefore requires $\lceil\log_2 m\rceil$ additional fixed-length bits relative to the forward sum. No additional selection bits are required if $u$ is already fixed and known.

Language illustrates the same principle at the level of meaning: repeated use establishes shared relational conventions, and those conventions constrain subsequent interpretation. A system must retain the distinctions on which its admissible operations depend. The body is the configuration that persists under this accounting; the labels used to describe it do not substitute for its relationships. [Atlas N1, N3]

This is informational symmetry: descriptions can discard distinctions only when the declared continuation cannot require them. For each admitted mathematical or physical law, the criterion determines its sufficient description. [Atlas T2a–d, T5b]

**Observation and directional recoverability.** An observation relates a described body, a describing body, their intervening geometry and the operation used to read it. A single bearing to an object retains direction but not range. In a symmetric parallax construction two observation points a distance $b$ apart view a body on the perpendicular bisector at range $z>0$ from the baseline midpoint; their angular separation is $\theta=2\arctan(b/(2z))$. The second direction restores range through $z=b/(2\tan(\theta/2))$. The body has not lost a dimension; the readout determines which directions are recoverable.

For a differentiable reading $P(x)$, its Jacobian $DP$ describes the locally distinguishable variations. The original informational-shear construction is illustrated by $P_\varepsilon(x,y,z)=(x,y,\varepsilon z)$: a known $0<\varepsilon\leq1$ retains depth, with inverse sensitivity $1/\varepsilon$; at zero the depth direction is in the kernel. We call this **directional recoverability**. A small singular value measures weak local sensitivity; a zero singular value marks a missing linearized direction. The original term *unitrinsic direction* describes the limiting case of one independently readable direction. [Atlas R1–R2]

**Relational visibility and signal geometry.** The earlier background-of-space constructions ask what the intervening relationship makes readable. A featureless view supplies no spatial landmarks; a calibrated signal supplies a relationship between bodies. In a stationary Euclidean setting, one-way travel delay $\Delta t_{ij}$ with synchronized clocks gives distance $d_{ij}=c\Delta t_{ij}$. If $D^2=(d_{ij}^2)$ and $H=I-\mathbf 1\mathbf 1^T/n$, the centered Gram matrix is $G=-HD^2H/2$. Its positive semidefinite factorization recovers the centered configuration up to orthogonal transformation. This is the original Simplics construction: geometric relations are read before coordinates are assigned. [Atlas BG1–BG2]

## 3. Golden continuation

**Construction A — The gravity of words.** Language is itself a relational construction. In ordinary shared usage, the word *system* earns a distinction between a whole and what lies outside its boundary; the word *part* presupposes a whole to which it belongs, and the word *remainder* presupposes what has already been distinguished. Each word carries inherited relationships which constrain the next description. This is a practical instance of relational gravity: the retained meaning of the preceding description governs its continuation. In language this constraint operates through culturally inherited meaning and context. Before assigning numbers we have already earned a whole, a distinguished part and its complement.

To turn this linguistic construction into a mathematical one, choose an additive measure and normalize the whole to one. Write $A$ for the larger share and $B$ for its complementary remainder, with $A>B>0$. Ask the relationship to retain its proportional identity when the larger part takes the role of the whole and the remainder takes the role of the part. This additional condition is proportional closure: the whole-to-large proportion equals the large-to-small proportion. Thus

$$A+B=1,\qquad \frac1A=\frac AB.$$

Consequently A²=B, so A²+A=1. Let φ=(1+√5)/2. The positive solution is A=φ⁻¹ and B=φ⁻².

The half-step construction takes r=A/2 and u=1−r. Its difference is D=u−r=B=4r². Returning to T1 gives

$$1=4ur+D^2.$$

The whole has not changed. The two shares and their contrast now have a specific self-proportion. Language supplied the roles; proportional closure supplied the quantitative condition. Together these two operations construct the golden division. [Atlas N8]

**Construction B — Geometric continuation.** Let P and F be positive retained and forward quantities. The unit-copy rule transfers F into the retained position and adds P to F in the forward position:

$$U(P,F)=(F,P+F).$$

Geometrically, when $0<P\le F$, attach a square of side $F$ to the full longer edge of a rectangle of sides $P,F$. The resulting rectangle has sides $F,P+F$. The operation is reversible on its image: $U^{-1}(a,b)=(b-a,a)$. Beginning at $(1,1)$ generates the Fibonacci lengths. At the fixed proportion the body grows while its proportional identity remains unchanged. The occurrence count is a separate retained relationship. [Atlas N4]

For the ratio x=P/F, the new ratio is 1/(1+x). Its positive fixed ratio is A. The other algebraic fixed ratio is −φ. Thus the linguistic division with proportional closure and the geometric unit-copy extension reach the same positive ratio by different constructive routes. [Atlas N4, N8]

**T3 — Golden continuation and contrast.** Define the normalized contrast c=(x−φ⁻¹)/(x+φ). After n successive unit-copy updates,

$$\boxed{c_n=(-D)^n c_0},\qquad D=\varphi^{-2}.\tag{T3}$$

The sign alternates while the magnitude contracts. For a nonfixed initial ratio, the retained contrast measures the number of occurrences on the specified orbit: n=log(|c₀|/|cₙ|)/(2 log φ). At the fixed ratio itself, the ratio alone cannot distinguish occurrences.

Unit copying and addition select the golden proportion. The addition weight determines the invariant ratio; the normalized contrast records continuation along the selected orbit. [Atlas T3a–c; T1c golden share]

## 4. Completing the geometric carrier

The next construction uses the square's ordered comparison in an eight-dimensional Euclidean record space. We seek a finite carrier closed under specified reflections. Two descriptions of that carrier arise from the research: one through the original binary comparison, the other through diagonals and midpoint signs.

For the second description, let e₁,…,e₈ be eight mutually perpendicular unit directions. Two-site diagonals are the vectors ±e_i±e_j with i<j. There are 28 pairs of positions and four sign choices, giving 112 vectors. Every one has squared length 2.

Now take the balanced midpoint h=(e₁+⋯+e₈)/2. Its squared length is also 2. Exchanges and paired sign reversals produce the half-coordinate vectors with an even number of negative signs. There are 2⁷=128 such vectors. The even-sign rule is preserved because signs change in pairs.

The original binary comparison gives a second description. Over the two-element field, use the four-by-four matrix P=J₄−I₄, where J₄ has every entry equal to one. It compares each of four positions with the other three. The code with words (v,Pv), v∈F₂⁴, has one word of weight zero, fourteen of weight four and one of weight eight. The associated scaled Construction A lattice has sixteen axial shortest vectors and 224 weight-four shortest vectors.

**T4 — Equivalent E₈ completion.** The two shortest-vector descriptions give the same root geometry:

$$\boxed{112+128=240=16+224}.\tag{T4}$$

The agreement is geometric. The explicit isometry pairs the eight code coordinates, replacing each pair by its sum and difference divided by two, with the last difference negated. It maps the scaled code lattice to the usual integer-or-half-integer even-sum E₈ lattice, and therefore preserves inner products and reflections. Its inverse is supplied by the corresponding pair sums and differences. Eight specified reflection normals generate the entire 240-root orbit; the original matrices, inverse, orbit certificate and Gram calculation remain in the atlas.

In this construction the binary pairing, parity rule, dimension and metric specify the completion. The golden recurrence and E₈ reflection carrier perform different jobs: contraction of relative contrast and closure of finite geometric directions. Together they furnish proportional continuation and reflection closure. [Atlas T4a–d]

## 5. Return is not erasure

The completed E₈ carrier admits a simultaneous quarter-turn J on its four coordinate pairs. For a pair (a,b), J(a,b)=(−b,a). Four turns return every pair to its initial position: J⁴=I.

If the configuration alone is read, the completed turn sequence and the empty sequence are identical. If the number of occurrences must remain available, they are not identical descriptions.

**T5 — Retained occurrence.** Give each elementary turn positive unit grade, and add grades on concatenation. For a root α, four turns give

$$\boxed{(\alpha,0)\longmapsto(\alpha,4)}.\tag{T5}$$

The geometric endpoint returns; the occurrence grade does not. The second component records an additional defining relationship. This grade cannot be recovered from the endpoint alone.

The distinction becomes stronger if the order of turns matters. Take n≥1 independent choices of J or J⁻¹. There are 2ⁿ words, split equally between two possible endpoints on a nonzero root. Once the count and endpoint are given, exactly n−1 additional fixed-length bits are necessary and sufficient to recover the full word. If the word is not required by later readings, this extra information is unnecessary. This is the direct application of T2 to a history.

The same idea has a geometric illustration. A helix with radius R and pitch p travels, in one turn, a length L satisfying L²=p²+4π²R². For R>0 the route is longer than the axial displacement |p|. The projected end-to-end displacement does not encode the travelled route. The affine E₈ extension supplies a separate integral grade δ without changing the finite root projection; its detailed construction is in the atlas.

This establishes the informational asymmetry between a retained history and its projected continuation: a completed path can carry more defining relations than its projected endpoint or a forward possibility. In this precise sense the past is heavier **when those relations must remain recoverable**. Information capacity and geometric route length give explicit measures of retained history; the physical time construction specifies their relation to a temporal readout. [Atlas T5a–d]

A completed configuration can thus carry more defining information than a selected forward direction: the past establishes the retained body, the future specifies the orientation of continuation, and the present is their operative reconciliation. The specified readings determine the information comparison.

A physical illustration distinguishes time dilation, a geometrically closed causal path, and restoration of an entire physical history. Restoring the entire state cannot also preserve a new record within that state. Selective restoration of the surroundings while retaining the traveller's later records is a distinct operation. Radiation, energy, scale, duration and distributed records belong to the accounting. A self-consistent closed causal history accounts for the traveller’s arrival as part of that history. [Atlas N5]

## 6. Ordered transport and geometric response

A retained relationship also becomes visible when different operations fail to commute. Use two opposed copies of the quarter-turn generator J. Write K=diag(J,−J), let T(α)=exp(αK) rotate the two copies oppositely, and let S exchange them. Exchange reverses the generator: SKS⁻¹=−K.

**T6 — Ordered comparison and response.** The closed comparison gives

$$\boxed{ST(\alpha)S^{-1}T(\alpha)^{-1}=T(-2\alpha)}.\tag{T6}$$

The individual operations preserve their prescribed geometry, but their order leaves a measurable net rotation. At α=π/2 that net rotation is −I. The comparison has retained an effect that the individual operation counts would not express.

A smooth geometric realization is the metric ds²=dx²+e^{2kx}dy², with Gaussian curvature −k². Opposed parallel transports around a region of oriented area A realize the comparison at 2α=k²A, with the stated orientation convention. This exhibits how a measured loop response can encode geometric curvature.

A corresponding multi-probe construction uses linear responses R_i in common readout units. Put their pairwise differences into a single map D_R, and form M=D_R*D_R. Because ⟨v,Mv⟩=‖D_Rv‖², its kernel is exactly the set where all the probe responses agree. After imposing a closed linear geometric constraint and removing the common-null directions, the remaining quotient represents the active common response. This is the quadratic comparison of T1 and the sufficient-description principle of T2, acting together.

**Interior, boundary and curved transmission.** Return to a square of side $r$, with endpoints $(0,0)$ and $(r,r)$. A straight diagonal, a quarter-circle centred at $(0,r)$ and a two-edge boundary path have respective lengths

$$\boxed{\sqrt2\,r<\frac{\pi r}{2}<2r}.\tag{S2}$$

The difference between the boundary and diagonal is the sum of the arc–diagonal and boundary–arc differences. The circular segment between chord and arc has area $(\pi/4-1/2)r^2$, a distinct measure from these lengths. The quarter-circle is a precise constrained realization: if a smooth unit-speed path must turn its tangent by net angle $\theta>0$ and satisfy $|\kappa|\le1/r$, then

$$\theta\le\int_0^L |\kappa(s)|\,ds\le L/r,\qquad L\ge r\theta.\tag{S3}$$

The constant-curvature arc attains equality when endpoints and tangents are compatible. At equal speed it minimizes travel time within that class. The Fibonacci quarter-arcs repeat the angle $\pi/2$ at changing scales, with curvature $1/r$ and length $\pi r/2$. Smaller arcs concentrate angular change per unit distance. The transmission-selection problem is to derive the permitted curvature bound from retained distinctions; S3 then determines the minimum admissible length.

For an unrestricted unit direction $F=(1,0)$ and a reconciled direction $R=(\cos\theta,\sin\theta)$, their difference $\Gamma=R-F$ has magnitude $2|\sin(\theta/2)|$. Its infinitesimal tangent-difference analogue per unit arc length is the curvature vector. In the relational vocabulary of this work, **gravity is the accounting of retained configuration in continuation**: transmission proceeds, inherited geometry constrains it, and curvature represents the directional reconciliation under the specified constraints. The quantitative gravity construction develops this accounting through a metric, coupling and dynamical law. [Atlas N6–N7]

The physical research expands this construction into reciprocal sectors, tidal geometry, quantum readouts, gravity and cosmological transmission. These extensions retain the distinction between a measured relative response and the dynamical law or calibration that selects a physical metric. The atlas contains the explicit models, including the temporal shear and expanding-distance interpretations; each with its own readout and governing law. [Atlas T6a–c and physical modules]

**Deformation and areal curvature.** The square supplies a direct comparison of deformation and area. Under the shear $F_k(x,y)=(x+ky,y)$ its derivative has determinant one. Its Gram matrix changes, recording changed angles and lengths, while the original square and the sheared parallelogram have equal area. For a planar deformation $F$, the area factor is $|\det DF|$; for two tangent vectors $u,v$, the squared parallelogram area is $Q(u)Q(v)-\langle u,v\rangle^2$. These are two forms of quadratic comparison. Directional recovery uses the singular values of the derivative, whereas area records their product.

Curvature describes a different retained response: the change of orientation through a route. In the above metric the oriented rotation $\Delta\theta=-k^2 A$ gives $K_G=\Delta\theta/A=-k^2$ for a contractible positively oriented loop with unwrapped transport angle. More generally on an oriented surface bounding a contractible region the Levi-Civita rotation is the integral of Gaussian curvature over the enclosed region, modulo $2\pi$; shrinking the region recovers local curvature. The area scale and the transported direction are both required readings. This is **areal holonomy**, connecting the area, Jacobian and turn constructions without identifying a coordinate shear with curvature. [Atlas R3–R4]

**Causal shape and scale.** Light directions retain the null structure under $\widetilde g=e^{2\sigma}g$. Freely falling trajectories add connection information; independently calibrated scale-bearing measurements select a metric representative. If a positive reading $Q$ has known nonzero weight $w$ under this rescaling, then $Q_{\rm phys}=e^{-w\sigma}Q[g]$ gives $\sigma=w^{-1}\log(Q[g]/Q_{\rm phys})$. All readings of the same scale must recover the same value. In a surface with constant rescaling, area grows by $e^{2\sigma}$ and Gaussian curvature scales by $e^{-2\sigma}$, leaving the integrated turn unchanged. The same turn can therefore encode different scales. This is T2 expressed in areal holonomy. A common expansion and a local deviation can likewise be separated as $S=a e^b$, with $\dot S/S=\dot a/a+\dot b$ along the declared curve. The baseline supplies the reference for the local deviation. The earlier acoustic construction offers a physical example of propagation geometry, where a specified fluid flow changes signal travel and the recovered effective metric. [Atlas BG3–BG6]

**Relative motion and transmission.** Relative position, orientation and scale determine which relationships can be reconstructed. Traversal of a reference length $L$ at speed $v$ has rate $v/L$. For two comoving bodies with separation $D=a\chi$, the rate is $\dot D=HD$, where $H=\dot a/a$. Bound bodies have locally constrained relative motion, the original gravitational-intimacy construction. The time and tidal constructions retain the ordered history of the relative geometry: a separation matrix $X$ supplies a Gram history $G=X^TX$ and an antisymmetric record $W=X^T\dot X-\dot X^TX$. In the nonsingular Jacobi model with symmetric tidal operator these determine the separation-matrix derivative through $\dot X=XG^{-1}(\dot G+W)/2$. Thus changing observational geometry, geometric deformation and physical transport have distinct operational readings. [Atlas R5–R6]

**Spectral coupling and reciprocal exchange.** The original spectral-intimacy construction concerns interacting bodies whose overlapping illumination or mode content constrains how energy is redistributed. We retain the term *spectral intimacy* for this physical question and use **spectral coupling** for the specified overlap and transfer law. A normalized overlap can compare two spectral profiles; the specified interaction, mode state and phase determine the exchange. Reciprocal exchange has an exact boundary account: for antisymmetric currents $J_{ij}=-J_{ji}$, summing $\dot m_i=\sum_j J_{ji}+s_i$ over a region cancels internal transfers, leaving sources and boundary flux. This is the original Ping and slip accounting in standard notation. A specified spectral interaction law supplies the physical current; the cancellation identity determines its net contribution. [Atlas R7–R8]

## 7. Arithmetic continuation

The same question can be asked of integers: what is lost when a collection of arithmetic relationships is reduced to a single count? Prime-power valuations provide an exact means of separating the retained contributions.

Let N and b be positive integers, with b an amplification parameter. For a prime power pʰ≤N, the exponent ⌊b(N/pʰ−1)⌋ counts integers j satisfying b<j≤bN/pʰ. Let L(t) be the least common multiple of 1,…,t.

**T7 — Retained carry.** Counting by prime power or by reciprocal-grid position gives the same product:

$$\boxed{A_b(N)=\prod_{p^h\le N}p^{\lfloor b(N/p^h-1)\rfloor}=\prod_{j=b+1}^{bN}L(\lfloor bN/j\rfloor)}.\tag{T7}$$

Indeed, each appearance of pʰ contributes one factor p on either side. Taking logarithms and dividing by b recovers the smoothed prime-power sum S(N)=Σ_{pʰ≤N}(N/pʰ−1)log p, with nonnegative rounding error at most ψ(N)/b, where ψ(N)=Σ_{pʰ≤N}log p. Thus the reciprocal grid preserves the arithmetic contribution exactly before normalization, and the rounding loss is controlled afterwards.

This is the arithmetic version of retaining defining distinctions through a change of representation. Its larger Number Ocean, residue and Collatz constructions are indexed separately in the atlas. [Atlas T7a]

## 8. Capacity, repetition and the Riemann comparison

The November 27 research compares the preceding prime-power ramp with a theta-lift construction. A generated quantity a/pʰ is compared with a receiving capacity w. The main retained amount has the form (a/pʰ−w)₊, where y₊=max(0,y). At constant w>0, writing a=wx gives

$$\frac1w(a/p^h-w)_+=(x/p^h-1)_+.$$

The two expressions share the same arithmetic ramp. In the archived theta-lift exposition this ramp is the main term of the local divisibility lower bound, with specified losses. A repeated determinant direction contributes no second independent factor, since det(B,B)=0. Divisibility gains add when integral maps compose. These observations explain the local absorption and successive retention mechanism; the source supplies the remaining quantitative transfer and nonvanishing conditions.

The decisive normalized estimate in the archived explanation takes the form E≲x/m+xm/k+m+k/n², up to stated small exponent losses, where m is the number of lifts and k,n are auxiliary scales. Given admissible choices controlling the second and fourth terms, the central competing costs are x/m and m.

**T8 — Retained balance.** Apply the original square comparison to a=√(x/m) and b=√m:

$$\boxed{\frac{x}{m}+m-2\sqrt{x}=\frac{(m-\sqrt{x})^2}{m}\ge0}.\tag{T8}$$

The minimum occurs at m=√x. Under the source's admissibility conditions, the linear accumulation cost yields the half exponent; a quadratic cost would instead balance at order x^{2/3}. Given the archived global extraction and analytic interval criterion, a half-exponent estimate excludes zeros to the right of the critical line, and functional-equation symmetry excludes the left.

Generation, distribution, exhaustion, retention, repetition and balance form the explanatory sequence. The arithmetic ramp, the divisibility estimates and the optimized square balance each perform a distinct job in this reconstruction. The atlas identifies the source estimates, their hypotheses and the analytic extraction used in the comparison. [Atlas T8a–c; R]

## 9. The complete structural picture

```text
                     ORDERED SQUARE (T1)
               whole • comparison • difference
                              |
                  SUFFICIENT DESCRIPTION (T2)
                              |
       +----------------------+----------------------+
       |                      |                      |
   CONTINUATION           RETAINED PATH           ARITHMETIC
   Golden update T3       Occurrence T5           Carry T7
   E8 completion T4       Ordered response T6     Balance T8
       |                      |                      |
   Root geometry          Time and physical       Theta-lift
   and symmetry           metric realizations     explanation
       +----------------------+----------------------+
                              |
                  THEOREM AND SOURCE ATLAS
```

The figure organizes the governing constructions and their expansion routes. The square supplies the quadratic comparison. Sufficient description specifies when a distinction must survive. The chosen continuation, geometric completion, positive occurrence, transport and arithmetic transfer laws realize those principles in different settings.

The paper is the common study sequence. Direction, transmission, curvature and linguistic closure are indexed as N1–N8 in the atlas; the full November 29 supplement is preserved there. The atlas is its expansion: each theorem leads to the original definitions, detailed mathematical derivations, tests, source records and remaining interfaces. The detailed branches can now be studied or developed without changing the structure of the central paper. The eight theorem addresses provide stable points of entry for that development. R1–R8 recover the earlier observation, shear, areal-curvature, relative-motion, tidal, spectral and reciprocal-exchange constructions.

**Purpose of the construction.** This paper establishes a generative dictionary of bodies, relationships and transformations. Its purpose is to provide the mathematical language through which proofs can be formulated, followed and reconstructed. Beginning with direction and the ordered square, the construction develops a common account of identity, continuation, retained occurrence, geometric response and arithmetic resolution. The convergence of the recovered mathematical constructions, comparisons with established mathematics and physical models provides the basis for extending the programme. The eight theorems organize that work; the companion atlas preserves the evidence, detailed derivations and routes for their expansion. The present paper supplies the architecture from which the individual proofs and physical realizations can be developed.
