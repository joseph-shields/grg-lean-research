# Generative Relational Geometry — The governing construction

Final manuscript v1.1 · Final editorial refinement · 30 November 2026. Originating research programme: Joseph Shields. Mathematical exposition and editorial synthesis: ChatGPT.

Companion: [Theorem and Source Atlas v0.15](../01_Final_Manuscript/GRG_Theorem_and_Source_Atlas_2026-11-29_v0.15.md). The LaTeX file is the authoritative typesetting source.

**Abstract.** Generative Relational Geometry (GRG) develops a common constructive framework for arithmetic, geometry and physical description. Its governing principle is that a system is constituted by relationships, and that continuation must preserve those distinctions required to recover or further transform it. Beginning with an ordered square, the paper derives an invertible whole--difference representation and extends it to sufficient descriptions of arbitrary configurations. A reversible unit-copy update selects the golden proportion and yields an exact contrast law. Binary comparison and Euclidean reflection give equivalent realizations of the 240-root $E_8$ carrier. The distinction between an endpoint and its generating history leads to a sharp information bound; opposed transport gives an exact noncommutative comparison. Applications to observation, metric reconstruction, curvature and conserved exchange develop the physical interpretation. In arithmetic, a reciprocal-grid identity preserves prime-power contributions, while quadratic comparison gives the optimization underlying the archived theta-lift analysis. Eight theorem addresses organize these constructions and connect them to the companion source atlas and Lean formalization.

**Companion.** *Theorem and Source Atlas v0.15* [1]. The stable addresses T1--T8 and the associated construction addresses connect the exposition to the original derivations, certificates and source records.

# The square: whole and difference

#### Governing foundation.

A system is a whole constituted by related parts. Distinguishing a part within a whole also determines its remainder; neither role can be specified independently of the relationship. Continuation is the transformation of a configuration with the distinctions required by subsequent operations retained. GRG adopts this as a governing thesis for the universe considered as a system: arithmetic, geometry and physical description admit a common relational foundation. The mathematical construction proceeds from explicit operations and their invariants, rather than assigning physical meanings to an algebraic identity in advance.

Direction supplies the first geometric distinction. Opposition produces a paired direction; transverse comparison supplies a second axis; equal scale makes comparison between axes symmetric. The square is the smallest regular polygon in which every vertex has an opposite partner. It is the elementary geometric setting in which the construction begins.

A transformation separates what is preserved from what changes. A conserved whole can conceal changes in its parts, and a returned configuration can conceal the path that produced it. The central question is therefore which relationships must remain available to distinguish admissible continuations. The paper develops this question in succession for ordered divisions, operational descriptions, invariant proportions, root systems, histories and arithmetic contributions.

A body is represented by a configuration, motion by transformations of that configuration, and propagation by transmission between configurations. Spatial extension is expressed through geometric relationships; temporal order is expressed through the ordering of transformations. A graph records input--output relationships, whereas an executed sequence supplies a history. The distinction between these descriptions becomes explicit in T5.

The unifying content of the construction is the preservation and recovery of defining relationships across changes of representation. The following constructions develop this principle through arithmetic, geometry, operational description and retained history.

Begin with a directed unit displacement and its opposite. In an oriented Euclidean plane, take an equally scaled perpendicular displacement, for instance $u=(0,1)$ and $v=(1,0)$. Their opposites complete the four axial directions. Perpendicularity and equality of scale are the stated Euclidean conditions of this construction.

A regular polygon has an antipodal vertex for every vertex exactly when its number of vertices is even; among polygons with at least three vertices, the square is the first such enclosure. Equivalently, reflecting the right-isosceles triangle with vertices $(0,0),(1,0),(1,1)$ across $y=x$ completes the unit square. Selecting a direction of transmission distinguishes the update without altering the equality of the spatial axes. \[Atlas N1--N2\]

Divide a line into two positive ordered lengths $a,b$. Its endpoints determine the whole, while its division determines an internal relationship. Copy the whole in an equal perpendicular direction to form a square with side $s=a+b$; retain the signed difference $d=a-b$.

Place four rectangles of sides $a,b$ cyclically inside the square. Their combined area is $4ab$, leaving a central square of side $|d|$. Equating the two area descriptions gives T1; algebraically the same identity holds for arbitrary real $a,b$.

**Theorem T1 (Whole and retained distinction).**

$$\boxed{s^2=4ab+d^2},\qquad s=a+b,\quad d=a-b.\tag{T1}$$

For $a=3,b=1$, the area identity is $16=12+4$. Exchanging the parts preserves $s$ and $d^2$ but reverses the sign of $d$. Thus the unsigned area is invariant under exchange, whereas the signed difference distinguishes the ordered divisions.

The original ordered division is recovered from

$$a=\frac{s+d}{2},\qquad b=\frac{s-d}{2}.$$

The map $(a,b)\mapsto(s,d)$ is invertible, with the inverse given above. The whole alone cannot recover its division; neither can the whole and unsigned residual distinguish a nontrivial exchange. T1 separates an invariant from the retained information needed for reconstruction.

The composite direction $u+v$ has a midpoint $(u+v)/2$ and unit bisector $(u+v)/\sqrt2$. Both lie along the same $45^\circ$ ray. Select the two composites sharing forward direction $v$, namely $c_+=v+u$ and $c_-=v-u$. Their sum and difference give

$$\boxed{\frac{c_++c_-}{2}=v,\qquad \frac{c_+-c_-}{2}=u}.\tag{S1}$$

Both the common longitudinal component and the opposed transverse component are recovered from the pair of readings. Retaining only the common component loses the transverse distinction unless it is independently known. S1 is the vector realization of the same invertible sum--difference operation. \[Atlas N2--N3\]

The same comparison extends from lengths to vectors. Let $Q(v)=\lVert v\rVert^2$ on a real normed vector space whose norm satisfies the parallelogram identity. The inner product is determined by comparing the combined and opposed directions:

$$g(u,v)=\frac{Q(u+v)-Q(u-v)}4.$$

From this comparison, reflection in the hyperplane perpendicular to a nonzero vector $v$ is

$$s_v(u)=u-\frac{2g(u,v)}{Q(v)}v.$$

The coefficient of $v$ is twice the projection of $u$ onto $v$. Subtracting it reverses that component, fixes the perpendicular component and preserves squared length. Under the parallelogram hypothesis, polarization therefore supplies the inner product from which both perpendicularity and reflection are expressed. \[Atlas T1a--c; Pass 56\]

# What a description must retain

T1 gives a sufficient pair of coordinates for the ordered division. To extend this idea, let $x$ be a configuration, and specify which operations and observations are admitted. A description is sufficient if it retains the distinctions needed by those operations and observations; it may also retain additional information. A minimally sufficient description removes distinctions unnecessary to the admitted observations and operations.

An admitted context $C[x]$ is a finite construction containing the configuration in a specified argument position; $O_C$ is its required observation. The family includes the permitted fixed arguments, enclosing operations and tests of definedness for partial operations. The profile records the reading together with its definedness whenever relevant.

**Theorem T2 (Sufficient relational description).** Equality of observational profiles defines the coarsest equivalence that preserves the admitted observations and operations, including their definedness, under the stated closure of contexts. The profile is

$$\boxed{\mathcal R_x(C)=O_C(C[x])}.\tag{T2}$$

Define $x\sim y$ when their profiles agree in every admitted context. This relation is an equivalence. It is a congruence when the admitted contexts include the corresponding enclosing tests: applying an operation to equivalent arguments cannot create a distinguishable reading, since the resulting test is itself an admitted context. For operations of finite arity, substitute the arguments one at a time. Conversely, any equivalence preserving the operations, their definedness and observations preserves every admitted finite context by composition. Its classes must therefore refine the profile classes. The quotient by $\sim$ is the coarsest sufficient description for the specified laws.

For a sequence $w$ of operations, write $B_x(w)=O(T_w x)$, where $T_w$ executes the sequence. If $a$ is the next operation, then

$$B_{T_ax}(w)=B_x(aw),$$

where $aw$ means $a$ followed by $w$. The description itself advances through its future readings. Its present reading is obtained from the empty sequence. This expresses configuration, comparison and continuation in one operational representation.

If there are $m\geq1$ distinguishable profile classes, an injective fixed-length binary representation of length $k$ requires $2^k\geq m$. The minimum length is consequently $\lceil\log_2 m\rceil$, attained by assigning distinct binary labels. Distinctions within a profile class require no additional information for the admitted readings.

For a concrete application of S1, fix $v$ and allow $u$ to take $m$ distinct transverse values that the admitted readings distinguish. The forward sum stays fixed while the difference recovers the chosen value. The complete description therefore requires $\lceil\log_2 m\rceil$ additional fixed-length bits relative to the forward sum. No additional selection bits are required if $u$ is already fixed and known.

Language supplies a familiar instance: shared conventions determine which distinctions in an expression are relevant to its subsequent interpretation. The labels attached to a configuration are not substitutes for the relationships they must encode. \[Atlas N1, N3\]

Operational equivalence is thus relative to the declared continuation. Changing the admitted observations may refine or coarsen the sufficient quotient; within a fixed family, the criterion is exact. \[Atlas T2a--d, T5b\]

#### Parallax and observability.

The same criterion applies when a configuration is known through measurements. Observation is a relationship between the configuration, observer, intervening geometry and measurement operation. A single bearing resolves direction but not range. Two observation points separated by a baseline $b>0$ view a body on the perpendicular bisector at distance $z>0$ from the midpoint. The parallax angle and inverse relation are $$\theta=2\arctan\frac{b}{2z},\qquad z=\frac{b}{2\tan(\theta/2)}.$$ For a calibrated baseline, the second bearing resolves range without changing the observed configuration. The admissible observations have refined the sufficient description (T2).

For an observation map $P$, the set $P^{-1}(P(x))$ consists of the configurations consistent with a reading. Additional observations refine this set. Its derivative $DP$ determines first-order sensitivity to local variations. For example, the linear map $P_\varepsilon(x,y,z)=(x,y,\varepsilon z)$ has singular values $1,1,\varepsilon$ for $0\leq\varepsilon\leq1$. For $\varepsilon>0$ its inverse amplifies depth errors by $1/\varepsilon$; at $\varepsilon=0$ depth is unobservable. Thus rank and singular values distinguish loss of information from weak measurement sensitivity. \[Atlas R1--R2, BG1\]

#### Distance geometry from calibrated signals.

Calibrated pairwise distances extend this reconstruction to a network. In a stationary Euclidean frame with synchronized clocks and fixed signal speed $c$, one-way propagation gives $d_{ij}=c\Delta t_{ij}$; a round trip to a stationary reflector gives $d=c\Delta t_{\rm round}/2$. For $n$ measured points, let $D^{[2]}=(d_{ij}^2)$ be the squared-distance matrix and $H=I-\mathbf 1\mathbf 1^T/n$ the centering matrix. Then $$G=-\tfrac12 H D^{[2]} H.$$ For Euclidean distance data, $G$ is positive semidefinite and factors as $XX^T$; the rows of $X$ recover the centered configuration up to orthogonal transformation. The rank of $G$ is its affine embedding dimension. This realizes geometric relations as coordinates only after the distance measurements have been specified. \[Atlas BG1--BG2\]

# Golden continuation

#### Construction A: relational definitions and proportional closure.

The whole, distinguished part and complement are mutually defined before any numerical assignment. In ordinary language, a system presupposes a boundary; a part presupposes a whole; a remainder presupposes a distinction already made. The definitions supply relational roles, while proportional closure supplies the mathematical condition on their continuation.

Represent the roles by a positive additive measure normalized to one. Let $A$ be the larger share and $B$ the complementary remainder, with $A>B>0$. Impose proportional closure: when the larger part takes the role of the whole and the remainder takes the role of the distinguished part, the proportion is preserved. This gives

$$A+B=1,\qquad \frac1A=\frac AB.$$

Consequently $A^2=B$ and $A^2+A=1$. With $\varphi=(1+\sqrt5)/2$, the unique positive solution is $A=\varphi^{-1}$, and $B=A^2=\varphi^{-2}$. The second algebraic root is negative and hence not an admissible share.

The half-step construction takes $r=A/2$ and $u=1-r$. Its difference is $D=u-r=B=4r^2$. Returning to T1 gives

$$1=4ur+D^2.$$

The normalized whole and signed difference are thereby determined by proportional closure. The golden division follows from the specified relational condition; its numerical value is not independently prescribed. \[Atlas N8\]

#### Construction B: geometric continuation.

Let $P,F>0$ denote the retained and forward quantities. The unit-copy update promotes the forward quantity to the first position and forms the second from their sum:

$$U(P,F)=(F,P+F).$$

For $0<P\leq F$, adjoining a square of side $F$ along the longer edge of the $P$-by-$F$ rectangle produces a rectangle of sides $F,P+F$. The inverse on its image is $U^{-1}(a,b)=(b-a,a)$. Iteration from $(1,1)$ gives consecutive Fibonacci lengths. The operation is reversible on the ordered pair even when a reduced ratio fails to distinguish occurrences. \[Atlas N4\]

For $x=P/F$, the induced ratio map is $f(x)=1/(1+x)$. Its fixed-point equation is $x^2+x=1$, or $(x-\varphi^{-1})(x+\varphi)=0$. Only $x=A$ belongs to the positive domain; the other algebraic fixed ratio is $-\varphi$. At $A$, the pair grows by the common factor $\varphi$. Relational proportional closure and geometric unit copying thus select the same invariant proportion. \[Atlas N4, N8\]

**Theorem T3 (Golden continuation and contrast).** For $x_0>0$, let $x_{n+1}=f(x_n)$ and define the normalized contrast $c(x)=(x-\varphi^{-1})/(x+\varphi)$, with $c_n=c(x_n)$. Then

$$\boxed{c_n=(-D)^n c_0},\qquad D=\varphi^{-2}.\tag{T3}$$

Using $\varphi=1+A$ and $A^2+A=1$, substitution gives $c(f(x))=-A^2c(x)$. Iteration gives T3: the contrast reverses sign and contracts in magnitude at every occurrence. For $c_0\ne0$, taking absolute values and logarithms recovers the occurrence count on the specified orbit, $n=\log(|c_0|/|c_n|)/(2\log\varphi)$. This readout requires the initial contrast; on the fixed orbit, $c_n=0$ for every $n$, and the ratio alone cannot distinguish occurrences.

The update selects the invariant proportion, while the contrast resolves deviation from that proportion and its evolution. Proportional identity and retained occurrence are distinct outputs of the same continuation. \[Atlas T3a--c; T1c golden share\]

# Construction of the root system {#completing-the-geometric-carrier}

Golden continuation preserves proportional identity under repeated extension; root completion preserves directional geometry under reflection. Both investigate invariance under specified operations, with T1 supplying the whole-and-difference comparison used throughout. The reflection construction has its own specified directions and operations; it is not a consequence of the golden recurrence. In eight Euclidean coordinates, the even-sign rule and reflection operations admit two equivalent realizations of the same root system: diagonal and half-coordinate vectors, and binary code coordinates.

For the diagonal description, let $e_1,\ldots,e_8$ be eight mutually perpendicular unit directions. Two-site diagonals are the vectors $\pm e_i\pm e_j$ with $i<j$. There are 28 pairs of positions and four sign choices, giving 112 vectors. Every one has squared length 2.

The balanced half-coordinate vector $h=(e_1+\cdots+e_8)/2$ also has squared length two. Permutations and paired sign reversals produce precisely the half-coordinate vectors with an even number of negative signs. Choosing seven signs determines the eighth, giving $2^7=128$ vectors.

The alternative realization starts over $\mathbb F_2$ with the four-by-four comparison matrix $P=J_4-I_4$, where $J_4$ is the all-ones matrix. Each output position compares the other three input positions. For a binary word $v$ of weight $w$, $Pv=v$ for even $w$ and $Pv=\mathbf 1-v$ for odd $w$. The code $C=\{(v,Pv):v\in\mathbb F_2^4\}$ therefore has weight enumerator $1+14t^4+t^8$. In the Construction A lattice $L=\{z/\sqrt2:z\in\mathbb Z^8,\ z\bmod2\in C\}$, a nonzero vector with even coordinates has unscaled squared norm at least four; a nonzero codeword has at least four odd coordinates and therefore the same lower bound. Equality occurs for sixteen signed axial vectors or for the fourteen weight-four supports, each with $2^4$ independent sign choices. The minimum scaled squared norm is two, attained by exactly $16+224$ vectors.

**Theorem T4 (Orthogonally equivalent $E_8$ completion).** The Construction A lattice is orthogonally equivalent to the standard even-sum $E_8$ lattice, preserving the normalized metric and reflections. Their shortest-vector sets correspond under this map, with the two descriptions giving

$$\boxed{112+128=240=16+224}.\tag{T4}$$

The equality is a coordinate equivalence, not merely a count. For $z=(a_1,\ldots,a_4,b_1,\ldots,b_4)$, map each corresponding pair to $((a_i+b_i)/2,(a_i-b_i)/2)$ and negate the final difference. The sum of the eight output squares equals half the sum of the input squares, so the map on $z/\sqrt2$ is orthogonal. Write $q=\sum_i a_i\pmod2$; the code condition is $a_i+b_i\equiv q\pmod2$. The images consequently have either all integral or all half-integral coordinates. Their sum is $a_1+a_2+a_3+b_4$, which is even. Conversely, taking the pair sums and differences (with the final sign reversed) recovers integral input coordinates. Their pair parities agree; the sum of the recovered first four entries is the output sum minus twice its final coordinate. Modulo two this equals the common pair parity, giving precisely the four code equations. Thus the map carries the entire code lattice onto the standard even-sum $E_8$ lattice, preserving the normalized metric and reflection operation. Its norm-two vectors are precisely the 112 integral diagonals and 128 half-coordinate vectors above. The eight specified reflection normals generate the full 240-root orbit; the explicit generators, coordinate inverse, Gram calculation and orbit certificate are retained in the atlas.

T4 establishes the equivalence of the two completed carriers under the stated dimension, comparison code and metric. The golden update and root completion are complementary modes of preservation: a proportion invariant under continuation, and a finite directional set invariant under its reflections. \[Atlas T4a--d\]

# Return is not erasure

A geometric operation can return a configuration to itself without erasing the occurrence of the operation. The $E_8$ carrier admits the simultaneous quarter-turn $J$ on its four coordinate pairs, with $J(a,b)=(-b,a)$. This preserves the norm and even-sum lattice: on integral coordinates the change of coordinate sum is an even integer; on half-integral coordinates the four changes sum to an even integer. Hence it permutes the roots, and $J^4=I$.

The empty path and a four-turn path give the same endpoint. If the occurrence count is an admitted reading, T2 distinguishes their descriptions.

**Theorem T5 (Retained occurrence and sharp history bound).** Give each elementary turn positive unit grade, and add grades on concatenation. Geometric return retains occurrence: for a root $\alpha$, four turns give

$$\boxed{(\alpha,0)\longmapsto(\alpha,4)}.\tag{T5}$$

Moreover, for $n\geq1$ signed quarter-turns $J$ or $J^{-1}$ of a nonzero root, exactly $n-1$ additional fixed-length bits are necessary and sufficient to distinguish all ordered histories, given the endpoint and length.

The endpoint returns but the grade advances. Grade is additive on concatenation, so no nonempty path of positive unit grade can be identified with an empty path when that reading is retained. It cannot be reconstructed from the endpoint alone.

If the complete ordered history is required, the grade alone is insufficient. For $n\geq1$, take $n$ choices of $J$ or $J^{-1}$. A word with $k$ inverse choices has endpoint $J^{n-2k}\alpha$; for a nonzero root there are exactly two endpoints, determined by the parity of $k$. Reversing one designated choice pairs the endpoint classes bijectively, so each contains $2^{n-1}$ words. Given the endpoint and length, the first $n-1$ choices determine the last by parity. The minimum fixed-length additional information is therefore exactly $n-1$ bits. If future readings do not distinguish the words, that extra information is unnecessary.

![Constructive comparisons for T1, T3 and T5](figures/constructive-illustrations.svg)

*Figure 1. Constructive comparisons. Left: four $ab$ rectangles leave a square of side $|a-b|$ (shown for $a=3,b=1$). Centre: an $F$-square extends a $P$-by-$F$ rectangle to sides $F,P+F$. Right: one coordinate pair under four turns of $J$; orientation returns while grade advances from zero to four.*

A geometric counterpart is a helix of radius $R>0$ and pitch $p$. One turn has length $L=\sqrt{p^2+4\pi^2R^2}>|p|$, although its projected displacement along the axis is only $|p|$. The projection omits the travelled route. The affine $E_8$ extension similarly supplies a separate integral grade through the null-root direction $\delta$, without changing the finite root projection; its construction is retained in the atlas.

T5 establishes a precise asymmetry between a completed path and its projected endpoint: the path may carry more defining relationships than the endpoint can resolve. In this sense the past is heavier than the future when the completed distinctions must remain recoverable and the forward description does not specify them. The asymmetry concerns required information; path length supplies a distinct geometric measure. The physical interpretation of time develops from these retained relationships. \[Atlas T5a--d\]

In the governing interpretation, the retained body is the configuration inherited from prior occurrences, the future is the admitted direction of continuation, and the present is their operative reconciliation. The distinction is determined by the readings that define the system.

This also distinguishes a closed physical trajectory from restoration of the entire physical state. A full restoration cannot simultaneously preserve a new internal record of the intervening history; retaining such a record is a selective restoration. Any physical realization must account for radiation, energy, duration and distributed records in its specified history. \[Atlas N5\]

# Ordered transport and geometric response

T5 distinguishes histories by retaining their occurrence. T6 resolves a different question: when does the order of transformations produce a distinct geometric response? Let $J$ be the plane quarter-turn, satisfying $J^2=-I$, and use two opposed copies with generator $K=\operatorname{diag}(J,-J)$. The transport $T(\alpha)=\exp(\alpha K)$ rotates the two copies oppositely. Let $S$ exchange them; then $SKS^{-1}=-K$.

**Theorem T6 (Ordered comparison and response).** The closed comparison gives

$$\boxed{ST(\alpha)S^{-1}T(\alpha)^{-1}=T(-2\alpha)}.\tag{T6}$$

Conjugation commutes with the exponential, so $ST(\alpha)S^{-1}=T(-\alpha)$; the inverse transport is also $T(-\alpha)$. Their product is $T(-2\alpha)$, proving T6. At $\alpha=\pi/2$, the response is $-I$. Thus two operations that separately preserve the prescribed geometry generate a measurable ordered comparison.

A smooth realization of the rotation parameter is furnished by the metric $ds^2=dx^2+e^{2kx}dy^2$, whose Gaussian curvature is $-k^2$. An oriented region of metric area $A$ produces a parallel-transport angle $-k^2A$ in the stated convention. Two opposed comparisons with $2\alpha=k^2A$ have the same rotation parameter as T6. The identification is with the loop response of the specified metric.

For linear probes $R_i$ in common readout units, collect all pairwise differences into one map $D_R$ and form $M=D_R^*D_R$. Since $\langle v,Mv\rangle=\lVert D_Rv\rVert^2$, $\ker M=\ker D_R$: these are exactly the directions for which every probe agrees. After restricting to an admissible closed linear geometric subspace, quotienting by its common-null directions retains the distinguishable mismatch response. This is T1's quadratic comparison combined with T2's sufficient-description criterion.

#### Interior, boundary and curved transmission.

Consider a square of side $r>0$ with endpoints $(0,0)$ and $(r,r)$. The straight diagonal, quarter-circle centred at $(0,r)$, and two-edge boundary path have respective lengths

$$\boxed{\sqrt2\,r<\frac{\pi r}{2}<2r}.\tag{S2}$$

The boundary--diagonal difference decomposes into the boundary--arc and arc--diagonal differences. The circular segment between arc and chord has area $(\pi/4-1/2)r^2$, a separate geometric measure. For a smooth unit-speed planar path whose tangent has net unwrapped turn $\theta>0$ and curvature bounded by $|\kappa|\leq1/r$, the integral of curvature bounds the required length:

$$\theta\le\int_0^L |\kappa(s)|\,ds\le L/r,\qquad L\ge r\theta.\tag{S3}$$

A constant-curvature arc with compatible endpoints and tangents attains equality; at a common constant speed it also minimizes transit time within that class. Fibonacci quarter-arcs repeat the angle $\pi/2$ at varying radii, with curvature $1/r$ and length $\pi r/2$. Smaller radii concentrate the angular change over shorter distances. S3 relates the required directional change to the admissible curvature bound.

For unit directions $F=(1,0)$ and $R=(\cos\theta,\sin\theta)$, the change $\Gamma=R-F$ has magnitude $2|\sin(\theta/2)|$. Infinitesimally, the change of a unit-speed curve's tangent is its curvature vector $dT/ds$. In gravitational geometry, geodesics and geodesic deviation express directional change through the metric and connection. The finite directional comparison and the differential response supply complementary descriptions of the specified geometry. \[Atlas N6--N7\]

The preceding operations distinguish observational reconstruction, deformation of a configuration, and transport of a direction along a path. The following realizations retain these distinctions while developing their common relational accounting. \[Atlas T6a--c; R1--R8; BG1--BG6\]

#### Deformation gradient and area.

The whole--difference construction distinguishes area from the relationships within it. In a deformation, the derivative records changes of lengths and angles that the determinant alone does not recover. For the shear $F_k(x,y)=(x+ky,y)$, the deformation gradient and its Gram matrix are $$DF_k=\begin{pmatrix}1&k\\0&1\end{pmatrix},\qquad (DF_k)^TDF_k=\begin{pmatrix}1&k\\k&1+k^2\end{pmatrix},\qquad \det DF_k=1.$$ The shear changes angles and directional lengths while preserving area. For a smooth planar deformation $F$, local area scales by $|\det DF|$. For tangent vectors $u,v$, squared parallelogram area equals $Q(u)Q(v)-g(u,v)^2$. The singular values of $DF$ give principal stretches; their product gives the area factor. These quantities are different measurements of the same transformation. \[Atlas R3\]

#### Parallel transport and Gaussian curvature.

Deformation compares neighboring configurations; parallel transport compares directions along paths. In the metric $ds^2=dx^2+e^{2kx}dy^2$, the unwrapped rotation around a positively oriented contractible loop enclosing metric area $A$ is $\Delta\theta=-k^2 A$. More generally, for an oriented surface region $\Sigma$ bounded by a simple contractible loop, Levi-Civita holonomy gives $$\Delta\theta=\int_\Sigma K_G\,dA\pmod{2\pi},\qquad K_G(p)=\lim_{\Sigma\to p}\frac{\Delta\theta}{\operatorname{area}(\Sigma)}.$$ The limit uses shrinking regular regions and a continuous choice of angle. This makes the area and transported orientation joint measurements of curvature. An area-preserving coordinate shear in a flat metric has zero intrinsic curvature; nonzero loop rotation measures a different geometric operation. \[Atlas R4\]

#### Conformal geometry and metric reconstruction.

Integrated curvature does not by itself separate curvature from area. For a Lorentzian metric $g$, a rescaling $\widetilde g=e^{2\sigma}g$ preserves null directions and unparameterized null geodesics. Free-fall trajectories supply projective connection data. Metric reconstruction additionally requires compatibility and a scale-bearing observation. If a positive observable $q$ has nonzero conformal weight $w$, defined by $q[e^{2\sigma}g]=e^{-w\sigma}q[g]$, then a calibrated value $q_{\rm phys}$ resolves $\sigma=w^{-1}\log(q[g]/q_{\rm phys})$. Independent readings at the same event must give the same scale. For constant $\sigma$ on a surface, $$d\widetilde A=e^{2\sigma}dA,\qquad \widetilde K_G=e^{-2\sigma}K_G,\qquad \int_\Sigma\widetilde K_G\,d\widetilde A=\int_\Sigma K_G\,dA.$$ Hence an integrated turn preserves curvature information without selecting an absolute area scale. This is another application of T2. \[Atlas BG3--BG4\]

#### Expansion, relative motion and tidal reconstruction.

A positive scale field $S=a(t)e^{b(x,t)}$ separates a specified baseline $a$ from its local logarithmic deviation $b$. Along a trajectory, $\dot S/S=\dot a/a+\dot b$. Comoving separation $D=a\chi$, with fixed $\chi$, obeys $\dot D=HD$ for $H=\dot a/a$. Isotropic expansion has zero trace-free kinematic shear; a bound configuration has its own local relative-motion constraints. For a square invertible separation matrix $X$ in a Jacobi model, assume $\ddot X=-\mathcal T X$ with symmetric tidal operator $\mathcal T$. Set $G=X^TX$ and $W=X^T\dot X-\dot X^TX$. Then $$\dot W=0,\qquad \dot X=\tfrac12 XG^{-1}(\dot G+W).$$ Symmetry of $\mathcal T$ gives $\dot W=X^T\ddot X-\ddot X^TX=0$; adding the symmetric Gram derivative to $W$ yields $\dot G+W=2X^T\dot X$, giving the reconstruction equation. With compatible initial orientation and a sufficiently smooth positive-definite Gram history, the equation reconstructs $X$, and $\mathcal T=-\ddot X X^{-1}$. The skew record is the additional relationship retained by the inverse problem. \[Atlas R5--R6, BG5\]

#### Propagation in a specified medium.

Calibrated propagation can recover geometry; conversely, a specified dynamical medium determines the geometry seen by its perturbations. In an inviscid, barotropic, irrotational fluid, linear acoustic perturbations propagate in an effective Lorentzian metric up to a positive conformal factor, $$ds_{\rm ac}^2\propto -(c_s^2-|\mathbf u|^2)dt^2-2\mathbf u\cdot d\mathbf x\,dt+|d\mathbf x|^2,$$ where $c_s$ is local sound speed and $\mathbf u$ is the background velocity. This supplies a concrete physical model in which signal propagation depends on the geometry of the intervening system. Its native fluid equations determine that geometry. \[Atlas BG6\]

#### Spectral overlap and conservation of flux.

For nonzero coherent spectral amplitude vectors $f,g$, the normalized overlap is $|f^*g|/(\|f\|\|g\|)$, while $\|f+g\|^2=\|f\|^2+\|g\|^2+2\operatorname{Re}(f^*g)$. The cross term is a phase-sensitive quadratic comparison (T1); the interaction law determines actual energy transfer. Let $J_{ij}=-J_{ji}$ be signed flux of a conserved quantity from $i$ to $j$. If $\dot m_i=\sum_j J_{ji}+s_i$ is the local balance, then a region $U$ satisfies $$\frac{d}{dt}\sum_{i\in U}m_i=\sum_{i\in U,\,j\notin U}J_{ji}+\sum_{i\in U}s_i.$$ Internal exchange cancels exactly, leaving the flux across the boundary and external sources. This supplies the conservation-law account of interacting configurations. \[Atlas R7--R8\]

# Arithmetic continuation

The physical realizations distinguish total quantities from the internal relationships needed to reconstruct or evolve them. Arithmetic provides an exact discrete counterpart: prime-power valuations separate individual contributions that an aggregate count conceals.

Let $N,b$ be positive integers, where $b$ is an amplification parameter. For each prime $p$ and integer $h\geq1$ with $p^h\leq N$, the exponent $\lfloor b(N/p^h-1)\rfloor$ counts the integers $j$ satisfying $b<j\leq bN/p^h$. Write $L(t)=\operatorname{lcm}(1,\ldots,t)$.

**Theorem T7 (Prime-power valuation identity).** Counting by prime power or by reciprocal-grid position gives the same product:

$$\boxed{A_b(N)=\prod_{p^h\le N}p^{\lfloor b(N/p^h-1)\rfloor}=\prod_{j=b+1}^{bN}L(\lfloor bN/j\rfloor)}.\tag{T7}$$

For a fixed grid position $j$, the eligible prime powers satisfy $p^h\leq\lfloor bN/j\rfloor$. Multiplying one factor $p$ for each such power gives $L(\lfloor bN/j\rfloor)$. Interchanging the two finite products proves T7. Let $S(N)=\sum_{p^h\leq N}(N/p^h-1)\log p$ and $\psi(N)=\sum_{p^h\leq N}\log p$. Since each floor loses less than one grid unit, $0\leq S(N)-b^{-1}\log A_b(N)\leq\psi(N)/b$. Thus the integer product preserves contributions exactly and the normalized approximation has a controlled rounding loss.

The reciprocal grid is a change of representation that preserves the full arithmetic contribution before normalization. Related modular arithmetic and Collatz constructions are indexed separately in the atlas. \[Atlas T7a\]

# Divisibility, accumulation and the Riemann comparison {#capacity-repetition-and-the-riemann-comparison}

T7 resolves local prime-power contributions. The archived theta-lift comparison studies how local divisibility gains accumulate and how their costs balance. A generated quantity $a/p^h$ is compared with a receiving capacity $w>0$; the retained main term is $(a/p^h-w)_+$, with $y_+=\max(0,y)$. At constant $w$, writing $a=wx$ gives

$$\frac1w(a/p^h-w)_+=(x/p^h-1)_+.$$

This is the same ramp as in T7, restricted to its positive part. In the theta-lift source it occurs as the main term of a local divisibility lower bound with specified losses. A repeated determinant direction contributes no second independent factor, since $\det(B,B)=0$; scalar divisibility factors multiply under composition, so their valuations add. The quantitative transfer and nonvanishing conditions of the lift remain those of the archived source.

The normalized estimate considered in the archived analysis has the form $E\lesssim x/m+xm/k+m+k/n^2$, subject to its stated exponent losses. Here $m$ is the number of lifts, and $k,n$ are auxiliary scales. When admissible choices control the second and fourth terms, the remaining balance is between $x/m$ and $m$.

**Theorem T8 (Square-root optimization).** For $x\geq0$ and $m>0$, substitute $a=\sqrt{x/m}$, $b=\sqrt m$ into the squared-difference identity:

$$\boxed{\frac{x}{m}+m-2\sqrt{x}=\frac{(m-\sqrt{x})^2}{m}\ge0}.\tag{T8}$$

For $x>0$, equality occurs uniquely at $m=\sqrt x$, giving the minimum $2\sqrt x$; for $x=0$, the infimum is zero as $m\downarrow0$. If the lift count must be integral, the continuous minimizer specifies the balancing scale. A quadratic accumulation cost would instead balance $x/m$ against $m^2$, yielding order $x^{2/3}$. The half-exponent in the theta-lift comparison is therefore the consequence of the linear cost, provided the source's admissibility and transfer estimates hold. The archived analytic extraction and interval criterion are the additional inputs for excluding nontrivial zeros to the right of the critical line; the functional equation gives the corresponding left-hand exclusion. T8 establishes the optimization step, rather than the analytic inputs themselves [2].

The arithmetic ramp resolves the local contribution; the divisibility mechanism accounts for accumulation; T8 establishes the resulting competing-cost balance. The source estimates and analytic extraction are indexed at T8a--c and R in the atlas.

# Conclusion {#the-complete-structural-picture}

The ordered square supplies an invertible representation of a whole and its signed difference. T2 identifies the sufficient quotient of a configuration under admitted operations and observations. The golden update selects invariant proportion, and the comparison code and reflections identify equivalent realizations of a complete root carrier. T5 distinguishes geometric return from retained occurrence; T6 extracts the response of ordered transport. Their physical realizations distinguish what observations recover, what configurations preserve, and what histories retain. T7 preserves individual prime-power contributions under a change of counting representation, and T8 closes the construction by returning to the original quadratic difference.

The governing construction is a relational account of mathematical description: identify the defining distinctions, specify the admissible operations, and retain precisely what those operations require. Its unifying content is the preservation and recovery of relationships across changes of representation, not the identification of otherwise distinct operations. The eight theorem addresses form the principal mathematical spine; the atlas records the proofs, original constructions, source chronology and further realizations. Together they provide a basis for applying and extending the framework without losing the relationships from which it was constructed.

```text
Direction and ordered square (T1)
                 |
       Sufficient description (T2)
        /           |           \
Continuation    Retained path    Arithmetic
 T3–T4           T5–T6            T7–T8
Root geometry   Metric/transport  Theta-lift comparison
        \           |           /
          Theorem and Source Atlas
```

*Figure 2. Organization of the governing construction. Arrows identify the reading sequence and shared constructive relationships; the individual theorems state their defining operations. S1–S3 supplement the directional and curvature comparisons.*

#### Source and formal verification.

The companion atlas [1] retains its original v0.15 addresses. The associated Lean repository preserves the historical core-closeout receipt for T1--T8, including its 76 selected transitive axiom checks [3]. The subsequent v1.1 targeted verification compiled the changed T3 module and root importer successfully; 78 selected transitive axiom checks and the unique positive fixed-ratio example passed, reusing existing compiled dependencies [4]. This editorial refinement preserves all tagged identities and formal declarations; no new Lean build is claimed. The physical realizations and the analytic estimates used in the theta-lift comparison retain their respective source conditions.

## References

1. J. Shields, *Generative Relational Geometry: Theorem and Source Atlas*, v0.15, 29 November 2026. Companion research archive; theorem addresses T1–T8, N1–N8, R1–R8, BG1–BG6 and source register.
2. *GRG Riemann Theta-Lift Mechanism Recovery*, 29 November 2026. Archived mechanism and external-estimate provenance, indexed at R and T8 in the companion atlas.
3. J. Shields, *Generative Relational Geometry: Papers and Lean Formalization*, core-closeout evidence, repository commit `b1fb50ed1644`. [Repository](https://github.com/joseph-shields/grg-lean-research).

4. J. Shields, *Generative Relational Geometry: Papers and Lean Formalization*, v1.1 targeted update, repository commit `5ad65efa66295013135b21df303c2c5f8b51fe3e`. [Update record](https://github.com/joseph-shields/grg-lean-research/blob/5ad65efa66295013135b21df303c2c5f8b51fe3e/docs/grg-v1.1.md); [78-check receipt](https://github.com/joseph-shields/grg-lean-research/blob/5ad65efa66295013135b21df303c2c5f8b51fe3e/verification/GRG-v1.1/lean-receipt.json).
