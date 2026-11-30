# Generative Relational Geometry — The governing construction

Structural study draft v0.15 · 29 November 2026. Originating research: Joseph Shields. Mathematical exposition and editorial synthesis: ChatGPT.

Companion: [Theorem and Source Atlas v0.15](GRG_Theorem_and_Source_Atlas_2026-11-29_v0.15.md). The LaTeX file is the authoritative typesetting source.

**Companion.** *Theorem and Source Atlas v0.15*. The eight theorem addresses T1--T8 are stable entry points into the atlas. The paper presents the governing construction; the atlas supplies its detailed derivations and expansion routes.

**Abstract.** A system is described by the relationships that establish its identity, the transformations through which it continues, and the distinctions that remain recoverable after those transformations. Generative Relational Geometry develops this principle from directed displacement and the ordered square. The square distinguishes a preserved whole from its internal signed difference; sufficient description makes that distinction operational. The subsequent constructions examine three consequences of the same principle: proportional continuation and reflection closure, the retention of ordered history and its expression in geometric response, and the conservation of arithmetic contributions under changes of representation. Parallax, signal-based metric reconstruction, deformation, curvature and physical exchange provide concrete realizations. The arithmetic comparison returns to the original square identity to exhibit the balance governing square-root optimization. The eight theorem addresses organize these relationships into a common language for reconstructing proofs; the companion atlas supplies the detailed constructions and their source records.

# The square: whole and difference

The purpose of beginning with direction is to identify the simplest relationship from which a geometric description can be developed. Opposition makes a directional distinction explicit; transverse comparison provides a second axis; equal scale allows those directions to be compared symmetrically. The square is the first regular enclosure in this construction that retains complete opposite pairing. It provides a concrete setting in which identity, difference, symmetry and transformation can be examined together.

The governing question is what a transformation preserves, what it changes, and what must remain available for the next operation. A preserved whole need not preserve the information that defines its parts. The distinction is fundamental to the following sequence: first establish the relationship, then determine how it can continue, how its history remains distinguishable, and how its effects can be read through other relationships. Geometry and arithmetic furnish different realizations of this common question.

The construction begins with the description of motion over bodies. A body is represented by a configuration and motion by a transformation of that configuration. Propagation transmits a signal or relation; a retained state records the distinctions required for subsequent operations. Spatial extension is represented by geometric relations, and temporal order by the ordering of transformations. A graph describes input--output relations, whereas iteration of a transformation generates an ordered history.

Begin with a directed unit displacement and its opposite. In an oriented Euclidean plane choose an equally scaled perpendicular displacement. For instance, take $u=(0,1)$ and $v=(1,0)$. Their opposites complete four axial directions. The transverse Euclidean rule supplies the second axis, and equal scale makes the two axial pairs symmetric.

A triangle establishes polygonal enclosure; a square is the smallest regular polygon with complete opposite pairing about its centre. A regular $n$-gon has an antipodal vertex for each vertex exactly when $n$ is even, and $n=4$ is the first admissible even value. A right-isosceles triangle with vertices $(0,0),(1,0),(1,1)$ reflects across $y=x$ into its complementary half; the two halves form the unit square. Marking a preferred direction of transmission distinguishes the update without changing the equality of the spatial axes. \[Atlas N1--N2\]

Start with a line divided into two positive, ordered lengths $a$ and $b$. The endpoints define the whole; the division defines a relationship within it. To make a square, copy the whole length in an equal perpendicular direction in a Euclidean reference. Its side length is $s=a+b$. The signed difference of the two parts is $d=a-b$.

A square of side $s$ can be divided into four rectangles of area $ab$ and a central square of side $|d|$, by placing the four rectangles cyclically. This gives the first governing identity.

**Theorem T1 (Whole and retained distinction).**

$$\boxed{s^2=4ab+d^2},\qquad s=a+b,\quad d=a-b.\tag{T1}$$

For example, $a=3$ and $b=1$ give $16=12+4$. Exchanging the parts leaves both the total area and the residual area unchanged, but changes $d$ from $2$ to $-2$. The residual *area* does not retain the direction of the difference. The signed difference does.

The original ordered division is recovered from

$$a=\frac{s+d}{2},\qquad b=\frac{s-d}{2}.$$

Thus the whole alone is insufficient to recover the division; the whole together with its signed difference is sufficient. This distinction between a preserved whole and its recoverable internal relationships will remain throughout the paper.

The composite direction $u+v$ has a midpoint $(u+v)/2$ and unit bisector $(u+v)/\sqrt2$. Both lie along the same $45^\circ$ ray. Select the two composites sharing forward direction $v$, namely $c_+=v+u$ and $c_-=v-u$. Their sum and difference give

$$\boxed{\frac{c_++c_-}{2}=v,\qquad \frac{c_+-c_-}{2}=u}.\tag{S1}$$

The shared longitudinal contribution and the opposing transverse contribution are both recoverable. The forward reading alone loses the latter if it was not already known. This is the directional form of the distinction established by T1, and leads to the question of what a body must retain. \[Atlas N2--N3\]

The same comparison extends from lengths to vectors. Let $Q(v)=\lVert v\rVert^2$ on a real normed vector space whose norm satisfies the parallelogram identity. The inner product is determined by comparing the combined and opposed directions:

$$g(u,v)=\frac{Q(u+v)-Q(u-v)}4.$$

From this comparison, reflection in the hyperplane perpendicular to a nonzero vector $v$ is

$$s_v(u)=u-\frac{2g(u,v)}{Q(v)}v.$$

Reflection removes twice the component along $v$, reversing it while preserving the perpendicular component and squared length. Quadratic geometry therefore provides comparison, perpendicularity and reflection without requiring separate independent laws for each. \[Atlas T1a--c; Pass 56\]

# What a description must retain

The ordered square distinguishes a conserved quantity from a recoverable relationship. This distinction becomes a general criterion for description when the parts are replaced by an arbitrary configuration and the permitted comparisons by operations. Suppose a configuration is called $x$. It may be possible to replace $x$ with a smaller description without changing any reading that matters. The question is not whether that smaller description contains every detail, but whether a later admitted construction can distinguish what was removed.

Let $C[x]$ denote an admitted finite mathematical construction containing $x$. Its required reading is $O_C(C[x])$. Include all permitted fixed parameters and tests of whether partial operations are defined.

**Theorem T2 (Sufficient relational description).**

$$\boxed{\mathcal R_x(C)=O_C(C[x])}.\tag{T2}$$

Two configurations are equivalent for the declared operations and readings precisely when their profiles agree in every admitted context. This equivalence is a congruence: substitution of one equivalent argument for another preserves every enclosing test. Conversely, any equivalence that preserves the operations and observations must preserve every such context. The profile classes consequently give the coarsest sufficient description for those laws.

For a sequence $w$ of operations, write $B_x(w)=O(T_w x)$, where $T_w$ executes the sequence. If $a$ is the next operation, then

$$B_{T_ax}(w)=B_x(aw),$$

where $aw$ means $a$ followed by $w$. The description itself advances through its future readings. Its present reading is obtained from the empty sequence. This expresses configuration, comparison and continuation in one operational representation.

If a reduced description contains $m$ distinguishable required-reading classes, recovering the class requires at least $\lceil\log_2 m\rceil$ binary digits in a fixed-length code; assigning a distinct label to each class attains this bound. If the classes cannot be distinguished by any admitted future reading, the extra distinction is unnecessary.

For a concrete application of S1, fix $v$ and allow $u$ to take $m$ distinct transverse values that the admitted readings distinguish. The forward sum stays fixed while the difference recovers the chosen value. The complete description therefore requires $\lceil\log_2 m\rceil$ additional fixed-length bits relative to the forward sum. No additional selection bits are required if $u$ is already fixed and known.

Language illustrates the same principle at the level of meaning: repeated use establishes shared relational conventions, and those conventions constrain subsequent interpretation. A system must retain the distinctions on which its admissible operations depend. The body is the configuration that persists under this accounting; the labels used to describe it do not substitute for its relationships. \[Atlas N1, N3\]

This is operational equivalence: descriptions can discard distinctions only when the declared continuation cannot distinguish them. For each admitted mathematical or physical law, the criterion determines its sufficient description. \[Atlas T2a--d, T5b\]

#### Parallax and observability.

Sufficient description becomes a physical question when a configuration is known through observations rather than given directly. Observation depends on the observed configuration, the observer, their intervening geometry and the measurement operation. A single bearing determines direction but not range. Two observation points separated by a baseline $b$ view a body on the perpendicular bisector at distance $z>0$ from the midpoint. The parallax angle and inverse relation are $$\theta=2\arctan\frac{b}{2z},\qquad z=\frac{b}{2\tan(\theta/2)}.$$ The second bearing resolves range; the object's geometry is unchanged. This is a physical instance of sufficient description (T2).

For an observation map $P$, the set $P^{-1}(P(x))$ consists of the configurations consistent with a reading. Additional observations refine this set. Its derivative $DP$ determines first-order sensitivity to local variations. For example, the linear map $P_\varepsilon(x,y,z)=(x,y,\varepsilon z)$ has singular values $1,1,\varepsilon$ for $0\leq\varepsilon\leq1$. For $\varepsilon>0$ its inverse amplifies depth errors by $1/\varepsilon$; at $\varepsilon=0$ depth is unobservable. Thus rank and singular values distinguish loss of information from weak measurement sensitivity. \[Atlas R1--R2, BG1\]

#### Distance geometry from calibrated signals.

Parallax recovers a distance from complementary directional observations. A network of calibrated distances extends the same operation from one body to a geometric configuration. A featureless observation provides no spatial landmarks. Calibrated signal transmission instead supplies pairwise geometric measurements. In a stationary Euclidean frame with synchronized clocks and fixed signal speed $c$, $d_{ij}=c\Delta t_{ij}$ for one-way propagation, or $d=c\Delta t_{\rm round}/2$ for a round trip to a stationary reflector. Define the squared-distance matrix $D^2=(d_{ij}^2)$ and centering matrix $H=I-\mathbf 1\mathbf 1^T/n$. Then $$G=-\tfrac12 H D^2 H.$$ For Euclidean distance data, $G$ is positive semidefinite and factors as $XX^T$; the rows of $X$ recover the centered configuration up to orthogonal transformation. The rank of $G$ is its affine embedding dimension. This realizes geometric relations as coordinates only after the distance measurements have been specified. \[Atlas BG1--BG2\]

# Golden continuation

#### Construction A: semantic constraints and proportional closure.

The preceding constructions establish how a relationship can be recovered at a given stage. We now ask how it can remain identifiable while the configuration grows. Proportional identity is the simplest quantitative form of this requirement. Language is itself a relational construction. In ordinary shared usage, the word *system* earns a distinction between a whole and what lies outside its boundary; the word *part* presupposes a whole to which it belongs, and the word *remainder* presupposes what has already been distinguished. Each word carries inherited relationships which constrain the next description. The retained meaning of the preceding description constrains its continuation through culturally established semantic conventions. Before assigning numbers we have already earned a whole, a distinguished part and its complement.

To turn this linguistic construction into a mathematical one, choose an additive measure and normalize the whole to one. Write $A$ for the larger share and $B$ for its complementary remainder, with $A>B>0$. Ask the relationship to retain its proportional identity when the larger part takes the role of the whole and the remainder takes the role of the part. This additional condition is proportional closure: the whole-to-large proportion equals the large-to-small proportion. Thus

$$A+B=1,\qquad \frac1A=\frac AB.$$

Consequently $A^2=B$, so $A^2+A=1$. Let $\varphi=(1+\sqrt5)/2$. The positive solution is $A=\varphi^{-1}$ and $B=\varphi^{-2}$.

The half-step construction takes $r=A/2$ and $u=1-r$. Its difference is $D=u-r=B=4r^2$. Returning to T1 gives

$$1=4ur+D^2.$$

The whole has not changed. The two shares and their contrast now have a specific self-proportion. Language supplied the roles; proportional closure supplied the quantitative condition. Together these two operations construct the golden division. \[Atlas N8\]

#### Construction B: geometric continuation.

Let $P$ and $F$ be positive retained and forward quantities. The unit-copy rule transfers $F$ into the retained position and adds $P$ to $F$ in the forward position:

$$U(P,F)=(F,P+F).$$

Geometrically, when $0<P\le F$, attach a square of side $F$ to the full longer edge of a rectangle of sides $P,F$. The resulting rectangle has sides $F,P+F$. The operation is reversible on its image: $U^{-1}(a,b)=(b-a,a)$. Beginning at $(1,1)$ generates the Fibonacci lengths. At the fixed proportion the body grows while its proportional identity remains unchanged. The occurrence count is a separate retained relationship. \[Atlas N4\]

For the ratio $x=P/F$, the new ratio is $1/(1+x)$. Its positive fixed ratio is $A$. The other algebraic fixed ratio is $-\varphi$. Thus the linguistic division with proportional closure and the geometric unit-copy extension reach the same positive ratio by different constructive routes. \[Atlas N4, N8\]

**Theorem T3 (Golden continuation and contrast).** Define the normalized contrast $c=(x-\varphi^{-1})/(x+\varphi)$. After $n$ successive unit-copy updates,

$$\boxed{c_n=(-D)^n c_0},\qquad D=\varphi^{-2}.\tag{T3}$$

The sign alternates while the magnitude contracts. For a nonfixed initial ratio, the retained contrast measures the number of occurrences on the specified orbit: $n=\log(|c_0|/|c_n|)/(2\log\varphi)$. At the fixed ratio itself, the ratio alone cannot distinguish occurrences.

Unit copying and addition select the golden proportion. The addition weight determines the invariant ratio; the normalized contrast records continuation along the selected orbit. \[Atlas T3a--c; T1c golden share\]

# Construction of the root system {#completing-the-geometric-carrier}

Golden continuation preserves a proportion through extension. A complementary question is how a collection of directions can remain complete under transformation: every admitted reflection should return a direction within the collection. Here the invariant is the geometry of the set rather than the ratio of successive lengths. The next construction uses the square's ordered comparison in an eight-dimensional Euclidean record space. We seek a finite root system closed under specified reflections. Two descriptions arise: one from a binary linear code, the other from diagonals and half-coordinate vectors.

For the second description, let $e_1,\ldots,e_8$ be eight mutually perpendicular unit directions. Two-site diagonals are the vectors $\pm e_i\pm e_j$ with $i<j$. There are 28 pairs of positions and four sign choices, giving 112 vectors. Every one has squared length 2.

Now take the balanced midpoint $h=(e_1+\cdots+e_8)/2$. Its squared length is also 2. Exchanges and paired sign reversals produce the half-coordinate vectors with an even number of negative signs. There are $2^7=128$ such vectors. The even-sign rule is preserved because signs change in pairs.

A binary linear code gives a second description. Over the two-element field, use the four-by-four matrix $P=J_4-I_4$, where $J_4$ has every entry equal to one. It compares each of four positions with the other three. The code with words $(v,Pv)$, $v\in\mathbb F_2^4$, has one word of weight zero, fourteen of weight four and one of weight eight. The associated scaled Construction A lattice has sixteen axial shortest vectors and 224 weight-four shortest vectors.

**Theorem T4 (Equivalent $E_8$ completion).** The two shortest-vector descriptions give the same root geometry:

$$\boxed{112+128=240=16+224}.\tag{T4}$$

The agreement is geometric. The explicit isometry pairs the eight code coordinates, replacing each pair by its sum and difference divided by two, with the last difference negated. It maps the scaled code lattice to the usual integer-or-half-integer even-sum $E_8$ lattice, and therefore preserves inner products and reflections. Its inverse is supplied by the corresponding pair sums and differences. Eight specified reflection normals generate the entire 240-root orbit; the original matrices, inverse, orbit certificate and Gram calculation remain in the atlas.

In this construction the binary pairing, parity rule, dimension and metric specify the completion. The common issue is identity under an operation: proportional identity in T3, and closure of the complete set of directions in T4. The golden recurrence and $E_8$ root system perform different jobs: contraction of relative contrast and closure of finite geometric directions. Together they furnish proportional continuation and reflection closure. \[Atlas T4a--d\]

# Return is not erasure

Closure makes a further distinction necessary. An operation may return a geometric configuration to itself even though a nonempty sequence of transformations has occurred. The sufficient-description criterion now applies to paths rather than only to configurations. The completed $E_8$ root system admits a simultaneous quarter-turn $J$ on its four coordinate pairs. For a pair $(a,b)$, $J(a,b)=(-b,a)$. Four turns return every pair to its initial position: $J^4=I$.

If the configuration alone is read, the completed turn sequence and the empty sequence are identical. If the number of occurrences must remain available, they are not identical descriptions.

**Theorem T5 (Retained occurrence).** Give each elementary turn positive unit grade, and add grades on concatenation. For a root $\alpha$, four turns give

$$\boxed{(\alpha,0)\longmapsto(\alpha,4)}.\tag{T5}$$

The geometric endpoint returns; the occurrence grade does not. The second component records an additional defining relationship. This grade cannot be recovered from the endpoint alone.

The distinction becomes stronger if the order of turns matters. Take $n\ge1$ independent choices of $J$ or $J^{-1}$. There are $2^n$ words, split equally between two possible endpoints on a nonzero root. Once the count and endpoint are given, exactly $n-1$ additional fixed-length bits are necessary and sufficient to recover the full word. If the word is not required by later readings, this extra information is unnecessary. This is the direct application of T2 to a history.

The same idea has a geometric illustration. A helix with radius $R$ and pitch $p$ travels, in one turn, a length $L$ satisfying $L^2=p^2+4\pi^2 R^2$. For $R>0$ the route is longer than the axial displacement $|p|$. The projected end-to-end displacement does not encode the travelled route. The affine $E_8$ extension supplies a separate integral grade $\delta$ without changing the finite root projection; its detailed construction is in the atlas.

This establishes the informational asymmetry between a retained history and its projected continuation: a completed path can carry more defining relations than its projected endpoint or a forward possibility. In this precise sense the past is heavier **when those relations must remain recoverable**. Information capacity and geometric route length give explicit measures of retained history; the temporal construction develops their relation to a physical time readout. \[Atlas T5a--d\]

A completed configuration can thus carry more defining information than a selected forward direction: the past establishes the retained body, the future specifies the orientation of continuation, and the present is their operative reconciliation. The specified readings determine the information comparison.

A physical illustration distinguishes time dilation, a geometrically closed causal path, and restoration of an entire physical history. Restoring the entire state cannot also preserve a new record within that state. Selective restoration of the surroundings while retaining the traveller's later records is a distinct operation. Radiation, energy, scale, duration and distributed records belong to the accounting. A self-consistent closed causal history accounts for the traveller's arrival as part of that history. \[Atlas N5\]

# Ordered transport and geometric response

T5 separates the geometric endpoint from the ordered history that produced it. T6 asks when the order of operations can be recovered through their effect on the geometry itself. A retained relationship also becomes visible when different operations fail to commute. Use two opposed copies of the quarter-turn generator $J$. Write $K=\operatorname{diag}(J,-J)$, let $T(\alpha)=\exp(\alpha K)$ rotate the two copies oppositely, and let $S$ exchange them. Exchange reverses the generator: $SKS^{-1}=-K$.

**Theorem T6 (Ordered comparison and response).** The closed comparison gives

$$\boxed{ST(\alpha)S^{-1}T(\alpha)^{-1}=T(-2\alpha)}.\tag{T6}$$

The individual operations preserve their prescribed geometry, but their order leaves a measurable net rotation. At $\alpha=\pi/2$ that net rotation is $-I$. The comparison has retained an effect that the individual operation counts would not express.

A smooth geometric realization is the metric $ds^2=dx^2+e^{2kx}dy^2$, with Gaussian curvature $-k^2$. Opposed parallel transports around a region of oriented area $A$ realize the comparison at $2\alpha=k^2A$, with the stated orientation convention. This exhibits how a measured loop response can encode geometric curvature.

A corresponding multi-probe construction uses linear responses $R_i$ in common readout units. Put their pairwise differences into a single map $D_R$, and form $M=D_R^*D_R$. Because $\langle v,Mv\rangle=\lVert D_Rv\rVert^2$, its kernel is exactly the set where all the probe responses agree. After imposing a closed linear geometric constraint and removing the common-null directions, the remaining quotient represents the active common response. This is the quadratic comparison of T1 and the sufficient-description principle of T2, acting together.

**Interior, boundary and curved transmission.** Return to a square of side $r$, with endpoints $(0,0)$ and $(r,r)$. A straight diagonal, a quarter-circle centred at $(0,r)$ and a two-edge boundary path have respective lengths

$$\boxed{\sqrt2\,r<\frac{\pi r}{2}<2r}.\tag{S2}$$

The difference between the boundary and diagonal is the sum of the arc--diagonal and boundary--arc differences. The circular segment between chord and arc has area $(\pi/4-1/2)r^2$, a distinct measure from these lengths. The quarter-circle is a precise constrained realization: if a smooth unit-speed path must turn its tangent by net angle $\theta>0$ and satisfy $|\kappa|\le1/r$, then

$$\theta\le\int_0^L |\kappa(s)|\,ds\le L/r,\qquad L\ge r\theta.\tag{S3}$$

The constant-curvature arc attains equality when endpoints and tangents are compatible. At equal speed it minimizes travel time within that class. The Fibonacci quarter-arcs repeat the angle $\pi/2$ at changing scales, with curvature $1/r$ and length $\pi r/2$. Smaller arcs concentrate angular change per unit distance. The transmission-selection problem is to derive the permitted curvature bound from retained distinctions; S3 then determines the minimum admissible length.

For unit directions $F=(1,0)$ and $R=(\cos\theta,\sin\theta)$, their difference $\Gamma=R-F$ has magnitude $2|\sin(\theta/2)|$. The differential counterpart is the curvature vector $dT/ds$ of a unit-speed curve with tangent $T$. Constraints on the admissible trajectory determine its directional change. In gravitational geometry, free-fall trajectories and geodesic deviation express such constraints through a metric and its connection. This relates the path comparisons to the quantitative study of gravitational response. \[Atlas N6--N7\]

The square supplies a local reference for all three comparisons: what a measurement resolves, how an actual configuration deforms, and how a transported direction changes on return. These are distinct operations on relationships. The following examples develop their connections through metric reconstruction, tidal evolution and physical exchange. \[Atlas T6a--c; R1--R8; BG1--BG6\]

#### Deformation gradient and area.

T1 separates preserved area from signed internal difference. A deformation gradient extends that distinction to changing configurations: it records directional changes that an area measurement alone cannot recover. For the shear $F_k(x,y)=(x+ky,y)$, the deformation gradient and its Gram matrix are $$DF_k=\begin{pmatrix}1&k\\0&1\end{pmatrix},\qquad (DF_k)^TDF_k=\begin{pmatrix}1&k\\k&1+k^2\end{pmatrix},\qquad \det DF_k=1.$$ The shear changes angles and directional lengths while preserving area. For a smooth planar deformation $F$, local area scales by $|\det DF|$. For tangent vectors $u,v$, squared parallelogram area equals $Q(u)Q(v)-g(u,v)^2$. The singular values of $DF$ give principal stretches; their product gives the area factor. These quantities are different measurements of the same transformation. \[Atlas R3\]

#### Parallel transport and Gaussian curvature.

Where deformation compares neighboring configurations, parallel transport compares directions along different paths. The loop response makes ordered comparison (T6) measurable relative to the area enclosed. In the metric $ds^2=dx^2+e^{2kx}dy^2$, an unwrapped parallel-transport rotation around a positively oriented contractible loop enclosing metric area $A$ is $\Delta\theta=-k^2 A$. More generally, for an oriented surface region $\Sigma$ bounded by a simple contractible loop, the Levi-Civita holonomy angle satisfies $$\Delta\theta=\int_\Sigma K_G\,dA\pmod{2\pi},\qquad K_G(p)=\lim_{\Sigma\to p}\frac{\Delta\theta}{\operatorname{area}(\Sigma)}.$$ The limit uses shrinking regular regions and a continuous choice of angle. This makes the area and transported orientation joint measurements of curvature. An area-preserving coordinate shear in a flat metric has zero intrinsic curvature; nonzero loop rotation measures a different geometric operation. \[Atlas R4\]

#### Conformal geometry and metric reconstruction.

An integrated turn records a relationship between curvature and area. To separate those quantities, the geometry must also carry a scale. This connects the transport comparison to the measurement reconstruction of T2. For a Lorentzian metric $g$, the rescaling $\widetilde g=e^{2\sigma}g$ preserves null directions and unparameterized null geodesics. Free-fall trajectories supply projective connection data; compatible connection and metricity conditions, together with scale-bearing measurements, specify the metric reconstruction. For a positive observable $q$ with nonzero conformal weight $w$ defined by $q[e^{2\sigma}g]=e^{-w\sigma}q[g]$, a calibrated reading $q_{\rm phys}$ recovers $\sigma=w^{-1}\log(q[g]/q_{\rm phys})$. Independent readings at the same event must agree on the scale. For constant $\sigma$ on a surface, $$d\widetilde A=e^{2\sigma}dA,\qquad \widetilde K_G=e^{-2\sigma}K_G,\qquad \int_\Sigma\widetilde K_G\,d\widetilde A=\int_\Sigma K_G\,dA.$$ Hence an integrated turn preserves curvature information without selecting an absolute area scale. This is another application of T2. \[Atlas BG3--BG4\]

#### Expansion, relative motion and tidal reconstruction.

Once a scale is recoverable, its evolution and local deviation become observable. The same distinction between a whole and its internal relationships separates overall expansion from relative motion. A positive scale field can be written $S=a(t)e^{b(x,t)}$, where $a$ is a specified baseline and $b$ its local logarithmic deviation. Along a trajectory, $\dot S/S=\dot a/a+\dot b$. For comoving separation $D=a\chi$ with fixed $\chi$, $\dot D=HD$, $H=\dot a/a$. Isotropic expansion has zero trace-free kinematic shear; bound systems have locally constrained relative motion. A separation matrix $X$ in a nonsingular Jacobi model satisfies $\ddot X=-\mathcal T X$ for a symmetric tidal operator $\mathcal T$. Define $G=X^TX$ and $W=X^T\dot X-\dot X^TX$. Then $$\dot W=0,\qquad \dot X=\tfrac12 XG^{-1}(\dot G+W).$$ Given compatible initial orientation, the Gram history and skew record reconstruct the separation matrix, and $\mathcal T=-\ddot X X^{-1}$. The additional skew component is the retained information needed by the reconstruction (T5). \[Atlas R5--R6, BG5\]

#### Propagation in a specified medium.

The earlier signal construction recovers geometry from calibrated propagation. A specified dynamical medium supplies the complementary direction of description: its configuration determines how signals propagate. In an inviscid, barotropic, irrotational fluid, linear acoustic perturbations propagate in an effective Lorentzian metric, up to a positive conformal factor, $$ds_{\rm ac}^2\propto -(c_s^2-|\mathbf u|^2)dt^2-2\mathbf u\cdot d\mathbf x\,dt+|d\mathbf x|^2,$$ where $c_s$ is local sound speed and $\mathbf u$ is the background velocity. This supplies a concrete physical model in which signal propagation depends on the geometry of the intervening system. Its native fluid equations determine that geometry. \[Atlas BG6\]

#### Spectral overlap and conservation of flux.

The next comparison concerns interacting rather than isolated configurations. Quadratic comparison resolves their shared spectral contribution, while conservation tracks what is transferred between them and across the enclosing boundary. For nonzero coherent spectral amplitude vectors $f,g$, normalized overlap is $|f^*g|/(\|f\|\|g\|)$, and $\|f+g\|^2=\|f\|^2+\|g\|^2+2\operatorname{Re}(f^*g)$. The phase-sensitive cross term recovers quadratic comparison (T1). A specified interaction law determines the energy transfer between modes or bodies. If $J_{ij}=-J_{ji}$ is a signed flux of a conserved quantity from $i$ to $j$, with local balance $\dot m_i=\sum_j J_{ji}+s_i$, then a region $U$ satisfies $$\frac{d}{dt}\sum_{i\in U}m_i=\sum_{i\in U,\,j\notin U}J_{ji}+\sum_{i\in U}s_i.$$ Internal exchange cancels exactly, leaving the flux across the boundary and external sources. This supplies the conservation-law account of interacting configurations. \[Atlas R7--R8\]

# Arithmetic continuation

The physical constructions distinguish the total account from the relationships within it: area from deformation, endpoint from history, and total conserved quantity from internal exchange. Arithmetic poses the same structural question in an exact discrete setting: what is lost when a collection of arithmetic relationships is reduced to a single count? Prime-power valuations provide an exact means of separating the retained contributions.

Let $N$ and $b$ be positive integers, with $b$ an amplification parameter. For a prime power $p^h\le N$, the exponent $\lfloor b(N/p^h-1)\rfloor$ counts integers $j$ satisfying $b<j\le bN/p^h$. Let $L(t)$ be the least common multiple of $1,\ldots,t$.

**Theorem T7 (Prime-power valuation identity).** Counting by prime power or by reciprocal-grid position gives the same product:

$$\boxed{A_b(N)=\prod_{p^h\le N}p^{\lfloor b(N/p^h-1)\rfloor}=\prod_{j=b+1}^{bN}L(\lfloor bN/j\rfloor)}.\tag{T7}$$

Indeed, each appearance of $p^h$ contributes one factor $p$ on either side. Taking logarithms and dividing by $b$ recovers the smoothed prime-power sum $S(N)=\sum_{p^h\le N}(N/p^h-1)\log p$, with nonnegative rounding error at most $\psi(N)/b$, where $\psi(N)=\sum_{p^h\le N}\log p$. Thus the reciprocal grid preserves the arithmetic contribution exactly before normalization, and the rounding loss is controlled afterwards.

This is the arithmetic version of retaining defining distinctions through a change of representation. Related modular arithmetic and Collatz constructions are indexed separately in the atlas. \[Atlas T7a\]

# Divisibility, accumulation and the Riemann comparison {#capacity-repetition-and-the-riemann-comparison}

T7 retains individual prime-power contributions while changing the representation in which they are counted. The next question is how successive gains accumulate and how their cost is balanced. The November 27 research compares the preceding prime-power ramp with a theta-lift construction. A generated quantity $a/p^h$ is compared with a receiving capacity $w$. The main retained amount has the form $(a/p^h-w)_+$, where $y_+=\max(0,y)$. At constant $w>0$, writing $a=wx$ gives

$$\frac1w(a/p^h-w)_+=(x/p^h-1)_+.$$

The two expressions share the same arithmetic ramp. In the archived theta-lift exposition this ramp is the main term of the local divisibility lower bound, with specified losses. A repeated determinant direction contributes no second independent factor, since $\det(B,B)=0$. Divisibility gains add when integral maps compose. These observations explain the local absorption and successive retention mechanism; the source supplies the remaining quantitative transfer and nonvanishing conditions.

The decisive normalized estimate in the archived explanation takes the form $E\lesssim x/m+xm/k+m+k/n^2$, up to stated small exponent losses, where $m$ is the number of lifts and $k,n$ are auxiliary scales. Given admissible choices controlling the second and fourth terms, the central competing costs are $x/m$ and $m$.

**Theorem T8 (Square-root optimization).** Apply the original square comparison to $a=\sqrt{x/m}$ and $b=\sqrt m$:

$$\boxed{\frac{x}{m}+m-2\sqrt{x}=\frac{(m-\sqrt{x})^2}{m}\ge0}.\tag{T8}$$

The minimum occurs at $m=\sqrt x$. Under the source's admissibility conditions, the linear accumulation cost yields the half exponent; a quadratic cost would instead balance at order $x^{2/3}$. Given the archived global extraction and analytic interval criterion, a half-exponent estimate excludes zeros to the right of the critical line, and functional-equation symmetry excludes the left.

Generation, distribution, exhaustion, retention, repetition and balance form the explanatory sequence. The arithmetic ramp, the divisibility estimates and the optimized square balance each perform a distinct job in this reconstruction. The atlas identifies the source estimates, their hypotheses and the analytic extraction used in the comparison. \[Atlas T8a--c; R\]

# The complete structural picture

<figure id="fig:construction">

<figcaption>Structural organization of the governing construction. S1–S3 supplement T1–T6 with directional and curvature comparisons.</figcaption>
</figure>

The figure identifies a common origin and three complementary developments. T1 and T2 establish comparison and sufficient description. T3 and T4 investigate identity under proportional growth and reflection; T5 and T6 distinguish a returned configuration from the path that produced it and recover ordered effects through geometric comparison; T7 and T8 retain discrete contributions and resolve competing costs. The final optimization is the original square comparison expressed in new variables. The sequence therefore returns to its starting identity, with each application specifying a different relationship to preserve or recover.

The eight theorem addresses provide the study sequence. Atlas N1--N8 develops the directional, linguistic and path constructions; R1--R8 and BG1--BG6 develop observation, distance geometry, deformation, conformal reconstruction, parallel transport, tidal evolution, spectral overlap and conservation laws. The atlas preserves the detailed derivations, source records and historical terminology.

#### Purpose of the construction.

This paper establishes a generative dictionary of bodies, relationships and transformations. Its unity lies in the distinction between a preserved whole and the information required to construct, recover or continue it. The square makes that distinction explicit; sufficient description generalizes it; proportional extension and reflection closure preserve identity under different operations; ordered histories and transport expose the information concealed by an endpoint; metric reconstruction and physical exchange make these relationships observable; arithmetic valuation and optimization express the same accounting in a discrete setting. The eight theorems are organized around this recurring operation, not around a common subject name. Their detailed derivations, source records and physical models are preserved in the companion atlas. Together, the paper and atlas provide a language in which individual proofs can be formulated, followed and reconstructed, with the governing relationships visible throughout.
