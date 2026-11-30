# The Universe in a Drop
## Distinction Mechanics through a fluid lens

**Joseph Shields — 29 September 2026 — Version 1.0**

Research perspective with technical methods. This editable reading copy accompanies the typeset PDF. Relative figure links work inside the complete source package.

# Abstract

A ripple, a moving parcel and a lasting mark are different things, even when they belong to the same water. Distinction Mechanics uses this separation to ask what a physical description must retain to predict a later comparison. This perspective rebuilds its September 2026 synthesis around a fluid model, while preserving the framework's operational, geometric, gauge, particle and cosmological branches. The organising rule is predictive: do not erase a difference that an admitted future experiment can reveal. An exactly solvable, spreading and rotating shallow-water dome makes this rule concrete. The same solution links horizontal size, depth, rotation, material history and wave speed; a deliberately incomplete inference model gives a different estimate of the same later expansion rate. Further calculations reproduce a phase-sensitive Navier--Stokes example, the 240-root carrier spectrum, a conditional compact-group gap expression and the specified DM-H1 Higgs-portal benchmark. Quantum measurement, gauge holonomy, gravity, chemistry and biological organisation are then compared through transport, internal orientation, response and memory. The proposed unification is a shared method for constructing faithful descriptions, not an identification of all fields with ordinary water. Its scientific programme is to recover domain-specific dynamics and measured observables from the smallest state that retains the distinctions those observables require.

## How to read this paper

Read the shaded water paragraphs first. They explain the physical object without requiring equations. The main text then gives the precise connection. The technical methods contain derivations, numerical checks and the parts of the original manuscript that need more machinery than the shallow-water picture.

> **The entire idea in ordinary words.** Watch a pond. A ripple moves across it. A leaf moves with it. A scratch on a measuring stick stays after the ripple has passed. To explain the next thing that happens, we must keep the right information about all three. A photograph may be enough for one question and not enough for another. Distinction Mechanics asks us to keep what the next question needs, and leave out only what makes no difference.

## What has been done in this edition

The supporting program executes 26 algebraic or numerical checks. They include an independent ordinary-differential-equation check of the exact puddle solution, its conserved quantities, a Navier--Stokes phase pair, the $E_8$ vertex spectrum, cycle-spectrum moments, a Higgs width, Bell-correlation benchmarks, delay-based geometry reconstruction and a reaction--diffusion instability. These checks have different scopes; a finite calculation is not a proof of every continuum or microscopic claim.

This is a new explanatory synthesis, not a replacement of the source manuscript's completion standard. A branch is identified as a calculation, an inherited result, a model definition or a research target where that distinction matters. The complete source-to-section map appears in Method G.

# Part I / The physical story --- Keep the difference that changes the next answer

> **The water picture.** Two ponds can look the same from far away. One is quietly moving to the left and the other to the right. Drop a leaf into each. Now they do different things. The picture was the same; the useful physical state was not.

A distinction is a difference that can matter to a stated experiment. A retained distinction is one that remains available to affect a later answer. This is the core of Distinction Mechanics, not a new substance added to the water. The source manuscript makes the rule exact through future-equivalent states and reductions that preserve their predictions \[D1, D2\].

Call two detailed states $x$ and $y$. Let $F_w$ mean an allowed sequence of physical interventions, and let $q$ be the readout. They can share one compressed description only when 

$$
q(F_w x)=q(F_w y)\quad\text{for every allowed }w.
$$

For random or quantum outcomes, equality means equality of the full predicted probability distributions. It is not merely equality of their averages. Here $=$ means that the admitted readout cannot distinguish the two cases; it does not mean that their microscopic descriptions must be identical.

This is a powerful compression rule. It does not demand a recording of every event that ever occurred. If the present state already contains everything needed for the future task, the extra historical labels can be discarded. If not, additional physical memory must remain. The relevant distinction is between a *complete predictive present* and a *coarse snapshot*, not between all present-state physics and all history-based physics.

Within the terminology developed in this conversation, a *past-like path* is a retained history and a *future-like path* is an admissible continuation. These are DM labels, not new categories replacing timelike and lightlike vectors in relativity. Levitas names the available alternatives; Gravitas names the constraint carried by what is retained. A physical gravitational field additionally needs a source and a geometrical response law.

## Three rules for one small model

Keep the state variables that affect later questions. State how those variables evolve. State how an apparatus reads them. These three ingredients prevent a small model from becoming a collection of suggestive names. Density alone does not determine a flow. A swirl drawing alone does not determine a quantum state. A count of records alone does not determine an energy in joules.

The rest of the paper applies this same discipline at every scale. The aim is to make explanations smaller without making the predictions poorer.

# Part I / The visible machine --- One puddle that spreads and turns

> **The water picture.** Imagine a very shallow mound of water spreading across a flat surface. Put a few tiny leaves on it and give the water a gentle turn. The leaves move outward and sideways. As the puddle gets wider, it gets thinner. Its amount of water does not change.

We use a reduced fluid equation appropriate to a thin layer, with gentle surface slopes and long surface waves. Let $d$ be water depth, $\mathbf u$ the horizontal velocity, $g$ gravitational acceleration and $t$ ordinary laboratory time. On a flat bottom, the ideal, unforced shallow-water equations are 

$$
\begin{aligned}
\partial_t d+\boldsymbol\nabla\cdot(d\mathbf u)&=0,\\
\partial_t\mathbf u+(\mathbf u\cdot\boldsymbol\nabla)\mathbf u&=-g\boldsymbol\nabla d.
\end{aligned}
$$

The first equation conserves water. The second says that a parcel changes its motion because the surface height changes across the puddle. $\partial_t$ means change at a fixed location; $\boldsymbol\nabla$ measures change from place to place. Following the moving parcel adds the transport term $(\mathbf u\cdot\boldsymbol\nabla)\mathbf u$.

For an exact solution of these reduced equations, give the surface a dome rather than assuming it is flat while also assigning it a pressure gradient: 

$$
d(r,t)=d_c(t)-\tfrac12 b(t)r^2,\qquad
u_r(r,t)=H(t)r,\qquad u_\phi(r,t)=\Omega(t)r.
$$

Here $r$ is horizontal distance from the centre; $d_c$ is centre depth; $b>0$ is the dome's profile coefficient; $H$ is the spreading rate; and $\Omega$ is the angular turning rate. The wet edge is where $d=0$. Both $H$ and $\Omega$ have units of inverse seconds. This $r$ is a distance, not the unrelated golden partition ratio used later.

Substitution gives four linked evolution laws: 

$$
\dot d_c=-2Hd_c,\quad \dot b=-4Hb,\quad
\dot\Omega=-2H\Omega,\quad \dot H=\Omega^2-H^2+gb.
$$

A dot means the rate of change with laboratory time. These laws are consequences of the selected water model. No cosmological force was inserted.

![One exact reduced-model solution at four times. The initial radius is 1 m and centre depth 10 mm. The surface gets wider and shallower; its volume remains 15.708 litres. The vertical axis is greatly exaggerated relative to the horizontal axis.](figures/puddle_profiles.png)

## One scale determines four changes

Let $a(t)$ be the ratio of current horizontal size to its initial size, so $a(0)=1$. Then 

$$
R=R_0a,\qquad d_c=\frac{d_{c0}}{a^2},\qquad
b=\frac{b_0}{a^4},\qquad \Omega=\frac{\Omega_0}{a^2},\qquad H=\frac{\dot a}{a}.
$$

The subscript $0$ means the starting value. Twice the radius means four times the area, one-quarter the centre depth and one-quarter the turning rate. This is dilution of rotation by spreading, not disappearance of the parcel's identity.

For this dome the answer can be written without a numerical solver: 

$$
a(t)=\sqrt{1+2H_0t+(H_0^2+\Omega_0^2+gb_0)t^2}.
$$

Method A proves the result and checks it against an independent integration. It is exact for the shallow-water equations in the wet interior and their moving-edge mass balance. Viscosity, surface tension, a finite wall, contact-line physics and breaking waves would require additional terms; it is not an exact account of every real puddle.

![Calculated parcel histories in the same solution. Each curve follows one parcel, not a separate force. Dots mark starting positions; arrows show forward travel. The dashed circles mark the initial and final wet edges. This diagram is not a drawing of photon trajectories or the shape of the universe.](figures/puddle_paths.png)

# Part I / Paths and clocks --- A ripple, a leaf and a clock are not the same thing

> **The water picture.** A ripple can cross the pond while a leaf hardly moves. A leaf can drift around while no ripple is present. A camera can keep a record of either. We need separate words because these are separate jobs.

The water model has *material paths*: routes followed by parcels. It also has *signal paths*: routes available to small disturbances. For sufficiently long, small-amplitude shallow-water waves, their local speed relative to the water is $c_w=\sqrt{gd}$. The letter $c_w$ is a water-wave speed, not the vacuum speed of light. It changes when water depth changes.

At short enough scales compared with changes of the background, a wave packet moves approximately as 

$$
\frac{\mathrm d\mathbf x}{\mathrm d t}=\mathbf u+c_w\mathbf n,
$$

where $\mathbf n$ is its chosen unit propagation direction relative to the fluid. Small surface disturbances have a family of possible signal directions. A passive leaf in a specified deterministic velocity field instead has one path fixed by its initial position. The dashed alternatives in a causal diagram must therefore refer to possible signals or changed preparations, not arbitrary choices made by an unforced leaf.

If the medium is at rest, uniform and isotropic, a pulse gives a circle in a two-dimensional surface and a sphere in a three-dimensional medium. An internal observer's sky is a sphere of directions. Neither statement establishes a spherical outer edge of the universe. Variable depth, flow and curvature deform equal-travel-time surfaces.

## Time as order, and time as a measurable interval

The DM interpretation attaches past-like labels to recorded paths and future-like labels to admissible continuations. It can place ordering before numerical clock readings. But ordering alone does not say whether an interval lasts a nanosecond or a year. A clock must be a physical comparison with a calibrated rate \[D1, D6\].

Counting arbitrary steps is not sufficient: dividing a calculation into ten steps instead of five must not make the physical duration double. The source manuscript therefore requires an additive, refinement-invariant age ledger. In plain language, splitting one journey into smaller written pieces must leave its measured total duration unchanged.

For expanding water, $N=\ln a$ is a useful expansion record and $\mathrm d N=H\mathrm d t$. It is not a universal clock: at $H=0$ the water may still oscillate, rotate and age. Thus $H^{-1}$ is an expansion timescale where $H\ne0$, not the origin of all time.

![Turning and spreading are different rates. In this solution the angular rate falls continuously, while the fractional spreading rate initially rises and then falls. A single clock records both. Their coexistence does not require identifying rotation with time.](figures/puddle_rates.png)

## The helical picture

A measured phase $\theta$ returns to the same angular value after a full turn. An independently retained clock reading need not return. The state $(\cos\theta(t),\sin\theta(t),t)$ is therefore drawn as a helix when the phase rate is constant. This is a useful representation of recurring phase plus an unwrapped record. It does not prove a circular path in space, a closed timelike curve or an extra dimension. The paper's exact rotating puddle gives curved histories with a *changing* angular rate, so its accumulated angle is not automatically a constant-pitch spring.

# Part I / The meaning of a record --- A photograph is not always enough

> **The water picture.** Put a hidden spring under a floating toy. In two photographs the toy sits at the same height. In one case the spring is stretched; in the other it is squeezed. Let go. The photographs match, but the next movements do not.

This is the framework's most transferable insight. The right state is not necessarily the most detailed photograph. It is the smallest description that still predicts the questions being asked. The retention atlas gives examples from hysteresis, fracture and local versus joint quantum readouts \[D2\].

An elementary exact model makes the issue visible. Let $x$ be a visible displacement and $z$ an unobserved internal state. Choose dimensionless rates and write 

$$
\dot x=-0.5x-z,\qquad \dot z=x-0.2z.
$$

These are specified coupled relaxation equations, not an inferred law of every material. Start both systems at $x=0$, with $z=+1$ in one and $z=-1$ in the other. The first derivatives of $x$ are then $-1$ and $+1$. The difference is already a physical prediction.

![A missing variable becomes a missing future. Both visible readings begin at zero. Opposite hidden preparations yield different subsequent readouts under the same equations. These are calculated trajectories, not experimental data.](figures/memory.png)

Eliminate $z$ algebraically and the equation for $x$ acquires an integral over its earlier values. Keep $z$ and the same dynamics is local in the enlarged state. A memory kernel and an extra internal variable can therefore be two ways of retaining the same predictive information. Method B derives this explicitly.

This connects the source manuscript's environmental-inertia and Master Readout branches to fluid modelling. It also supplies a test: construct two preparations with the same proposed reduced state. If an admitted future readout distinguishes them, that reduction failed. No universal history weight or new force is needed to make this test work.

## Memory is not identical to entropy

A record can preserve useful correlations while a surrounding system dissipates energy. Entropy production measures irreversibility in a specified thermodynamic model; it does not count all memories or all events. Fine-grained quantum entropy, thermodynamic entropy and a stored bit must not be silently assigned the same symbol or units. Trajectory-level thermodynamics makes the relevant balances explicit \[19\].

A non-dissipative rotation can wind with no bulk viscous heating. A stretched viscous fluid can produce heat without keeping a readable diary of every turn. In DM language, *record retention* and *irreversible loss* are different physical roles, even when one process contains both.

# Part II / Turbulence --- Navier--Stokes: stretching against smoothing

> **The water picture.** Pull a turning ribbon of water longer and thinner. Its turning can become more concentrated. Water's internal friction tries to smooth sharp changes. The hard question is whether concentration can outrun smoothing in the exact equation being studied.

For an incompressible Newtonian fluid, the velocity $\mathbf u$ obeys 

$$
\partial_t\mathbf u+(\mathbf u\cdot\boldsymbol\nabla)\mathbf u
=-\rho^{-1}\boldsymbol\nabla p+\nu\Delta\mathbf u+\mathbf f,\qquad
\boldsymbol\nabla\cdot\mathbf u=0.
$$

Here $\rho$ is mass density, $p$ pressure, $\nu>0$ kinematic viscosity and $\mathbf f$ force per unit mass. $\Delta$ is the sum of second spatial derivatives. Its positive coefficient in this equation produces smoothing. Taking the curl gives the vorticity $\boldsymbol\omega=\boldsymbol\nabla\times\mathbf u$ and, for constant density, 

$$
D_t\boldsymbol\omega=(\boldsymbol\omega\cdot\boldsymbol\nabla)\mathbf u+\nu\Delta\boldsymbol\omega+\boldsymbol\nabla\times\mathbf f.
$$

The first term stretches existing vorticity. Stretching without circulation need not create a vortex; rotational topology cannot be inferred from elongation alone.

## The DM calculation: keep the phase

The recovered unforced periodic notes study the energy, its first spatial-derivative measure and its second-derivative measure, called $E_0,E_1,E_2$. They then subtract the best multiple of the velocity from its Laplacian response. The remainder is a spectral mismatch $D$, defined precisely in Method C. It obeys 

$$
D^2=E_2-\frac{E_1^2}{E_0},\qquad
S=-\langle w,N(\mathbf u)\rangle.
$$

$S$ is integrated vortex stretching, $w$ the residual and $N$ the incompressible nonlinear transport term. The exact cancellation says that stretching reads the residual, not just total energy \[D3, D4, 2\].

The crucial example is even simpler to describe. Two smooth velocity fields have the same entire energy spectrum but opposite stretching because their Fourier phases differ. We recompute that example here. A spectrum says how much is present at each spatial scale; it does not say how the patterns line up.

![The verified phase pair has the same energy spectrum and opposite stretching. This is a direct failure of a spectrum-only predictive state, not a singularity. Both chosen flows belong to a globally smooth special family.](figures/ns_phase.png)

## The precise continuation target

The notes prove smooth continuation if the accumulated positive-alignment defect is finite. They do not obtain its necessary all-data bound from the scalar summaries. Keeping relative phase is thus a concrete instruction for the next estimate, not a replacement for it. Method C states the conditional theorem and the counterexample to universal instantaneous contraction.

> **Status checked on 29 September 2026.** A new smooth-forced Navier--Stokes blow-up construction was announced in September 2026. Its stated theorem starts from rest and uses a smooth compactly supported force. CMI's 11 September notice described an apparent settlement and an evaluation process still to follow. The source calculations presented here address the *unforced periodic* continuation problem; they neither verify nor refute that announced proof. We do not reuse the older blanket label "unsolved" for every version of the problem \[3, 4\].

Real water also stops being accurately described as a smooth continuum near molecular scales. That physical limitation is not, by itself, a bound on the ideal continuum equation. The mathematical problem must be analysed under its stated assumptions; a molecular cutoff defines a different model.

# Part II / Measurement --- The ripple and the click

> **The water picture.** A ripple is spread across the pond. A little switch can click at one place when water reaches it. The click is a local record. It is not a tiny photograph of the entire ripple. But a water switch alone does not explain everything a photon counter does.

This preserves the initial geometric idea without turning a detector's limited view into an unsupported explanation of quantisation. A finite apparatus has a response in space and time. Its duration, aperture, bandwidth and physical coupling decide what information survives in the recorded result. A short local readout need not reconstruct a trajectory. Conversely, a detector can retain a time series rather than a single endpoint.

For an ideal balanced two-path photon experiment, the source manuscript gives 

$$
P_+=\tfrac12\bigl[1+\operatorname{Re}(e^{i\delta}\gamma)\bigr].
$$

$P_+$ is one output probability, $\delta$ the relative phase and $\gamma$ the overlap of states that could record which path was taken. The final event is local, but its probability depends on the relation between both alternatives \[D1\]. Local detection does not imply that interference information was absent at the output. In particular, the output's local intensity can already contain the cross term formed during recombination.

## What "space versus time" can measure

An apparatus length $L$ and a response duration $T$ define a dimensionless ratio $\chi=cT/L$, where $c$ is the vacuum signal speed. This compares a duration with a light-crossing time. It does *not* itself assign probabilities to spatial and temporal information, and $\chi=1$ is not a universal particle--wave threshold. Which length and which duration enter must be tied to a specific instrument.

For a time-dependent measured signal $I(t)$, a top-hat integration window of duration $T$ attenuates a sinusoidal modulation at angular frequency $\omega$ by $\sin(\omega T/2)/(\omega T/2)$. This is a derived averaging effect. It must not be confused with a universal attenuation of optical interference: a steady interferometer can convert optical phase into a stationary intensity difference that survives a long integration.

## The quantum-fluid bridge

For a nonrelativistic scalar particle of mass $m$, write the wavefunction as 

$$
\psi=\sqrt n\,e^{iS/\hbar},\qquad \mathbf v=\frac{\boldsymbol\nabla S}{m}.
$$

$n$ is probability density, $S$ a phase action and $\hbar$ Planck's constant divided by $2\pi$. The Schrödinger equation becomes a continuity equation plus a force equation with a quantum-potential term. This is a precise density-and-phase reformulation where its regularity and phase conditions hold; it is not ordinary water with quantum behaviour obtained for free \[7\].

A photon is not a massive scalar Schrödinger particle, so its field and polarisation require the electromagnetic machinery given later. This keeps the fluid lens useful without changing the type of the object midway through the calculation.

# Part II / Joint states --- Two records can belong to one experiment

> **The water picture.** Two boats can feel the same wave. Their readings can be related even if the boats never talk. But quantum experiments ask for a very particular pattern of related answers. Drawing one big wave is only the beginning; the numbers still have to match.

The conversation's path-first viewpoint is retained: the two arms have different physical routes, environments and histories, and each apparatus makes a local record. No Bell inequality assumes those routes are physically identical. Nor does the inequality require that a detector know the source exists before interaction.

For a specified entangled-photon preparation, the quantum correlation of linear-polarisation outcomes is 

$$
E(a,b)=\cos[2(a-b)],
$$

where $a,b$ are analyser angles and $E$ is the average product of the two $\pm1$ results. Other Bell states change signs or reference conventions. This benchmark uses the joint quantum state; it is not derived here from classical shallow water.

![A quantitative target for any proposed relational-fluid account of this Bell preparation. Agreement with a verbal account of "one relation, two records" is not yet agreement with this complete setting-dependent curve.](figures/bell_curve.png)

The CHSH combination uses four angle pairs. Every deterministic local assignment has magnitude at most 2; the quantum benchmark reaches $2\sqrt2$. A mixture of local assignments, even ones carrying elaborate classical histories, stays within the same bound when the Bell assumptions hold. The companion program enumerates all sixteen assignments and evaluates the quantum benchmark \[8, 9, 10\].

The familiar quantum CHSH-game success probability is about $85.36\%$. That is not a measured statement that the apparatus weights space by $85\%$ and time by $15\%$. A proposed timing or sampling explanation must specify its trial selection and predict all settings together.

The fluid programme can retain a genuinely quantum, nonseparable state as part of its state space. That is compatible with the framework's insistence on joint relations, but then the quantum state and its measurement law are retained physical machinery, not a result obtained from classical locality by renaming paths. Method D.4 gives the elementary bound and the exact benchmark. This is a calibration of the proposal, not a reason to abandon path-based description.

# Part II / Connections and loops --- Yang--Mills: remember how the arrows turned

> **The water picture.** Carry a tiny arrow around a loop in the water. At each step, use a local rule to turn it. You may come home with the arrow pointing differently. The route has left something in the arrow, even though its position is back where it started.

A gauge connection is a rule for comparing internal states at different locations. The net comparison around a closed route is a holonomy. An ordinary visible swirl concerns movement in physical space; gauge transport concerns an internal orientation. Water carries the picture, while the mathematical state specifies which kind of orientation is being transported.

For a matrix-valued connection, a path $\gamma$ carries a path-ordered transport operator $U_\gamma$. Neighbouring transport operations need not commute: doing one and then another can differ from doing them in reverse. The corresponding curvature is schematically 

$$
F=\mathrm d A+A\wedge A,
$$

with the coupling absorbed into the connection $A$. $\mathrm d$ takes a spatial/spacetime derivative and $\wedge$ combines differential forms with matrix multiplication. The nonlinear term retains noncommuting order. It is not present for a single Abelian phase in the same way.

This is the source manuscript's Logical Action in a concrete setting: do not discard path ordering, loop data, gauge constraints or a topological sector that a future comparison can read \[D1, D5\]. Method D demonstrates order dependence with finite rotations, and then states what must additionally be retained in a quantum gauge theory.

## The mass-gap question in simple terms

Think of a drum's smallest non-silent note. A quantum mass gap is an analogous separation between the vacuum and the lowest physical excitation energy, but in an infinite-volume quantum field theory rather than a finite drum. It is not simply the damping rate of a water ripple or the lowest frequency allowed by a small container. The Clay target requires a nontrivial four-dimensional quantum Yang--Mills theory and a positive physical gap \[5\].

Your earlier construction supplies a carefully specified compact-group heat-kernel representative. Under its retained-neighbour and Poincaré assumptions it gives a positive dimensionless lower bound. We re-evaluate the $SU(3)$ expression: 

$$
\Delta_{\rm model}\ell_{\star}\ \ge\ 0.1081260925
\quad (\hbar=c=1).
$$

$\ell_{\star}$ is the chosen physical block scale. The product is dimensionless in the stated units. This is a concrete result for the specified construction, not an absolute energy selected by the number alone \[D5, 6\].

The decisive next connection is equality, or sufficient spectral domination, between that representative and the actual pure Yang--Mills continuum measure while preserving the vacuum, positivity and observables. The water lens identifies the object to protect: the slowest physical non-vacuum mode, through every change of scale.

# Part II / Geometry --- How a flow can become a ruler

> **The water picture.** Try sending a ripple upstream and downstream. It takes different times. Someone who only sees the ripples can learn about the current by comparing those journeys. The journeys become a way to read the medium.

This is the experimentally concrete side of Simplics: use travel delay, arrival direction and phase or polarisation transport as relational data, then reconstruct a geometry. A grid of labelled positions is a useful representation of those data, not necessarily the starting object \[D6\].

In the included synthetic test, twelve points are first generated in three dimensions. Their pairwise light-travel delays reconstruct those separations numerically using classical distance geometry. This recovers the dimension encoded in the supplied data; it does not prove that nature must have three spatial dimensions. The earlier Simplics paper also joins Shapiro delay and gravitational deflection as two readouts of one gravitational source parameter.

## The exact acoustic connection

For an inviscid, barotropic, irrotational background fluid, the linear sound-potential equation can be written as a scalar wave equation in an effective Lorentzian metric. Up to a positive factor, its line element has the form 

$$
\mathrm d s_{\rm ac}^{2}\propto
-(c_s^2-|\mathbf u|^2)\mathrm d t^2-2\mathbf u\cdot\mathrm d\mathbf x\,\mathrm d t
+|\mathrm d\mathbf x|^2.
$$

$c_s$ is the local sound speed. The equation says exactly which perturbations can travel where. It provides a rigorous analogue of causal cones and horizons \[11, 12\].

Our rotating puddle has vorticity. It therefore cannot automatically borrow this single scalar-potential equation as its complete perturbation theory. Its local long-wave characteristics remain useful, but a full calculation must keep the coupled depth and velocity perturbations. Conditions are part of a theorem's machinery.

## From path mismatch to gravity

Two journeys can disagree because of a current, a refractive material, a push or gravitational curvature. Calling every disagreement gravity would erase the distinction needed to tell those causes apart. In GR, neighbouring freely falling histories give a controlled curvature measurement through geodesic deviation. Their relative acceleration is determined by the Riemann tensor \[13\].

Thus DM's "mismatch in traversal" becomes a testable gravitational statement when the paths, transport rule, source and non-gravitational forces have been specified. The Levi--Civita connection is the metric-compatible transport rule for both timelike matter and null light paths; it is not a light-only connection. Causal light cones determine conformal shape, while scale requires additional physical comparisons. Full Einstein dynamics is not obtained merely by constructing an acoustic metric.

## Gödel's useful separation

Gödel's original solution combines rotating dust and a cosmological term. It is stationary, not an expanding radiation-dominated universe. It demonstrates that local forward-directed causal motion need not furnish one global increasing time coordinate. A turning water flow illustrates the kinematic idea of a rotating congruence, not Gödel's complete metric or closed timelike curves \[14\].

The useful synthesis is therefore: light probes causal shape; material clocks compare proper durations; rotation supplies an orientation history; physical records make some of that history later readable. These roles connect without being identical.

# Part II / Expansion --- The Hubble question: compare the same later universe

> **The water picture.** Measure a puddle today. Or measure it earlier, use a rule to predict today, and compare the two answers. If the rule forgot a swirl, the prediction can be wrong even when the earlier measurement was right. Both methods must aim at the same day.

A Hubble parameter is a fractional expansion rate, $H=\dot a/a$. In our water model it measures changing horizontal separations. In homogeneous cosmology it measures the scale factor's change in proper cosmic time. The same definition does not make the underlying dynamics identical.

The cosmological Hubble tension compares estimates of the *same present-day* parameter $H_0$, obtained using different data and physical inference. It is not the discovery that an earlier universe had a different expansion rate. For fixed historical benchmarks, Planck's base-$\Lambda$CDM analysis gives $67.4\pm0.5$ and the 2022 SH0ES analysis gives $73.04\pm1.04$ in km s$^{-1}$ Mpc$^{-1}$ \[15, 16\]. These are dated benchmarks, not a comprehensive September 2026 data review.

## An executed inference experiment

Take the same initial depth, radial flow and clock in the exact puddle. The complete model retains its starting rotation. A restricted model sets that rotation to zero, despite using the same initial depth and outward velocity. Compare their predicted $H$ at one second, not at different times: 

$$
H_{\rm complete}=0.264804\ \mathrm{s}^{-1},\qquad
H_{\rm restricted}=0.217750\ \mathrm{s}^{-1}.
$$

The difference is $21.61\%$ relative to the restricted result for the chosen parameters. It was not tuned to the cosmological discrepancy. Restoring the omitted rotation restores the complete solution.

![A same-epoch comparison. The two curves differ because their evolution laws retain different information. Two correctly calibrated methods using the same complete water model agree. This is an inference demonstration, not a fit to the Hubble tension.](figures/inference_bias.png)

A cosmological version must identify a particular missing source, stress, transport or readout term and fit its effects to CMB, BAO, supernovae, lensing and other observations with one parameter set. A phase-space vortex cannot be inserted into the ordinary spacetime Raychaudhuri equation without deriving the stress or geometrical coupling that makes it participate.

The source manuscript already contains a probe-conditioned Hubble ansatz. It remains an explicit hypothesis about complete observational pipelines, not several physical expansion rates. The water calculation supplies a clearer laboratory question: which state variable was omitted, and do independent measurements of that variable repair the prediction? \[D1\]

## Why increasing total load can have different effects

For a separately conserved homogeneous component with total energy $W\propto a^q$ in volume $V\propto a^3$, the adiabatic balance $\mathrm d W=-p\mathrm d V$ gives $p=-(q/3)W/V$. Consequently $q=3$ gives constant energy density and $w=p/\epsilon=-1$, where $\epsilon=W/V$. This follows only under the specified conservation law. Pumping energy into water introduces a source term and does not automatically create vacuum pressure.

Positive mixtures of dust and radiation keep their pressure between the component pressures; relabelling their fractions cannot generate $w=-1$. This restriction is already present in the full DM manuscript. Deriving a new negative-pressure component requires its own action or constitutive law, not the blanket metaphor \[D1, 13\].

# Part III / The complete framework --- From a water picture to the full DM machine

> **The water picture.** A drawing of water pipes tells us which pools are connected. It does not tell us what each pool contains, how the valves behave or which things can pass through. A small map becomes a working machine only after those rules are supplied.

The original manuscript contains more than the puddle model. Its exact-copy rule, internal carrier, gauge fields, particle member, source tests, vacuum analysis and observational limits must survive the rewrite. They are not replaced by the single word "flow" \[D1\].

## The golden copy rule

A specified memory-one update adds present resolution and retained context to make the next resolution; the previous resolution becomes the next context. Its two-by-two matrix is $\bigl(\begin{smallmatrix}1&1\\1&0\end{smallmatrix}\bigr)$. Its positive eigenvalue is $\varphi=(1+\sqrt5)/2$. Within that copy model, the derived two-side mixing ratio is $r_g=1/(2\varphi)$. We use $r_g$ here to distinguish it from a radial distance.

The three structural weights are 

$$
(W_L,W_B,W_M)=((1-r_g)^2,\,2r_g(1-r_g),\,r_g^2)
\simeq(0.477458,0.427051,0.095492).
$$

They sum to one. They specify propagation, mixed and retention roles in the declared construction. They are not automatically cosmic density fractions, photon probabilities or masses. The source paper's Markov and coherent walks explicitly show that the same one-step weights can lead to very different later transport because their composition rules differ.

## The internal carrier is a network, not ordinary space

A selected binary coding construction produces the $E_8$ lattice and its 240 shortest root vectors. Connect root labels by their stated inner-product rule. The graph has degree 56, 6,720 edges and 60,480 triangular faces. Its Laplacian spectrum is 

$$
0^{(1)},\quad28^{(8)},\quad48^{(35)},\quad58^{(112)},\quad60^{(84)}.
$$

The superscripts count independent modes with each eigenvalue. We independently rebuild the root graph and verify these finite data. They organise an internal space of comparisons. They do not say that physical space has 240 directions, that a root label is a detected particle, or that the graph alone fixes every field equation.

The pipe analogy becomes exact for linear transport on the graph: a Laplacian measures differences between linked sites. It remains an analogy for the choice of a microscopic gauge theory. The continuum, a finite graph, a quantum tensor product and a Lie algebra are distinct state spaces.

## DM-H1: one specified interacting member

DM-H1 keeps the conventional visible chiral gauge sector and an additional $U(1)^{240}$ hidden sector. They share a metric and a Higgs--cycle interaction. Abelian graph fields are not renamed into non-Abelian gluons. The theory states its group, fields, action, parameters and low-energy perturbative domain \[D1\].

Water language makes the organisation intuitive: there is a visible network, an additional internal network, a specified valve connecting them, and one common account of energy and stress. The actual valve is a gauge-invariant Higgs portal, not literal fluid exchange. Method E retains its field dictionary and central predictions.

![The ten inherited cycle levels, evaluated at the source manuscript's chosen DM-H1 benchmark. Height counts independent scalar modes; horizontal position is their mass. The width calculation uses every open level. This is a model spectrum, not a measured particle discovery.](figures/portal_spectrum.png)

At that benchmark, the extra Higgs width is $0.0911844$ MeV and its branching fraction is $2.17562\%$. These values are reproduced in the new script. They are not outputs of the shallow-water equation and do not determine the cosmological abundance of the hidden sector. Their value to the fluid-first exposition is that they show what a complete physical connection requires: a specified interaction and a calculable observable.

# Part III / Across science --- Chemistry, life and information: change plus transport

> **The water picture.** Put two colours in water. They spread. Now imagine the colours can change each other: one helps make more of the other, while another slows it down. Some patterns grow and others fade. Movement and change together can make spots, stripes and waves.

A species concentration $c_A$ can be carried, diffuse and react. An elementary continuum equation is 

$$
\partial_t c_A+\boldsymbol\nabla\cdot(c_A\mathbf u)
=D_A\Delta c_A+R_A(c_1,c_2,\ldots).
$$

$D_A$ is a diffusion coefficient and $R_A$ a specified production-minus-consumption law. The subscript $A$ labels a species, not an observer. Diffusion alone tends to smooth a concentration. Coupled reactions and unequal diffusion can destabilise a uniform mixture, selecting a pattern scale. Turing's mechanism and active-matter hydrodynamics give established forms of this idea \[17, 18\].

The companion calculation checks a two-species linearisation. Its uniform reaction state is stable, yet a range of nonzero spatial wave numbers grows when diffusion is added. This is a calculation of pattern onset, not a simulation of a living organism.

![A selected reaction--diffusion system is stable for the uniform mode at the left, but some nonuniform modes have positive growth rates. The chosen coefficients are dimensionless. Positive growth identifies a pattern instability; nonlinear saturation would be a separate calculation.](figures/pattern_instability.png)

Cells, tissues and organisms add energy use, internal regulation, molecular specificity and reproduction. Hydrodynamic variables can describe collective movement; reaction networks can describe selected chemical processes. Neither class alone derives life, evolution or consciousness. A successful biological compression must predict an independent response---for example, how a prepared or trained system reacts to a later perturbation---rather than merely draw a cell-shaped vortex \[18, D2\].

## Materials and information

Elasticity adds a deformation variable to track how a solid is strained. Viscoelasticity adds relaxing stress or memory. Plasma models retain electric and magnetic fields as well as matter transport. Statistical models retain probability currents instead of pretending probability density is a literal mass density. These are related equation structures with different units, conservation laws and readouts.

A word and a planet can both be discussed as persistent relational structures. That is a comparison of organisation, not a numerical equivalence between semantic weight and gravitational mass. To measure kilograms or curvature, the source and coupling must be physical. DM's predictive criterion tells us when a language, memory or field description is faithful; it does not erase the distinctions between their media.

## Why a common fluid grammar is still useful

Across these domains, the same questions recur: what is conserved; what can move; how does it respond; which internal orientations matter; and what information survives? Hydrodynamics is especially universal for long-lived, long-wavelength variables \[1\]. The common grammar explains how to organise a theory. The constitutive law---the rule for stress, reaction or response---still carries the domain-specific physics. Counting only the grammar while hiding all complexity in that law would not be genuine compression.

# Part III / Returning to light --- Can massless light be fluid-like as a whole?

> **The water picture.** One small push can point one way. Two equal pushes can point opposite ways. The pushes do not disappear, but their total direction can cancel. Light can also carry energy while the momentum of the whole collection cancels.

The final tangent can now be stated without introducing an unexplained "afterimage mass." Individual photons have zero rest mass. A collection of photons can nevertheless have positive *invariant mass* because total energy and total momentum combine differently. In a flat-spacetime system where they can be consistently totalled, 

$$
M^2c^4=E_{\rm tot}^2-c^2|\mathbf P_{\rm tot}|^2.
$$

For two photons of equal energy $E$ separated by angle $\alpha$, vector addition gives 

$$
Mc^2=2E\,|\sin(\alpha/2)|.
$$

Parallel momenta give zero collective invariant mass; opposite momenta give $2E/c^2$. No individual photon gained rest mass. A stored detector afterimage belongs to the detector and its environment; its energy must be counted there, not as a duplicate contribution to the vanished photon.

![A geometric collective-mass result. The vertical quantity is rest energy of the pair divided by its total energy. It depends on the angle between momenta, not on how long someone remembers the light. The calculation does not require rotation or confinement.](figures/light_collective_mass.png)

## Three precise meanings of fluid-like light

A coarse radiation field has energy, momentum flux and stress. An isotropic radiation gas has pressure $p=\epsilon/3$, where $\epsilon$ is energy density. Its gravitational effect follows from its complete stress tensor, not from rest mass alone. It is not a negative-pressure dark-energy component \[13\].

Electromagnetic fields also admit a compact complex-vector formulation. With $\mathbf F=\mathbf E+ic\mathbf B$ in vacuum, Maxwell's equations become $i\partial_t\mathbf F=c\boldsymbol\nabla\times\mathbf F$ and $\boldsymbol\nabla\cdot\mathbf F=0$. This is a genuine shared mathematical language of propagation and curl, with electromagnetic constraints still retained \[20\].

Finally, engineered quantum fluids of light use optical confinement or diffraction and interactions supplied by a nonlinear medium. Their effective mass is a property of the engineered dispersion, not a measured vacuum photon rest mass \[21\]. This is the closest literal laboratory realisation of the fluid-light idea.

A self-confined rotating light structure would require an actual confinement or gravitational solution and a stability calculation. Winding alone does not supply inward force; centrifugal support presupposes a force balance. The constructive endpoint is stronger than the original metaphor: collective energy, momentum, stress and phase can already be calculated, so a proposed persistent light object has well-defined equations to satisfy.

# Part IV / The research programme --- The large questions, reduced to things to calculate

The water model provides a common place to begin, not a licence to declare every endpoint reached. The following map identifies the object, the useful calculation and the result that would distinguish an explanation from a resemblance. These are selected major targets spanning the conversation and source manuscript, not an exhaustive catalogue of all science.

  Question                       Water-first handle                                                         Required discriminator
  ------------------------------ -------------------------------------------------------------------------- ------------------------------------------------------------------------------------------------------------------
  Question                       Water-first handle                                                         Required discriminator
  Turbulence and regularity      Stretching, alignment and smoothing compete.                               A priori bounds for the selected PDE; distinguish forced, unforced and molecular models.
  Yang--Mills gap                Transport internal arrows around loops; preserve the slowest excitation.   A physical continuum theory and a uniform gauge-invariant spectral gap.
  Quantum records                A local receiver samples an extended relation.                             Born probabilities, instrument dynamics and the full interference law.
  Entanglement                   Two local records probe one joint preparation.                             All setting-dependent correlations and no-signalling; identify assumptions changed from a local classical model.
  Time and its arrow             Clock cycles, order and dissipative histories play different roles.        A refinement-invariant clock calibration and a thermodynamic account, not an arbitrary update count.
  Spacetime emergence            Signals reveal a causal geometry.                                          Recover cone structure, scale, dimension and dynamics from retained observables.
  Gravity                        Neighbouring free-fall histories compare curvature.                        One universal metric/stress coupling and measured tidal, timing and bending predictions.
  Black holes                    Signals may fail to travel upstream.                                       Distinguish analogue characteristics from Einstein dynamics and quantum evaporation.
  Hubble tension                 A missing flow variable biases a later prediction.                         One present-$H_0$ inference across data sets, including acoustic-ruler calibration and structure constraints.
  Dark matter                    Hidden modes carry energy and can cluster.                                 Abundance, stability, lensing and structure from the same particle action.
  Dark energy                    Total energy and pressure determine expansion response.                    Derive an actual negative-pressure source and its magnitude; positive routing is insufficient.
  Particle masses and spin       Internal patterns have spectra and transformation laws.                    Chiral representations, statistics, couplings and masses; a vortex drawing is not a fermion.
  Matter--antimatter imbalance   Reactions can move populations out of equilibrium.                         Specified symmetry violation, charge evolution and quantitative relic abundance.
  Life and complex patterns      Transport and reaction amplify selected disturbances.                      Molecular kinetics, energy balance, reproduction and held-out predictive tests.
  Learning and memory            Different hidden preparations can share one readout.                       A future-response improvement that survives controls and generalises.

# Part IV / The whiteboard version --- What the whole paper says in one picture

::: center
> Predictive state → admissible continuation → transport and change → physical readout → a new predictive state.
:::

> **The water picture.** The ripple shows how a change can travel. The leaf shows how a piece can move. The arrow shows how a relation can turn. The mark shows what can remain. The next question tells us which of those things we must keep.

For the original photon question, the accurate short explanation is this:

> The interferometer preserves and combines phase relations across its paths. The detector makes a local, quantised record according to its interaction with the field. That record can depend on an extended interference geometry without containing a movie of the whole propagation. To say how much space and time it resolves, we must measure its response, not infer that ratio from the fact that it clicked.

For the wider framework, the compressed thesis is:

> Distinction Mechanics asks for the smallest physical state that still predicts every admitted future comparison. A fluid is a visible model of how such states move, mix, turn and leave records. The same method can organise many sciences, while each science must retain the laws that make its predictions true.

# Technical methods / A --- Exact water dynamics and its checks

## Domain, variables and approximation

The water is incompressible in three dimensions, but its depth-averaged *horizontal* velocity may have nonzero divergence. Vertical motion compensates horizontal spreading. We use a flat bottom, hydrostatic vertical balance, constant gravitational acceleration, negligible surface tension and no viscous or external-force term in the solved model. The boundary moves with the water. A fixed impermeable circular wall would not admit the same expanding solution.

All the following statements concern the reduced equations (2)--(3). A full three-dimensional solution with a realistic contact line has not been computed. The depth is positive inside $R(t)=\sqrt{2d_c/b}$ and zero at the moving edge.

## Derivation by matching the coefficients

For the axisymmetric fields (4), continuity reads 

$$
\begin{aligned}
0&=\partial_t d+\frac1r\partial_r(rdu_r)\\
&=(\dot d_c+2Hd_c)-\tfrac12(\dot b+4Hb)r^2.
\end{aligned}
$$

The constant and $r^2$ coefficients vanish separately. The radial material acceleration includes the centripetal term: 

$$
\partial_tu_r+u_r\partial_ru_r-\frac{u_\phi^2}{r}
=(\dot H+H^2-\Omega^2)r.
$$

The right-hand side of the radial momentum equation is $-g\partial_r d=gbr$. The azimuthal acceleration is $(\dot\Omega+2H\Omega)r$, with no imposed torque. These give (5) directly.

With $a(0)=1$ and $\dot a=Ha$, the depth, profile and spin laws integrate to (6). Define 

$$
C=\Omega_0^2+gb_0,\qquad K=H_0^2+C.
$$

$C$ and $K$ have units s$^{-2}$. The radial equation becomes 

$$
\ddot a=\frac{C}{a^3},\qquad
\dot a^2+\frac{C}{a^2}=K.
$$

Multiplying the second-order equation by $2\dot a$ proves the first integral. Differentiating $a^2$ twice then gives $\ddot{(a^2)}=2K$, yielding (7). The positive square root gives the regular spreading branch used in the figures.

The first integral is a conserved dynamical quantity. It is proportional to the model's physical energy once its volume and second spatial moment are included, not an additional energy species. Direct integration gives the volume 

$$
V_w=2\pi\int_0^R r\,d(r,t)\,\mathrm d r
=\frac{\pi d_c^2}{b}=\frac{\pi d_{c0}^2}{b_0}.
$$

The total shallow-water energy for constant density $\rho$ is 

$$
E_w=\rho\int\left(\frac{d|\mathbf u|^2}{2}+\frac{gd^2}{2}\right)\mathrm d^2x
=\frac{\rho V_wd_{c0}}{3b_0}\,K.
$$

Thus energy and volume both remain constant. Increasing radius is not an increase in the water's total mass.

## Material winding and its changing rate

Vorticity is $\zeta=(1/r)\partial_r(ru_\phi)=2\Omega$. A parcel initially at radius $r_0$ obeys $r(t)=a(t)r_0$. Its depth is $d(r(t),t)=d(r_0,0)/a^2$, hence 

$$
\frac{\zeta(t)}{d(r(t),t)}
=\frac{2\Omega_0}{d(r_0,0)}.
$$

This is the nonrotating-background potential-vorticity invariant of this ideal shallow-water solution. Its finiteness is asserted inside the wet region; the ratio diverges at the ideal dry edge where depth vanishes.

Integrating $\dot\phi=\Omega_0/a^2$ gives 

$$
\phi(t)-\phi_0=
\frac{\Omega_0}{\sqrt C}
\left[\arctan\frac{Kt+H_0}{\sqrt C}
-\arctan\frac{H_0}{\sqrt C}\right].
$$

The angle need not complete even one full turn for the chosen initial data. At late times $a\sim\sqrt K\,t$ and $\Omega\sim t^{-2}$. A constant nonzero $\Omega/H$ or a perpetual helical pitch would require different dynamics or forcing. It is not an identity of the freely spreading puddle.

## Numerical values and independent check

The selected inputs are $g=9.81$ m s$^{-2}$, $R_0=1$ m, $d_{c0}=0.010$ m, $H_0=0.1$ s$^{-1}$ and $\Omega_0=0.3$ s$^{-1}$. Therefore $b_0=0.020$ m$^{-1}$ and $C=0.2862$ s$^{-2}$. They define an example, not measured universal parameters.

::: center
    $t$ (s)   $R$ (m)   $d_c$ (mm)   $H$ (s$^{-1}$)   $\Omega$ (s$^{-1}$)
  --------- --------- ------------ ---------------- ---------------------
          0   1.00000      10.0000         0.100000              0.300000
        0.5   1.08354      8.51752         0.211320              0.255526
          1   1.22319      6.68360         0.264804              0.200508
          2   1.60773      3.86877         0.267874              0.116063
          3   2.06538      2.34423         0.231750              0.070327
:::

The program integrates the four coupled equations independently with `solve_ivp` and compares the result with the analytical formula at 1,201 times. It also checks constant volume, the energy integral and potential vorticity on four interior material paths. Tolerances and actual residuals are recorded in `data/verification.json`. This is numerical corroboration of the derivation, not its substitute.

## Causal-radius language

For a locally radial long wave, $\dot r=Hr\pm\sqrt{gd(r,t)}$. Where $Hr=\sqrt{gd}$, the inward characteristic has zero instantaneous coordinate radial speed. Since depth and flow vary with both $r$ and $t$, this surface is not generically $c_w/H$ for one global constant $c_w$, and it is not automatically an event horizon. An event horizon depends on complete future signal trajectories. This corrects the overly broad identification in the exploratory conversation.

# Technical methods / B --- Memory, measurement and temporal resolution

## Exact elimination of a hidden state

Consider the general linear pair 

$$
\dot x=-\alpha x-\beta z,\qquad
\dot z=\gamma x-\delta z,
$$

with real coefficients and a specified initial state. Integrating the second equation gives 

$$
z(t)=z_0e^{-\delta t}
+\gamma\int_0^t e^{-\delta(t-s)}x(s)\,\mathrm d s.
$$

The visible equation is therefore 

$$
\dot x(t)=-\alpha x(t)-\beta z_0e^{-\delta t}
-\beta\gamma\int_0^t e^{-\delta(t-s)}x(s)\,\mathrm d s.
$$

The full two-state dynamics is Markovian; the projected one-state description has a memory integral and an initial-hidden-state term. Dropping either can change the next prediction. This provides a minimal exact version of the source manuscript's response-kernel interpretation \[D1\].

The plot uses $(\alpha,\beta,\gamma,\delta)=(0.5,1,1,0.2)$ and $x_0=0$, with $z_0=\pm1$. Matrix exponentiation computes the two histories. All rates are dimensionless model values; no physiological or cosmological time calibration is implied.

## A finite readout needs a specified kernel

A linear readout of a classical field $O$ can be written 

$$
R=\int K(\mathbf x,t)O(\mathbf x,t)\,\mathrm d^dx\,\mathrm d t.
$$

The kernel $K$ includes coupling, window and normalisation. More general apparatuses are nonlinear or quantum instruments; the integral alone is not a universal measurement law. In particular, integrating field amplitude coherently and integrating intensity incoherently are different operations.

For $I(t)=I_0+A\cos(\omega t+\phi)$, an average centred at $t_0$ over width $T$ gives 

$$
\bar I_T=I_0+A\frac{\sin(\omega T/2)}{\omega T/2}
\cos(\omega t_0+\phi).
$$

This follows by integrating a cosine between $t_0-T/2$ and $t_0+T/2$. At $\omega T=0$, the ratio is defined by its limit 1. Increasing integration time suppresses sufficiently rapid modulation; it does not suppress a constant interference term by the same argument.

For a distributed absorbing detector with absorption coefficient $\alpha_D(s)$, the probability density of a first absorption at position $s$ is proportional to 

$$
\alpha_D(s)\exp\!\left[-\int_0^s\alpha_D(s')\,\mathrm d s'\right].
$$

It is not generally a uniform spatial average. Changing detector length may change absorption probability, bandwidth or environmental entanglement. Those changes must be modelled before attributing an effect to a new space--time balance principle.

## Realisation time is an operational threshold

A useful definition needs both a measurement task and a finite resolution. Let $p_Q(\cdot;t)$ be the outcome distribution of a chosen readout $Q$ at elapsed time $t$. With initial preparation fixed and detectability threshold $\epsilon>0$, define 

$$
\tau_R(Q,\epsilon)=\inf\{t>0:
D_{\rm TV}[p_Q(\cdot;t),p_Q(\cdot;0)]\ge\epsilon\},
$$

where $D_{\rm TV}(p,q)=\frac12\sum_i|p_i-q_i|$ for discrete outcomes. The set can be empty, giving no finite detection time for that task. This is a system-and-instrument quantity, not an assumed smallest spacetime grain.

For a coherent equal superposition of two energy levels separated by $\Delta E$, a full relative-phase cycle takes $T_\phi=h/\Delta E$. But an optimal state comparison can distinguish an orthogonal state after $h/(2\Delta E)$ in this simple two-level case. A full cycle returns the relative phase to its original value. Thus a period is not automatically the earliest realisation time. Atomic transition lifetimes, wave-packet durations and detector response times are further distinct quantities.

## Dissipation and an entropy ledger

For a Newtonian incompressible fluid at temperature $T_{\rm th}$, local viscous heating is $\Phi=2\mu S_{ij}S_{ij}$, where $\mu$ is dynamic viscosity and $S$ the symmetric rate-of-strain tensor. A locally affine three-dimensional volume-preserving extension with strain eigenvalues $(H,H,-2H)$ has $\Phi=12\mu H^2$. Solid-body rotation adds no symmetric strain.

The corresponding entropy production is $\Phi/T_{\rm th}$ per unit volume and time under the usual local-equilibrium treatment. To obtain total produced entropy, integrate over volume and time. Merely integrating a local production density along one path does not automatically give the entropy of an entire object. This is a dissipative extension, not a term included in the ideal puddle solution. Thermal conduction and boundary effects would add their own terms \[19\].

# Technical methods / C --- Navier--Stokes: the retained mismatch calculation

## The exact cancellation

Work on the mean-zero periodic domain $(\mathbb R/2\pi\mathbb Z)^3$ with unnormalised volume $V=(2\pi)^3$. Let $P$ be the projection onto divergence-free fields, $A=-P\Delta$ and $N(\mathbf u)=P((\mathbf u\cdot\boldsymbol\nabla)\mathbf u)$. The unforced equation is $\bfu_t+\nu A\mathbf u+N(\mathbf u)=0$.

Use the real integral inner product $\langle f,g\rangle=\int f\cdot g\,\mathrm d V$ and its norm. Define 

$$
\begin{aligned}
E_0&=\|\mathbf u\|_2^2,&E_1&=\langle\mathbf u,A\mathbf u\rangle,&E_2&=\|A\mathbf u\|_2^2,\\
q&=E_1/E_0,&w&=(A-q)\mathbf u,&D&=\|w\|_2.
\end{aligned}
$$

These ratios are used on nonzero smooth-solution intervals. Incompressibility and periodicity give $\langle\mathbf u,N\rangle=0$. Consequently 

$$
E_0'=-2\nu E_1,\quad E_1'=2S-2\nu E_2,\quad
S=-\langle w,N\rangle,\quad D^2=E_2-E_1^2/E_0.
$$

The term subtracted in $w$ is the least-squares multiple of $\mathbf u$ approximating $A\mathbf u$. It is a precise spectral residual, not a new force. Its vanishing at an instant makes $S=0$ then; it does not prove that later dynamics remains in the same eigenspace \[D3\].

## Explicit phase-sensitive non-closure

For amplitude $A_0>0$ and a real phase-sign coefficient $b_1$, choose 

$$
\bfu_{b_1}(x,y,z)=A_0(\sin y,0,\sin x-b_1\sin(x+y)).
$$

The fields are smooth and divergence-free. Fourier orthogonality gives 

$$
\begin{aligned}
E_0&=VA_0^2(1+b_1^2/2),&
E_1&=VA_0^2(1+b_1^2),\\
E_2&=VA_0^2(1+2b_1^2),&S&=VA_0^3b_1/4.
\end{aligned}
$$

Every higher energy moment also depends only on $b_1^2$. The sign choice $b_1=\pm1$ changes stretching while leaving the spectrum unchanged. For $X=\sqrt{E_0E_1}/\nu^2$ and $b_1=1$, 

$$
(\log X)'(0)=A_0/8-17\nu/6.
$$

At $A_0=24,\nu=1$ this is $1/6>0$. The included Fourier-exact periodic quadrature verifies the energies and stretching. Temporary growth is not blow-up: this special solution reduces to a smooth shear coupled to a linear advection--diffusion equation \[D3\].

The next source note gives an even stronger pair, $\bfu_b=A_0(\sin y,0,\sin x+b\sin(x+2y))$. At $b=\pm1$, the complete energy spectrum and $S(0)=0$ agree, but 

$$
S'_+(0)=3VA_0^4/4,\qquad S'_-(0)=VA_0^4/4.
$$

This inherited analytical result shows why adding only instantaneous stretching does not close the reduced state. It is described from the source proof rather than counted as a new numerical check in this edition \[D4\].

## A conditional continuation theorem

The source notes use the Sobolev estimate $\|N\|_2\le C_*E_1^{3/4}E_2^{1/4}$ for a fixed domain constant $C_*$. Retain the positive alignment 

$$
\alpha_+(t)=\frac{\max(S,0)}{D\|N\|_2}\in[0,1],
$$

and define it as zero if the denominator vanishes. It measures the positive part of the angle between $-w$ and $N$ in the real field inner-product space. Then 

$$
E_1'\le 2C_*\alpha_+D E_1^{3/4}E_2^{1/4}-2\nu E_2.
$$

Young's inequality bounds the positive term by $\nu E_2+K_*\nu^{-1/3}\alpha_+^{4/3}D^{4/3}E_1$, with $K_*=3C_*^{4/3}/2^{4/3}$. Hence 

$$
E_1(t)\le E_1(0)\exp\!\left[K_*\nu^{-1/3}
\int_0^t\alpha_+^{4/3}D^{4/3}\,\mathrm d s\right].
$$

Finiteness of the integral up to a finite time gives an $H^1$ bound and the standard strong-solution continuation. The spectral-defect mechanism has an established antecedent in Miller's work; the source notes give the periodic derivation and alignment refinement \[2, D3, D4\].

The unfinished step in this route is an a priori bound on the integral in (51) from the prescribed data for every targeted unforced solution. The scalar energy balances alone do not imply it: the source gives an abstract divergent scalar history compatible with those bounds, but does not construct a velocity field realising that history. The exact conclusion is non-closure of that reduction, not a proof of physical or mathematical blow-up.

## How this advances the fluid-first programme

This branch makes a substantive demand on the universal grammar. A density of "distinction" is not enough. The *orientation of the nonlinear response relative to the residual* changes the growth. A successful coarse fluid model must retain that alignment, model its memory or prove a bound making it safely removable. This is a mathematical implementation of the framework's core rule, rather than an appeal to the visual shape of a vortex.

# Technical methods / D --- Gauge transport, spectral gaps and quantum benchmarks

## A loop has more information than its endpoints

Let $R_x$ and $R_y$ be ordinary three-dimensional rotations by $90^\circ$ about different axes. Applied to the unit $z$ vector, $R_xR_y$ and $R_yR_x$ produce different answers. The program verifies this explicit finite example. It explains noncommuting transport; it does not identify $SO(3)$ rotations with the $SU(3)$ colour gauge group.

A non-Abelian gauge theory uses a connection in its specified Lie algebra, covariant derivatives and gauge-invariant observables. Its loop operator retains the ordered product of local transports. In a lattice formulation, a small plaquette measures curvature; a continuum quantum limit also needs a measure, positivity and renormalisation. These objects cannot be replaced merely by the presence of circular water paths \[D1, D5\].

## The inherited compact-group calculation

Use the golden weights $W_B=(3\sqrt5-5)/4$ and $W_M=(3-\sqrt5)/8$. For a compact group Laplacian with nontrivial representation eigenvalues $-C_2$, the heat-kernel transfer $\exp(W_B\Delta_G)$ has local gap 

$$
\gamma_0=1-e^{-W_BC_{\min}}.
$$

The earlier model stipulates compatible neighbour conditional influences with total $q_4\le8W_M=3-\sqrt5<1$. If its conditional spectral-gap and Gibbs-specification hypotheses satisfy the cited local-to-global Poincaré estimate, the bound used in the manuscript is 

$$
\Gamma\ge(1-q_4)\gamma_0.
$$

The quoted transfer/Hamiltonian normalisation then gives 

$$
\Delta_{\rm model}\ell_{\star}\ge
-\log\left[1-(\sqrt5-2)\left(1-e^{-W_BC_{\min}}\right)\right].
$$

With $C_{\min}=4/3$ in the stated $SU(3)$ convention, the bound evaluates to $0.108126092523$. The arithmetic is re-executed. The full compatible measure construction and its equivalence to pure Yang--Mills are not independently certified by evaluating this scalar formula \[D5, 6\].

An intertwiner can transfer a spectrum if it is actually constructed with the required physical structure preserved. Merely declaring two representatives equivalent does not supply such a map. A finite-container gap may vanish as the container grows; a fixed-cutoff gap may vanish in a continuum limit. These are the precise scale questions a Yang--Mills fluid analogy must answer \[5\].

## Madelung equations and what they retain

Substituting $\psi=\sqrt n\,e^{iS/\hbar}$ into $i\hbar\partial_t\psi=-(\hbar^2/2m)\Delta\psi+V\psi$ gives 

$$
\begin{aligned}
\partial_t n+\boldsymbol\nabla\cdot(n\mathbf v)&=0,\\
mD_t\mathbf v&=-\boldsymbol\nabla(V+Q),\qquad
Q=-\frac{\hbar^2}{2m}\frac{\Delta\sqrt n}{\sqrt n}.
\end{aligned}
$$

Here $\mathbf v=\boldsymbol\nabla S/m$. This derivation applies where the fields are regular and $n>0$. Nodes and global phase circulation require care. Single-valued wavefunctions impose circulation quantisation; discarding it can create fluid solutions not corresponding to the selected quantum theory \[7\].

For entangled many-body states, the joint wavefunction generally lives on configuration space, not as independent scalar fluids in ordinary three-space. A fluid representation can retain that joint structure, but must not hide the larger state space in a drawing of two classical droplets.

## Bell's elementary bound and the quantum target

Let $A_0,A_1,B_0,B_1$ be deterministic $\pm1$ local outcomes for two alternative settings on each side. For each complete hidden state, 

$$
S_\lambda=A_0(B_0+B_1)+A_1(B_0-B_1)=\pm2.
$$

Exactly one bracket is zero and the other is $\pm2$. A common, setting-independent mixture therefore gives $|S|\le2$. Complex paths, thermal histories and common clocks can be included in that hidden state without altering the algebra. Setting-dependent selection or a change to locality or setting independence changes the assumptions and must be stated explicitly \[8\].

For the specified photon preparation, choose $a_0=0$, $a_1=\pi/4$, $b_0=\pi/8$, $b_1=-\pi/8$. Equation (15) gives $S=2\sqrt2$. The associated CHSH-game success is $1/2+S/8=0.853553\ldots$. The programme verifies these values and all sixteen deterministic local assignments. Experimental Bell tests address physical detection and locality conditions as well as this algebra \[9, 10\].

The "one evolving relational state" description is useful if it carries the actual quantum joint probabilities. It is not a classical derivation of those probabilities unless the model independently produces them. This is the distinction the new manuscript preserves while retaining the conversation's insistence on complete path histories.

# Technical methods / E --- Retaining the quantitative DM-H1 member

## Finite geometry and the visible--hidden distinction

The construction in the source paper starts from affine binary records on three binary variables. Their code is $\mathrm{RM}(1,3)$, with sixteen words and weight enumerator $1+14z^4+z^8$. Construction A gives the $E_8$ lattice. Its root set can be generated by 112 vectors with two $\pm1$ entries and by 128 half-integer vectors with an even number of minus signs.

The program regenerates these 240 roots, joins pairs of inner product one, and diagonalises the vertex Laplacian. It verifies (21), 6,720 edges and 60,480 triangles. The much larger cycle operator is *not* reconstructed in this edition; its ten-level spectrum is inherited from the source certificate. Its multiplicity and trace moments are independently re-evaluated \[D1\].

The visible and hidden gauge groups are 

$$
G_{\rm vis}=(SU(3)_c\times SU(2)_L\times U(1)_Y)/\mathbb Z_6,
\qquad G_D=U(1)^{240}.
$$

DM-H1 adopts three conventional chiral visible families with singlet neutrinos and finite Yukawa matrices. Its graph fermions are vectorlike and hidden. The group choice, family count, Yukawas and gauge couplings are physical inputs of this member. Branching through $\mathfrak e_8\supset\mathfrak a_3\oplus\mathfrak d_5$ motivates a representation route; it does not make an Abelian graph algebra generate the visible non-Abelian brackets.

The dark source assignment is essential. A force calculated between dark-charged sources is not automatically a correction to ordinary electron--proton electromagnetism. The common metric makes both sectors gravitate; it does not give them the same non-gravitational charge.

## The action and its domain

Use $\hbar=c=1$ and metric signature $(-+++)$. Let $B$ be the vertex--edge incidence matrix and $C_{\triangle}$ the edge--triangle boundary matrix, so $BC_{\triangle}=0$. Let $\theta$ denote compact link phases and $A_D$ the hidden Abelian potentials. Define 

$$
D_\mu\theta=\partial_\mu\theta-g_DB^TA_{D\mu},\qquad Z=I+\eta L.
$$

The hidden bosonic action includes 

$$
\begin{aligned}
\mathcal L_D={}&-\tfrac14 F_D^T ZF_D
-\tfrac{f^2}{2}(D_\mu\theta)^T D^\mu\theta\\
&-f^2\nu_D^2\sum_{j\in\triangle}[1-\cos(C_{\triangle}^T\theta)_j].
\end{aligned}
$$

Here $f$ is a link scale and $\nu_D$ a hidden cycle mass scale, not the kinematic viscosity. The Dirac sector uses mass/hopping matrix $mI+t_sL$ in the homogeneous vacuum. The Higgs doublet is written $\mathsf H$ here to avoid confusion with an expansion rate.

The portal is 

$$
\mathcal L_{HD}=-\kappa f^2(\mathsf H^\dagger\mathsf H)
\sum_{j\in\triangle}[1-\cos(C_{\triangle}^T\theta)_j].
$$

For nonnegative stated couplings, the chosen classical scalar potential is bounded below. Dark charge conjugation excludes a visible--dark kinetic mixing term in this member. The common action adds the usual visible action, hidden fermions and $\bar M^2 R/2-\rho_{\rm vac}$ under $\int\sqrt{-g}\,\mathrm d^4x$, with $\bar M=(8\pi G)^{-1/2}$. Its declared domain is perturbative, low curvature and near the trivial link sector. Classical positivity is not a proof of every quantum or high-energy stability property \[D1\].

This is the rigorous meaning of "one machine" for DM-H1: sectors connected by one explicit interaction and one metric action. It is stronger than a shared analogy and narrower than deriving every coupling from future sufficiency alone.

## Modes and the reproduced portal number

Connectivity leaves one massless diagonal dark vector and 239 relative massive vectors. The 6,481 cycle directions supply real scalar modes; 240 vectorlike Dirac modes remain. No mode is silently deleted because one particular source cannot see it.

For vertex-Laplacian level $\lambda$ and cycle level $s$, 

$$
M_{V,\lambda}^2=\frac{(g_Df)^2\lambda}{1+\eta\lambda},\qquad
M_s^2=s(\nu_D^2+\kappa v^2/2),\qquad g_{hss}=\kappa vs.
$$

The Higgs width into all open real cycle channels is 

$$
\Gamma_{hD}=\frac{\kappa^2v^2}{32\pi m_h}
\sum_s d_s s^2\sqrt{1-4M_s^2/m_h^2}\;\Theta(m_h-2M_s).
$$

$d_s$ is the multiplicity and $\Theta$ turns the channel on only when its threshold is open. The identical-particle phase-space factor is included. The same portal sets the mass shift and vertex; counting a second independent copy would change the theory.

::: center
  Cycle eigenvalue $s$     Multiplicity $d_s$
  ---------------------- --------------------
  9                                        28
  14                                      160
  $(49-\sqrt{161})/2$                     567
  20                                      560
  24                                      210
  29                                     1120
  30                                     1344
  $(49+\sqrt{161})/2$                     567
  32                                     1400
  33                                      525
:::

The sums are $\sum d_s=6481$, $\sum d_ss=181440$ and $\sum d_ss^2=5261760$. The new program verifies these arithmetic identities.

At $m_h=125$ GeV, $v=246$ GeV, $\nu_D=5$ GeV and $\kappa=2\times10^{-6}$, all ten classes are open. The mass range is 15.0181--28.7576 GeV, $\Gamma_{hD}=0.0911844$ MeV and, with the source's supplied visible width 4.1 MeV, $B_D=0.0217562$. This is the same specified benchmark, newly re-evaluated, not a fit to collider data. Detector invisibility and higher-order decays remain separate physical questions. The source paper's comparison to the fixed ATLAS 2023 invisible-width bound is preserved as an inherited conditional comparison rather than updated here \[D1, 23\].

## Source response and two cross-channel predictions

A homogeneous hidden ground-state source has no diagonal coupling to relative vertex modes, although inelastic transitions and stored field energy can remain. A pinned source profile can expose different residues. This is the same operational lesson as the toy's hidden spring: absence from one readout does not establish absence from every future measurement.

With $\mu=g_Df$, the squared relative ranges obey $\ell_\lambda^2=(\eta+1/\lambda)/\mu^2$ in natural units. Hence 

$$
\frac{\ell_{28}^2-\ell_{48}^2}{\ell_{48}^2-\ell_{58}^2}=\frac{29}{7},\qquad
\frac{\ell_{48}^2-\ell_{58}^2}{\ell_{58}^2-\ell_{60}^2}=\frac{25}{4}.
$$

The program reproduces both. These are useful because they eliminate two parameters from a specified channel. They remain dark-source predictions, and poorly separated ranges or source form factors can make their inference difficult \[D1\].

The source also derives low-momentum response identities and model-specific bound-state stability estimates. This edition retains them in the coverage map rather than reporting their full interval-certificate suites as newly executed. A finite-source profile cannot be re-fitted independently for each observable merely to preserve agreement.

# Technical methods / F --- Gravity, vacuum and broader constitutive tests

## Which path mismatch is gravitational?

In geometric optics, a phase $\Phi$ gives a wave covector $k_a=\nabla_a\Phi$. For vacuum null propagation, $g^{ab}k_ak_b=0$ and $k^b\nabla_bk^a=0$ with affine parametrisation. The connection and metric determine ray transport; phase alone does not determine a gravitational source. A scalar phase gradient is locally hypersurface-orthogonal, so it must not be equated automatically with a rotating matter congruence.

For neighbouring timelike geodesics, a separation vector $\xi^\mu$ obeys, in the stated Riemann-sign convention, 

$$
\frac{D^2\xi^\mu}{\mathrm d\tau^2}
=-R^\mu{}_{\alpha\nu\beta}u^\alpha\xi^\nu u^\beta.
$$

This is a curvature-sensitive relational observable. An arbitrary squared velocity difference can be nonzero in flat spacetime and is not this curvature. A positive mismatch norm additionally requires a specified observer projection or response norm; a Lorentzian interval is not a positive Euclidean squared distance \[13\].

To generate gravitational dynamics in DM-H1, vary the common action. The Hilbert stress is 

$$
T_{\mu\nu}=-\frac{2}{\sqrt{-g}}\frac{\delta S_{\rm matter}}{\delta g^{\mu\nu}},
\qquad \bar M^2G_{\mu\nu}+\rho_{\rm vac}g_{\mu\nu}=T_{\mu\nu}.
$$

Every source sector and the portal contribute once. This is an adopted Einstein effective-theory member, not a derivation of Einstein's equations from the shallow-water wave cone \[D1, 22\].

## What rotation does and does not imply

A velocity-gradient tensor splits into expansion, symmetric trace-free shear and antisymmetric rotation. The trace is $2H$ in our horizontal model, $3H$ for a three-dimensional isotropic expanding flow. A three-dimensional incompressible water motion has zero *total* divergence even if its horizontal divergence is positive.

For a line-of-sight unit vector $n_i$, the antisymmetric part obeys $n_i\Omega_{ij}n_j=0$. Pure rotation therefore gives no first-order radial Hubble term. It may alter radial evolution through the full equations, as in the puddle's $\Omega^2$ contribution. Similarly, a symmetric trace-free tensor transforms in a spin-two representation of spatial rotations, but that algebra alone does not establish a propagating massless gravitational field.

Nonzero phase winding $n=(2\pi)^{-1}\oint_C\mathrm d\theta$ on a loop can force a defect in an appropriate order-parameter field. The existence of a phase circle allows $n=0$ as well. All-direction light propagation plus periodic phase does not require a nonzero winding sector, a maximal-mismatch surface or a vortex universe. Boundary conditions and dynamics must select the sector.

Gödel's metric is an independent exact rotating-dust solution of Einstein's equations, not the sum of a light-only metric and a separately added matter metric. Its dust has local proper time despite the failure of a global time function. A lifted orientation--clock plot can represent that local history but does not remove Gödel's causal structure without changing the spacetime \[14\].

## Conservation before a dark-energy identification

For one noninteracting adiabatic cosmological component with energy density $\epsilon$, pressure $p$ and volume $V$, $\mathrm d(\epsilon V)=-p\mathrm d V$. If $W=\epsilon V\propto a^q$ and $V\propto a^3$, then $w=p/\epsilon=-q/3$. A variable $q$ can be defined locally as $\mathrm d\ln W/\mathrm d\ln a$ where these derivatives exist. Energy exchange adds a source and changes this inference.

The acceleration equation is 

$$
\frac{\ddot a}{a}=-\frac{4\pi G}{3c^2}(\epsilon+3p)
$$

when the cosmological-constant contribution is included as a component. For positive $\epsilon$, the single-component power law accelerates when $q>1$. Nothing in conserved ordinary water requires that cosmological constitutive law.

DM's nonnegative routing matrix conserves its summed labelled quantities, but cannot change dust/radiation equations of state into $w=-1$ by relabelling. The source's one-registration fractions remain structural fractions until a stress and physical clock map are supplied \[D1\].

## Vacuum energy cannot be read from normalisation alone

On a fixed metric, adding a constant energy-density term shifts the action by $-\epsilon_0\int\sqrt{-g}\,\mathrm d^4x$. The same constant phase multiplies numerator and denominator of a normalised matter generating functional, so it cancels there. Vary the metric and the stress shifts by $-\epsilon_0g_{\mu\nu}$. Therefore identical normalised matter statistics on a fixed background need not determine the gravitational vacuum coefficient.

The source manuscript proves this obstruction and tests several additional selection mechanisms. Its proposed golden $r_g^{240}$ vacuum relation is retained as a separate quantitative hypothesis, not as an established consequence of that normalisation. A successful new mechanism would need metric-sensitive dynamics that fixes the missing coefficient \[D1\].

## Pattern onset as an explicit cross-science test

Linearise a two-species reaction--diffusion model about a uniform fixed point. Use the chosen reaction Jacobian 

$$
J=\begin{pmatrix}0.8&1\\-1.8&-1\end{pmatrix},\qquad
D=\operatorname{diag}(0.01,1).
$$

The uniform reaction system is stable because $\operatorname{Tr} J=-0.2<0$ and $\det J=1>0$. A Fourier perturbation with squared wave number $q$ evolves under $J-qD$. Its determinant is 

$$
\det(J-qD)=1-0.79q+0.01q^2.
$$

It is negative between two positive roots, so one growth eigenvalue is positive there even though the trace stays negative. The included plot evaluates the eigenvalues directly. The chosen Jacobian can arise from a Schnakenberg-type reaction law, but this calculation establishes only linear pattern selection for the specified coefficients, not a complete chemical or biological realisation \[17\].

# Technical methods / G --- Coverage of the source paper and conversation

This edition reads the complete September 22 synthesis and the named Navier--Stokes, Yang--Mills, retention and Simplics material as the source record. It gives every major branch a place below. "Retained" means the branch is carried into the new account with its scientific role intact; it does not mean every earlier numerical suite was re-executed.

  Source branch                                        Fluid-lens translation                                                        Treatment in this edition
  ---------------------------------------------------- ----------------------------------------------------------------------------- -----------------------------------------------------------------------------------
  Source branch                                        Fluid-lens translation                                                        Treatment in this edition
  Future equivalence and sufficient quotient           Keep the differences that change later experiments.                           Core definition; explicit memory example.
  Logical, Equivalent and Informational Least Action   First preserve the dynamics, then optimise its representation.                Hierarchy retained; boundary minimisation cannot invent omitted topology.
  Golden copy model and three roles                    A specified two-channel update and its combined weights.                      Algebra retained and numerical weights checked.
  Ballistic, Markov and coherent transport             Keeping direction or phase changes what identical first steps become.         Source walk distinction retained; 400-step suite not rerun.
  Quantum instruments and path records                 A receiver is another physical subsystem.                                     Interference law retained; quantum state not replaced by classical sampling.
  Personal Relativity and Master Readout               An extra observer coordinate matters only if a future probe reads it.         State-rank rule retained; no automatic five-dimensional spacetime claim.
  Clock ledger and helical lift                        Phase recurrence plus independently readable elapsed history.                 Refinement invariance and phase/period distinction retained.
  Persistent objecthood and cross-seeding              Stable flow features; views must retain the task's predictive distinctions.   Persistence and task-relative view logic retained.
  $E_8$ code, carrier and graph                        A selected internal network of comparisons.                                   240-root graph and vertex spectrum independently rebuilt.
  Angular transport and Simplics                       Delay, direction and phase are edge records.                                  New delay reconstruction check; original solar closure retained as source result.
  Yang--Mills loop and transfer route                  Internal transport keeps order around loops and across scales.                Conditional model gap re-evaluated; physical continuum map still required.
  Visible representation route                         Internal symmetries organise possible matter representations.                 Group branching retained; chirality and masses not derived from water.
  DM-H1 visible/hidden dictionary                      Two distinct systems linked by one specified interaction.                     Group, field content, portal, symmetry and domain retained.
  Source blindness and inelastic response              A probe can miss an internal mode that another question detects.              Correct source assignment retained.
  Cycle spectrum and Higgs widths                      Many internal modes contribute to one inclusive readout.                      Inherited cycle levels; moments and width recomputed.
  Force, phase and range identities                    One response law must predict several readouts.                               Two range ratios checked; full form-factor suite not rerun.
  Bound-state and stability gates                      An admissible response must remain physically bounded in its stated domain.   Operator-specific results retained, not enlarged to universal stability.
  Cosmic routing and Hubble readout                    Internal bookkeeping requires pressure and a calibrated clock.                Routing restrictions retained; same-epoch water inference newly calculated.
  Galaxy law and environmental inertia                 Constitutive response and retained environmental memory.                      $g(g-g_b)=a_0g_b$ retained as a separate hypothesis; memory example executed.
  Common metric and total stress                       Every sector enters one energy--stress account.                               Einstein effective member retained; no double counting of portal energy.
  Vacuum matching and golden amplitude                 Normalised readouts can erase the coefficient gravity needs.                  Obstruction and separate hypothesis retained; no invented vacuum prediction.
  S301 and observability gates                         A formula can require information an instrument cannot recover.               Negative single-star quadrupole result retained as an inherited report.
  Pattern Atlas and biological retention               Future-response tests distinguish useful memory from hidden detail.           No transfer of algorithmic success into cosmological evidence.

## Additional conversation branches

The initial detector-length thought experiment is retained as a response-kernel question, not a universal detection time equal to flight time. The $6$ m and $12$ m light-crossing examples are reference lengths: $L/c$ is about $20.0$ ns and $40.0$ ns, respectively. They are not measured interaction times of a specified detector. The historical Aspect Bell arrangement is not a recombining two-path interferometer.

The molecular-fluid tangent distinguishes continuum validity from a theorem about an ideal PDE. The Planck tangent is recast as an operational realisation threshold instead of a presumed spacetime pixel. Atomic phase, lifetime and orbit-like visualisations are separated. The sky-sphere, boundary-mismatch and vortex tangents retain their geometry while treating nonzero winding and constitutive tension as additional model data.

The Schwarzschild blanket picture is replaced by intrinsic metric comparisons. A fixed difference in Schwarzschild radial coordinate is not a fixed proper length near a horizon; static clocks cannot be held at the horizon itself. Coordinate travel-time divergence must not be described as the photon's own aging. These corrections prevent the visual analogy from assigning incompatible meanings to distance and time.

The Bell and macro-history discussion contributes the valid measurement lesson---a limited readout need not specify its generating state---without claiming that unmeasured classical path histories evade the inequality. The final light-afterimage idea is resolved into collective invariant mass, electromagnetic stress, detector energy and engineered photon-fluid dispersion, which are four different physical quantities.

## What the fluid lens does not erase

The source's reported galaxy fit, source-size degeneracies, bound-state interval certificates, quantum walks and full cycle-operator certificate remain inherited results requiring their original datasets or proofs for an independent audit. This paper does not represent them as new measurements. No CMB, BAO, supernova, collider, galaxy or physiological likelihood is fitted here.

It also does not claim that all microscopic fields have been derived from ordinary water. The framework-level statement is about future-sufficient descriptions. The physical members supply actual equations. Preserving this distinction is how the entire paper can become simpler without becoming scientifically less specific.

# Technical methods / H --- Reproducibility, source roles and next calculations

## What to run

The package contains the editable LaTeX manuscript, a Markdown reading copy, original template, computed figures, numerical data and the program `src/verify_and_plot.py`. Run

    python src/verify_and_plot.py
    bash build.sh

The numerical script uses Python, NumPy, SciPy and Matplotlib. It performs no network requests. The PDF uses XeLaTeX and locally installed fonts. Font files are not redistributed.

The JSON file lists each check and its scope. The 26 checks are not 26 independent empirical confirmations. Some are conservation identities; some verify numerical reproduction of an analytical solution; some re-evaluate inherited model parameters; and some deliberately test an inference or reduction against a counterexample.

## Newly executed versus inherited

New calculations in this package include the water solution and its independent ODE comparison, material trajectories, same-epoch omitted-rotation example, explicit two-state memory, numerical Navier--Stokes phase-pair check, root-graph reconstruction, quantum and classical CHSH benchmarks, synthetic delay reconstruction, and reaction--diffusion linear instability. The scalar Yang--Mills bound and DM-H1 width are recalculations of specified source expressions. The cycle eigenvalues themselves are inherited.

The main synthesis, retention atlas and both Navier--Stokes notes were read in full. The Yang--Mills audit was read in full; its construction is represented conditionally rather than claimed to have undergone a new full proof audit. Simplics is used as an operational and numerical source. The new September 2026 Navier--Stokes announcement was checked against CMI and the stated theorem in the public manuscript; the long proof was not independently verified here.

## A focused experimental programme

The most direct water test measures depth, parcel velocities and pulse travel times in the same apparatus. Initial conditions and boundary conditions must be independently recorded. Predict the later readouts from the measured initial state, then compare a complete model with deliberately reduced alternatives. Changing the model and changing the measurement window are separate interventions.

The strongest cross-domain continuation is a shared hidden-state test. Prepare two cases that match every quantity retained by a candidate reduction. Apply the same later probe. A reproducible difference identifies missing predictive structure. In fluids this could be phase alignment; in a material, internal stress; in gauge theory, loop transport; in a quantum experiment, joint state information. The underlying mechanisms differ, but the test of faithful compression is the same.

For new fundamental predictions, choose one fully specified extension at a time. It must supply units, a law of evolution, preparation and response, an observable not used to fit it, and a control model. A future numerical success should be recorded at the scale it actually tests. That is how a water-first explanation becomes an increasingly connected physical theory rather than an unlimited dictionary of similarities.

## Closing statement

The central result of this edition is an organised, calculable translation of Distinction Mechanics through one physical teaching model. It produces exact water relations, preserves the quantitative particle member and identifies explicit tests across major scientific questions. The proposed universal element is not a material called water. It is the requirement that transport, comparison and reduction preserve every distinction still capable of changing the next answer.

# References

#### \[D1\]

Shields, J. *The Gravity of Distinctions: Distinction Mechanics---A Unified Theory of Matter, Time, Information and Geometry*. Comprehensive synthesis 2.0, 22 September 2026. User-provided Library manuscript, `The_Gravity_of_Distinctions_Complete.md`. Foundational and DM-H1 source; not a claim of independent publication or review.

#### \[D2\]

Shields, J. *Gravity of Distinctions---Unconventional Retention Atlas*. September 2026. Library manuscript, `distinction_retention_atlas.md`. Future-equivalence, memory and readout tests.

#### \[D3\]

Shields, J. *Navier--Stokes: spectral-defect proof check*. Working note, 18 September 2026. Library manuscript, `Navier_Stokes_Spectral_Defect_Proof_Check.md`.

#### \[D4\]

Shields, J. *Navier--Stokes: history and phase continuation*. Working note, 19 September 2026. Library manuscript, `Navier_Stokes_History_and_Phase_Continuation.md`.

#### \[D5\]

Shields, J. *Logical-Action Compression of Four-Dimensional Yang--Mills Theory*. Research Paper Edition 2.0, 3 August 2026; accompanying *Rigor Audit*, `Logical_Action_Compression_v3_RIGOR_AUDIT.md`. The finite-scale representative and continuum-identification requirements are kept separate.

#### \[D6\]

Shields, J. *Simplics: Light-Derived Relational Geometry Without a Primitive Metric*. Working paper dated 28 September 2026; Library package `Simplics_Working_Paper_and_Tests.zip`. Related source: *Where Spacetime Comes From*, 24 September 2026.

#### \[1\]

Dubovsky, S., Hui, L., Nicolis, A. & Son, D. T. Effective field theory for hydrodynamics: thermodynamics, and derivative expansion. *Physical Review D* **85**, 085029 (2012). [doi:10.1103/PhysRevD.85.085029](https://doi.org/10.1103/PhysRevD.85.085029); arXiv:1107.0731.

#### \[2\]

Miller, E. Global regularity for solutions of the Navier--Stokes equation sufficiently close to being eigenfunctions of the Laplacian. *Proceedings of the AMS, Series B* **8**, 129--144 (2021). [doi:10.1090/bproc/62](https://doi.org/10.1090/bproc/62); arXiv:2005.14152.

#### \[3\]

Clay Mathematics Institute. *Navier--Stokes Announcement*, 11 September 2026. <https://www.claymath.org/news/navier-stokes-announcement/>. Status checked 29 September 2026; CMI described an apparent settlement and subsequent evaluation process.

#### \[4\]

OpenAI. *Finite Time Blowup for Navier--Stokes*. Public research manuscript announced September 2026, Theorem 1.1. Smooth-forced construction from zero initial velocity. [Public manuscript](https://cdn.openai.com/pdf/32d9f210-8b73-45e0-91bc-82a30aef8a9a/navier-stokes.pdf). The theorem's scope is reported; the proof is not independently certified here.

#### \[5\]

Jaffe, A. & Witten, E. *Quantum Yang--Mills Theory*. Official Millennium problem description, Clay Mathematics Institute; current overview <https://www.claymath.org/millennium/yang-mills-the-maths-gap/>. Status checked 29 September 2026.

#### \[6\]

Wu, L. Poincaré and transportation inequalities for Gibbs measures under the Dobrushin uniqueness condition. *Annals of Probability* **34**, 1960--1989 (2006). [doi:10.1214/009117906000000368](https://doi.org/10.1214/009117906000000368); arXiv:math/0611635.

#### \[7\]

Reddiger, M. & Poirier, B. Towards a mathematical theory of the Madelung equations. *Journal of Physics A* **56**, 193001 (2023). [doi:10.1088/1751-8121/acc7db](https://doi.org/10.1088/1751-8121/acc7db); arXiv:2207.11367.

#### \[8\]

Clauser, J. F., Horne, M. A., Shimony, A. & Holt, R. A. Proposed experiment to test local hidden-variable theories. *Physical Review Letters* **23**, 880--884 (1969). [doi:10.1103/PhysRevLett.23.880](https://doi.org/10.1103/PhysRevLett.23.880).

#### \[9\]

Giustina, M. et al. Significant-loophole-free test of Bell's theorem with entangled photons. *Physical Review Letters* **115**, 250401 (2015). [doi:10.1103/PhysRevLett.115.250401](https://doi.org/10.1103/PhysRevLett.115.250401); arXiv:1511.03190.

#### \[10\]

Shalm, L. K. et al. Strong loophole-free test of local realism. *Physical Review Letters* **115**, 250402 (2015). [doi:10.1103/PhysRevLett.115.250402](https://doi.org/10.1103/PhysRevLett.115.250402); arXiv:1511.03189.

#### \[11\]

Visser, M. Acoustic black holes: horizons, ergospheres, and Hawking radiation. *Classical and Quantum Gravity* **15**, 1767--1791 (1998). [doi:10.1088/0264-9381/15/6/024](https://doi.org/10.1088/0264-9381/15/6/024); arXiv:gr-qc/9712010.

#### \[12\]

Barceló, C., Liberati, S. & Visser, M. Analogue gravity. *Living Reviews in Relativity* **14**, 3 (2011). [doi:10.12942/lrr-2011-3](https://doi.org/10.12942/lrr-2011-3).

#### \[13\]

Carroll, S. M. *Lecture Notes on General Relativity*. arXiv:gr-qc/9712019 (1997). Author lecture notes used for metric, curvature, source and cosmological conventions.

#### \[14\]

Gödel, K. An example of a new type of cosmological solutions of Einstein's field equations of gravitation. *Reviews of Modern Physics* **21**, 447--450 (1949). [doi:10.1103/RevModPhys.21.447](https://doi.org/10.1103/RevModPhys.21.447).

#### \[15\]

Planck Collaboration. Planck 2018 results. VI. Cosmological parameters. *Astronomy & Astrophysics* **641**, A6 (2020). [doi:10.1051/0004-6361/201833910](https://doi.org/10.1051/0004-6361/201833910); arXiv:1807.06209. Historical base-$\Lambda$CDM benchmark.

#### \[16\]

Riess, A. G. et al. A comprehensive measurement of the local value of the Hubble constant with 1 km s$^{-1}$ Mpc$^{-1}$ uncertainty from the Hubble Space Telescope and the SH0ES team. *Astrophysical Journal Letters* **934**, L7 (2022). [doi:10.3847/2041-8213/ac5c5b](https://doi.org/10.3847/2041-8213/ac5c5b). Historical benchmark, not a latest-data assessment.

#### \[17\]

Turing, A. M. The chemical basis of morphogenesis. *Philosophical Transactions of the Royal Society B* **237**, 37--72 (1952). [doi:10.1098/rstb.1952.0012](https://doi.org/10.1098/rstb.1952.0012).

#### \[18\]

Marchetti, M. C. et al. Hydrodynamics of soft active matter. *Reviews of Modern Physics* **85**, 1143--1189 (2013). [doi:10.1103/RevModPhys.85.1143](https://doi.org/10.1103/RevModPhys.85.1143).

#### \[19\]

Seifert, U. Stochastic thermodynamics, fluctuation theorems, and molecular machines. *Reports on Progress in Physics* **75**, 126001 (2012). [doi:10.1088/0034-4885/75/12/126001](https://doi.org/10.1088/0034-4885/75/12/126001); arXiv:1205.4176.

#### \[20\]

Bialynicki-Birula, I. & Bialynicka-Birula, Z. The role of the Riemann--Silberstein vector in classical and quantum theories of electromagnetism. *Journal of Physics A* **46**, 053001 (2013). [doi:10.1088/1751-8113/46/5/053001](https://doi.org/10.1088/1751-8113/46/5/053001); arXiv:1211.2655.

#### \[21\]

Carusotto, I. *Quantum Fluids of Light*. Invited contribution to the second edition of the Encyclopedia of Condensed Matter Physics; arXiv:2211.10980 (2022). Confinement/diffraction and nonlinear-medium photon-fluid constructions.

#### \[22\]

Donoghue, J. F. General relativity as an effective field theory: the leading quantum corrections. *Physical Review D* **50**, 3874--3888 (1994). [doi:10.1103/PhysRevD.50.3874](https://doi.org/10.1103/PhysRevD.50.3874); arXiv:gr-qc/9405057.

#### \[23\]

ATLAS Collaboration. Combination of searches for invisible decays of the Higgs boson using 139 fb$^{-1}$ of proton--proton collision data at $\sqrt{s}=13$ TeV collected with the ATLAS experiment. *Physics Letters B* **842**, 137963 (2023). [doi:10.1016/j.physletb.2023.137963](https://doi.org/10.1016/j.physletb.2023.137963); arXiv:2301.10731. Used as an inherited fixed comparison, not an updated bound.
