# Ductus
## A Physical Geometry of Deduction
### Textbook v0.1 — Foundations and First Deductions

---

## Preface

This book begins from a different mathematical question.

Ordinary calculus often asks:

> How much is a quantity changing?

Ductus asks:

> Given this physical form, its retained history, and the relations that constrain it, what form can it traverse into next?

The distinction matters. A derivative is one possible way of describing an already-chosen evolution. Ductus begins one level earlier: with the object, its relations, the allowed traversal, and the conditions under which a next form is admissible, necessary, impossible, or non-unique.

The central verb is **deduce**.

To deduce a form is to derive its admissible continuation from what is already physically or geometrically present.

The central noun is **Ductus**.

In this textbook, **Ductus** means the study of rule-governed traversal of form.

This is a technical use of the word. It is inspired by the Latin *ductus*, meaning a leading, course, or path, and by the same *ducere* family that appears in *deduce*. The usefulness of the word comes from the mathematical distinction it lets us make:

- calculation evaluates a quantity;
- differentiation measures local change;
- integration accumulates;
- deduction derives what follows from constraints;
- Ductus studies the traversal by which one physical or geometric form becomes another.

Ductus does not abolish algebra, calculus, geometry, topology, probability, differential equations, or relativity. It is meant to place them after a more primitive question:

> What is actually traversing, what must remain, and what is allowed to happen next?

---

# How this textbook works

Every new idea is introduced in the same order.

## 1. Scene

Start with something that can be physically imagined.

## 2. Distinctions

Identify what can actually differ in the scene.

## 3. Relations

Identify what constrains those distinctions relative to one another.

## 4. Allowed traversal

Ask what changes are physically or geometrically admissible.

## 5. Deduction

Derive the next form, or the set of possible next forms.

## 6. Readout

Identify what an observer, instrument, boundary, or later state can actually recover.

## 7. Standard translation

Only now translate the result into familiar mathematics.

This order is deliberate. A symbol is not introduced merely because conventional mathematics uses it. The operation represented by the symbol must first be understandable as an action on a form.

---

# Part I — The Primitive Objects of Ductus

# Chapter 1 — Distinction

## Scene

Imagine a completely uniform field with no visible marks, gradients, edges, textures, or landmarks.

If every local view is identical, moving within the field does not produce a readable positional difference.

Now place one stone in the field.

The field contains a readable difference.

That difference is a **distinction**.

## Definition 1.1 — Distinction

A **distinction** is a difference that can affect a present or future readout.

This definition contains an important restriction. A merely imagined difference that can never affect any relation or readout is not doing mathematical work in the physical theory.

A distinction therefore has two sides:

1. something differs;
2. the difference can matter to some relation.

## First notation

Only after the physical idea is clear do we introduce a symbol.

Let

\[
A \neq B
\]

mean that two forms, labelled \(A\) and \(B\), are distinguishable under the readout being considered.

The symbol \(\neq\) means “is not equal to.”

It does not tell us *why* they differ. Ductus therefore treats \(A\neq B\) as the beginning of the problem, not the end.

## Ductus question

Once a distinction exists, ask:

> What relations preserve it, erase it, transform it, or make it readable later?

---

# Chapter 2 — Relation

## Scene

Place two stones in the field.

A stone by itself has properties, but the pair now contains additional information:

- separation;
- orientation;
- ordering;
- relative motion;
- possible contact;
- possible causal influence.

These are not properties of either stone in isolation. They belong to the relation.

## Definition 2.1 — Relation

A **relation** is a constraint linking distinctions such that changing one can alter what is admissible, readable, or determined for another.

In this framework, gravity is used in the broad relational sense:

> relations between objects determining the objects.

Physical gravitational phenomena are a particular readout of such determining relations; the word is not restricted here to the Newtonian force law alone.

## Why relations come before coordinates

Coordinates are labels assigned to relations after a measurement convention is chosen.

A distance such as “three metres” is not primitive. First there must be two distinguishable objects, a reproducible comparison between them, and a chosen unit.

Ductus therefore uses the order

\[
\text{distinction}
\longrightarrow
\text{relation}
\longrightarrow
\text{readout}
\longrightarrow
\text{coordinate}.
\]

The arrow \(\longrightarrow\) means “leads to” or “is used to construct.” It does not automatically mean motion through physical space.

---

# Chapter 3 — Body

## Scene

Look at a cup from one metre away and then from two metres away.

Its image changes size on your retina, but you still identify the same cup.

A useful physical object must therefore survive some changes of presentation.

## Definition 3.1 — Body

A **body** is a persistent relational form whose identifying pattern remains recoverable across an allowed change of scale, view, or internal state.

For the simplest geometric version used in this book, a body can be treated as an image or relational pattern invariant under the scale changes relevant to the problem.

“Invariant” means that some identifying relation remains unchanged even when other quantities vary.

A body is therefore not necessarily frozen. Its internal relations may evolve while enough structure persists for the body to remain identifiable.

## Object as snapshot

An **object** is a body read at a particular stage of its traversal.

This gives a useful distinction:

- body: persistence across traversal;
- object: the readable form at one stage;
- history: the ordered record joining those stages.

---

# Chapter 4 — Traversal

## Scene

Move a triangle across a page without deforming it.

The triangle occupies many positions, yet the relation between its three sides remains the same.

Now stretch one vertex.

The same triangle-body may remain identifiable, but its internal geometry changes.

In both cases something is traversed: position in the first example, shape in the second.

## Definition 4.1 — Traversal

A **traversal** is an ordered passage of a body or relation through admissible forms.

Traversal is more primitive than “change in a number.” Numbers may be attached later to describe the traversal.

## Path notation

Let

\[
A \rightarrow B
\]

mean that form \(A\) traverses into form \(B\).

This notation is intentionally weak. It tells us that a transition occurred, but not yet whether it was:

- necessary;
- merely possible;
- reversible;
- unique;
- continuous;
- discrete;
- local;
- globally constrained.

Ductus exists to answer those questions.

---

# Chapter 5 — History

## Scene

A hand on a clock returns to the same visible angle every twelve hours.

The visible form can repeat while history does not.

A repeated phase is therefore not the same as a repeated event.

## Definition 5.1 — Retained history

**Retained history** is the ordered information that distinguishes one occurrence of a form from another occurrence with the same immediate appearance.

We can represent a state as a pair:

\[
X=(P,F).
\]

Here:

- \(X\) names the whole state;
- \(P\) means the **retained** part, what the present carries from earlier traversal;
- \(F\) means the **forward** part, what is available to be extended into the next closure.

The parentheses mean that \(P\) and \(F\) are being treated together as one ordered object.

This is the first genuinely Ductus-like state: it contains not only what the system looks like, but what role each part plays in traversal.

---

# Part II — Deduction

# Chapter 6 — What “deduce” means in Ductus

In ordinary logic, to deduce is to derive a conclusion from premises.

Ductus keeps that necessity structure but makes the premises physical or geometric.

## Definition 6.1 — Deducible continuation

Given a present form \(X\), retained history \(H\), and a rule-set \(R\), a **deducible continuation** is any next form compatible with all three.

Before giving this a symbol, imagine the operation:

1. inspect the current form;
2. retain whatever the next step must know;
3. apply the allowed transformation rules;
4. reject continuations that violate the constraints;
5. collect the continuations that survive.

Only now define

\[
\operatorname{Ded}_R(X,H)
\]

as the set of next forms deducible from \(X\) and \(H\) under rules \(R\).

The notation \(\operatorname{Ded}\) is read “deduce.”

The subscript \(R\) means “using rule-set \(R\).”

The parentheses contain the information being acted upon.

## Four outcomes of deduction

A Ductus problem can end in four basic ways.

### Impossible

\[
\operatorname{Ded}_R(X,H)=\varnothing.
\]

The symbol \(\varnothing\) means the empty set: no continuation satisfies the rules.

### Non-unique

\[
|\operatorname{Ded}_R(X,H)|>1.
\]

The vertical bars mean “number of members in the set.” More than one continuation is admissible.

### Unique

\[
|\operatorname{Ded}_R(X,H)|=1.
\]

Exactly one next form is allowed.

### Invariant

The detailed form may change, but some relation \(I\) remains the same:

\[
I(X_{n+1})=I(X_n).
\]

The small \(n\) labels the present step, and \(n+1\) labels the next step.

This is the core discipline of Ductus: never call something “deduced” until the rules specify whether the continuation is impossible, possible, unique, or invariant only at a coarser level.

---

# Chapter 7 — Closure

## Scene

Imagine drawing a polygon one edge at a time.

During a stroke, the form is still being extended. When the stroke reaches a point at which the present construction can be read as a new completed relation, the traversal has reached a **closure**.

Closure does not have to mean returning to the starting point. It means enough of the traversal has resolved for the next state to be defined.

## Definition 7.1 — Closure

A **closure** is the event at which an admissible traversal produces a new readable state that can itself become the input to another traversal.

This gives the basic Ductus cycle:

\[
\text{retain}
\longrightarrow
\text{extend}
\longrightarrow
\text{close}
\longrightarrow
\text{read}
\longrightarrow
\text{retain again}.
\]

---

# Chapter 8 — The canonical retain-and-extend deduction

Now we apply the vocabulary to the simplest current machine.

## Scene

Take two ordered quantities.

The first is what has been retained from the previous closure.

The second is the present forward value.

To continue:

1. carry the forward value into the retained position;
2. extend the history by combining retained and forward values;
3. close the new pair.

This operation can be understood before any algebra is written.

## Symbolic form

Let the current state be

\[
(P,F).
\]

The canonical copy rule is

\[
(P,F)
\longmapsto
(F,P+F).
\]

The symbol \(\longmapsto\) means “is mapped by the rule to.”

The plus sign means the two carried quantities are combined additively at closure.

This is a Ductus rule because it does not merely measure change. It specifies how the present relation may be traversed into its next relation.

We can therefore write

\[
\boxed{
\operatorname{Ded}(P,F)=(F,P+F)
}
\]

when this rule is the complete rule-set for the example.

## Why this is different from a derivative

A derivative might tell us how rapidly \(P\) or \(F\) changes with respect to another variable.

The deduction above tells us something different:

> what the next relational state is.

No infinitesimal limit was required.

No coordinate time was required.

No pre-existing continuous curve was required.

The traversal rule came first.

---

# Chapter 9 — Fibonacci growth as a consequence of deduction

Start from

\[
(P_0,F_0)=(1,1).
\]

The subscript \(0\) labels the starting closure.

Deduce once:

\[
(1,1)\longmapsto(1,2).
\]

Deduce again:

\[
(1,2)\longmapsto(2,3).
\]

Again:

\[
(2,3)\longmapsto(3,5).
\]

Again:

\[
(3,5)\longmapsto(5,8).
\]

The Fibonacci sequence appears because the rule retains one value and extends the next by addition.

The important conceptual order is therefore

\[
\text{retain-and-extend traversal}
\longrightarrow
\text{Fibonacci recurrence},
\]

not the reverse.

The recurrence is the arithmetic readout of the traversal rule.

---

# Chapter 10 — The matrix is a compressed instruction

Once the physical operation is understood, linear algebra can compress it.

The same rule can be written

\[
\begin{pmatrix}
P_{n+1}\\
F_{n+1}
\end{pmatrix}
=
\begin{pmatrix}
0&1\\
1&1
\end{pmatrix}
\begin{pmatrix}
P_n\\
F_n
\end{pmatrix}.
\]

A matrix is a rectangular arrangement of numbers that encodes how input components are combined to make output components.

Read the first row \((0,1)\):

- take zero copies of old \(P\);
- take one copy of old \(F\);
- therefore new \(P\) equals old \(F\).

Read the second row \((1,1)\):

- take one copy of old \(P\);
- take one copy of old \(F\);
- add them;
- therefore new \(F=P+F\).

The matrix is not the primitive object. It is the compact written form of the traversal that has already been physically defined.

---

# Chapter 11 — Shape of the traversal

Two different questions must be kept separate.

### Question A

What rule moves the state?

Answer: the retain-and-extend deduction.

### Question B

What geometric properties does repeated deduction produce?

Now quantities such as orientation, area, eigen-directions, growth, contraction, and curvature can be introduced.

For one pair, define the update matrix

\[
M=
\begin{pmatrix}
0&1\\
1&1
\end{pmatrix}.
\]

For a vector

\[
v=(P,F),
\]

the next vector is \(Mv\).

The signed area formed by \(v\) and \(Mv\) is

\[
q(P,F)=\det(v,Mv).
\]

The word **determinant** here means the oriented area-scaling quantity associated with the two vectors.

Carrying out the arithmetic gives

\[
q(P,F)=P^2+PF-F^2.
\]

For the seed \((1,1)\), repeated deductions alternate the sign of this oriented area.

That alternating sign is a property of the traversal geometry. It is not yet physical spacetime curvature.

This distinction is essential:

> a trajectory can turn without the space of neighbouring trajectories being curved.

Curvature requires comparison of neighbouring traversals around a loop.

---

# Part III — Ductus and Calculus

# Chapter 12 — Calculus becomes a local readout of Ductus

Ductus does not replace calculus by decree. It asks what calculus is actually measuring.

## Scene

A car moves along a road.

The whole traversal is the path of the car through its admissible positions.

At one chosen moment, calculus can ask how quickly its position is changing.

Ductus asks first:

- what counts as the car-body;
- what road positions are admissible;
- what direction is retained;
- what constraints act on the next position;
- whether the next position is unique.

After that, the path may be represented by a function

\[
x(t).
\]

Here \(t\) labels measured time and \(x\) labels measured position.

The derivative

\[
\frac{dx}{dt}
\]

means the local rate at which the measured position changes with measured time.

In Ductus language:

> the derivative is a local numerical readout of an already specified traversal.

This reverses the usual teaching order. We do not begin from \(dx/dt\) and then try to imagine what it means. We begin from the traversal and introduce \(dx/dt\) only when local rate is the readout we need.

---

# Chapter 13 — Integration as retained accumulation

## Scene

Water flows into a bucket.

Each small interval contributes some additional amount of water.

The bucket retains what previously entered.

If \(Q(t)\) is the flow rate, then ordinary calculus writes accumulated volume as

\[
V(t)=V(t_0)+\int_{t_0}^{t}Q(\tau)\,d\tau.
\]

Read this physically before reading it algebraically:

- begin with retained volume at an initial time;
- traverse successive flow intervals;
- add each contribution;
- close at the final readout time.

The integral sign \(\int\) is therefore a compact instruction for continuous accumulation.

Ductus classifies integration as one special kind of retained traversal:

\[
\text{many local contributions}
\longrightarrow
\text{one retained total}.
\]

---

# Chapter 14 — Differential equations as traversal constraints

A differential equation does not merely contain derivatives. It restricts what local traversals are admissible.

For example,

\[
\frac{dx}{dt}=v
\]

says that admissible paths must have local slope \(v\).

Ductus reads the equation as a constraint on continuation:

> among all imaginable future positions, keep only paths whose local traversal obeys the stated relation.

This gives a useful hierarchy:

\[
\text{Ductus rule}
\supseteq
\text{admissible paths}
\supseteq
\text{chosen representation}
\supseteq
\text{calculus readout}.
\]

The symbol \(\supseteq\) means “contains or is broader than.”

The claim is methodological, not that every mathematical theory literally has this set-theoretic nesting.

---

# Part IV — Time and Space as Ductus Readouts

# Chapter 15 — Time as forward retained order

## Scene

A rotating hand returns to its old angle.

The visible phase repeats, but the event does not become the earlier event again.

Something has been retained through the repetition: ordered history.

## Ductus definition

Time is treated here first as the oriented ordering by which admissible relations become retained history.

This is not yet a clock reading.

A clock is a relational readout of duration.

Different clocks can use different physical processes while representing the same local elapsed duration after calibration.

## Step notation

Let

\[
n\rightarrow n+1
\]

mean that one closure has been retained and another is reached.

The number \(n\) is an order label. It need not initially be seconds.

This gives a primitive asymmetry:

\[
\text{retained}
\longrightarrow
\text{forward},
\]

rather than an unordered pair of interchangeable directions.

---

# Chapter 16 — Realised time and clock readout

The framework distinguishes the existence of ordered elapsed traversal from a particular instrument used to label it.

A second is treated as a unit of local elapsed time. Caesium oscillations, pendulum swings, light-travel counts, bucket-flow partitions, and other clocks are different relational readouts that can be calibrated to duration.

This means a clock does not create time. It supplies a reproducible mapping from traversal to a numerical label.

If a clock assigns an interval \(\Delta t\), the Greek capital delta \(\Delta\) means “difference between two readouts.”

Thus

\[
\Delta t=t_2-t_1
\]

means final clock reading minus initial clock reading.

---

# Chapter 17 — Space as measurable causal separation

## Scene

Suppose a signal leaves one distinction and later reaches another.

Once the propagation time and signal rule are calibrated, the relation can be assigned a spatial separation.

For a limiting causal signal in a locally calibrated frame,

\[
d=c\,\Delta t_{\mathrm c}.
\]

Here:

- \(d\) is measured light-path distance;
- \(c\) is the limiting causal propagation speed used in the calibration;
- \(\Delta t_{\mathrm c}\) is the measured travel-time interval in the chosen local frame.

Ductus reads this as

\[
\text{distinction}
\longrightarrow
\text{propagation relation}
\longrightarrow
\text{elapsed readout}
\longrightarrow
\text{measurable separation}.
\]

Space is therefore not introduced as an empty container before relations exist. Spatial coordinates are readouts of relations among distinguishable events or bodies.

---

# Chapter 18 — From local relation to four-component event

A local physical readout may need one temporal ordering component and several independently measurable spatial separations.

Write

\[
X^\mu=(T,X^1,X^2,X^3).
\]

The superscript \(\mu\) is an index. It tells us that \(X\) has several components. In this case the components are one temporal entry \(T\) and three spatial entries \(X^1,X^2,X^3\).

These symbols do not mean that the universe was assumed to be a box with three pre-existing rulers. They label a calibrated four-component local readout after independent relations have been identified.

With local isotropy and a universal limiting signal speed, the familiar light boundary can be written

\[
c^2\Delta t^2
-(\Delta x^1)^2
-(\Delta x^2)^2
-(\Delta x^3)^2
=0.
\]

This is a translation into standard spacetime geometry after the relational readout has been established.

---

# Part V — Carrier, Projection, and Readout

# Chapter 19 — Internal state versus visible event

A recurring mistake in mathematical physics is to identify the full internal state with whatever one measurement displays.

Ductus keeps three things separate:

1. **carrier** — the state structure capable of retaining and extending information;
2. **projection** — the rule selecting what becomes readable now;
3. **event** — the resulting physical readout.

A hidden difference may therefore matter even when the present projection makes it invisible, provided later deduction can make it readable.

This is why retained history can be physically relevant without being present in one instantaneous display.

---

# Chapter 20 — Eight-component carrier as a conditional construction

If four physical readout channels each require a retained and a forward role, the internal pair structure has eight components:

\[
(P,F),
\qquad
P\in\mathbb R^4,
\qquad
F\in\mathbb R^4.
\]

The symbol \(\mathbb R^4\) means an ordered list of four real numbers.

The update acts component by component:

\[
\mathcal M(P,F)=(F,P+F).
\]

The calligraphic symbol \(\mathcal M\) names the four-channel update rule.

This eight-component object is an internal carrier. It is not automatically an eight-dimensional physical spacetime.

If one additionally imposes specific discrete conditions—positive-definite lattice structure, even squared norms, self-duality, and minimum nonzero rank—then the rank-eight carrier is connected with the \(E_8\) lattice.

Those extra conditions are model assumptions or derived conditions that must be stated explicitly. They are not consequences of the word Ductus, of Fibonacci recurrence alone, or of ordinary spacetime measurement.

This separation is a permanent rule of the textbook:

> never hide an extra physical assumption inside a change of notation.

---

# Part VI — Curvature and Gravity

# Chapter 21 — A turning path is not yet curvature

## Scene

Draw a curved line on a flat sheet of paper.

The line turns, but the sheet can remain flat.

Therefore the turning of one trajectory does not prove curvature of the geometry in which it lies.

To detect curvature, compare how neighbouring directions are transported around a closed loop.

## Ductus interpretation

Take a relation from one local state to a neighbour.

Carry it around two different ordered routes that end at the same comparison point.

If the returned relation depends on the route, the loop contains a mismatch.

That mismatch is the geometric object from which curvature can be read after a continuum calibration is chosen.

This gives the chain

\[
\text{neighbouring traversal}
\longrightarrow
\text{transport}
\longrightarrow
\text{closed-loop comparison}
\longrightarrow
\text{mismatch}
\longrightarrow
\text{curvature readout}.
\]

---

# Chapter 22 — Continuum transport

When a network of local comparisons is refined so neighbouring calibrated differences become small, one may write a comparison link as

\[
L_\mu(x,\epsilon)
=
I+\epsilon A_\mu(x)+O(\epsilon^2).
\]

This notation is introduced only after the geometric operation is understood.

- \(L_\mu\) is the rule for comparing a state with a nearby state in direction \(\mu\);
- \(x\) labels the present location in the calibrated readout;
- \(\epsilon\) is a small separation scale;
- \(I\) means “do nothing” or identity transformation;
- \(A_\mu\) is the first-order comparison rule;
- \(O(\epsilon^2)\) means terms that become at least as small as the square of \(\epsilon\) as the refinement becomes finer.

Comparing the two orders around a small loop produces

\[
\mathcal F_{\mu\nu}
=
\partial_\mu A_\nu
-
\partial_\nu A_\mu
+
[A_\mu,A_\nu].
\]

This is standard connection-curvature structure.

Ductus contributes the physical interpretation:

> curvature is a mismatch in the deduced transport of relations around a closed comparison.

If the comparison rule is the metric-compatible spacetime connection, the loop mismatch is read as spacetime curvature.

---

# Chapter 23 — Gravity as determining relation

The framework uses **gravity** in a deliberately relational sense:

> gravity is the relations between objects determining the objects.

At the level of physical spacetime geometry, one readout of gravity is the way neighbouring histories constrain causal continuation and generate nontrivial transport mismatch.

This does not by itself supply a gravitational field equation.

A complete physical theory must separately state how matter, energy, or other sources determine the geometry and show that the resulting equations reproduce experiment.

Ductus therefore separates:

- kinematics: what continuations and comparisons are geometrically admissible;
- dynamics: which admissible continuation is physically selected and how sources affect it.

That distinction prevents a geometric picture from being mistaken for a complete dynamical theory.

---

# Part VII — Black Space and Readability

# Chapter 24 — Black space

In this framework, **black space** names an unresolved propagation context: a regime in which distinctions are not yet resolved into the particular relational gradient being read.

It is not automatically identical with the quantum-field-theory vacuum and it does not imply literal emptiness.

The term is used to contrast unresolved relational possibility with resolved readable structure.

A useful Ductus question is therefore not simply

> What is in empty space?

but

> What distinctions are available, what propagation can make them readable, and what relations survive the comparison?

This keeps black space as a readout/background concept rather than smuggling in an unsupported claim about microscopic ontology.

---

# Part VIII — Worked Deductions

# Chapter 25 — Translation of a triangle

## Scene

A triangle moves without changing side lengths or angles.

## Distinctions

The vertices remain distinguishable.

## Relations

Side lengths and internal angles are retained.

## Allowed traversal

All three vertices receive the same displacement.

## Deduction

If a displacement vector is \(u\), then each vertex \(v_i\) traverses as

\[
v_i\longmapsto v_i+u.
\]

The subscript \(i\) labels which vertex is being discussed.

## Invariant

For any two vertices,

\[
(v_i+u)-(v_j+u)=v_i-v_j.
\]

The internal separation is unchanged.

## Standard translation

This is an ordinary Euclidean translation.

## Ductus lesson

The object persists because the relation defining the triangle is invariant under the traversal.

---

# Chapter 26 — Rotation

## Scene

Rotate a rigid arrow around a fixed origin.

## Physical operation

The distance from the origin remains fixed while orientation changes.

## Symbolic compression

Once the operation is understood, a two-dimensional rotation can be written

\[
\begin{pmatrix}
x'\\y'\end{pmatrix}
=
\begin{pmatrix}
\cos\theta&-\sin\theta\\
\sin\theta&\cos\theta
\end{pmatrix}
\begin{pmatrix}x\\y\end{pmatrix}.
\]

The angle \(\theta\) tells how far the arrow turns.

The prime marks \(x'\) and \(y'\) as the new coordinates after traversal.

## Ductus lesson

The matrix is not “the rotation” in the physical sense. It is a compressed rule that deduces the new coordinates of the already-understood rotational traversal.

---

# Chapter 27 — Water from a watering can into a bucket

## Scene

Water leaves a watering-can opening, travels through air, and is retained by a bucket.

## Distinctions

We can distinguish:

- water still inside the can;
- water currently in flight;
- water already retained in the bucket.

## Relations

The traversal is constrained by:

- opening geometry;
- pressure and gravity;
- velocity of the exiting water;
- bucket boundary;
- time ordering.

## Ductus decomposition

Instead of beginning with a differential equation, begin with the transition structure:

\[
\text{stored}
\longrightarrow
\text{released}
\longrightarrow
\text{transported}
\longrightarrow
\text{captured}
\longrightarrow
\text{retained}.
\]

Each arrow is a different physical traversal and can therefore receive its own mathematical compiler.

For the retained bucket amount, calculus may then be the appropriate compiler:

\[
V_{n+1}=V_n+\Delta V_n
\]

for discrete pours, or

\[
V(t)=V(t_0)+\int_{t_0}^{t}Q(\tau)\,d\tau
\]

for a continuous flow-rate model.

## Ductus lesson

The integral is not discarded. It is placed at the exact stage where accumulation is the physical operation being performed.

---

# Chapter 28 — Interference

## Scene

Two waves arrive at the same readout point.

Their visible result depends on relative phase.

## Distinctions

Two propagation histories can remain distinct even if the final amplitudes partially or completely cancel.

## Relation

The readout depends on the relation between their phases, not only on the amplitude of either path separately.

## Ductus lesson

Cancellation at a projection does not imply that the traversals had no history.

This makes interference a natural example of why carrier, path, and readout should not be collapsed into one object.

---

# Part IX — The Ductus Rigor Gate

# Chapter 29 — Four questions every deduction must survive

Every claimed deduction should be tested by four gates.

## Gate 1 — What is primitive?

State what is being assumed rather than derived.

Examples:

- a distinction exists;
- a particular update rule is adopted;
- a limiting signal speed is universal;
- a discrete carrier satisfies evenness and self-duality.

These are not all the same kind of statement and must not be mixed.

## Gate 2 — What is actually deduced?

Show the chain from the primitives to the result.

If a result needs an extra condition, name it where it enters.

## Gate 3 — Is the result unique?

If several continuations satisfy the rules, Ductus returns a set, not a fake certainty.

## Gate 4 — What would make the deduction fail physically?

A physical theory must eventually meet measurement.

If two different internal constructions give the same readout, more data or a new experiment is needed to distinguish them.

---

# Chapter 30 — Deduction, prediction, and calibration

These words must remain separate.

## Deduction

A result follows from stated rules and premises.

## Prediction

A deduced result is mapped to an observable quantity that has not been used to fit the model.

## Calibration

A scale, unit, parameter, or mapping is fixed by comparison with one or more measurements.

A strong test therefore has the form

\[
\text{calibrate once}
\longrightarrow
\text{hold the rule fixed}
\longrightarrow
\text{deduce many new readouts}
\longrightarrow
\text{compare with experiment}.
\]

If every new observation requires a new free adjustment, the framework is fitting rather than predicting.

---

# Part X — A Compact Formal Core

# Chapter 31 — The minimal Ductus object

A useful minimal mathematical state is

\[
\mathcal X_n=(B_n,H_n,R_n).
\]

Do not read the symbols before their roles are clear:

- \(B_n\): the body or presently readable relational form at closure \(n\);
- \(H_n\): retained history required for future sufficiency;
- \(R_n\): relations and constraints acting at that closure.

The Ductus operator returns the admissible next states:

\[
\boxed{
\mathfrak D(\mathcal X_n)
=
\{\mathcal X_{n+1}:\mathcal X_{n+1}\text{ satisfies the traversal rules}\}.
}
\]

The Gothic-style letter \(\mathfrak D\) is simply a name for the Ductus operation.

If the set has one member, evolution is uniquely deduced.

If it has many members, the theory requires either:

- additional constraints;
- a probability law;
- a selection principle;
- a measurement rule;
- or an admission that the continuation is genuinely non-unique at that level.

This formulation is intentionally broad enough to contain deterministic mechanics, probabilistic theories, discrete automata, geometric transport, and continuous differential systems without pretending they are identical.

---

# Chapter 32 — Body persistence as an invariant

Suppose \(I(B)\) extracts the relation that defines the identity of a body.

A traversal preserves the body when

\[
I(B_{n+1})=I(B_n)
\]

through the relevant range of steps.

The detailed state may change while identity persists.

This gives a precise version of the intuitive statement:

> an object is a readable snapshot; a body is what survives the traversal.

Different sciences choose different invariants:

- rigid geometry may preserve distances;
- fluid parcels may preserve material labels over a chosen interval;
- wave modes may preserve frequency relations;
- a topological object may preserve connectivity;
- a physical particle model may preserve conserved quantum numbers.

Ductus does not decide the invariant in advance. The physical problem does.

---

# Chapter 33 — Future sufficiency

A present state is useful only if it retains enough information to determine the future readout claimed by the theory.

Suppose two internal histories look identical under a present projection but produce different next readouts.

Then the present projection is not a sufficient state description for that evolution.

Ductus therefore asks of every proposed state:

> If I erase this piece of history, can two states that now look identical evolve differently later?

If yes, the erased relation was dynamically relevant.

This is the **future-sufficiency test**.

It prevents a model from throwing away hidden history and then pretending the resulting state still determines the future.

---

# Part XI — Ductus as a Teaching Language

# Chapter 34 — The rule for introducing symbols

No symbol enters this book before the reader is told:

1. what physical or geometric object it refers to;
2. what operation the symbol performs or records;
3. what can be measured;
4. what is merely a label;
5. what assumptions make the operation valid.

For example, before writing

\[
\frac{dx}{dt},
\]

we first need:

- an identifiable body;
- a traversed relation called position;
- an ordered duration readout;
- a path on which local comparison makes sense.

Only then does the derivative become meaningful.

---

# Chapter 35 — The hierarchy of mathematical languages

Ductus treats established mathematics as a family of compilers for different kinds of traversal.

## Arithmetic

Combines discrete retained amounts.

## Algebra

Manipulates relations while preserving equivalence.

## Geometry

Represents form, separation, orientation, closure, and invariants.

## Linear algebra

Compresses relation-preserving transformations between multi-component states.

## Calculus

Describes local change and continuous accumulation.

## Differential equations

Constrain continuous admissible traversals.

## Probability

Weights multiple admissible continuations when the state does not select a unique one.

## Topology

Tracks relational properties that survive continuous deformation.

## Differential geometry

Describes local measurement and transport when comparison rules vary across the manifold.

The goal is not to replace these subjects with one vague word. The goal is to know **why each subject enters**.

---

# Chapter 36 — The shortest definition of the discipline

Ductus can now be compressed to one sentence:

> **Ductus is the study of how a physically or geometrically defined form may be deduced through its admissible traversal while retaining exactly the history required to determine future readout.**

Its basic question is:

\[
\boxed{
\text{Given what this is and what constrains it, what can it become next?}
}
\]

Its basic operation is:

\[
\boxed{
\text{deduce the traversal.}
}
\]

Its basic warning is:

\[
\boxed{
\text{do not confuse a readout of change with the rule that makes the change admissible.}
}
\]

---

# Appendix A — Vocabulary

**Admissible** — allowed by the stated physical or mathematical constraints.

**Black space** — the framework's unresolved propagation/readout context; not automatically the QFT vacuum or literal emptiness.

**Body** — a persistent relational form whose identity survives the transformations relevant to the problem.

**Calibration** — fixing a mapping between an abstract/readout quantity and a physical unit or measurement.

**Carrier** — an internal state structure capable of retaining distinctions needed for future traversal.

**Closure** — a stage at which a traversal resolves into a new readable state.

**Deduce** — derive admissible next form or forms from present form, retained history, and constraints.

**Distinction** — a difference capable of affecting present or future readout.

**Ductus** — the study of rule-governed traversal of form.

**Event** — a readable resolved state at a closure.

**Gravity** — in the framework's broad usage, relations between objects determining the objects; physical gravitational geometry is a specific readout/dynamical realization.

**History** — ordered retained information distinguishing otherwise similar present readouts.

**Invariant** — a relation that remains unchanged across an allowed traversal.

**Object** — a body as read at one stage of traversal.

**Projection** — a rule mapping internal state to a particular readout.

**Relation** — a constraint linking distinctions so that they help determine one another's admissible or readable state.

**Traversal** — ordered passage through admissible forms.

---

# Appendix B — Notation introduced so far

\[
A\neq B
\]
Two forms are distinguishable under the relevant readout.

\[
A\rightarrow B
\]
A traverses or leads to B.

\[
A\longmapsto B
\]
A specified rule maps A to B.

\[
(P,F)
\]
An ordered retained/forward pair.

\[
\operatorname{Ded}_R(X,H)
\]
The set of next forms deducible from state \(X\) and history \(H\) under rules \(R\).

\[
\varnothing
\]
The empty set: no admissible continuation.

\[
|S|
\]
The number of members in set \(S\).

\[
X_n
\]
State \(X\) at closure number \(n\).

\[
\Delta x
\]
Difference between two readouts of \(x\).

\[
\mathbb R^4
\]
The set of ordered four-component real-number states.

\[
\mathfrak D
\]
A general Ductus operator returning admissible next states.

---

# Appendix C — Source lineage and status discipline

This draft reorganizes the current Distinction Mechanics / Physical Expression material around the new Ductus terminology.

It preserves the following existing structural ideas:

- distinction before coordinate;
- relation before metric readout;
- object/body persistence through change;
- traversal as primitive operation;
- retained history and forward continuation;
- retain-and-extend / copy-rule evolution;
- separation of internal carrier from physical projection;
- time as forward retained order and clocks as calibrated readouts;
- space as measurable relational/causal separation;
- four-component physical readout distinct from an eight-component retained/forward carrier;
- loop transport rather than single-path turning as the relevant curvature test;
- gravity as determining relation;
- black space as an unresolved framework context rather than automatically literal vacuum;
- future sufficiency as a test of whether a state has discarded dynamically relevant history.

The draft also imposes an explicit status discipline:

1. **Definition** — fixes vocabulary.
2. **Primitive / assumption** — accepted input to a derivation.
3. **Deduction** — follows from the stated inputs.
4. **Calibration** — fixes a scale or physical interpretation against measurement.
5. **Prediction** — observable consequence not separately fitted.
6. **Standard translation** — expression of the same operation in established mathematics.
7. **Open physical claim** — requires further derivation or experiment.

This distinction is essential if Ductus is to become a rigorous mathematical language rather than only a change of terminology.

---

# Appendix D — Proposed next volume

A second volume can build directly from this foundation:

1. Ductus of lines, circles, spheres, helices, and surfaces.
2. Ductus of oscillation and phase.
3. Ductus of fluids: continuity, transport, vorticity, and Navier–Stokes.
4. Ductus of light: propagation, interference, causal boundaries, and readout.
5. Ductus of clocks and projective time.
6. Ductus of curvature and gravitation.
7. Ductus of probabilistic and quantum state spaces.
8. Ductus of discrete carriers and \(E_8\).
9. Ductus of thermodynamic retention and irreversibility.
10. Ductus compilers: how to translate one physical traversal into algebra, calculus, tensors, differential forms, numerical simulation, and formal proof.

The rule for every volume remains the same:

> show the traversal first; introduce the mathematics only when the reader can already picture what the mathematics must do.
