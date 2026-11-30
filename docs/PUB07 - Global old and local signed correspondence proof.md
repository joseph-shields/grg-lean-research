# PUB07 — explicit old history and local signed continuation

**Source:** Section 5's claim that the chosen expanding radiation branch extends locally through inverse scale $s=0$. The exact Lean theorem is `supercritical_global_old_matches_local_signed` in `Continuance/ReciprocalRadiation/GlobalOldLocalCorrespondence.lean`.

**Status:** Lean identifies a signed local scalar solution with the **specified explicit supercritical old history** on a nonempty interval ending at its finite conformal future. Together with the separately checked local uniqueness theorem, this proves uniqueness among local solutions of the same scalar ODE through zero. The result is homogeneous and does not establish a generic metric, matter-field or quantum-state crossover.

Let $a_-(t)$ be the explicit old expanding radiation branch with $m,k,\Lambda>0$ and $m\Lambda>9k^2/4$. Fix $t_0>0$. Its [[PUB07 - Old conformal coordinate proof|conformal coordinate]] has finite future endpoint $E$, and the [[PUB07 - Old conformal image inverse proof|unique image inverse]] gives $t(\eta)\to+\infty$ and $1/a_-(t(\eta))\to0$ as $\eta\uparrow E$. The [[PUB07 - Old conformal endpoint derivative proof|old-side extension]] has value zero and left derivative $-\sqrt{\Lambda/3}$ at $E$.

Independently, the [[PUB07 - Local signed continuation proof|local ODE proof]] constructs $s(x)$ through $s(0)=0$ with

$$
s'=-\sqrt{\frac\Lambda3-ks^2+\frac m3s^4},
\qquad s(x)>0\quad(x<0),
\qquad s(x)<0\quad(x>0)
$$

on sufficiently short intervals. Shift this solution to the old endpoint by $x=\eta-E$. Lean uses the continuous endpoint value, both old-side derivatives and a local Lipschitz neighborhood of the vector field to apply **backward ODE uniqueness** on $[E-\delta,E]$ for some $\delta>0$. It proves

$$
\frac1{a_-(t(\eta))}=s(\eta-E)
\qquad (E-\delta\le\eta<E).
$$

At $\eta=E$, both inverse-scale extensions equal zero. Lean proves $0<\delta<\min(\varepsilon,E)$, so the old overlap is inside the actual positive-time coordinate image and the local ODE interval. The previously checked local uniqueness theorem says any other solution of this scalar ODE through zero agrees near zero. On the next side, $s<0$ and $a_+=-bs>0$ for the positive alternative bridge scale; its conformal radiation equation and proper-time orientation were checked in the local proof.

This identifies the specified **homogeneous scalar branch** and its local signed continuation. It does not splice a positive physical radius across zero; old and next positive radii occupy disjoint domains. Generic CCC metrics, fields, quantum states and dust-era matching remain outside this theorem.

[[PUB07 - Supporting claims and evidence|Supporting-claim inventory]] · [[PUB07 - Proof Package|PUB07 package]] · [[PUB07 - A Global Consistency Test for Reciprocal Radiation Cosmologies|Working paper]].
