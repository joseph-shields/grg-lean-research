# PUB02 — distance bucket and witness proof

**Source:** frozen `sources/PUB02/source/paper.tex`, exact separation formula and reference algorithms; supplied `sources/PUB02/code/recovery.py`, `state_distance` and `distance_witness` at lines 158–188. Lean file: `Continuance/ScheduledRecovery/DistanceBucketList.lean`.

## List counts and exact distance

The source forms $t\bmod z_\kappa(p)$ for every acquisition time and counts each observed residue class. `listClassCount` represents that finite-list frequency. Lean proves that it equals the indexed `acquisitionBucket` used in the mathematical theorem, including repeated residue classes and unsorted schedules. A class absent from the list has count zero, so taking a maximum over observed classes gives the same value as taking a maximum over all $z_\kappa(p)$ classes.

`observedPrimeBucketMax` takes that largest count across every actual prime factor of $q$. For a nonempty list and $q\ge2$, Lean proves the source-shaped expression

$$
|T|-\max_{p\mid q}\max_{r\text{ observed}}\#\{t\in T:t\bmod z_\kappa(p)=r\}
=d_T,
$$

where $d_T$ is the already checked distance between records of **distinct states**. The equality continues to give zero when a schedule is noninjective. It uses the existing prime-factor separation theorem; it does not assume every record is attainable.

## The returned witness

For a prime factor $p$ and a residue class $r$, the source takes the sampling row $(u,v)$ at time $r$ and returns the vector $(q/p)(v,-u)$ modulo $q$. `residueClassWitness` represents that exact coordinate formula. Lean proves it is nonzero, and its record has weight $|T|$ minus the count of class $r$. `observed_class_witness_attains` proves that **if the selected class has the global maximum count**, this returned vector attains $d_T$. The proof works for any maximizing class, so ties do not affect correctness.

The sampling row and rank are tied to the checked matrix recurrence and first-zero loop in [[PUB02 - Sampling directions proof]] and [[PUB02 - Distance helper rank search proof]]. The independent source-bound check still compares `state_distance` and `distance_witness` with direct recurrence enumeration on **1,887** settings each. Its receipt now binds both Lean files as well as the frozen source and checker hashes.

**Remaining software scope:** the [[PUB02 - Trial division implementation proof|source-shaped factor arithmetic]] and [[PUB02 - Optimal distance runner proof|optimal-distance runner]] are now Lean checked for ordinary typed inputs, while this proof uses actual prime factors and ranks in its list expression. Python `Counter` behavior on arbitrary objects and exception ordering remain open. The finite source check is evidence only on its declared domain.

[[PUB02 - Proof Package|PUB02 package]] · [[PUB02 - Supporting claims and evidence|Evidence map]]
