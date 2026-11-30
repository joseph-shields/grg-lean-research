"""Exact scalar recovery for invertible rank-two modular recurrences.

Task: U(a,f)=(f,a+kappa*f) mod q, with first-coordinate readings at known,
distinct, nonnegative integer times. No floating-point operations are used.
The bounded decoder is a reference implementation, not a fast coding library.
"""
from __future__ import annotations
from collections import Counter
from functools import lru_cache
from math import gcd
from typing import Sequence

class RecoveryError(ValueError):
    """Base class for a rejected reconstruction request."""
class AmbiguousRecord(RecoveryError):
    """At least two allowed states match the record and error budget."""
class InconsistentRecord(RecoveryError):
    """No allowed state matches the record and error budget."""
class WorkLimit(RecoveryError):
    """The requested reference computation exceeds its explicit budget."""

def integer(value: int, name: str, minimum: int = 0) -> int:
    if isinstance(value, bool) or not isinstance(value, int) or value < minimum:
        raise ValueError(f"{name} must be an integer >= {minimum}")
    return value

def validated_times(times: Sequence[int]) -> tuple[int, ...]:
    result = tuple(times)
    if not result:
        raise ValueError("A nonempty acquisition schedule is required")
    for t in result:
        integer(t, "time")
    if len(set(result)) != len(result):
        raise ValueError("Acquisition times must be distinct")
    return result

def parameters(q: int, kappa: int) -> None:
    integer(q, "q", 2)
    integer(kappa, "kappa", 1)

def residue(value: int, q: int) -> int:
    if isinstance(value, bool) or not isinstance(value, int):
        raise ValueError("A reading or state coordinate must be an integer")
    return value % q

@lru_cache(maxsize=16384)
def sequence_pair(kappa: int, n: int, q: int | None = None) -> tuple[int, int]:
    """Return A_n,A_(n+1) by exact fast doubling; optionally reduce modulo q."""
    integer(kappa, "kappa", 1)
    integer(n, "n")
    if q is not None:
        integer(q, "q", 2)
    a, b = 0, 1
    for bit in bin(n)[2:]:
        even = a * (2*b-kappa*a)
        odd = a*a+b*b
        a, b = (even, odd) if bit == "0" else (odd, kappa*odd+even)
        if q is not None:
            a, b = a % q, b % q
    return a, b

def row(t: int, q: int, kappa: int = 1) -> tuple[int, int]:
    parameters(q, kappa)
    a, b = sequence_pair(kappa, t, q)
    return (b-kappa*a) % q, a

def encode(state: Sequence[int], times: Sequence[int], q: int,
           kappa: int = 1) -> tuple[int, ...]:
    parameters(q, kappa)
    ts = validated_times(times)
    if len(state) != 2:
        raise ValueError("A state has exactly two coordinates")
    a, f = (residue(x, q) for x in state)
    return tuple((u*a+v*f) % q for u, v in (row(t,q,kappa) for t in ts))

def fibre_count(times: Sequence[int], q: int, kappa: int = 1) -> int:
    parameters(q, kappa)
    ts = validated_times(times)
    t0 = min(ts)
    answer = q
    for t in ts:
        answer = gcd(answer, sequence_pair(kappa,t-t0,q)[0])
    return answer

def bezout(values: Sequence[int]) -> tuple[int, tuple[int, ...]]:
    if not values:
        raise ValueError("Empty Bezout problem")
    g, coefficients = int(values[0]), [1]
    for value in values[1:]:
        r0,r1,s0,s1,t0,t1 = g,int(value),1,0,0,1
        while r1:
            quotient = r0 // r1
            r0,r1,s0,s1,t0,t1 = r1,r0-quotient*r1,s1,s0-quotient*s1,t1,t0-quotient*t1
        if r0 < 0:
            r0,s0,t0 = -r0,-s0,-t0
        g = r0
        coefficients = [s0*c for c in coefficients]+[t0]
    return g,tuple(coefficients)

def backward(state: tuple[int,int], n: int, q: int, kappa: int) -> tuple[int,int]:
    a,b = sequence_pair(kappa,n,q)
    sign = -1 if n % 2 else 1
    x,y = state
    return (sign*(b*x-a*y)) % q, (sign*(-a*x+(b-kappa*a)*y)) % q

def recover_exact(times: Sequence[int], values: Sequence[int], q: int,
                  kappa: int = 1) -> tuple[int,int]:
    """Invert an injective schedule and check all readings for consistency."""
    parameters(q,kappa)
    ts = validated_times(times)
    if len(ts) != len(values):
        raise ValueError("One value per time is required")
    ys = tuple(residue(v,q) for v in values)
    pairs = sorted(zip(ts,ys))
    t0,a0 = pairs[0]
    multipliers, rhs = [], []
    for t,y in pairs[1:]:
        u,v = row(t-t0,q,kappa)
        multipliers.append(v)
        rhs.append((y-u*a0) % q)
    g,weights = bezout([q]+multipliers)
    if g != 1:
        raise AmbiguousRecord(f"The schedule has {g} states per attained record; consistency not decided")
    f0 = sum(c*y for c,y in zip(weights[1:],rhs)) % q
    answer = backward((a0,f0),t0,q,kappa)
    if encode(answer,ts,q,kappa) != ys:
        raise InconsistentRecord("No exact state matches every supplied reading")
    return answer

@lru_cache(maxsize=1024)
def prime_divisors(q: int) -> tuple[int,...]:
    integer(q,"q",2)
    out,divisor = [],2
    while divisor*divisor <= q:
        if q % divisor == 0:
            out.append(divisor)
            while q % divisor == 0:
                q //= divisor
        divisor = 3 if divisor == 2 else divisor+2
    if q > 1:
        out.append(q)
    return tuple(out)

@lru_cache(maxsize=2048)
def rank_of_apparition(kappa: int, p: int) -> int:
    """Prime-field projective period. Trial division and O(p) iteration.

    This is exact but is not a large-integer factorization algorithm.
    """
    integer(kappa,"kappa",1)
    integer(p,"p",2)
    if prime_divisors(p) != (p,):
        raise ValueError("rank_of_apparition expects a prime")
    a,b = 0,1
    for n in range(1,p+2):
        a,b = b,(a+kappa*b) % p
        if a == 0:
            return n
    raise ArithmeticError("Projective period exceeded p+1")

def state_distance(times: Sequence[int], q: int, kappa: int = 1) -> int:
    parameters(q,kappa)
    ts = validated_times(times)
    largest = 0
    for p in prime_divisors(q):
        z = rank_of_apparition(kappa,p)
        largest = max(largest,max(Counter(t % z for t in ts).values()))
    return len(ts)-largest

def distance_witness(times: Sequence[int], q: int, kappa: int = 1) -> tuple[int,int]:
    """A nonzero state difference attaining the exact state separation."""
    parameters(q,kappa)
    ts = validated_times(times)
    best = None
    for p in prime_divisors(q):
        z = rank_of_apparition(kappa,p)
        for cls,count in Counter(t % z for t in ts).items():
            if best is None or count > best[0]:
                best = (count,p,cls)
    _,p,t = best
    u,v = row(t,p,kappa)
    return ((q//p)*v) % q, (-(q//p)*u) % q

def optimal_distance(m: int, q: int, kappa: int = 1) -> int:
    integer(m,"m",1)
    parameters(q,kappa)
    z = min(rank_of_apparition(kappa,p) for p in prime_divisors(q))
    return m-(m+z-1)//z

def decode(times: Sequence[int], observed: Sequence[int | None], q: int,
           kappa: int = 1, errors: int = 0, max_states: int = 1_000_000) -> tuple[int,int]:
    """Enumerate states and return only a unique in-budget candidate.

    None denotes a known erasure. Correct recovery of the true state requires
    that the actual errors lie within the declared budget and the model is right.
    """
    parameters(q,kappa)
    integer(errors,"errors")
    integer(max_states,"max_states",1)
    ts = validated_times(times)
    if len(ts) != len(observed):
        raise ValueError("One observation per time is required")
    obs = tuple(None if v is None else residue(v,q) for v in observed)
    if q*q > max_states:
        raise WorkLimit(f"{q*q} states exceed limit {max_states}")
    rows = [row(t,q,kappa) for t in ts]
    found = None
    for a in range(q):
        for f in range(q):
            mismatches = 0
            for (u,v),value in zip(rows,obs):
                if value is not None and (u*a+v*f) % q != value:
                    mismatches += 1
                    if mismatches > errors:
                        break
            if mismatches <= errors:
                if found is not None:
                    raise AmbiguousRecord("At least two states match the declared budget")
                found = (a,f)
    if found is None:
        raise InconsistentRecord("No state matches the declared budget")
    return found
