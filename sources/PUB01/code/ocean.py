"""Small exact engine used by the standalone Number Ocean paper.

The core module uses only Python's standard library. Integers are unbounded;
all modular outputs use the canonical representative in range(q).
"""
from __future__ import annotations
from dataclasses import dataclass
from fractions import Fraction
from math import gcd
from typing import Sequence

@dataclass(frozen=True)
class Ocean:
    base: int
    modulus: int

    def __post_init__(self) -> None:
        if not isinstance(self.base, int) or self.base < 2:
            raise ValueError('base must be an integer >= 2')
        if not isinstance(self.modulus, int) or self.modulus < 2:
            raise ValueError('modulus must be an integer >= 2')

    def divide(self, r: int, multiplier: int | None = None) -> tuple[int, int]:
        if not isinstance(r, int) or not 0 <= r < self.modulus:
            raise ValueError('r must be a canonical remainder')
        a = self.base if multiplier is None else multiplier
        if not isinstance(a, int) or a < 1:
            raise ValueError('multiplier must be a positive integer')
        return divmod(a*r, self.modulus)

    def word(self, r: int, width: int) -> int:
        if not isinstance(width, int) or width < 1:
            raise ValueError('width must be a positive integer')
        return self.divide(r, self.base**width)[0]

    def orbit(self, r: int) -> tuple[list[int], list[int]]:
        self.divide(r)  # validate before iteration
        seen: dict[int, int] = {}; states: list[int] = []
        while r not in seen:
            seen[r] = len(states); states.append(r)
            r = self.divide(r)[1]
        cut = seen[r]
        return states[:cut], states[cut:]

    def recover_word(self, w: int, width: int) -> int:
        B = self.base**width
        if B < self.modulus:
            raise ValueError('width is below the full-space recovery threshold')
        r = (self.modulus*w+B-1)//B
        if not 0 <= r < self.modulus or self.word(r,width) != w:
            raise ValueError('word is not attained by this machine')
        return r

    def lift(self, blocks: Sequence[int], width: int = 1,
             states: Sequence[int] | None = None) -> set[int]:
        """Return all possible end states of a finite compatible output history."""
        candidates = set(range(self.modulus) if states is None else states)
        if not blocks:
            return candidates
        candidates = {r for r in candidates if self.word(r,width) == blocks[0]}
        B = self.base**width
        for w in blocks[1:]:
            candidates = {self.divide(r,B)[1] for r in candidates}
            candidates = {r for r in candidates if self.word(r,width) == w}
        return candidates

    def rational_series_value(self, r: int) -> Fraction:
        pre, cyc = self.orbit(r)
        b = self.base; t = len(pre); L = len(cyc)
        prefix = sum((Fraction(self.divide(s)[0],b**(i+1)) for i,s in enumerate(pre)),Fraction())
        block = sum(self.divide(s)[0]*b**(L-1-i) for i,s in enumerate(cyc))
        return prefix + Fraction(block,b**t*(b**L-1))


def value(coefficients: Sequence[int], b: int) -> int:
    """Evaluate low-to-high polynomial coefficients by Horner's rule."""
    v=0
    for c in reversed(coefficients): v=v*b+c
    return v


def valuation(n: int, p: int) -> int:
    if n < 1 or p < 2:
        raise ValueError('valuation requires n>0 and a prime p>=2')
    v=0
    while n%p==0: v+=1; n//=p
    return v


def factors(n: int) -> dict[int,int]:
    if n < 1: raise ValueError('positive integer required')
    out={}; p=2
    while p*p <= n:
        while n%p==0: out[p]=out.get(p,0)+1; n//=p
        p+=1
    if n>1: out[n]=out.get(n,0)+1
    return out


def onset(b: int, q: int, a: int, r: int) -> int | None:
    """First n with q | a*b**n*r, or None when it never happens."""
    M=q//gcd(q,a*r)
    need=0
    for p,v in factors(M).items():
        if b%p: return None
        step=valuation(b,p)
        need=max(need,(v+step-1)//step)
    return need


def quadratic_update(a: int, f: int, kappa: int, q: int) -> tuple[int,int]:
    return f%q, (a+kappa*f)%q


def dual_read(a: int,f: int,b: int,kappa: int,q: int) -> tuple[int,int]:
    if (b*b-kappa*b-1)%q:
        raise ValueError('base is not a root of the quadratic modulo q')
    gamma=(kappa-b)%q
    return (a+b*f)%q,(a+gamma*f)%q


def dual_recover(r: int,s: int,b: int,kappa: int,q: int) -> tuple[int,int]:
    gamma=(kappa-b)%q; delta=(gamma-b)%q
    if gcd(q,delta)!=1:
        raise ValueError('dual reading is not injective; use retained-slot coordinates')
    f=pow(delta,-1,q)*(s-r)%q
    return (r-b*f)%q,f


def future_partition(updates: Sequence[Sequence[int]], outputs: Sequence[int]) -> tuple[int,...]:
    """Coarsest all-future output partition for finite deterministic total maps."""
    n=len(outputs)
    if n==0 or any(len(u)!=n or any(not 0<=v<n for v in u) for u in updates):
        raise ValueError('nonempty state set and total maps required')
    def labels(items):
        lookup={}
        return tuple(lookup.setdefault(x,len(lookup)) for x in items)
    p=labels(outputs)
    while True:
        new=labels((p[s],tuple(p[u[s]] for u in updates)) for s in range(n))
        if new==p:return p
        p=new
