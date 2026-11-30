"""Exact sampling and history certificates for Continuance Arithmetic Pass 08.

All state-recovery and Collatz certificate arithmetic uses integers/Fraction.
The sampling theorem concerns scalar coordinates of the two-slot carrier,
not arbitrary decimal digit strings. Collatz certificates certify finite
prefixes or specified residue-class tails, not the full conjecture.
"""
from __future__ import annotations
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache
from math import gcd
from typing import Iterable, Sequence


def _integer(x: int, name: str, minimum: int = 0) -> int:
    if isinstance(x, bool) or not isinstance(x, int) or x < minimum:
        raise ValueError(f'{name} must be an integer >= {minimum}')
    return x


@lru_cache(maxsize=32768)
def recurrence_pair(kappa: int, n: int, modulus: int | None = None) -> tuple[int, int]:
    """Return A_n,A_(n+1), A_0=0,A_1=1,A_(n+1)=kappa*A_n+A_(n-1)."""
    _integer(kappa, 'kappa', 1); _integer(n, 'n')
    if modulus is not None: _integer(modulus, 'modulus', 2)
    a,b=0,1
    for bit in bin(n)[2:]:
        d=a*(2*b-kappa*a); e=a*a+b*b
        a,b=(d,e) if bit=='0' else (e,kappa*e+d)
        if modulus is not None: a%=modulus; b%=modulus
    return a,b


def row(n: int, q: int, kappa: int=1) -> tuple[int,int]:
    a,b=recurrence_pair(kappa,n,q)
    return (b-kappa*a)%q,a


def schedule(times: Sequence[int]) -> tuple[int,...]:
    if not times: raise ValueError('At least one sample is required')
    out=tuple(_integer(t,'sample time') for t in times)
    if len(set(out))!=len(out): raise ValueError('Repeated acquisition times are not admitted')
    return out


def codeword(state: tuple[int,int], times: Sequence[int], q: int, kappa: int=1) -> tuple[int,...]:
    _integer(q,'q',2); times=schedule(times)
    a,f=state
    if not isinstance(a,int) or not isinstance(f,int): raise ValueError('Integer states required')
    return tuple((u*a+v*f)%q for u,v in (row(t,q,kappa) for t in times))


def ambiguity_count(times: Sequence[int],q: int,kappa: int=1) -> int:
    """Number of initial states in each attained reading fibre."""
    _integer(q,'q',2); times=schedule(times); t0=min(times)
    g=q
    for t in times: g=gcd(g,recurrence_pair(kappa,t-t0,q)[0])
    return g


def xgcd(a: int,b: int) -> tuple[int,int,int]:
    old_r,r=a,b;old_s,s=1,0;old_t,t=0,1
    while r:
        quo=old_r//r
        old_r,r=r,old_r-quo*r
        old_s,s=s,old_s-quo*s
        old_t,t=t,old_t-quo*t
    if old_r<0: return -old_r,-old_s,-old_t
    return old_r,old_s,old_t


def bezout(values: Sequence[int]) -> tuple[int,tuple[int,...]]:
    if not values: raise ValueError('Nonempty integer list required')
    g=values[0];co=[1]
    for value in values[1:]:
        g,s,t=xgcd(g,value);co=[c*s for c in co]+[t]
    return g,tuple(co)


def _backward(state:tuple[int,int],n:int,q:int,kappa:int) -> tuple[int,int]:
    # U^(-n) = (-1)^n [[A_(n+1), -A_n],[-A_n,A_(n-1)]].
    an,bn=recurrence_pair(kappa,n,q);sgn=-1 if n%2 else 1
    a,f=state
    return (sgn*(bn*a-an*f))%q,(sgn*(-an*a+(bn-kappa*an)*f))%q


def recover_exact(times: Sequence[int],values:Sequence[int],q:int,kappa:int=1) -> tuple[int,int]:
    """Recover a full initial pair using any jointly invertible schedule.

    Rejects ambiguous schedules and inconsistent records; no arbitrary
    representative is returned in either case.
    """
    times=schedule(times);_integer(q,'q',2)
    if len(times)!=len(values): raise ValueError('One value per sample time required')
    if any(not isinstance(v,int) for v in values): raise ValueError('Integer readouts required')
    ix=sorted(range(len(times)),key=lambda i:times[i]);ts=[times[i] for i in ix];ys=[values[i]%q for i in ix]
    a0=ys[0];coeff=[];rhs=[]
    for t,y in zip(ts[1:],ys[1:]):
        u,v=row(t-ts[0],q,kappa);coeff.append(v);rhs.append((y-u*a0)%q)
    g,weights=bezout([q]+coeff)
    if g!=1: raise ValueError(f'Readings leave {g} compatible states, not a unique state')
    f0=sum(c*y for c,y in zip(weights[1:],rhs))%q
    original=_backward((a0,f0),ts[0],q,kappa)
    if codeword(original,times,q,kappa)!=tuple(v%q for v in values):
        raise ValueError('Inconsistent record: no exact trajectory has these values')
    return original


def prime_factors(n:int) -> tuple[int,...]:
    _integer(n,'n',2);ans=[];p=2
    while p*p<=n:
        if n%p==0:
            ans.append(p)
            while n%p==0:n//=p
        p=3 if p==2 else p+2
    if n>1:ans.append(n)
    return tuple(ans)


@lru_cache(maxsize=2048)
def rank_apparition(kappa:int,p:int) -> int:
    """First positive n with A_n=0 modulo p (works for any p>=2).

    Finite-state search, not a general large-prime factorization routine.
    """
    _integer(kappa,'kappa',1);_integer(p,'p',2)
    a,b=0,1
    for n in range(1,p*p+1):
        a,b=b,(a+kappa*b)%p
        if a==0:return n
    raise ArithmeticError('Invertible recurrence failed to return')


def separation_distance(times:Sequence[int],q:int,kappa:int=1) -> int:
    """Minimum Hamming separation of records of distinct initial states.

    Equals the code's minimum distance for an injective schedule; is zero
    when distinct initial states give an identical record.
    """
    times=schedule(times);_integer(q,'q',2)
    worst=max(max(Counter(t%rank_apparition(kappa,p) for t in times).values()) for p in prime_factors(q))
    return len(times)-worst


def distance_witness(times:Sequence[int],q:int,kappa:int=1) -> tuple[int,int]:
    """Nonzero state whose record has exactly the stated separation distance."""
    times=schedule(times);best=None
    for p in prime_factors(q):
        z=rank_apparition(kappa,p);buckets=Counter(t%z for t in times)
        residue,count=max(buckets.items(),key=lambda x:x[1])
        if best is None or count>best[0]:best=(count,p,residue)
    _,p,t=best;u,v=row(t,p,kappa)
    return ((q//p)*v)%q,(-(q//p)*u)%q


def decode_bounded(times:Sequence[int],observed:Sequence[int|None],q:int,
                   errors:int=0,kappa:int=1,max_states:int=1_000_000) -> tuple[int,int]:
    """Reference exhaustive decoder with an explicit work cap.

    None marks a known erasure. It returns only a unique state within the
    promised substitution-error radius. This is a small-modulus verifier,
    not a claimed asymptotically efficient production decoder.
    """
    times=schedule(times);_integer(q,'q',2);_integer(errors,'errors')
    if len(times)!=len(observed):raise ValueError('Mismatched readout length')
    if any(v is not None and not isinstance(v,int) for v in observed):raise ValueError('Residues or None required')
    if q*q>max_states:raise ValueError('Reference decoder state budget exceeded')
    matches=[]
    rows=[row(t,q,kappa) for t in times]
    for a in range(q):
        for f in range(q):
            d=0
            for (u,v),obs in zip(rows,observed):
                if obs is not None and (u*a+v*f)%q!=obs%q:
                    d+=1
                    if d>errors:break
            if d<=errors:
                matches.append((a,f))
                if len(matches)>1:raise ValueError('Ambiguous within the declared error budget')
    if not matches:raise ValueError('No compatible state within the declared error budget')
    return matches[0]


def shortcut(n:int) -> int:
    if not isinstance(n,int):raise ValueError('Integer required')
    return (3*n+1)//2 if n&1 else n//2


def parity_record(n:int,length:int) -> tuple[tuple[int,...],int]:
    _integer(length,'length');bits=[]
    for _ in range(length):
        bits.append(n&1);n=shortcut(n)
    return tuple(bits),n


def _bits(bits:Sequence[int]) -> tuple[int,...]:
    b=tuple(bits)
    if any(bit not in (0,1) for bit in b):raise ValueError('Parity bits must be zero or one')
    return b


def word_affine(bits:Sequence[int]) -> tuple[int,int,int]:
    b=_bits(bits);A,B,M=1,0,1
    for bit in b:
        if bit:A,B=3*A,3*B+M
        M*=2
    return A,B,M


def word_residue(bits:Sequence[int]) -> int:
    A,B,M=word_affine(bits)
    return (-B*pow(A,-1,M))%M if M>1 else 0


def concatenate_affine(first:Sequence[int],second:Sequence[int]) -> tuple[int,int,int]:
    a,b,m=word_affine(first);c,d,n=word_affine(second)
    return c*a,c*b+m*d,m*n


@dataclass(frozen=True)
class PrefixCertificate:
    bits:tuple[int,...]
    multiplier:int
    carry:int
    modulus:int
    residue:int
    least_positive:int
    survivor_upper:int|None
    survivor_lifts:int|None
    def as_dict(self):
        return {'bits':''.join(map(str,self.bits)),'multiplier':self.multiplier,
                'carry':self.carry,'modulus':self.modulus,'residue':self.residue,
                'least_positive':self.least_positive,'survivor_upper':self.survivor_upper,
                'survivor_lifts':self.survivor_lifts}


def prefix_certificate(bits:Sequence[int]) -> PrefixCertificate:
    """Exact starting cylinder and all-prefix non-descent upper endpoint.

    survivor_lifts is the number of positive cylinder starts whose first
    len(bits) iterates all stay >= their own starting value. None means
    the tested prefixes impose no upper bound. This is not convergence.
    """
    bits=_bits(bits);A,B,M=1,0,1;upper=None
    for bit in bits:
        if bit:A,B=3*A,3*B+M
        M*=2;D=M-A
        if D>0:
            endpoint=B//D
            upper=endpoint if upper is None else min(upper,endpoint)
    residue=word_residue(bits);n0=residue if residue else M
    count=None if upper is None else max(0,1+(upper-n0)//M)
    return PrefixCertificate(bits,A,B,M,residue,n0,upper,count)


def check_prefix_certificate(record:dict) -> bool:
    """Recompute a JSON certificate with explicit comparisons (safe under -O)."""
    try:
        bits=tuple(int(b) for b in record['bits'])
        return prefix_certificate(bits).as_dict()==record
    except (ValueError,KeyError,TypeError):return False


def canonical_step(n:int) -> dict:
    _integer(n,'canonical positive odd n',1)
    if not n&1 or (n+1)%3==0:raise ValueError('Canonical odd input required')
    def v(x,p):
        if x<=0:raise ValueError('Valuation of a positive integer required')
        j=0
        while x%p==0:x//=p;j+=1
        return j
    k=v(n+1,2);lam=(n+1)//(2**k);Y=lam*3**k;t=v(Y-1,2)
    e=(Y-1)//(2**t);p=v(e+1,2);z=(e+1)//2**p;d=v(z,3);mu=z//3**d
    return {'k':k,'lam':lam,'t':t,'p':p,'d':d,'mu':mu,'Y':Y,'e':e,'next_n':mu*2**(p+d)-1}


def odd_step(n:int) -> int:
    _integer(n,'n',1)
    if n%2==0:raise ValueError('Odd input required')
    m=3*n+1
    while m%2==0:m//=2
    return m
