from fractions import Fraction
from collections import Counter
from math import gcd

def T(n): return (3*n+1)//2 if n%2 else n//2

def v2(n): return (n & -n).bit_length()-1

counts=Counter(); outcomes=Counter()
for n in range(1,200000,2):
    x=n+1; a=v2(x); m=x>>a; Q=2**a+3**a
    y=n
    for j in range(a):
        assert y%2==1 and y+1==2**(a-j)*3**j*m
        assert Fraction(2,y+1)==Fraction(2,x)*Fraction(2,3)**j
        y=T(y)
    assert y%2==0 and y+1==3**a*m
    assert (x+y+1)%Q==0
    assert ((x+y+1)//Q)==m
    t=v2(y); z=y
    for j in range(t):
        assert z%2==0; z=T(z)
    assert z%2 and z==(3**a*m-1)//2**t
    assert Fraction(z+1)==Fraction(3**a,2**(a+t))*x+1-Fraction(1,2**t)
    assert (z<n)==((2**(a+t)-3**a)*m>2**t-1)
    assert (z>n)==((2**(a+t)-3**a)*m<2**t-1)
    for k in (1,2,3,4,5,8):
        assert (t>=k)==(m%(2**k)==pow(3**a,-1,2**k))
        counts['handoff congruences']+=1
    if a==2: assert (z<n)==(m%4==1)
    outcomes['descent' if z<n else 'growth' if z>n else 'equal']+=1
    counts['odd runs and returns']+=1
for n in range(1,200001):
    r=(n+1)%13
    assert (T(n)+1)%13==(8*r if n%2 else 7*(r+1))%13
    counts['13-grid branches']+=1
for h in range(1,13):
    M=2**h
    for w in range(M):
        A,B=1,0; L=None
        bits=[(w>>j)&1 for j in range(h)]
        for j,e in enumerate(bits):
            if e: A,B=3*A,3*B+2**j
            D=2**(j+1)-A
            if D>0: L=B//D if L is None else min(L,B//D)
        r=(-pow(A,-1,M)*B)%M; n0=r or M
        ks={0,1,2}
        if L is not None:
            k=(L-n0)//M
            ks.update(i for i in (k-1,k,k+1) if i>=0)
        for k in ks:
            n=n0+M*k; y=n; survives=True
            for e in bits:
                assert y%2==e; y=T(y); survives=survives and y>=n
            assert y==(A*n+B)//M
            assert survives==(L is None or n<=L)
            counts['prefix lift comparisons']+=1
        counts['parity cylinders']+=1
for q in range(2,1001):
    assert 2*q%q==3*q%q and T(2*q)%q!=T(3*q)%q
    counts['fixed modulus counterexamples']+=1
for k in range(1,41):
    n=8**k-5; y=n
    for j in range(k):
        for e in (1,1,0): assert y%2==e; y=T(y)
    assert y+5==9**k
    counts['repeated 110 finite witnesses']+=1
assert (3+1)%13==(315+1)%13==4
assert v2(4)==v2(316)==2 and gcd(1,6)==gcd(79,6)==1
assert v2(9-1)==3 and v2(9*79-1)==1
assert (9-1)//8==1 and (9*79-1)//2==355
print(dict(counts)); print(dict(outcomes)); print('All assertions passed.')
