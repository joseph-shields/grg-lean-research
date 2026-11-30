#!/usr/bin/env python3
"""Number Ocean v0.5: independent exact-arithmetic integrations.

Only the Python standard library is required here. Integer polynomials are
stored low-degree coefficient first. No special real constants are inputs.
"""
from __future__ import annotations
from collections import Counter, defaultdict
from itertools import product
from math import gcd, factorial, lcm
from typing import Iterable, Sequence


def validate(b: int, q: int, r: int = 0) -> None:
    if b < 2 or q < 2 or not 0 <= r < q:
        raise ValueError('Require base >= 2, modulus >= 2, and 0 <= state < modulus.')


def factor(n: int) -> dict[int, int]:
    if n < 1:
        raise ValueError('Factorization requires a positive integer.')
    ans: dict[int, int] = {}
    p = 2
    while p * p <= n:
        while n % p == 0:
            ans[p] = ans.get(p, 0) + 1
            n //= p
        p += 1
    if n > 1:
        ans[n] = ans.get(n, 0) + 1
    return ans


def order(b: int, q: int) -> int:
    if q == 1:
        return 1
    if q < 1 or gcd(b, q) != 1:
        raise ValueError('Multiplicative order requires a unit modulo a positive modulus.')
    r, n = b % q, 1
    while r != 1:
        r = r * b % q
        n += 1
    return n


def orbit(b: int, q: int, r: int = 1) -> tuple[list[int], list[int]]:
    validate(b, q, r)
    seen: dict[int, int] = {}
    seq: list[int] = []
    while r not in seen:
        seen[r] = len(seq)
        seq.append(r)
        r = b * r % q
    j = seen[r]
    return seq[:j], seq[j:]


def all_cycles(b: int, q: int) -> list[list[int]]:
    validate(b, q)
    if gcd(b, q) != 1:
        raise ValueError('This cycle enumerator is for invertible multiplication.')
    unseen = set(range(q))
    cycles: list[list[int]] = []
    while unseen:
        prefix, cyc = orbit(b, q, min(unseen))
        assert not prefix
        unseen.difference_update(cyc)
        cycles.append(cyc)
    return cycles


def word(b: int, q: int, r: int, k: int = 1) -> int:
    validate(b, q, r)
    if k < 1:
        raise ValueError('Word width must be positive.')
    return b**k * r // q


def poly_value(coeffs: Sequence[int], x: int) -> int:
    v = 0
    for c in reversed(coeffs):
        v = v * x + c
    return v


def poly_normal_form(coeffs: Sequence[int], b: int, q: int) -> dict:
    """P(x) = (x-b) H(x) + q*C + rho, 0 <= rho < q (exact)."""
    validate(b, q)
    if not coeffs:
        raise ValueError('Supply at least a constant coefficient.')
    work = list(coeffs)
    h = [0] * (len(work) - 1)
    for j in range(len(work) - 1, 0, -1):
        h[j - 1] = work[j]
        work[j - 1] += b * work[j]
        work[j] = 0
    c, rho = divmod(work[0], q)
    return {'quotient_coeffs': h, 'integer_multiple': c,
            'residual': rho, 'evaluation': work[0]}


def kernel_image_sizes(q: int, scalar: int) -> tuple[int, int]:
    if q < 2:
        raise ValueError('Modulus must be at least 2.')
    g = gcd(q, scalar)
    return g, q // g


def joint_readout_sizes(q: int, scalars: Sequence[int]) -> tuple[int, int]:
    if q < 2 or not scalars:
        raise ValueError('Supply a modulus >= 2 and one or more multipliers.')
    g = gcd(q, *scalars)
    return g, q // g


def two_valuation(n: int) -> int:
    if n <= 0:
        raise ValueError('The finite 2-adic valuation requires a positive integer.')
    v = 0
    while n % 2 == 0:
        n //= 2
        v += 1
    return v


def synchronized_mirror(b: int, q: int) -> dict:
    """CRT mirror criterion, including the fixed-mirror modulus 2 endpoint."""
    validate(b, q)
    if gcd(b, q) != 1:
        raise ValueError('Mirror synchronization here requires invertible multiplication.')
    if q == 2:
        return {'reachable': True, 'fixed_mirror': True, 'local': [], 'half_time': 0}
    rows = []
    for p, a in factor(q).items():
        m = p**a
        if m == 2:  # Here +1 = -1, so this factor imposes no time constraint.
            continue
        L = order(b, m)
        local_mirror = L % 2 == 0 and pow(b, L//2, m) == m-1
        rows.append({'prime': p, 'exponent': a, 'modulus': m, 'order': L,
                     'two_valuation': two_valuation(L), 'mirror': local_mirror})
    reachable = all(x['mirror'] for x in rows) and len({x['two_valuation'] for x in rows}) == 1
    return {'reachable': reachable, 'fixed_mirror': False, 'local': rows,
            'half_time': order(b, q)//2 if reachable else None}


def poly_recurrence_coefficients(c: Sequence[int]) -> list[int]:
    """For r[n+d] = sum c[j]*r[n+j] modulo q, return P(x)."""
    if not c:
        raise ValueError('A recurrence needs at least one preceding coefficient.')
    return [-a for a in c] + [1]


def carry_witness(b: int, q: int, r: int, c: Sequence[int]) -> dict:
    """Exact carry lift and induced digit law for any resonant recurrence."""
    validate(b, q, r)
    P = poly_recurrence_coefficients(c)
    if poly_value(P, b) % q:
        raise ValueError('The proposed recurrence is not valid for all states.')
    d = len(c)
    states = [r]
    for _ in range(d+1):
        states.append(b*states[-1] % q)
    digits = [b*x//q for x in states]
    carries = []
    for n in (0, 1):
        numerator = sum(c[j]*states[n+j] for j in range(d)) - states[n+d]
        assert numerator % q == 0
        carries.append(numerator//q)
    digit_defect = digits[d] - sum(c[j]*digits[j] for j in range(d))
    return {'states': states, 'digits': digits, 'carry_current': carries[0],
            'carry_next': carries[1], 'digit_defect': digit_defect,
            'predicted_digit_defect': carries[1] - b*carries[0]}


def recurrence_survey(limit: int = 600) -> list[dict]:
    rows = []
    for b in (2, 3, 5, 10):
        for d in range(2, 6):
            for c in product((0, 1), repeat=d):
                if not any(c):
                    continue
                value = poly_value(poly_recurrence_coefficients(c), b)
                if value <= 1:
                    continue
                for q in range(2, min(limit, value)+1):
                    if value % q == 0:
                        rows.append({'base': b, 'degree': d,
                                     'coeffs_low_to_high': ''.join(map(str, c)),
                                     'modulus': q, 'resonance_value': value})
    return rows


def word_graph(b: int, q: int, states: Sequence[int], k: int) -> dict:
    B = b**k
    bins: dict[int, list[int]] = defaultdict(list)
    outs: dict[int, set[int]] = defaultdict(set)
    for r in states:
        w = word(b, q, r, k)
        bins[w].append(r)
        outs[w].add(word(b, q, B*r % q, k))
    return {'vertices': len(bins), 'edges': sum(len(x) for x in outs.values()),
            'branching_vertices': sum(len(x)>1 for x in outs.values()),
            'injective': len(bins) == len(states),
            'deterministic': all(len(x)==1 for x in outs.values())}


def dynamical_centralizer_size(b: int, q: int) -> int:
    """All state permutations commuting with a reversible T_b (not only affine)."""
    counts = Counter(map(len, all_cycles(b, q)))
    return __import__('functools').reduce(
        lambda a, item: a * item[0]**item[1] * factorial(item[1]), counts.items(), 1)


def fraction_normalization(b: int, q: int, r: int, t: int) -> tuple:
    """Equivalent rational coordinates yield the same digit and normalized next state."""
    from fractions import Fraction
    validate(b, q, r)
    if t < 1:
        raise ValueError('Scale factor must be positive.')
    d, s = divmod(b*r, q)
    dd, ss = divmod(b*t*r, t*q)
    return d, Fraction(s,q), dd, Fraction(ss,t*q)


def polynomial_rule_onset(b: int, q: int, scalar: int, r: int = 1) -> int | None:
    """First n with q | scalar*b**n*r; None if the rule never becomes true.

    scalar is P(b). Once the equality holds, it holds at every later time.
    The result is therefore the exact onset of a modular recurrence along a state.
    """
    validate(b,q,r)
    M=q//gcd(q,scalar*r)
    fb=factor(b)
    onset=0
    for p,a in factor(M).items():
        if p not in fb:
            return None
        onset=max(onset,(a+fb[p]-1)//fb[p])
    return onset
