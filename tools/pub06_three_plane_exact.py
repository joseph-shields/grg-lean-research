#!/usr/bin/env python3
"""Exact Q(sqrt(5)) spectral and lower-bound certificates for PUB06 triples.

G is the sum of the three actual plane information matrices, F=2H is the
STF Frobenius Gram matrix, and lambda=(3-sqrt(5))/5. All arithmetic uses
Fraction pairs. This is computational evidence, not a Lean proof.
"""
from fractions import Fraction
from itertools import combinations, permutations
from pathlib import Path
import hashlib
import json

from pub06_four_plane_exact import (
    Quad5, PLANES, H, ldl, null_witness, quadratic, reconstruction,
)

ROOT = Path(__file__).resolve().parents[1]
Q = Quad5
ZERO, ONE = Q(), Q(1)
N = 5
F = [[Q(2) * H[i][j] for j in range(N)] for i in range(N)]
LAMBDA = Q(Fraction(3, 5), Fraction(-1, 5))


def p_add(a, b):
    return [
        (a[k] if k < len(a) else ZERO) + (b[k] if k < len(b) else ZERO)
        for k in range(max(len(a), len(b)))
    ]


def p_mul(a, b):
    out = [ZERO for _ in range(len(a) + len(b) - 1)]
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return out


def sign_of_permutation(p):
    return -1 if sum(p[i] > p[j] for i in range(len(p)) for j in range(i + 1, len(p))) % 2 else 1


def characteristic(g):
    """det(zF-G)/det(F); det(F)=24 for the printed STF coordinates."""
    entries = [[[(-g[i][j]), F[i][j]] for j in range(N)] for i in range(N)]
    poly = [ZERO for _ in range(N + 1)]
    for p in permutations(range(N)):
        term = [Q(sign_of_permutation(p))]
        for i in range(N):
            term = p_mul(term, entries[i][p[i]])
        poly = p_add(poly, term)
    return [x / Q(24) for x in poly]


def source_class_polynomial(sign):
    linear = [Q(Fraction(-3, 5), Fraction(-sign, 5)), ONE]
    quad = [Q(Fraction(3, 10), Fraction(-3 * sign, 50)),
            Q(Fraction(-6, 5), Fraction(sign, 10)), ONE]
    return p_mul(linear, p_mul(quad, quad))


def main():
    source = ROOT / 'sources/PUB06/source/paper.tex'
    supplement = ROOT / 'sources/PUB06/source/supplement.tex'
    expected = {sign: source_class_polynomial(sign) for sign in (-1, 1)}
    rows = []
    for axes in combinations(range(6), 3):
        g = [[sum((PLANES[k][i][j] for k in axes), ZERO)
              for j in range(N)] for i in range(N)]
        poly = characteristic(g)
        matching = [sign for sign in (-1, 1) if poly == expected[sign]]
        assert len(matching) == 1, axes
        sign = matching[0]
        defect = [[g[i][j] - LAMBDA * F[i][j] for j in range(N)]
                  for i in range(N)]
        lower, diagonal = ldl(defect)
        assert all(reconstruction(lower, diagonal, i, j) == defect[i][j]
                   for i in range(N) for j in range(N)), axes
        assert all(x.sign() >= 0 for x in diagonal), axes
        zeros = [k for k, x in enumerate(diagonal) if x == ZERO]
        assert len(zeros) == (1 if sign == -1 else 0), axes
        row = {
            'retained_axes_1_based': [k + 1 for k in axes],
            'source_triple_sign': sign,
            'characteristic_coefficients_ascending': [x.record() for x in poly],
            'defect_matrix': [[x.record() for x in line] for line in defect],
            'lower_triangular': [[x.record() for x in line] for line in lower],
            'diagonal': [x.record() for x in diagonal],
        }
        if zeros:
            witness = null_witness(lower, zeros[0])
            norm = quadratic(F, witness)
            assert any(x != ZERO for x in witness) and norm.sign() > 0, axes
            assert quadratic(defect, witness) == ZERO, axes
            assert quadratic(g, witness) == LAMBDA * norm, axes
            row.update({
                'zero_pivot': zeros[0],
                'equality_witness': [x.record() for x in witness],
                'witness_frobenius_squared': norm.record(),
                'witness_retained_energy': quadratic(g, witness).record(),
            })
        rows.append(row)
    assert sum(x['source_triple_sign'] == -1 for x in rows) == 10
    assert sum(x['source_triple_sign'] == 1 for x in rows) == 10
    output = {
        'claim': 'PUB06/WHOLE-ORBIT-ERASURE',
        'source': str(source),
        'source_sha256': hashlib.sha256(source.read_bytes()).hexdigest(),
        'supplement': str(supplement),
        'supplement_sha256': hashlib.sha256(supplement.read_bytes()).hexdigest(),
        'arithmetic': 'Exact Fraction pairs [a,b] represent a+b*sqrt(5).',
        'matrix_contract': 'G=sum of actual three plane coefficient Gram matrices; F=2H is the STF Frobenius Gram matrix; defect=G-(3-sqrt(5))/5*F.',
        'characteristic_contract': 'det(zF-G)/det(F), det(F)=24, agrees exactly with the two printed factorized source polynomials.',
        'limitation': 'Exact standard-library arithmetic certificate; this Python algorithm and its matrix correspondence are not yet Lean checked.',
        'success': True,
        'triples': rows,
    }
    dest = ROOT / 'verification/computations/PUB06-three-plane-exact.json'
    dest.write_text(json.dumps(output, indent=2) + '\n')
    print('PASS: 20 exact triple polynomials, LDL bounds, 10 positive-norm sharp witnesses')


if __name__ == '__main__':
    main()
