#!/usr/bin/env python3
"""Exact Q(sqrt(5)) certificates for PUB06 four-retained sensitivity.

The five STF coordinates are (Qxx,Qyy,Qxy,Qxz,Qyz), with Frobenius form
2 H where H=x²+y²+xy+z²+w²+t². For an erased pair i,j, the matrix
M=(8/5)H-E_i-E_j is congruent to a nonnegative diagonal LDLᵀ matrix.
This program checks each identity using Fraction arithmetic, including an
exact null witness. It is computational evidence, not a Lean proof.
"""
from fractions import Fraction as Rational
import hashlib
import itertools
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]

class Quad5:
    """a+b*sqrt(5) with exact rational a,b."""
    __slots__ = ('a', 'b')
    def __init__(self, a=0, b=0):
        self.a, self.b = Rational(a), Rational(b)
    def __add__(self, other):
        other = quad(other)
        return Quad5(self.a+other.a, self.b+other.b)
    __radd__ = __add__
    def __neg__(self):
        return Quad5(-self.a, -self.b)
    def __sub__(self, other):
        return self + -quad(other)
    def __rsub__(self, other):
        return quad(other) - self
    def __mul__(self, other):
        other = quad(other)
        return Quad5(self.a*other.a+5*self.b*other.b,
                     self.a*other.b+self.b*other.a)
    __rmul__ = __mul__
    def __truediv__(self, other):
        other = quad(other)
        denominator = other.a*other.a-5*other.b*other.b
        if denominator == 0:
            raise ZeroDivisionError
        return Quad5((self.a*other.a-5*self.b*other.b)/denominator,
                     (self.b*other.a-self.a*other.b)/denominator)
    def __eq__(self, other):
        other = quad(other)
        return self.a == other.a and self.b == other.b
    def sign(self):
        if self.a == 0:
            return (self.b > 0) - (self.b < 0)
        if self.b == 0:
            return (self.a > 0) - (self.a < 0)
        if self.a > 0 and self.b > 0:
            return 1
        if self.a < 0 and self.b < 0:
            return -1
        difference = self.a*self.a - 5*self.b*self.b
        if self.a > 0:
            return (difference > 0) - (difference < 0)
        return (difference < 0) - (difference > 0)
    def record(self):
        return [str(self.a), str(self.b)]

def quad(value):
    return value if isinstance(value, Quad5) else Quad5(value)

ZERO, ONE = Quad5(), Quad5(1)
SQRT5_OVER5 = Quad5(0, Rational(1,5))
SMALL_SQ = Quad5(Rational(1,2), -Rational(1,10))
LARGE_SQ = Quad5(Rational(1,2), Rational(1,10))
N = 5

def zeros():
    return [[ZERO for _ in range(N)] for _ in range(N)]

def add_outer(matrix, vector, scale=ONE):
    for row in range(N):
        for col in range(N):
            matrix[row][col] += scale*vector[row]*vector[col]

def plane_information(position, sign):
    """Exact Gram matrix of one actual tangent reading (two components)."""
    matrix = zeros()
    if position == 'yz':
        first, second = 2, 3
        u2, v2 = SMALL_SQ, LARGE_SQ
        tangent = [sign*SQRT5_OVER5, sign*2*SQRT5_OVER5,
                   ZERO, ZERO, v2-u2]
    elif position == 'xy':
        first, second = 3, 4
        u2, v2 = SMALL_SQ, LARGE_SQ
        tangent = [sign*SQRT5_OVER5, -sign*SQRT5_OVER5,
                   v2-u2, ZERO, ZERO]
    else:
        assert position == 'xz'
        first, second = 2, 4
        u2, v2 = LARGE_SQ, SMALL_SQ
        tangent = [sign*2*SQRT5_OVER5, sign*SQRT5_OVER5,
                   ZERO, v2-u2, ZERO]
    add_outer(matrix, [ONE if k == first else ZERO for k in range(N)], u2)
    add_outer(matrix, [ONE if k == second else ZERO for k in range(N)], v2)
    matrix[first][second] += sign*SQRT5_OVER5
    matrix[second][first] += sign*SQRT5_OVER5
    add_outer(matrix, tangent)
    return matrix

PLANES = [plane_information(kind, sign)
          for kind in ('yz','xy','xz') for sign in (1,-1)]
H = [[Quad5(1 if row == col else Rational(1,2)
            if {row,col} == {0,1} else 0)
      for col in range(N)] for row in range(N)]

def ldl(matrix):
    diagonal = []
    lower = [[ONE if row == col else ZERO for col in range(N)]
             for row in range(N)]
    for col in range(N):
        pivot = matrix[col][col] - sum(
            (lower[col][k]*lower[col][k]*diagonal[k]
             for k in range(col)), ZERO)
        diagonal.append(pivot)
        for row in range(col+1,N):
            numerator = matrix[row][col] - sum(
                (lower[row][k]*lower[col][k]*diagonal[k]
                 for k in range(col)), ZERO)
            if pivot == ZERO:
                assert numerator == ZERO, 'zero pivot has nonzero cross term'
            else:
                lower[row][col] = numerator/pivot
    return lower, diagonal

def reconstruction(lower, diagonal, row, col):
    return sum((lower[row][k]*diagonal[k]*lower[col][k]
                for k in range(N)), ZERO)

def null_witness(lower, zero_pivot):
    """Solve lower.T * q = e_zero_pivot by backward substitution."""
    q = [ZERO for _ in range(N)]
    for col in range(N-1,-1,-1):
        q[col] = (ONE if col == zero_pivot else ZERO) - sum(
            (lower[row][col]*q[row] for row in range(col+1,N)), ZERO)
    return q

def quadratic(matrix, vector):
    return sum((vector[row]*matrix[row][col]*vector[col]
                for row in range(N) for col in range(N)), ZERO)

if __name__ == "__main__":
    rows = []
    for i,j in itertools.combinations(range(6),2):
        matrix = [[Quad5(Rational(8,5))*H[row][col]
                   - PLANES[i][row][col] - PLANES[j][row][col]
                   for col in range(N)] for row in range(N)]
        lower, diagonal = ldl(matrix)
        assert all(reconstruction(lower,diagonal,row,col) == matrix[row][col]
                   for row in range(N) for col in range(N))
        assert all(value.sign() >= 0 for value in diagonal)
        nulls = [k for k,value in enumerate(diagonal) if value == ZERO]
        assert len(nulls) == 1
        witness = null_witness(lower, nulls[0])
        assert any(value != ZERO for value in witness)
        assert quadratic(matrix,witness) == ZERO
        frobenius_sq = 2*quadratic(H,witness)
        assert frobenius_sq.sign() > 0
        omitted_energy = quadratic(PLANES[i],witness)+quadratic(PLANES[j],witness)
        assert omitted_energy == Quad5(Rational(4,5))*frobenius_sq
        retained_energy = Quad5(Rational(6,5))*frobenius_sq-omitted_energy
        assert retained_energy == Quad5(Rational(2,5))*frobenius_sq
        rows.append({
            'erased_axes_1_based':[i+1,j+1],
            'diagonal': [value.record() for value in diagonal],
            'lower_triangular': [[value.record() for value in row] for row in lower],
            'null_coordinate_witness': [value.record() for value in witness],
            'witness_frobenius_squared': frobenius_sq.record(),
            'witness_retained_energy': retained_energy.record(),
        })

    source = ROOT/'sources/PUB06/source/paper.tex'
    output = {
        'claim':'PUB06/WHOLE-ORBIT-ERASURE',
        'source':str(source),
        'source_sha256':hashlib.sha256(source.read_bytes()).hexdigest(),
        'lean_source_binding':'Continuance.OrbitalQuadrupole.ico_plane_info_matrix_is_actual_readout and ico_four_retained_defect_source',
        'arithmetic':'Exact Fraction pairs [a,b] represent a+b*sqrt(5); no floating point.',
        'quadratic_form':'STF coordinates [Qxx,Qyy,Qxy,Qxz,Qyz]; tr(Q²)=2 qᵀ H q.',
        'certificate':'For each erased pair, M=(8/5)H-E_i-E_j=L D Lᵀ; D>=0 and has exactly one zero pivot. Listed q solves Lᵀq=e_zero, tr(Q²)>0 and retained energy=(2/5)tr(Q²).',
        'limitation':'Exact arithmetic computational certificate. Lean checks its separately written source matrix, but does not check this Python LDL calculation or equivalence of the Python and Lean matrix entries; Corollary 5.2 remains partial.',
        'success':True,
        'pairs':rows,
    }
    dest=ROOT/'verification/computations/PUB06-four-plane-exact.json'
    dest.write_text(json.dumps(output,indent=2)+'\n')
    print(f'PASS: {len(rows)} erased pairs; exact LDL, nonnegative pivots, positive-norm sharp witnesses')
