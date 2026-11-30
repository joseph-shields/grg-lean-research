#!/usr/bin/env python3
"""Independent numerical cross-check of PUB06 Corollary 5.2's 63 subsets.

This is computational evidence only. It does not certify an exact spectrum or
replace the Lean proof of the source statement.
"""
import hashlib
import itertools
import json
import math
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parents[1]
phi = (1 + math.sqrt(5)) / 2
raw = np.array([
    [0, 1, phi], [0, 1, -phi], [1, phi, 0],
    [1, -phi, 0], [phi, 0, 1], [phi, 0, -1],
], dtype=float)
axes = raw / math.sqrt(1 + phi * phi)
a = 1 / math.sqrt(2)
b = 1 / math.sqrt(6)
basis = np.array([
    [[a, 0, 0], [0, -a, 0], [0, 0, 0]],
    [[b, 0, 0], [0, b, 0], [0, 0, -2*b]],
    [[0, a, 0], [a, 0, 0], [0, 0, 0]],
    [[0, 0, a], [0, 0, 0], [a, 0, 0]],
    [[0, 0, 0], [0, 0, a], [0, a, 0]],
])
assert np.allclose(np.einsum('aij,bij->ab', basis, basis), np.eye(5), atol=1e-15)
blocks = []
for n in axes:
    reading = np.array([q @ n - n * (n @ q @ n) for q in basis]).T
    blocks.append(reading.T @ reading)
expected_min = {
    1: 0., 2: 0., 3: 3/5 - 1/math.sqrt(5),
    4: 2/5, 5: 7/10, 6: 6/5,
}
rows = []
for k in range(1, 7):
    for subset in itertools.combinations(range(6), k):
        spectrum = np.linalg.eigvalsh(sum((blocks[i] for i in subset), np.zeros((5, 5))))
        rows.append({'retained_axes_1_based': [i+1 for i in subset],
                     'eigenvalues_ascending': [float(x) for x in spectrum]})
worst = {k: min(row['eigenvalues_ascending'][0] for row in rows
                if len(row['retained_axes_1_based']) == k) for k in range(1, 7)}
max_worst_residual = max(abs(worst[k]-expected_min[k]) for k in worst)
triple_classes = [sorted([3/5+s/math.sqrt(5)] +
                         [3/5-s*math.sqrt(5)/20+t*math.sqrt(29)/20
                          for t in (-1, 1) for _ in range(2)])
                  for s in (-1, 1)]
four_plane = sorted([6/5-x for x in
                     (4/5, 1/5, 1/2+1/(2*math.sqrt(5)),
                      1/2-1/(2*math.sqrt(5)), 0)])
five_plane = sorted([7/10, 7/10, 6/5, 6/5, 6/5])
def max_residual(got, expected):
    return max(abs(x-y) for x, y in zip(got, expected))
pattern_residual = max(
    min(max_residual(row['eigenvalues_ascending'], pattern)
        for pattern in triple_classes) if len(row['retained_axes_1_based']) == 3 else
    max_residual(row['eigenvalues_ascending'], four_plane)
        if len(row['retained_axes_1_based']) == 4 else
    max_residual(row['eigenvalues_ascending'], five_plane)
        if len(row['retained_axes_1_based']) == 5 else
    max_residual(row['eigenvalues_ascending'], [6/5]*5)
        if len(row['retained_axes_1_based']) == 6 else 0
    for row in rows)
source = ROOT / 'sources/PUB06/source/paper.tex'
output = {
    'claim': 'PUB06/WHOLE-ORBIT-ERASURE',
    'source': str(source), 'source_sha256': hashlib.sha256(source.read_bytes()).hexdigest(),
    'method': 'numpy float64, direct tangent projection of five Frobenius-orthonormal STF basis matrices; all 63 nonempty subsets',
    'independent_of_lean': True,
    'limitation': 'Numerical cross-check, not exact or Lean-certified; least-squares error bound is not tested.',
    'reference_worst_minimum': expected_min,
    'computed_worst_minimum': worst,
    'max_abs_worst_minimum_residual': max_worst_residual,
    'max_abs_k3_to_k6_full_spectrum_residual': pattern_residual,
    'tolerance': 1e-12,
    'success': max_worst_residual < 1e-12 and pattern_residual < 1e-12
               and len(rows) == 63,
    'subsets': rows,
}
dest = ROOT / 'verification/computations/PUB06-erasure-subsets.json'
dest.write_text(json.dumps(output, indent=2) + '\n')
print(f"{'PASS' if output['success'] else 'FAIL'}: {len(rows)} subsets; "
      f"max worst-minimum residual {max_worst_residual:.3g}; "
      f"max k=3..6 spectrum residual {pattern_residual:.3g}")
if not output['success']:
    raise SystemExit(1)
