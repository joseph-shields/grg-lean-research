#!/usr/bin/env python3
"""Exact all-pairs cross-check of PUB04 root-graph neighbour intersections."""

import hashlib
import json
from pathlib import Path

from generate_pub04_root_geometry import SOURCE, read_rows

ROOT = Path(__file__).resolve().parents[1]
DEST = ROOT / "verification/computations/PUB04-intersection-exact.json"
DOT_CLASS = {8: 0, 4: 1, 0: 2, -4: 3, -8: 4}
COEFFICIENTS = (
    (1, 1, 1, 1, 1),
    (8, 4, 0, -4, -8),
    (35, 5, -5, 5, 35),
    (112, -4, 0, 4, -112),
    (84, -6, 4, -6, 84),
)
LEVELS = (0, 28, 48, 58, 60)


def main():
    rows = read_rows()
    relation = []
    for x in rows:
        r = []
        for y in rows:
            dot = sum(a * b for a, b in zip(x, y))
            if dot not in DOT_CLASS:
                raise RuntimeError(f"Unexpected doubled-root dot product: {dot}")
            r.append(DOT_CLASS[dot])
        relation.append(r)
    neighbours = [[k for k, cls in enumerate(row) if cls == 1] for row in relation]
    if any(len(row) != 56 for row in neighbours):
        raise RuntimeError("A source root does not have graph degree 56")
    table = [None] * 5
    counts_by_class = [0] * 5
    for i in range(240):
        for j in range(240):
            cls = relation[i][j]
            counts = [0] * 5
            for k in neighbours[i]:
                counts[relation[k][j]] += 1
            counts = tuple(counts)
            if table[cls] is None:
                table[cls] = counts
            elif counts != table[cls]:
                raise RuntimeError(f"Intersection mismatch at pair ({i}, {j})")
            counts_by_class[cls] += 1
    for level, coeff in zip(LEVELS, COEFFICIENTS):
        adjacency_eigenvalue = 56 - level
        for cls, row in enumerate(table):
            if sum(n * coeff[t] for t, n in enumerate(row)) != \
                    adjacency_eigenvalue * coeff[cls]:
                raise RuntimeError(f"Table eigenvalue mismatch at ({level}, {cls})")
    result = {
        "success": True,
        "method": "Exact integer scan of every ordered root pair and its 56 neighbours",
        "source_sha256": hashlib.sha256(SOURCE.read_bytes()).hexdigest(),
        "ordered_pairs": 240 * 240,
        "neighbor_checks": 240 * 240 * 56,
        "relation_pair_counts": counts_by_class,
        "intersection_table": table,
        "levels": list(LEVELS),
        "scope": "Independent exact Python cross-check of the same all-pairs table proved in Lean by reflection transport.",
    }
    DEST.write_text(json.dumps(result, indent=2) + "\n")
    print("PASS: exact PUB04 neighbour intersections on all 57,600 ordered pairs")


if __name__ == "__main__":
    main()
