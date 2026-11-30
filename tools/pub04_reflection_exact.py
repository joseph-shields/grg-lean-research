#!/usr/bin/env python3
"""Exact source-root reflection orbit certificate for the PUB04 symmetry route."""

from collections import Counter, deque
import hashlib
import json
from pathlib import Path

from generate_pub04_root_geometry import SOURCE, read_rows

ROOT = Path(__file__).resolve().parents[1]
DEST = ROOT / "verification/computations/PUB04-reflection-exact.json"
GENERATORS = (160, 190, 195, 162, 164, 167, 15, 175)


def main():
    roots = read_rows()
    index = {row: i for i, row in enumerate(roots)}
    maps = []
    for a_index in GENERATORS:
        a = roots[a_index]
        permutation = []
        for x in roots:
            dot = sum(u * v for u, v in zip(x, a))
            if dot % 4:
                raise RuntimeError("Reflection coefficient is not integral")
            reflected = tuple(u - (dot // 4) * v for u, v in zip(x, a))
            if reflected not in index:
                raise RuntimeError("Reflected root is outside the supplied root list")
            permutation.append(index[reflected])
        if any(permutation[permutation[i]] != i for i in range(240)):
            raise RuntimeError("Root reflection is not involutive")
        for i in range(240):
            for j in range(240):
                left = sum(u * v for u, v in
                           zip(roots[permutation[i]], roots[permutation[j]]))
                right = sum(u * v for u, v in zip(roots[i], roots[j]))
                if left != right:
                    raise RuntimeError("Root reflection changed a dot product")
        maps.append(permutation)
    distance = [-1] * 240
    parent = [0] * 240
    parent_generator = [0] * 240
    distance[0] = 0
    queue = deque([0])
    while queue:
        i = queue.popleft()
        for g, permutation in enumerate(maps):
            j = permutation[i]
            if distance[j] < 0:
                distance[j] = distance[i] + 1
                parent[j] = i
                parent_generator[j] = g
                queue.append(j)
    if any(d < 0 for d in distance):
        raise RuntimeError("The eight reflections are not root-transitive")
    report = {
        "success": True,
        "source_sha256": hashlib.sha256(SOURCE.read_bytes()).hexdigest(),
        "generator_root_indices": list(GENERATORS),
        "root_count": len(roots),
        "pair_checks": len(GENERATORS) * 240 * 240,
        "orbit_size": sum(d >= 0 for d in distance),
        "maximum_path_length": max(distance),
        "distance_counts": {str(k): v for k, v in sorted(Counter(distance).items())},
        "parent": parent,
        "parent_generator": parent_generator,
        "permutations": maps,
        "scope": "Independent exact Python reflection and transitivity cross-check; all eight coordinate maps and orbit transport are separately checked in Lean.",
    }
    DEST.write_text(json.dumps(report, indent=2) + "\n")
    print("PASS: eight exact root reflections preserve dots and reach all 240 roots")


if __name__ == "__main__":
    main()
