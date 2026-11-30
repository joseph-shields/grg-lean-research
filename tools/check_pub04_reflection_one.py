#!/usr/bin/env python3
"""Check the first Lean reflection permutation against supplied root rows."""

import hashlib
import re
from pathlib import Path

from generate_pub04_root_geometry import SOURCE, read_rows

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "Continuance/SourcePairFiltering/RootReflectionOne.lean"
GENERATOR = 160


def main():
    roots = read_rows()
    index = {row: i for i, row in enumerate(roots)}
    a = roots[GENERATOR]
    expected = []
    for x in roots:
        dot = sum(u * v for u, v in zip(x, a))
        if dot % 4:
            raise RuntimeError("Reflection coefficient is not integral")
        y = tuple(u - (dot // 4) * v for u, v in zip(x, a))
        if y not in index:
            raise RuntimeError("Reflected source root is missing")
        expected.append(index[y])
    match = re.search(r"def reflectIndexArray : Array Nat := #\[([^]]+)\]", LEAN.read_text())
    if not match:
        raise RuntimeError("Lean reflection array not found")
    found = [int(value) for value in re.findall(r"\d+", match.group(1))]
    if found != expected:
        raise RuntimeError("Lean reflection permutation differs from source coordinates")
    if any(expected[expected[i]] != i for i in range(240)):
        raise RuntimeError("Reflection is not an involution")
    print("Verified PUB04 reflection index 160 on 240 supplied roots; CSV SHA-256 " +
          hashlib.sha256(SOURCE.read_bytes()).hexdigest())


if __name__ == "__main__":
    main()
