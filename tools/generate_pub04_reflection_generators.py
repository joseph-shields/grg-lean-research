#!/usr/bin/env python3
"""Source-bind the remaining seven PUB04 root reflection generators."""

import argparse
import hashlib
from pathlib import Path

from generate_pub04_root_geometry import SOURCE, read_rows
from pub04_reflection_exact import GENERATORS

ROOT = Path(__file__).resolve().parents[1]
DEST = ROOT / "Continuance/SourcePairFiltering"


def render(g: int, a_index: int, permutation: list[int], digest: str) -> str:
    values = ",\n  ".join(
        ", ".join(map(str, permutation[k : k + 16]))
        for k in range(0, 240, 16)
    )
    return f"""import Continuance.SourcePairFiltering.RootReflectionGeneric

/-! PUB04 reflection generator {g}, source root index {a_index}.
Generated from `sources/PUB04/data/roots_doubled.csv` SHA-256 `{digest}`.
The array proposes labels; Lean checks the exact coordinate reflection,
involution and neighbour-intersection transfer. -/

namespace Continuance.SourcePairFiltering

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

def rootReflectionArray{g} : Array Nat := #[
  {values}
]

theorem root_reflection_bound_{g} :
    ∀ i : Fin 240, rootReflectionArray{g}[i.val]! < 240 := by
  decide

def rootReflectionIndex{g} (i : Fin 240) : Fin 240 :=
  ⟨rootReflectionArray{g}[i.val]!, root_reflection_bound_{g} i⟩

theorem root_reflection_involution_{g} :
    ∀ i : Fin 240, rootReflectionIndex{g} (rootReflectionIndex{g} i) = i := by
  decide

theorem root_reflection_divisible_{g} :
    ∀ i : Fin 240, rootDot i ({a_index} : Fin 240) =
      4 * (rootDot i ({a_index} : Fin 240) / 4) := by
  decide

theorem root_reflection_coordinate_{g} :
    ∀ i : Fin 240, ∀ t : Fin 8,
      rootCoord (rootReflectionIndex{g} i) t =
        rootCoord i t - (rootDot i ({a_index} : Fin 240) / 4) *
          rootCoord ({a_index} : Fin 240) t := by
  decide

theorem root_reflection_relation_{g} (i j : Fin 240) :
    rootRelation (rootReflectionIndex{g} i) (rootReflectionIndex{g} j) =
      rootRelation i j :=
  root_reflection_preserves_relation rootReflectionIndex{g}
    ({a_index} : Fin 240) root_reflection_divisible_{g}
    root_reflection_coordinate_{g} i j

theorem root_reflection_transfer_{g}
    (i : Fin 240)
    (hi : ∀ j t, rootNeighborIntersectionCount i j t =
      rootIntersectionNumber (rootRelation i j) t) :
    ∀ j t, rootNeighborIntersectionCount (rootReflectionIndex{g} i) j t =
      rootIntersectionNumber (rootRelation (rootReflectionIndex{g} i) j) t :=
  root_reflection_transfers_intersection_row rootReflectionIndex{g}
    root_reflection_involution_{g} root_reflection_relation_{g} i hi

end Continuance.SourcePairFiltering
"""


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    roots = read_rows()
    index = {row: i for i, row in enumerate(roots)}
    digest = hashlib.sha256(SOURCE.read_bytes()).hexdigest()
    for g in range(1, 8):
        a_index = GENERATORS[g]
        a = roots[a_index]
        permutation = []
        for x in roots:
            dot = sum(u * v for u, v in zip(x, a))
            if dot % 4:
                raise RuntimeError("Nonintegral root reflection coefficient")
            y = tuple(u - (dot // 4) * v for u, v in zip(x, a))
            if y not in index:
                raise RuntimeError("Reflected root missing from source list")
            permutation.append(index[y])
        path = DEST / f"RootReflectionGenerator{g:02d}.lean"
        content = render(g, a_index, permutation, digest)
        if args.check:
            if not path.exists() or path.read_text() != content:
                raise SystemExit(f"Stale generated Lean reflection: {path}")
        else:
            path.write_text(content)
    print(f"{'Verified' if args.check else 'Generated'} seven PUB04 root reflection modules from {digest}")


if __name__ == "__main__":
    main()
