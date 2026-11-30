#!/usr/bin/env python3
"""Generate a Lean-checked orbit certificate for the eight source reflections."""

import argparse
from collections import deque
import hashlib
from pathlib import Path

from generate_pub04_root_geometry import SOURCE, read_rows
from pub04_reflection_exact import GENERATORS

ROOT = Path(__file__).resolve().parents[1]
DEST = ROOT / "Continuance/SourcePairFiltering/RootReflectionOrbit.lean"


def array(values):
    return ",\n  ".join(
        ", ".join(map(str, values[k:k + 16])) for k in range(0, len(values), 16)
    )


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    roots = read_rows()
    index = {root: i for i, root in enumerate(roots)}
    maps = []
    for a_index in GENERATORS:
        a = roots[a_index]
        permutation = []
        for x in roots:
            dot = sum(u * v for u, v in zip(x, a))
            if dot % 4:
                raise RuntimeError("Nonintegral reflection coefficient")
            y = tuple(u - (dot // 4) * v for u, v in zip(x, a))
            permutation.append(index[y])
        maps.append(permutation)
    distance = [-1] * 240
    parent = [0] * 240
    generator = [0] * 240
    distance[0] = 0
    queue = deque([0])
    while queue:
        i = queue.popleft()
        for g, permutation in enumerate(maps):
            j = permutation[i]
            if distance[j] == -1:
                distance[j] = distance[i] + 1
                parent[j] = i
                generator[j] = g
                queue.append(j)
    if any(d < 0 for d in distance):
        raise RuntimeError("Eight reflections did not reach all roots")
    digest = hashlib.sha256(SOURCE.read_bytes()).hexdigest()
    imports = "\n".join(
        f"import Continuance.SourcePairFiltering.RootReflectionGenerator{g:02d}"
        for g in range(1, 8)
    )
    text = f"""import Continuance.SourcePairFiltering.RootReflectionOne
{imports}

/-! PUB04 source-root orbit certificate. The parent, generator and distance
arrays are search data generated from `sources/PUB04/data/roots_doubled.csv`
SHA-256 `{digest}`. Lean checks every decreasing parent step against
the coordinate-verified reflection maps, then transports the zero-row
intersection table to all 240 rows. -/

namespace Continuance.SourcePairFiltering

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

def rootReflectionStep (g : Fin 8) (i : Fin 240) : Fin 240 :=
  (![reflectIndex, rootReflectionIndex1, rootReflectionIndex2,
    rootReflectionIndex3, rootReflectionIndex4, rootReflectionIndex5,
    rootReflectionIndex6, rootReflectionIndex7] :
      Fin 8 → Fin 240 → Fin 240) g i

theorem root_reflection_step_transfer (g : Fin 8) (i : Fin 240)
    (hi : ∀ j t, rootNeighborIntersectionCount i j t =
      rootIntersectionNumber (rootRelation i j) t) :
    ∀ j t, rootNeighborIntersectionCount (rootReflectionStep g i) j t =
      rootIntersectionNumber (rootRelation (rootReflectionStep g i) j) t := by
  fin_cases g
  · simpa [rootReflectionStep] using reflect_transfers_intersection_row i hi
"""
    for g in range(1, 8):
        text += (f"  · simpa [rootReflectionStep] using "
                 f"root_reflection_transfer_{g} i hi\n")
    text += f"""
def rootOrbitDistanceCodes : Array Nat := #[
  {array(distance)}
]

def rootOrbitParentCodes : Array Nat := #[
  {array(parent)}
]

def rootOrbitGeneratorCodes : Array Nat := #[
  {array(generator)}
]

def rootOrbitDistance (i : Fin 240) : Nat :=
  rootOrbitDistanceCodes[i.val]!

theorem root_orbit_parent_in_bounds :
    ∀ i : Fin 240, rootOrbitParentCodes[i.val]! < 240 := by decide

theorem root_orbit_generator_in_bounds :
    ∀ i : Fin 240, rootOrbitGeneratorCodes[i.val]! < 8 := by decide

def rootOrbitParent (i : Fin 240) : Fin 240 :=
  ⟨rootOrbitParentCodes[i.val]!, root_orbit_parent_in_bounds i⟩

def rootOrbitGenerator (i : Fin 240) : Fin 8 :=
  ⟨rootOrbitGeneratorCodes[i.val]!, root_orbit_generator_in_bounds i⟩

theorem root_orbit_parent_step :
    ∀ i : Fin 240, i ≠ 0 →
      rootOrbitDistance (rootOrbitParent i) < rootOrbitDistance i ∧
      rootReflectionStep (rootOrbitGenerator i) (rootOrbitParent i) = i := by
  decide

/-- Every source-root pair has the five-class neighbour-intersection counts. -/
theorem root_intersection_all_rows (i j : Fin 240) (t : Fin 5) :
    rootNeighborIntersectionCount i j t =
      rootIntersectionNumber (rootRelation i j) t := by
  have rows : ∀ n : Nat, ∀ i : Fin 240, rootOrbitDistance i = n →
      ∀ j t, rootNeighborIntersectionCount i j t =
        rootIntersectionNumber (rootRelation i j) t := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
        intro i distance_eq
        by_cases at_zero : i = 0
        · subst i
          exact root_intersection_zero_row
        · obtain ⟨parent_lower, parent_step⟩ :=
            root_orbit_parent_step i at_zero
          have earlier : rootOrbitDistance (rootOrbitParent i) < n := by
            simpa [distance_eq] using parent_lower
          have parent_rows := ih (rootOrbitDistance (rootOrbitParent i))
            earlier (rootOrbitParent i) rfl
          have moved := root_reflection_step_transfer
            (rootOrbitGenerator i) (rootOrbitParent i) parent_rows
          rw [parent_step] at moved
          exact moved
  exact rows (rootOrbitDistance i) i rfl j t

theorem root_intersection_regular : RootIntersectionRegular := by
  intro i j t
  exact root_intersection_all_rows i j t

end Continuance.SourcePairFiltering
"""
    if args.check:
        if not DEST.exists() or DEST.read_text() != text:
            raise SystemExit(f"Stale generated Lean orbit: {DEST}")
    else:
        DEST.write_text(text)
    print(f"{'Verified' if args.check else 'Generated'} PUB04 Lean root orbit from {digest}")


if __name__ == "__main__":
    main()
