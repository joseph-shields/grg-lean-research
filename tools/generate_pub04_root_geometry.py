#!/usr/bin/env python3
"""Bind the supplied PUB04 doubled roots to a compact Lean source module."""

import argparse
from collections import deque
import csv
import hashlib
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "sources/PUB04/data/roots_doubled.csv"
DEST = ROOT / "Continuance/SourcePairFiltering/RootGeometry.lean"
CONNECT_DEST = ROOT / "Continuance/SourcePairFiltering/RootConnectivity.lean"
HEADER = [f"x{k}" for k in range(1, 9)]


def read_rows():
    with SOURCE.open(newline="") as handle:
        reader = csv.DictReader(handle)
        if reader.fieldnames != HEADER:
            raise RuntimeError("PUB04 root CSV header differs from the eight source coordinates")
        rows = [tuple(int(row[name]) for name in HEADER) for row in reader]
    if len(rows) != 240 or len(set(rows)) != 240:
        raise RuntimeError("PUB04 root CSV must contain 240 distinct rows")
    if any(any(x not in (-2, -1, 0, 1, 2) for x in row) for row in rows):
        raise RuntimeError("PUB04 doubled root coordinate outside the base-5 alphabet")
    if any(sum(x * x for x in row) != 8 for row in rows):
        raise RuntimeError("PUB04 doubled root has squared norm other than eight")
    return rows


def render():
    rows = read_rows()
    codes = [sum((x + 2) * 5**k for k, x in enumerate(row)) for row in rows]
    if any(tuple((code // 5**k) % 5 - 2 for k in range(8)) != row
           for code, row in zip(codes, rows)):
        raise RuntimeError("Base-5 root encoding failed exact round-trip")
    literals = ",\n  ".join(
        ", ".join(map(str, codes[k : k + 16]))
        for k in range(0, len(codes), 16)
    )
    digest = hashlib.sha256(SOURCE.read_bytes()).hexdigest()
    return f"""import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fin.VecNotation

/-!
# PUB04 doubled-coordinate root data

Generated from `sources/PUB04/data/roots_doubled.csv` SHA-256 `{digest}`.
Each root's eight doubled coordinates are stored as one base-5 natural,
with digit `x_k + 2`. The source-binding verifier regenerates this file.
The checked population theorem concerns only row zero, not all 240 rows.
-/

namespace Continuance.SourcePairFiltering

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

def rootCodes : Array Nat := #[
  {literals}
]

def rootCoord (i : Fin 240) (k : Fin 8) : Int :=
  Int.ofNat (((rootCodes[i.val]!) / 5 ^ k.val) % 5) - 2

def rootDot (i j : Fin 240) : Int :=
  ∑ k : Fin 8, rootCoord i k * rootCoord j k

/-- Relation indices 0,1,2,3,4 encode root inner products
2,1,0,-1,-2 respectively. -/
def rootRelation (i j : Fin 240) : Fin 5 :=
  if rootDot i j = 8 then 0 else
  if rootDot i j = 4 then 1 else
  if rootDot i j = 0 then 2 else
  if rootDot i j = -4 then 3 else 4

def rootGeometryPopulation : Fin 5 → Nat :=
  ![1, 56, 126, 56, 1]

theorem root_codes_length : rootCodes.size = 240 := by decide

theorem root_all_squared_norm_eight :
    ∀ i : Fin 240, rootDot i i = 8 := by
  decide

theorem root_codes_distinct : rootCodes.toList.Nodup := by
  decide

/-- Exact first-row population certificate; uniformity over every
root remains a separate graph-geometry obligation. -/
theorem root_row_zero_populations :
    ∀ s : Fin 5,
      (Finset.univ.filter (fun j : Fin 240 =>
        rootRelation 0 j = s)).card = rootGeometryPopulation s := by
  decide

end Continuance.SourcePairFiltering
"""


def render_connectivity():
    rows = read_rows()
    distances = [-1] * 240
    parents = [0] * 240
    distances[0] = 0
    queue = deque([0])
    while queue:
        i = queue.popleft()
        for j in range(240):
            if sum(x * y for x, y in zip(rows[i], rows[j])) == 4 and distances[j] < 0:
                distances[j] = distances[i] + 1
                parents[j] = i
                queue.append(j)
    if any(d < 0 for d in distances) or max(distances) != 3:
        raise RuntimeError("Supplied PUB04 root graph connectivity changed")

    def literal(values):
        return ",\n  ".join(
            ", ".join(map(str, values[k : k + 16]))
            for k in range(0, len(values), 16)
        )

    digest = hashlib.sha256(SOURCE.read_bytes()).hexdigest()
    return f"""import Continuance.SourcePairFiltering.RootGeometryBridge

/-!
# PUB04 root-graph connectivity certificate

Generated from `sources/PUB04/data/roots_doubled.csv` SHA-256 `{digest}`.
The parent and distance arrays are proof-search data. Lean checks every
parent step against the actual decoded root relation before using them.
-/

namespace Continuance.SourcePairFiltering

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

def rootDistanceCodes : Array Nat := #[
  {literal(distances)}
]

def rootParentCodes : Array Nat := #[
  {literal(parents)}
]

def rootDistance (i : Fin 240) : Nat := rootDistanceCodes[i.val]!

theorem root_parent_code_in_bounds :
    ∀ i : Fin 240, rootParentCodes[i.val]! < 240 := by decide

def rootParent (i : Fin 240) : Fin 240 :=
  ⟨rootParentCodes[i.val]!, root_parent_code_in_bounds i⟩

theorem root_distance_zero_only :
    ∀ i : Fin 240, rootDistance i = 0 → i = 0 := by decide

theorem root_parent_step :
    ∀ i : Fin 240, i ≠ 0 →
      rootDistance (rootParent i) < rootDistance i ∧
      rootRelation i (rootParent i) = 1 := by decide

end Continuance.SourcePairFiltering
"""


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true",
                        help="check generated Lean bytes without writing")
    args = parser.parse_args()
    expected = render()
    connectivity = render_connectivity()
    if args.check:
        if (not DEST.exists() or DEST.read_text() != expected or
                not CONNECT_DEST.exists() or CONNECT_DEST.read_text() != connectivity):
            raise RuntimeError("PUB04 root Lean certificates differ from the supplied CSV")
        print("PASS: PUB04 root geometry and connectivity certificates match all 240 supplied rows")
    else:
        DEST.write_text(expected)
        CONNECT_DEST.write_text(connectivity)
        print(f"Generated {DEST} and {CONNECT_DEST} from {SOURCE}")


if __name__ == "__main__":
    main()
