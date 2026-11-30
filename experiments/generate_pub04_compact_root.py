#!/usr/bin/env python3
"""Generate a compact, kernel-checkable Lean trial from PUB04's exact root CSV."""

import csv
import hashlib
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "sources/PUB04/data/roots_doubled.csv"
DEST = ROOT / "experiments/PUB04-root-compact-one-row.lean"
DATA_DEST = ROOT / "experiments/PUB04-root-compact-data-only.lean"
POP_DEST = ROOT / "experiments/PUB04-root-compact-row-populations.lean"
VALID_DEST = ROOT / "experiments/PUB04-root-compact-validity.lean"
COMBINED_DEST = ROOT / "experiments/PUB04-root-compact-combined.lean"

rows = [tuple(map(int, row.values())) for row in csv.DictReader(SOURCE.open())]
assert len(rows) == 240
assert all(len(row) == 8 and all(-2 <= x <= 2 for x in row) for row in rows)
assert len(set(rows)) == 240
codes = [sum((x + 2) * 5**k for k, x in enumerate(row)) for row in rows]
assert all(
    tuple((code // 5**k) % 5 - 2 for k in range(8)) == row
    for code, row in zip(codes, rows)
)
digest = hashlib.sha256(SOURCE.read_bytes()).hexdigest()
code_lines = [
    ", ".join(map(str, codes[k : k + 16])) for k in range(0, len(codes), 16)
]
code_literal = ",\n  ".join(code_lines)
prefix = f"""import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fin.VecNotation

/-!
Generated from `sources/PUB04/data/roots_doubled.csv` SHA-256 `{digest}`.
Each eight-coordinate root is a single base-5 natural with digit x_k+2.
EXPERIMENT: outside audited library until resource and axiom gates pass.
-/

namespace Continuance.SourcePairFiltering

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

private def compactRootCodes : Array Nat := #[
  {code_literal}
]

private def compactRootCoord (i : Fin 240) (k : Fin 8) : Int :=
  Int.ofNat (((compactRootCodes[i.val]!) / 5 ^ k.val) % 5) - 2

private def compactRootDot (i j : Fin 240) : Int :=
  ∑ k : Fin 8, compactRootCoord i k * compactRootCoord j k

private def compactRootRelation (i j : Fin 240) : Fin 5 :=
  if compactRootDot i j = 8 then 0 else
  if compactRootDot i j = 4 then 1 else
  if compactRootDot i j = 0 then 2 else
  if compactRootDot i j = -4 then 3 else 4

theorem compact_root_data_length : compactRootCodes.size = 240 := by decide

"""

DEST.write_text(prefix + """theorem compact_root_one_row_class_zero :
    (Finset.univ.filter (fun j : Fin 240 =>
      compactRootRelation 0 j = (0 : Fin 5))).card = 1 := by
  decide

end Continuance.SourcePairFiltering
""")

DATA_DEST.write_text(prefix + "end Continuance.SourcePairFiltering\n")

POP_DEST.write_text(prefix + """private def compactRootClassPopulation : Fin 5 → Nat :=
  ![1, 56, 126, 56, 1]

theorem compact_root_row_zero_populations :
    ∀ s : Fin 5,
      (Finset.univ.filter (fun j : Fin 240 =>
        compactRootRelation 0 j = s)).card =
          compactRootClassPopulation s := by
  decide

end Continuance.SourcePairFiltering
""")

VALID_DEST.write_text(prefix + """theorem compact_root_all_squared_norm_eight :
    ∀ i : Fin 240, compactRootDot i i = 8 := by
  decide

theorem compact_root_codes_distinct : compactRootCodes.toList.Nodup := by
  decide

end Continuance.SourcePairFiltering
""")

COMBINED_DEST.write_text(prefix + """private def compactRootClassPopulation : Fin 5 → Nat :=
  ![1, 56, 126, 56, 1]

theorem compact_root_all_squared_norm_eight :
    ∀ i : Fin 240, compactRootDot i i = 8 := by
  decide

theorem compact_root_codes_distinct : compactRootCodes.toList.Nodup := by
  decide

theorem compact_root_row_zero_populations :
    ∀ s : Fin 5,
      (Finset.univ.filter (fun j : Fin 240 =>
        compactRootRelation 0 j = s)).card =
          compactRootClassPopulation s := by
  decide

end Continuance.SourcePairFiltering
""")
print(f"generated {DEST}, {DATA_DEST}, {POP_DEST}, {VALID_DEST}, {COMBINED_DEST} from {len(rows)} exact roots; SHA-256 {digest}")
