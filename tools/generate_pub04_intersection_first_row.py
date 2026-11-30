#!/usr/bin/env python3
"""Generate bounded Lean certificates for PUB04 root-zero neighbour intersections."""

import argparse
import hashlib
from pathlib import Path

from generate_pub04_root_geometry import SOURCE, read_rows

ROOT = Path(__file__).resolve().parents[1]
DEST = ROOT / "Continuance/SourcePairFiltering"


def render_block(block: int, digest: str) -> str:
    return f"""import Continuance.SourcePairFiltering.RootIntersectionAlgebra

/-! PUB04 root-zero neighbour intersections, columns {16 * block}–{16 * block + 15}.
Generated from `sources/PUB04/data/roots_doubled.csv` SHA-256 `{digest}`.
Lean checks all five counts for every column in this block. -/

namespace Continuance.SourcePairFiltering

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

theorem root_intersection_zero_block_{block} :
    ∀ j : Fin 16, ∀ t : Fin 5,
      rootNeighborIntersectionCount 0
        (finProdFinEquiv (m := 15) (n := 16) (⟨{block}, by decide⟩, j)) t =
      rootIntersectionNumber
        (rootRelation 0
          (finProdFinEquiv (m := 15) (n := 16)
            (⟨{block}, by decide⟩, j))) t := by
  decide

end Continuance.SourcePairFiltering
"""


def render_assembly() -> str:
    imports = "\n".join(
        f"import Continuance.SourcePairFiltering.RootIntersectionZeroBlock{b:02d}"
        for b in range(15)
    )
    cases = "\n".join(
        f"    · exact fun k => root_intersection_zero_block_{b} k t" for b in range(15)
    )
    return f"""{imports}
import Mathlib.Tactic.FinCases

/-! All five neighbour-intersection counts at source root zero. -/

namespace Continuance.SourcePairFiltering

theorem root_intersection_zero_row (j : Fin 240) (t : Fin 5) :
    rootNeighborIntersectionCount 0 j t =
      rootIntersectionNumber (rootRelation 0 j) t := by
  have blocks : ∀ b : Fin 15, ∀ k : Fin 16,
      rootNeighborIntersectionCount 0
        (finProdFinEquiv (m := 15) (n := 16) (b, k)) t =
      rootIntersectionNumber
        (rootRelation 0
          (finProdFinEquiv (m := 15) (n := 16) (b, k))) t := by
    intro b
    fin_cases b
{cases}
  let p := (finProdFinEquiv (m := 15) (n := 16)).symm j
  have hj : finProdFinEquiv (m := 15) (n := 16) p = j :=
    Equiv.apply_symm_apply _ j
  rcases p with ⟨b, k⟩
  simpa only [hj] using blocks b k

end Continuance.SourcePairFiltering
"""


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    read_rows()
    digest = hashlib.sha256(SOURCE.read_bytes()).hexdigest()
    outputs = {
        DEST / f"RootIntersectionZeroBlock{b:02d}.lean": render_block(b, digest)
        for b in range(15)
    }
    outputs[DEST / "RootIntersectionZeroRow.lean"] = render_assembly()
    for path, content in outputs.items():
        if args.check:
            if not path.exists() or path.read_text() != content:
                raise SystemExit(f"Stale generated Lean certificate: {path}")
        else:
            path.write_text(content)
    print(f"{'Verified' if args.check else 'Generated'} {len(outputs)} PUB04 root-zero intersection modules from {digest}")


if __name__ == "__main__":
    main()
