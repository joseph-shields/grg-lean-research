#!/usr/bin/env python3
"""Generate bounded Lean certificates for root-coordinate adjacency action."""

import argparse
import hashlib
from pathlib import Path

from generate_pub04_root_geometry import SOURCE, read_rows

ROOT = Path(__file__).resolve().parents[1]
DEST = ROOT / "Continuance/SourcePairFiltering"


def render_block(block: int, digest: str) -> str:
    return f"""import Continuance.SourcePairFiltering.RootGeometry
import Mathlib.Logic.Equiv.Fin.Basic

/-! PUB04 adjacency action on eight doubled-coordinate functions,
root rows {16 * block}–{16 * block + 15}.
Generated from `sources/PUB04/data/roots_doubled.csv` SHA-256 `{digest}`.
Lean's kernel checks the integer neighbour sums. -/

namespace Continuance.SourcePairFiltering

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

theorem root_coordinate_eigen_block_{block} :
    ∀ i : Fin 16, ∀ t : Fin 8,
      (∑ k : Fin 240, if rootRelation
          (finProdFinEquiv (m := 15) (n := 16) (⟨{block}, by decide⟩, i)) k = 1
        then rootCoord k t else 0) =
        28 * rootCoord
          (finProdFinEquiv (m := 15) (n := 16) (⟨{block}, by decide⟩, i)) t := by
  decide

end Continuance.SourcePairFiltering
"""


def render_assembly() -> str:
    imports = "\n".join(
        f"import Continuance.SourcePairFiltering.RootCoordinateEigenBlock{b:02d}"
        for b in range(15)
    )
    cases = "\n".join(
        f"    · exact fun k => root_coordinate_eigen_block_{b} k t" for b in range(15)
    )
    return f"""{imports}
import Mathlib.Tactic.FinCases

/-! All supplied root coordinates satisfy the exact adjacency action. -/

namespace Continuance.SourcePairFiltering

theorem root_coordinate_neighbor_sum (i : Fin 240) (t : Fin 8) :
    (∑ k : Fin 240, if rootRelation i k = 1 then rootCoord k t else 0) =
      28 * rootCoord i t := by
  have blocks : ∀ b : Fin 15, ∀ k : Fin 16,
      (∑ j : Fin 240, if rootRelation
          (finProdFinEquiv (m := 15) (n := 16) (b, k)) j = 1
        then rootCoord j t else 0) =
        28 * rootCoord (finProdFinEquiv (m := 15) (n := 16) (b, k)) t := by
    intro b
    fin_cases b
{cases}
  let p := (finProdFinEquiv (m := 15) (n := 16)).symm i
  have hi : finProdFinEquiv (m := 15) (n := 16) p = i :=
    Equiv.apply_symm_apply _ i
  rcases p with ⟨b, k⟩
  simpa only [hi] using blocks b k

end Continuance.SourcePairFiltering
"""


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    read_rows()
    digest = hashlib.sha256(SOURCE.read_bytes()).hexdigest()
    outputs = {
        DEST / f"RootCoordinateEigenBlock{b:02d}.lean": render_block(b, digest)
        for b in range(15)
    }
    outputs[DEST / "RootCoordinateEigen.lean"] = render_assembly()
    for path, content in outputs.items():
        if args.check:
            if not path.exists() or path.read_text() != content:
                raise SystemExit(f"Stale generated Lean certificate: {path}")
        else:
            path.write_text(content)
    print(f"{'Verified' if args.check else 'Generated'} {len(outputs)} PUB04 coordinate-action modules from {digest}")


if __name__ == "__main__":
    main()
