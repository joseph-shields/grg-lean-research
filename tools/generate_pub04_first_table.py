#!/usr/bin/env python3
"""Generate bounded certificates tying the first nonconstant table row to root dots."""

import argparse
import hashlib
from pathlib import Path

from generate_pub04_root_geometry import SOURCE, read_rows

ROOT = Path(__file__).resolve().parents[1]
DEST = ROOT / "Continuance/SourcePairFiltering"


def render_block(block: int, digest: str) -> str:
    return f"""import Continuance.SourcePairFiltering.RootGeometry
import Continuance.SourcePairFiltering.RootFirstCoefficient
import Mathlib.Logic.Equiv.Fin.Basic

/-! PUB04 level-28 coefficient row, root rows {16 * block}–{16 * block + 15}.
Generated from `sources/PUB04/data/roots_doubled.csv` SHA-256 `{digest}`.
Lean checks the complete 16-by-240 identity with its kernel. -/

namespace Continuance.SourcePairFiltering

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

theorem root_first_table_block_{block} :
    ∀ i : Fin 16, ∀ j : Fin 240,
      rootDot (finProdFinEquiv (m := 15) (n := 16)
        (⟨{block}, by decide⟩, i)) j =
        rootFirstCoefficientInt (rootRelation
          (finProdFinEquiv (m := 15) (n := 16)
            (⟨{block}, by decide⟩, i)) j) := by
  decide

end Continuance.SourcePairFiltering
"""


def render_assembly() -> str:
    imports = "\n".join(
        f"import Continuance.SourcePairFiltering.RootFirstTableBlock{b:02d}"
        for b in range(15)
    )
    cases = "\n".join(
        f"    · exact fun k => root_first_table_block_{b} k j" for b in range(15)
    )
    return f"""{imports}
import Mathlib.Tactic.FinCases

/-! The source's level-28 table row equals each doubled-coordinate dot. -/

namespace Continuance.SourcePairFiltering

theorem root_first_coefficient_dot (i j : Fin 240) :
    rootDot i j = rootFirstCoefficientInt (rootRelation i j) := by
  have blocks : ∀ b : Fin 15, ∀ k : Fin 16,
      rootDot (finProdFinEquiv (m := 15) (n := 16) (b, k)) j =
        rootFirstCoefficientInt (rootRelation
          (finProdFinEquiv (m := 15) (n := 16) (b, k)) j) := by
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
        DEST / f"RootFirstTableBlock{b:02d}.lean": render_block(b, digest)
        for b in range(15)
    }
    outputs[DEST / "RootFirstTable.lean"] = render_assembly()
    for path, content in outputs.items():
        if args.check:
            if not path.exists() or path.read_text() != content:
                raise SystemExit(f"Stale generated Lean certificate: {path}")
        else:
            path.write_text(content)
    print(f"{'Verified' if args.check else 'Generated'} {len(outputs)} PUB04 first-table modules from {digest}")


if __name__ == "__main__":
    main()
