#!/usr/bin/env python3
"""Generate bounded Lean certificates for every supplied PUB04 root row."""

import argparse
import hashlib
from pathlib import Path

from generate_pub04_root_geometry import SOURCE, read_rows

ROOT = Path(__file__).resolve().parents[1]
DEST = ROOT / "Continuance/SourcePairFiltering"


def render_block(block: int, digest: str) -> str:
    return f"""import Continuance.SourcePairFiltering.RootGeometry
import Mathlib.Logic.Equiv.Fin.Basic

/-! Source-bound PUB04 root relation counts, rows {16 * block}–{16 * block + 15}.
Generated from `sources/PUB04/data/roots_doubled.csv` SHA-256 `{digest}`.
The generator selects blocks; Lean's kernel checks all five counts in each row. -/

namespace Continuance.SourcePairFiltering

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

theorem root_block_{block}_populations :
    ∀ i : Fin 16, ∀ s : Fin 5,
      (Finset.univ.filter (fun j : Fin 240 =>
        rootRelation (finProdFinEquiv (m := 15) (n := 16)
          (⟨{block}, by decide⟩, i)) j = s)).card =
        rootGeometryPopulation s := by
  decide

end Continuance.SourcePairFiltering
"""


def render_assembly() -> str:
    imports = "\n".join(
        f"import Continuance.SourcePairFiltering.RootRegularityBlock{b:02d}"
        for b in range(15)
    )
    cases = "\n".join(
        f"    · exact fun k => root_block_{b}_populations k s" for b in range(15)
    )
    return f"""{imports}
import Continuance.SourcePairFiltering.RootGeometryBridge

/-! Uniform five-class counts over all 240 supplied PUB04 roots.
Each 16-row block is checked by the Lean kernel against the decoded CSV data. -/

namespace Continuance.SourcePairFiltering

theorem root_all_row_populations (i : Fin 240) (s : Fin 5) :
    (Finset.univ.filter (fun j : Fin 240 => rootRelation i j = s)).card =
      rootClassPopulation s := by
  have blocks : ∀ b : Fin 15, ∀ k : Fin 16,
      (Finset.univ.filter (fun j : Fin 240 =>
        rootRelation (finProdFinEquiv (m := 15) (n := 16) (b, k)) j = s)).card =
        rootGeometryPopulation s := by
    intro b
    fin_cases b
{cases}
  let p := (finProdFinEquiv (m := 15) (n := 16)).symm i
  have hi : finProdFinEquiv (m := 15) (n := 16) p = i :=
    Equiv.apply_symm_apply _ i
  rcases p with ⟨b, k⟩
  simpa only [hi, root_geometry_population_matches_class_table] using blocks b k

theorem root_all_column_populations (j : Fin 240) (s : Fin 5) :
    (Finset.univ.filter (fun i : Fin 240 => rootRelation i j = s)).card =
      rootClassPopulation s := by
  have sets_equal :
      (Finset.univ.filter (fun i : Fin 240 => rootRelation i j = s)) =
        Finset.univ.filter (fun i : Fin 240 => rootRelation j i = s) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [root_relation_comm]
  rw [sets_equal]
  exact root_all_row_populations j s

theorem root_adjacency_regular (i : Fin 240) :
    (∑ j, rootAdjacency i j) = 56 := by
  have h := root_all_row_populations i (1 : Fin 5)
  calc
    (∑ j, rootAdjacency i j) =
        ∑ j, if rootRelation i j = (1 : Fin 5) then (1 : ℝ) else 0 := rfl
    _ = ((Finset.univ.filter (fun j : Fin 240 =>
          rootRelation i j = 1)).card : ℝ) := Finset.sum_boole _ _
    _ = 56 := by rw [h]; rfl

end Continuance.SourcePairFiltering
"""


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    read_rows()
    digest = hashlib.sha256(SOURCE.read_bytes()).hexdigest()
    outputs = {
        DEST / f"RootRegularityBlock{b:02d}.lean": render_block(b, digest)
        for b in range(15)
    }
    outputs[DEST / "RootClassRegularity.lean"] = render_assembly()
    for path, content in outputs.items():
        if args.check:
            if not path.exists() or path.read_text() != content:
                raise SystemExit(f"Stale generated Lean certificate: {path}")
        else:
            path.write_text(content)
    print(f"{'Verified' if args.check else 'Generated'} {len(outputs)} PUB04 regularity modules from {digest}")


if __name__ == "__main__":
    main()
