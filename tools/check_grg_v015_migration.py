#!/usr/bin/env python3
"""Check GRG source custody, preserved definitions and current audited bridges."""

import csv
import datetime
import hashlib
import json
import shutil
import subprocess
from pathlib import Path

from lean_declarations import source_declarations
from verify import ALLOWED_AXIOMS, navigation, parse_axioms, source_integrity

ROOT = Path(__file__).resolve().parents[1]


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    started = datetime.datetime.now(datetime.timezone.utc).isoformat()
    evidence = ROOT / "verification/GRG-v0.15"
    register_path = ROOT / "project-records/grg-v015-migration.json"
    register = json.loads(register_path.read_text())
    baseline_path = ROOT / register["baseline_manifest"]
    assert sha(baseline_path) == register["baseline_manifest_sha256"], "Baseline identity changed"
    baseline = json.loads(baseline_path.read_text())
    preserved = {p: digest for p, digest in baseline.items()
                 if p not in register["allowed_baseline_changes"]}
    for path, digest in preserved.items():
        assert sha(ROOT / path) == digest, f"Existing framework changed: {path}"
    manifest_path = ROOT / register["source_manifest"]
    assert sha(manifest_path) == register["source_manifest_sha256"], "Source manifest changed"
    with manifest_path.open(newline="") as handle:
        manifest = {row["archive_path"]: row for row in csv.DictReader(handle)}
    for path, digest in register["source_files"].items():
        file = ROOT / path
        relative = str(file.relative_to(manifest_path.parent))
        assert sha(file) == digest == manifest[relative]["sha256"], f"Source changed: {path}"
        assert file.stat().st_size == int(manifest[relative]["bytes"]), path
    lake = shutil.which("lake") or str(Path.home() / ".elan/bin/lake")

    def run(command, name):
        result = subprocess.run(command, cwd=ROOT, text=True, stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT)
        (evidence / name).write_text(result.stdout)
        assert result.returncode == 0, f"Command failed; inspect {evidence / name}"
        return result.stdout

    version = run([lake, "env", "lean", "--version"], "lean-version.log").strip()
    run([lake, "build"], "integrated-build-pass.log")
    axioms = parse_axioms(run([lake, "env", "lean", "AxiomAudit.lean"], "axioms-pass.log"))
    actual = set(source_declarations())
    assert actual == set(axioms), "Public axiom coverage changed"
    new = sorted(name for name in actual if name.startswith("Continuance.GRG."))
    for name in new:
        assert set(axioms[name]) <= ALLOWED_AXIOMS, name
    imports = (ROOT / "Continuance.lean").read_text().splitlines()
    assert [row["address"] for row in register["addresses"]] == [f"T{i}" for i in range(1, 9)]
    for row in register["addresses"]:
        assert "import " + row["module"] in imports, f"Module not in normal build: {row['module']}"
        assert row["scope_and_remaining"], "Scope statement missing"
        for name in row["checked_declarations"]:
            assert name in actual, f"Missing bridge: {name}"
    old_registry = json.loads((ROOT / "claim-registry.json").read_text())
    for claim in old_registry["results"] + old_registry["supporting_results"]:
        assert claim["formal_status"] == "lean_checked", claim["id"]
        assert claim["lean_declarations"] and set(claim["lean_declarations"]) <= actual, claim["id"]
    nav = navigation()
    integrity = source_integrity()
    failure_path = evidence / "full-verifier-first-failure.json"
    broader = json.loads(failure_path.read_text())
    inputs = [register_path, ROOT / "Continuance.lean", ROOT / "AxiomAudit.lean",
              ROOT / "claim-registry.json", ROOT / "README.md", Path(__file__),
              ROOT / "docs/GRG v0.15 - Definition migration.md", baseline_path, manifest_path]
    inputs += sorted((ROOT / "Continuance/GRG").glob("*.lean"))
    inputs += [ROOT / path for path in register["source_files"]]
    print(json.dumps({
        "success": True,
        "scope": "Lean migration build, complete axiom audit, preserved source and map checks; the broader numerical verifier remains failed as recorded below.",
        "started_utc": started,
        "finished_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "lean_version": version,
        "preserved_library_modules": sum(p.startswith("Continuance/") for p in preserved),
        "preserved_baseline_files": len(preserved),
        "copied_current_source_files": len(register["source_files"]),
        "theorem_addresses": len(register["addresses"]),
        "new_audited_declarations": len(new),
        "total_audited_declarations": len(actual),
        "preserved_numbered_claims": len(old_registry["results"]),
        "preserved_supporting_claims": len(old_registry["supporting_results"]),
        "new_declarations": new,
        "navigation": nav,
        "source_integrity": integrity,
        "broader_verifier": broader,
        "broader_failure_receipt_sha256": sha(failure_path),
        "baseline_full_receipt_sha256": sha(evidence / "baseline-proof-receipt.json"),
        "register_sha256": sha(register_path),
        "source_archive_sha256": register["source_archive_sha256"],
        "input_sha256": {str(path.relative_to(ROOT)): sha(path) for path in inputs},
    }, indent=2) + "\n")


if __name__ == "__main__":
    main()
