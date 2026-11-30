#!/usr/bin/env python3
"""Bind PUB03's execution-count paragraph to dated source-hashed receipts."""

import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PACKAGE = ROOT / "sources/PUB03"
FROZEN = Path(
    "/home/joe/Work/Continuance_Seven_Paper_Review_Set_v0.1/"
    "review/source_snapshots/PUB03/paper.tex"
)
RECEIPT = ROOT / "verification/computations/PUB03-provenance-audit.json"
COUNTS = {"exact_states": 72, "spectrum_cases": 120,
          "joint_error_cases": 240, "forward_inverse_times": 301}


def sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def read(path: Path) -> dict:
    return json.loads(path.read_text())


def check() -> dict:
    frozen = FROZEN.read_text()
    for phrase in ("a dedicated thirty-method verification suite",
                   "fourteen selected unchanged methods",
                   "72 exact rational Jacobi states", "120 generalized-spectrum comparisons",
                   "240 simultaneous-perturbation cases", "301-time forward/inverse reconstruction"):
        assert phrase in frozen, phrase
    execution = read(PACKAGE / "audit/execution.json")
    jobs = {job["label"]: job for job in execution["jobs"]}
    assert set(jobs) == {"normal", "optimized", "inherited", "data"}
    assert all(job["returncode"] == 0 for job in jobs.values())
    for label in jobs:
        for stream in ("stdout", "stderr"):
            assert sha(PACKAGE / f"audit/run_{label}.{stream}") == \
                jobs[label][f"{stream}_sha256"]
    assert execution["sources_unchanged"]
    for relative, digest in execution["source_hashes_before"].items():
        assert execution["source_hashes_after"][relative] == digest
        assert sha(PACKAGE / relative) == digest
    archived = [read(PACKAGE / f"audit/tests_{mode}.json")
                for mode in ("normal", "optimized")]
    names = set(archived[0]["methods"])
    assert len(names) == 30
    for test in archived:
        assert test["passed"] and test["method_count"] == 30
        assert test["failures"] == test["errors"] == 0
        assert set(test["methods"]) == names
        assert all(test["counts"][key] == value for key, value in COUNTS.items())
    inherited = read(PACKAGE / "audit/inherited_selected.json")
    assert inherited["passed"] and inherited["selected_methods"] == 14
    assert len(inherited["records"]) == 14
    assert len({record["method"] for record in inherited["records"]}) == 14
    assert all(record["passed"] for record in inherited["records"])
    assert not inherited["external_replication"]
    assert inherited["source_hashes_before"] == inherited["source_hashes_after"]
    for filename, digest in inherited["source_hashes_before"].items():
        assert sha(PACKAGE / "provenance/pass05" / filename) == digest
    fresh = [read(ROOT / f"verification/computations/PUB03-opt{mode}.json")
             for mode in (0, 1)]
    fresh_names = set(method["method"].rsplit(".", 1)[-1]
                      for method in fresh[0]["methods"])
    assert fresh_names == names
    for mode, run in enumerate(fresh):
        assert run["success"] and run["optimization"] == mode
        assert run["method_count"] == 30 and len(run["methods"]) == 30
        assert all(method["passed"] for method in run["methods"])
        assert set(method["method"].rsplit(".", 1)[-1]
                   for method in run["methods"]) == names
        assert run["started_utc"] < run["finished_utc"]
        for relative, digest in run["source_sha256"].items():
            assert sha(ROOT / relative) == digest
    return {
        "success": True,
        "evidence_type": "read-only reconciliation of dated saved execution and current source identities",
        "frozen_source_sha256": sha(FROZEN),
        "archived_execution_sha256": sha(PACKAGE / "audit/execution.json"),
        "archived_runs_utc": {label: [job["started_utc"], job["finished_utc"]]
                              for label, job in jobs.items()},
        "archived_method_count_each_mode": 30,
        "archived_selected_inherited_methods": 14,
        "archived_counts_each_mode": COUNTS,
        "later_supplied_suite_runs_utc": {str(i): [run["started_utc"], run["finished_utc"]]
                                          for i, run in enumerate(fresh)},
        "later_supplied_receipt_sha256": {
            str(i): sha(ROOT / f"verification/computations/PUB03-opt{i}.json")
            for i in (0, 1)},
        "source_identity_checked": True,
        "limitation": "Reconciles archived and 11 October rerun records; does not rerun the 30/14 methods in this audit. Overlap, independence, mathematical generality and empirical validity are separate questions.",
    }


if __name__ == "__main__":
    result = check()
    RECEIPT.write_text(json.dumps(result, indent=2) + "\n")
    print("PASS: PUB03 dated 30/30 and selected 14-method execution receipts, counts and source hashes")
