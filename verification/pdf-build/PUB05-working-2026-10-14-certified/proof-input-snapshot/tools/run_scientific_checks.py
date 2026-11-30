#!/usr/bin/env python3
"""Run supplied suites with fresh receipts and preserved archived outputs."""

import argparse
import datetime
import hashlib
import importlib.util
import json
import platform
import sys
import time
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SUITES = {
    "PUB01": ("code/test_paper.py", "PaperChecks", "SCOPE"),
    "PUB02": ("code/test_recovery.py", "Checks", "COUNTS"),
    "PUB03": ("code/test_tidal.py", None, "METRICS"),
    "PUB04": ("code/test_filtering.py", None, "METRICS"),
    "PUB05": ("code/test_two_spin.py", "TwoSpinChecks", "METRICS"),
    "PUB06": ("code/test_orbital.py", None, "SCOPES"),
}


class Recorder(unittest.TextTestResult):
    def __init__(self, *args, **kwargs):
        super().__init__(*args, **kwargs)
        self.records = []

    def startTest(self, test):
        self.started = time.perf_counter()
        super().startTest(test)

    def stopTest(self, test):
        bad = any(t is test for t, _ in self.failures + self.errors)
        self.records.append({
            "method": test.id(), "passed": not bad,
            "elapsed_seconds": time.perf_counter() - self.started,
        })
        super().stopTest(test)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("paper", choices=SUITES)
    args = parser.parse_args()
    paper = args.paper
    relative, cls, metric = SUITES[paper]
    source = ROOT / "sources" / paper / relative
    started = datetime.datetime.now(datetime.timezone.utc).isoformat()
    code = source.parent
    hashes = {str(p.relative_to(ROOT)): hashlib.sha256(p.read_bytes()).hexdigest()
              for p in sorted(code.glob("*.py"))}
    sys.path.insert(0, str(code))
    spec = importlib.util.spec_from_file_location("supplied_checks", source)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    # PUB01 tests generate CSVs. Redirect these into fresh evidence, leaving the
    # working source package's archived outputs intact.
    if paper == "PUB01":
        output = ROOT / "verification" / "computations" / f"{paper}-opt{sys.flags.optimize}"
        (output / "data").mkdir(parents=True, exist_ok=True)
        module.ROOT = output
    loader = unittest.defaultTestLoader
    suite = loader.loadTestsFromTestCase(getattr(module, cls)) if cls else loader.loadTestsFromModule(module)
    result = unittest.TextTestRunner(verbosity=2, resultclass=Recorder).run(suite)
    import numpy
    import scipy
    import sympy
    report = {
        "paper": paper, "started_utc": started,
        "finished_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "python": platform.python_version(), "optimization": sys.flags.optimize,
        "versions": {"numpy": numpy.__version__, "scipy": scipy.__version__, "sympy": sympy.__version__},
        "source_sha256": hashes, "method_count": result.testsRun,
        "success": result.wasSuccessful(), "methods": result.records,
        "scopes": {key: getattr(module, key) for key in
                  ("SCOPE", "COUNTS", "METRICS", "SCOPES") if hasattr(module, key)},
        "limitation": "Supplied bounded exact/symbolic/numerical checks; no universal formal-proof or empirical validation claim.",
    }
    output = ROOT / "verification" / "computations"
    output.mkdir(exist_ok=True)
    def scientific_value(value):
        if isinstance(value, numpy.generic):
            return value.item()
        if isinstance(value, numpy.ndarray):
            return value.tolist()
        raise TypeError(f"Unsupported scientific receipt value: {type(value).__name__}")
    (output / f"{paper}-opt{sys.flags.optimize}.json").write_text(
        json.dumps(report, indent=2, default=scientific_value) + "\n")
    raise SystemExit(0 if result.wasSuccessful() else 1)


if __name__ == "__main__":
    main()
