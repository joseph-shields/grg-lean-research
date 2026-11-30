#!/usr/bin/env python3
"""Bind one observed NumPy projection result to its exact Lean rounding witness."""

import hashlib
import importlib.util
import json
import re
import sys
from fractions import Fraction
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "sources/PUB05/code/two_spin.py"
LEAN = ROOT / "Continuance/SpinReadout/ProjectionRoundingWitness.lean"
OUT = ROOT / "verification/computations/PUB05-projection-rounding.json"


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def declared_values(name):
    match = re.search(r"def " + name + r"[^=]*:=\s*!\[([^]]+)\]", LEAN.read_text())
    if not match:
        raise RuntimeError(f"Missing Lean witness vector: {name}")
    return [Fraction(value.strip()) for value in match[1].split(",")]


def run_check():
    spec = importlib.util.spec_from_file_location("continuance_projection_rounding_source", SOURCE)
    source = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = source
    spec.loader.exec_module(source)
    raw = np.diag([0.1, 0.2, 0.3, 0.4]).astype(complex)
    output = source.project_density(raw)
    if output.shape != (4, 4) or not np.isfinite(output).all():
        raise RuntimeError("Observed projection returned an unexpected matrix")
    if not np.array_equal(output, np.diag(np.diag(output))) or np.any(output.imag != 0):
        raise RuntimeError("Observed diagonal witness no longer matches the source output")
    inputs = [Fraction(float(raw[i, i].real)) for i in range(4)]
    outputs = [Fraction(float(output[i, i].real)) for i in range(4)]
    if inputs != declared_values("sourceObservedInputValuesQ") or \
            outputs != declared_values("sourceObservedOutputValuesQ"):
        raise RuntimeError("Current source runtime values differ from the Lean witness")
    trace = sum(outputs, Fraction())
    if trace != Fraction(36028797018963973, 36028797018963968):
        raise RuntimeError("Observed exact output trace changed")
    threshold = (sum(inputs, Fraction()) - 1) / 4
    ideal = [v - threshold for v in inputs]
    distance_sq = sum(((a-b)**2 for a, b in zip(outputs, ideal)), Fraction())
    if distance_sq != Fraction(33, 2**112):
        raise RuntimeError("Observed rounding-distance identity changed")
    result = {
        "success": True, "source_sha256": sha(SOURCE), "lean_sha256": sha(LEAN),
        "checker_sha256": sha(Path(__file__)), "numpy_version": np.__version__,
        "input_diagonal_binary_rationals": [str(v) for v in inputs],
        "output_diagonal_binary_rationals": [str(v) for v in outputs],
        "exact_output_trace": str(trace), "exact_trace_defect": str(trace-1),
        "exact_ideal_threshold": str(threshold),
        "exact_squared_frobenius_error": str(distance_sq),
        "scope": "One observed diagonal input/output, interpreted as exact binary rationals. "
                 "Lean proves its trace defect and distance bound. No unrestricted NumPy theorem."
    }
    OUT.parent.mkdir(parents=True, exist_ok=True)
    OUT.write_text(json.dumps(result, indent=2)+"\n")
    return result


if __name__ == "__main__":
    result = run_check()
    print("PASS: source/runtime/Lean witness bound; exact trace defect " + result["exact_trace_defect"])
