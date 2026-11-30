#!/usr/bin/env python3
"""Bind source input-tolerance observations to exact Lean certificates."""

import hashlib
import importlib.util
import json
import sys
from pathlib import Path

import numpy as np

from certify_pub05_projection import (
    ROOT, SOURCE, Q, certificate, exact, adjoint, subtract, squared,
    matrix_term, lean_case, encode
)

LEAN = ROOT / "Continuance/SpinReadout/GeneratedInputToleranceCertificates.lean"
OUT = ROOT / "verification/computations/PUB05-input-tolerance-certificates.json"


def tolerance_case(name, data):
    certificate_name = "tolerance_"+name
    result = lean_case(certificate_name, data)
    result += f'''
def sourceToleranceInputReal_{name} : SourceRatMatrix :=
  {matrix_term(data['original_input'], 0)}

def sourceToleranceInputImag_{name} : SourceRatMatrix :=
  {matrix_term(data['original_input'], 1)}

theorem source_tolerance_{name}_checked :
    sourceRationalToleranceChecks sourceToleranceInputReal_{name} sourceToleranceInputImag_{name}
      sourceRuntimeCertificate_{certificate_name} (1 / 1000000) := by
  unfold sourceRationalToleranceChecks sourceRationalProjectionChecksAt sourceRationalProjectionBaseChecks
  decide +kernel

theorem source_tolerance_{name}_sound :
    let c := sourceRuntimeCertificate_{certificate_name}
    let M := sourceRatComplexMatrix sourceToleranceInputReal_{name} sourceToleranceInputImag_{name}
    let H := sourceHermitianPart M
    let hH := source_hermitian_part_isHermitian M
    let P := sourceRatComplexMatrix c.pr c.pi
    let R := sourceRatComplexMatrix c.rr c.ri
    P.PosSemidef ∧ Matrix.trace P = 1 ∧
      ‖R - sourceComputedSpectralProjection H hH‖ ≤ ((1 / 1000000 : ℚ) : ℝ) :=
  source_rational_tolerance_certificate_sound _ _ _ _ source_tolerance_{name}_checked

'''
    return result


def run_check(verify_existing=False):
    spec = importlib.util.spec_from_file_location("continuance_input_tolerance_source", SOURCE)
    source = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = source
    spec.loader.exec_module(source)
    real_upper = np.eye(4, dtype=complex)/4
    real_upper[0, 1] = 1e-10
    imaginary_diagonal = np.eye(4, dtype=complex)/4
    imaginary_diagonal[0, 0] += 1e-10j
    rng = np.random.default_rng(20261014)
    z = rng.normal(size=(4, 4))+1j*rng.normal(size=(4, 4))
    dense = (z+z.conj().T)/4
    dense[0, 1] += 1e-10
    cases = {"real_upper": real_upper, "imaginary_diagonal": imaginary_diagonal, "dense_upper": dense}
    rejected_proposal = None
    try:
        certificate(real_upper, source, hermitize_input=True)
    except ValueError as error:
        rejected_proposal = str(error)
    if rejected_proposal is None:
        raise RuntimeError("Previously rejected original-factor proposal changed; review the historical witness")
    results = {}
    for name, raw in cases.items():
        data = certificate(raw, source, hermitize_input=True, proposal_from_hermitian=True)
        defect = squared(subtract(data["original_input"], adjoint(data["original_input"])))
        if not Q(0) < defect <= Q(1, 10**18):
            raise RuntimeError("Input is not in the exact declared non-Hermitian tolerance domain")
        data["input_adjoint_defect_squared"] = defect
        results[name] = data
    outside = np.eye(4, dtype=complex)/4
    outside[0, 1] = 1e-6
    try:
        source.project_density(outside)
    except ValueError as error:
        rejection = str(error)
    else:
        raise RuntimeError("Source unexpectedly accepted the outside-tolerance input")
    outside_exact = exact(outside)
    outside_defect = squared(subtract(outside_exact, adjoint(outside_exact)))
    if outside_defect <= Q(1, 10**18):
        raise RuntimeError("Rejection case is not outside the exact bound")
    header = '''import Continuance.SpinReadout.RationalToleranceCertificate
import Continuance.SpinReadout.GeneratedProjectionCertificates

/-! Recorded source-accepted non-Hermitian inputs and an outside-tolerance rejection. -/
namespace Continuance.SpinReadout
open scoped ComplexOrder Matrix.Norms.Frobenius

'''
    rejected_lean = f'''
def sourceOutsideToleranceReal : SourceRatMatrix := {matrix_term(outside_exact, 0)}
def sourceOutsideToleranceImag : SourceRatMatrix := {matrix_term(outside_exact, 1)}

theorem source_outside_tolerance_defect_exceeds :
    (1 / 1000000000000000000 : ℚ) < sourceRatSquaredFrobenius
      (sourceOutsideToleranceReal - sourceOutsideToleranceReal.transpose)
      (sourceOutsideToleranceImag + sourceOutsideToleranceImag.transpose) := by
  decide +kernel

theorem source_outside_tolerance_certificate_impossible
    (c : SourceRationalProjectionCertificate) (ε : ℚ) :
    ¬sourceRationalToleranceChecks sourceOutsideToleranceReal sourceOutsideToleranceImag c ε := by
  intro h
  have hb := h.2.2.1
  have hx := source_outside_tolerance_defect_exceeds
  linarith

'''
    generated = header+"\n".join(tolerance_case(name, data) for name, data in results.items())+rejected_lean+"\nend Continuance.SpinReadout\n"
    if verify_existing:
        if not LEAN.is_file() or LEAN.read_text() != generated:
            raise RuntimeError("Fresh tolerance certificates differ from their existing Lean witnesses")
    else:
        LEAN.write_text(generated)
    report = {"success": True, "numpy_version": np.__version__, "seed": 20261014,
              "source_sha256": hashlib.sha256(SOURCE.read_bytes()).hexdigest(),
              "checker_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
              "lean_sha256": hashlib.sha256(LEAN.read_bytes()).hexdigest(), "cases": encode(results),
              "original_factor_proposal_rejection": rejected_proposal,
              "outside_tolerance_rejection": {"reason": rejection, "input": encode(outside_exact),
                                               "exact_adjoint_defect_squared": str(outside_defect)},
              "scope": "Three source-accepted slightly non-Hermitian inputs and one rejected input; exact Hermitian target/error/input binding. Kernel compilation remains a separate gate."}
    OUT.write_text(json.dumps(report, indent=2)+"\n")
    return report


if __name__ == "__main__":
    report = run_check(verify_existing="--verify" in sys.argv[1:])
    print("PASS: three exact input-tolerance certificates and preserved proposal/source rejection observations; kernel gate separate.")
