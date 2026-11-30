#!/usr/bin/env python3
"""Construct exact rational projection certificates and emit Lean kernel checks.

NumPy proposes candidates and slack shifts. All factor identities, signs,
trace and error budgets are checked with Fraction arithmetic and emitted as
pure rational Lean checks. A finite batch is evidence for its recorded inputs.
"""

import hashlib
import importlib.util
import json
import sys
from fractions import Fraction as Q
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "sources/PUB05/code/two_spin.py"
OUT = ROOT / "verification/computations/PUB05-projection-certificates.json"
LEAN = ROOT / "Continuance/SpinReadout/GeneratedProjectionCertificates.lean"
ZERO = (Q(0), Q(0))
ONE = (Q(1), Q(0))


def add(a, b):
    return a[0]+b[0], a[1]+b[1]


def neg(a):
    return -a[0], -a[1]


def mul(a, b):
    return a[0]*b[0]-a[1]*b[1], a[0]*b[1]+a[1]*b[0]


def scale(a, q):
    return a[0]*q, a[1]*q


def conj(a):
    return a[0], -a[1]


def total(values):
    result = ZERO
    for v in values:
        result = add(result, v)
    return result


def matmul(a, b):
    return [[total(mul(a[i][k], b[k][j]) for k in range(4)) for j in range(4)] for i in range(4)]


def adjoint(a):
    return [[conj(a[j][i]) for j in range(4)] for i in range(4)]


def subtract(a, b):
    return [[add(a[i][j], neg(b[i][j])) for j in range(4)] for i in range(4)]


def exact(a):
    return [[(Q(float(a[i, j].real)), Q(float(a[i, j].imag))) for j in range(4)] for i in range(4)]


def trace(a):
    return total(a[i][i] for i in range(4))


def squared(a):
    return sum((r*r+s*s for row in a for r, s in row), Q())


def factor(l, d):
    return matmul([[scale(l[i][j], d[j]) for j in range(4)] for i in range(4)], adjoint(l))


def ldl(a):
    if a != adjoint(a):
        raise ValueError("Exact matrix is not Hermitian")
    l = [[ONE if i == j else ZERO for j in range(4)] for i in range(4)]
    d = []
    for j in range(4):
        pivot = add(a[j][j], neg(total(scale(mul(l[j][k], conj(l[j][k])), d[k]) for k in range(j))))
        if pivot[1] or pivot[0] < 0:
            raise ValueError("Exact LDL pivot is not nonnegative real")
        d.append(pivot[0])
        for i in range(j+1, 4):
            residual = add(a[i][j], neg(total(scale(mul(l[i][k], conj(l[j][k])), d[k]) for k in range(j))))
            if d[j] == 0:
                if residual != ZERO:
                    raise ValueError("Zero LDL pivot has a nonzero residual")
                l[i][j] = ZERO
            else:
                l[i][j] = scale(residual, 1/d[j])
    if factor(l, d) != a:
        raise ValueError("Exact LDL identity failed")
    return l, d


def certificate(raw, source, tolerance=Q(1, 1000000), hermitize_input=False, proposal_from_hermitian=False):
    tolerance = Q(tolerance)
    if tolerance <= 0:
        raise ValueError("Certificate error tolerance must be positive")
    if raw.shape != (4, 4) or not np.isfinite(raw).all():
        raise ValueError("Expected finite four-by-four input")
    original = exact(raw)
    if hermitize_input and squared(subtract(original, adjoint(original))) > Q(1, 10**18):
        raise ValueError("Input exceeds the exact declared Hermitian tolerance")
    a = original
    if a != adjoint(a):
        if not hermitize_input:
            raise ValueError("Certificate domain requires exact Hermitian binary input")
        a = [[scale(add(original[i][j], conj(original[j][i])), Q(1, 2)) for j in range(4)] for i in range(4)]
    output = source.project_density(raw)
    if not np.isfinite(output).all():
        raise ValueError("Nonfinite source output")
    proposal = raw
    if proposal_from_hermitian:
        proposal = np.array([[complex(float(r), float(s)) for r, s in row] for row in a])
    eig, u = np.linalg.eigh(proposal)
    descending = np.sort(eig)[::-1]
    c = np.cumsum(descending)-1
    k = np.nonzero(descending-c/np.arange(1, 5) > 0)[0][-1]
    p = [Q(float(v)) for v in np.maximum(eig-c[k]/(k+1), 0)]
    if any(v < 0 for v in p):
        raise ValueError("Negative proposed weight")
    w = factor(exact(u), p)
    tr = trace(w)
    if tr[1] or tr[0] <= 0:
        raise ValueError("Weighted reconstruction trace is not positive real")
    candidate = [[scale(v, 1/tr[0]) for v in row] for row in w]
    pl, pd = ldl(candidate)
    b = subtract(a, candidate)
    approx_b = np.array([[complex(float(r), float(s)) for r, s in row] for row in b])
    estimate = Q(float(np.linalg.eigvalsh(approx_b)[-1]))
    margin = Q(1, 2**48)
    rejected = 0
    for _ in range(20):
        t = estimate+margin
        slack = [[add(scale(ONE, t) if i == j else ZERO, neg(b[i][j])) for j in range(4)] for i in range(4)]
        try:
            zl, zd = ldl(slack)
            break
        except ValueError:
            rejected += 1
            margin *= 2
    else:
        raise ValueError("No exact positive-slack certificate found")
    gap = t-trace(matmul(b, candidate))[0]
    returned = exact(output)
    error_sq = squared(subtract(returned, candidate))
    if trace(candidate) != ONE or gap < 0 or gap > tolerance*tolerance/8 or error_sq > tolerance*tolerance/4:
        raise ValueError("Certificate trace/gap/rounding budget failed")
    return {"a": a, "p": candidate, "r": returned, "pl": pl, "pd": pd,
            "zl": zl, "zd": zd, "t": t, "gap": gap, "error_sq": error_sq,
            "slack_proposals_rejected": rejected,
            "original_input": original, "tolerance": tolerance,
            "proposal_from_hermitian": proposal_from_hermitian}


def rational(q):
    return f"({q.numerator}/{q.denominator})"


def matrix_term(a, component):
    rows = [", ".join(rational(v[component]) for v in row) for row in a]
    return "sourceCertificateMatrix (!!["+";\n      ".join(rows)+"] : Matrix (Fin 4) (Fin 4) ℚ)"


def vector_term(d):
    return "sourceCertificateVector !["+", ".join(rational(v) for v in d)+"]"


def lean_case(name, data):
    fields = {"ar": ("a", 0), "ai": ("a", 1), "pr": ("p", 0), "pi": ("p", 1),
              "rr": ("r", 0), "ri": ("r", 1), "plr": ("pl", 0), "pli": ("pl", 1),
              "zlr": ("zl", 0), "zli": ("zl", 1)}
    lines = [f"def sourceRuntimeCertificate_{name} : SourceRationalProjectionCertificate where"]
    for field, (key, component) in fields.items():
        lines.append(f"  {field} := "+matrix_term(data[key], component))
    for field in ["pd", "zd"]:
        lines.append(f"  {field} := "+vector_term(data[field]))
    lines.append("  t := "+rational(data["t"]))
    lines += ["", f"theorem source_runtime_certificate_{name}_checked :",
              f"    sourceRationalProjectionChecks sourceRuntimeCertificate_{name} := by",
              "  unfold sourceRationalProjectionChecks sourceRationalProjectionBaseChecks", "  decide +kernel", "",
              f"theorem source_runtime_certificate_{name}_sound :",
              f"    let c := sourceRuntimeCertificate_{name}",
              "    let A := sourceRatComplexMatrix c.ar c.ai",
              f"    let hA := source_rational_certificate_input_hermitian c source_runtime_certificate_{name}_checked",
              "    let P := sourceRatComplexMatrix c.pr c.pi",
              "    let R := sourceRatComplexMatrix c.rr c.ri",
              "    P.PosSemidef ∧ Matrix.trace P = 1 ∧",
              "      ‖R - sourceComputedSpectralProjection A hA‖ ≤ (1 / 1000000 : ℝ) :=",
              f"  source_rational_projection_certificate_sound _ source_runtime_certificate_{name}_checked", ""]
    return "\n".join(lines)


def encode(data):
    if isinstance(data, Q):
        return str(data)
    if isinstance(data, (list, tuple)):
        return [encode(v) for v in data]
    if isinstance(data, dict):
        return {k: encode(v) for k, v in data.items()}
    return data


def run_check(verify_existing=False):
    spec = importlib.util.spec_from_file_location("continuance_certified_projection_source", SOURCE)
    source = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = source
    spec.loader.exec_module(source)
    rng = np.random.default_rng(20261014)
    z = rng.normal(size=(4, 4))+1j*rng.normal(size=(4, 4))
    dense = (z+z.conj().T)/4
    real_z = rng.normal(size=(4, 4))
    dense_real = (real_z+real_z.T)/4
    full_z = rng.normal(size=(4, 4))+1j*rng.normal(size=(4, 4))
    full = np.eye(4)/4+(full_z+full_z.conj().T)/128
    cases = {"mixed": np.eye(4, dtype=complex)/4,
             "decimal": np.diag([0.1, 0.2, 0.3, 0.4]).astype(complex),
             "zero": np.zeros((4, 4), dtype=complex),
             "rank_one": np.diag([2, -1, 0, 0]).astype(complex),
             "rank_two": np.diag([1, 1, -1, -1]).astype(complex),
             "rank_three": np.diag([0.5, 0.5, 0.5, -1]).astype(complex),
             "dense_complex": dense, "dense_real": dense_real,
             "dense_fullrank": full}
    results = {name: certificate(raw, source) for name, raw in cases.items()}
    header = '''import Continuance.SpinReadout.RationalProjectionCertificate

/-! Source-runtime certificates. Generated rational data; checks use the Lean kernel. -/
namespace Continuance.SpinReadout

open scoped ComplexOrder Matrix.Norms.Frobenius

def sourceCertificateMatrix (A : Matrix (Fin 4) (Fin 4) ℚ) : SourceRatMatrix :=
  A.submatrix sourceFourLabelEquiv.symm sourceFourLabelEquiv.symm

def sourceCertificateVector (v : Fin 4 → ℚ) : PairIndex → ℚ :=
  v ∘ sourceFourLabelEquiv.symm

'''
    generated = header+"\n".join(lean_case(name, data) for name, data in results.items())+"\nend Continuance.SpinReadout\n"
    if verify_existing:
        if not LEAN.is_file() or LEAN.read_text() != generated:
            raise RuntimeError("Fresh source certificates differ from the kernel witness file")
    else:
        LEAN.write_text(generated)
    report = {"success": True, "seed": 20261014, "numpy_version": np.__version__, "source_sha256": hashlib.sha256(SOURCE.read_bytes()).hexdigest(),
              "lean_sha256": hashlib.sha256(LEAN.read_bytes()).hexdigest(), "cases": encode(results),
              "checker_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
              "scope": "Nine recorded exact-Hermitian inputs. Fraction certificate construction and emitted Lean checks; kernel compilation is a separate required gate."}
    OUT.write_text(json.dumps(report, indent=2)+"\n")
    return report


if __name__ == "__main__":
    report = run_check(verify_existing="--verify" in sys.argv[1:])
    mode = "matched existing witnesses" if "--verify" in sys.argv[1:] else "emitted witnesses"
    print(f"PASS: {len(report['cases'])} exact source certificates; {mode}; Lean kernel gate remains separate.")
