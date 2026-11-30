#!/usr/bin/env python3
"""Recompute the PUB04 R=0.2 label-mixing example from saved exact inputs.

This check does not call the supplied floating-point filtering implementation.
It rebuilds the class counts from the root coordinates, uses rational pinning
and preparation data, and evaluates only the smooth exponential/form-factor
terms with 80-digit Decimal arithmetic.
"""

import csv
import hashlib
import json
from collections import Counter
from decimal import Decimal, localcontext
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PACKAGE = ROOT / "sources/PUB04"
SOURCE = PACKAGE / "source/paper.tex"
ROOTS = PACKAGE / "data/roots_doubled.csv"
TABLE = PACKAGE / "data/projector_class_table.csv"
PREPARATIONS = PACKAGE / "data/preparations_exact.json"
ENDPOINTS = PACKAGE / "data/endpoint_recovery.json"
RECEIPT = ROOT / "verification/computations/PUB04-variance-example.json"


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def decimal_fraction(value):
    value = Fraction(value)
    return Decimal(value.numerator) / Decimal(value.denominator)


def variance(probabilities, values):
    mean = sum(p * y for p, y in zip(probabilities, values, strict=True))
    return sum(p * (y - mean) ** 2 for p, y in zip(probabilities, values, strict=True))


def check():
    source = SOURCE.read_text()
    assert "approximately $2.23165$" in source
    assert "$0.0371905$ for the optimal cancelling pair" in source
    assert "random label mixing alone" in source
    with ROOTS.open(newline="") as handle:
        roots = [[int(v) for v in row.values()] for row in csv.DictReader(handle)]
    assert len(roots) == 240 and all(len(row) == 8 for row in roots)
    first = roots[0]
    counts = Counter(sum(a * b for a, b in zip(first, row, strict=True)) // 4
                     for row in roots)
    relations = (2, 1, 0, -1, -2)
    population = tuple(counts[k] for k in relations)
    assert population == (1, 56, 126, 56, 1)
    with TABLE.open(newline="") as handle:
        table = list(csv.DictReader(handle))
    assert [int(row["level"]) for row in table] == [0, 28, 48, 58, 60]
    levels = [int(row["level"]) for row in table]
    ranks = [int(row["rank"]) for row in table]
    class_coefficients = [[int(row[str(k)]) for k in relations] for row in table]
    assert sum(ranks) == 240
    preparation = next(row for row in json.loads(PREPARATIONS.read_text())
                       if row["level"] == 58)
    endpoint = next(row for row in json.loads(ENDPOINTS.read_text())
                    if row["level"] == 58)
    assert preparation["relations"] == list(relations)

    with localcontext() as context:
        context.prec = 80
        eta = Decimal(1) / 20
        depth = Decimal(10)
        radius = Decimal(1) / 20
        separation = Decimal(1) / 5
        # Exact rational resolvent classes and pinning eigenvalues.
        g = [sum(Fraction(class_coefficients[q][s], 240 * (10 + levels[q]))
                 for q in range(5)) for s in range(5)]
        denominator = sum(Fraction(ranks[q], 240 * (10 + levels[q]) ** 2)
                          for q in range(5))
        class_probability = [v * v / denominator for v in g]
        attenuation = [sum(Fraction(population[s] * class_coefficients[q][s], ranks[q])
                           * class_probability[s] for s in range(5))
                       for q in range(5)]
        assert attenuation[0] == 1
        assert all(0 < value < 1 for value in attenuation[1:])

        responses = []
        for q in range(1, 5):
            level = Decimal(levels[q])
            kappa = (level / (1 + eta * level)).sqrt()
            x = kappa * radius
            exp_x = x.exp()
            exp_neg_x = (-x).exp()
            cosh_x = (exp_x + exp_neg_x) / 2
            sinh_x = (exp_x - exp_neg_x) / 2
            ball = 3 * (x * cosh_x - sinh_x) / x ** 3
            response = ((-separation * kappa).exp()
                        * decimal_fraction(attenuation[q]) ** 2
                        * ball ** 2 / (1 + eta * level))
            responses.append(response)
        class_means = [1 + sum(Decimal(class_coefficients[q][s]) * responses[q - 1]
                               for q in range(1, 5)) for s in range(5)]

        calculated = {}
        for label, prefix in (("balanced", "balanced"), ("optimal", "optimal")):
            plus = [decimal_fraction(v) for v in preparation[prefix + "_plus"]]
            minus = [decimal_fraction(v) for v in preparation[prefix + "_minus"]]
            contrast = decimal_fraction(preparation[prefix + "_contrast"])
            assert sum(plus) == sum(minus) == 1 and contrast > 0
            value = 2 * (variance(plus, class_means) + variance(minus, class_means)) / contrast ** 2
            calculated[label] = value
        saved_balanced = Decimal(str(endpoint["balanced_total_trial_variance_coefficient"]))
        saved_optimal = Decimal(str(endpoint["optimal_random_total_trial_variance_coefficient"]))
        assert abs(calculated["balanced"] - saved_balanced) < Decimal("1e-14")
        assert abs(calculated["optimal"] - saved_optimal) < Decimal("1e-14")
        assert calculated["balanced"].quantize(Decimal("0.00001")) == Decimal("2.23165")
        assert calculated["optimal"].quantize(Decimal("0.0000001")) == Decimal("0.0371905")
        ratio = calculated["balanced"] / calculated["optimal"]
        assert 59 < ratio < 61
        return {
            "success": True,
            "evidence_type": "independent exact-rational and 80-digit Decimal calculation of the finite model example",
            "source_sha256": sha(SOURCE),
            "input_sha256": {str(path.relative_to(PACKAGE)): sha(path)
                             for path in (ROOTS, TABLE, PREPARATIONS, ENDPOINTS)},
            "root_count": len(roots),
            "class_population": list(population),
            "decimal_precision": context.prec,
            "parameters": {"R": "1/5", "mu": "1", "eta": "1/20", "depth_a": "10",
                           "depth_b": "10", "radius_a": "1/20", "radius_b": "1/20"},
            "balanced_coefficient": str(calculated["balanced"]),
            "optimal_coefficient": str(calculated["optimal"]),
            "ratio": str(ratio),
            "max_saved_absolute_difference": str(max(
                abs(calculated["balanced"] - saved_balanced),
                abs(calculated["optimal"] - saved_optimal))),
            "limitation": "Calculated finite-source model, not measured variance; Decimal transcendental evaluation is numerical, not a Lean proof or interval certificate.",
        }


if __name__ == "__main__":
    result = check()
    RECEIPT.write_text(json.dumps(result, indent=2) + "\n")
    print("PASS: PUB04 R=0.2 variance coefficients 2.23165 and 0.0371905; "
          f"ratio {float(result['ratio']):.6f}")
