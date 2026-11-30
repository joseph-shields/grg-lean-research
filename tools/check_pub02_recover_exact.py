#!/usr/bin/env python3
"""Bounded, source-hashed outcome audit for the supplied PUB02 recover_exact."""

import hashlib
import itertools
import json
import sys
from collections import defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "sources/PUB02/source/paper.tex"
IMPLEMENTATION = ROOT / "sources/PUB02/code/recovery.py"
LEAN = ROOT / "Continuance/ScheduledRecovery/RecoveryWrapper.lean"
RECEIPT = ROOT / "verification/computations/PUB02-recover-exact-outcomes.json"
sys.path.insert(0, str(IMPLEMENTATION.parent))
import recovery  # noqa: E402


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def direct_reading(state, time, modulus, coefficient):
    """Iterate the defining two-register recurrence; use no source helpers."""
    first, second = state
    for _ in range(time):
        first, second = second, (first + coefficient * second) % modulus
    return first


def direct_fibres(times, modulus, coefficient):
    fibres = defaultdict(list)
    for state in itertools.product(range(modulus), repeat=2):
        word = tuple(direct_reading(state, t, modulus, coefficient) for t in times)
        fibres[word].append(state)
    return fibres


def expect_outcome(times, values, modulus, coefficient, fibres, counts):
    normalized = tuple(v % modulus for v in values)
    sizes = {len(states) for states in fibres.values()}
    assert len(sizes) == 1, (times, modulus, coefficient, sizes)
    fibre_size = sizes.pop()
    if fibre_size > 1:
        expected = recovery.AmbiguousRecord
        counts["ambiguous"] += 1
    elif normalized not in fibres:
        expected = recovery.InconsistentRecord
        counts["inconsistent"] += 1
    else:
        expected = fibres[normalized][0]
        counts["unique_return"] += 1
    try:
        actual = recovery.recover_exact(times, values, modulus, coefficient)
    except Exception as error:
        assert isinstance(expected, type) and type(error) is expected, (
            times, values, modulus, coefficient, expected, error)
        if expected is recovery.AmbiguousRecord:
            assert f"{fibre_size} states per attained record" in str(error)
    else:
        assert actual == expected, (times, values, modulus, coefficient, expected, actual)
        assert all(0 <= x < modulus for x in actual)
    counts["outcome_cases"] += 1


def invalid_input_controls():
    cases = [
        ("q before kappa", ((), (), 1, 0), ValueError, "q must be an integer >= 2"),
        ("bool q", ((0,), (0,), True, 1), ValueError, "q must be an integer >= 2"),
        ("kappa before times", ((), (), 2, 0), ValueError, "kappa must be an integer >= 1"),
        ("bool kappa", ((0,), (0,), 2, False), ValueError, "kappa must be an integer >= 1"),
        ("empty schedule", ((), (), 2, 1), ValueError, "A nonempty acquisition schedule is required"),
        ("negative time", ((-1,), (0,), 2, 1), ValueError, "time must be an integer >= 0"),
        ("bool time", ((False,), (0,), 2, 1), ValueError, "time must be an integer >= 0"),
        ("duplicate before length", ((0, 0), (0,), 2, 1), ValueError,
         "Acquisition times must be distinct"),
        ("length before value", ((0, 1), (False,), 2, 1), ValueError,
         "One value per time is required"),
        ("bool reading", ((0,), (False,), 2, 1), ValueError,
         "A reading or state coordinate must be an integer"),
        ("float reading", ((0,), (1.0,), 2, 1), ValueError,
         "A reading or state coordinate must be an integer"),
    ]
    for label, args, expected_type, expected_text in cases:
        try:
            recovery.recover_exact(*args)
        except Exception as error:
            assert type(error) is expected_type and str(error) == expected_text, (
                label, type(error), str(error))
        else:
            raise AssertionError(f"{label}: expected rejection")
    return len(cases)


def main():
    assert "The undamaged inverse first uses extended Euclidean arithmetic" in SOURCE.read_text()
    assert "if encode(answer,ts,q,kappa) != ys:" in IMPLEMENTATION.read_text()
    counts = defaultdict(int)
    schedules = (
        (0,), (3,), (0, 1), (2, 0), (0, 2), (3, 1),
        (0, 1, 2), (3, 0, 2), (0, 2, 4), (5, 2, 0, 3),
    )
    for modulus in range(2, 10):
        for coefficient in (1, 2, 3):
            for times in schedules:
                fibres = direct_fibres(times, modulus, coefficient)
                assert sum(map(len, fibres.values())) == modulus * modulus
                counts["schedule_settings"] += 1
                keys = sorted(fibres)
                selected = list(dict.fromkeys(keys[:3] + keys[-3:]))
                missing = list(itertools.islice(
                    (word for word in itertools.product(range(modulus), repeat=len(times))
                     if word not in fibres), 3))
                for word in selected + missing:
                    expect_outcome(times, word, modulus, coefficient, fibres, counts)
                # Readings are normalized before any reconstruction branch.
                for word in selected[:2]:
                    shifted = tuple(value + (modulus if i % 2 else -modulus)
                                    for i, value in enumerate(word))
                    expect_outcome(times, shifted, modulus, coefficient, fibres, counts)
    counts["validation_controls"] = invalid_input_controls()
    receipt = {
        "success": True,
        "source_tex_sha256": sha(SOURCE),
        "implementation_source_sha256": sha(IMPLEMENTATION),
        "lean_source_sha256": sha(LEAN),
        "checker_sha256": sha(Path(__file__)),
        "method": "Independent direct iteration of the defining two-register recurrence and enumeration of all q^2 states for each schedule setting; compare actual source return/exception outcomes and fixed validation-order controls",
        "domain": "q=2..9, kappa in {1,2,3}, ten declared nonempty distinct schedules, up to three missing words plus attained endpoints and shifted-residue controls per setting",
        "counts": dict(counts),
        "limitation": "Finite source-code comparison. It does not establish unrestricted Python semantics or replace the universal Lean mathematical contract.",
    }
    RECEIPT.write_text(json.dumps(receipt, indent=2) + "\n")
    print("PASS:", counts["schedule_settings"], "schedule settings,",
          counts["outcome_cases"], "outcomes,",
          counts["validation_controls"], "validation-order controls")


if __name__ == "__main__":
    main()
