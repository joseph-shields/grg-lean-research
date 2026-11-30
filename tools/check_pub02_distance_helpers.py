#!/usr/bin/env python3
"""Bounded independent check of the frozen PUB02 distance helper routines."""

import hashlib
import importlib.util
import itertools
import json
import math
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "sources/PUB02/code/recovery.py"
PAPER = ROOT / "sources/PUB02/source/paper.tex"
LEAN = ROOT / "Continuance/ScheduledRecovery/RankSearchLoop.lean"
BUCKET_LEAN = ROOT / "Continuance/ScheduledRecovery/DistanceBucketList.lean"
TRIAL_LEAN = ROOT / "Continuance/ScheduledRecovery/TrialDivision.lean"
OPTIMAL_LEAN = ROOT / "Continuance/ScheduledRecovery/OptimalDistanceRunner.lean"
OUTPUT = ROOT / "verification/computations/PUB02-distance-helpers-exact.json"


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def direct_primes(q):
    return tuple(p for p in range(2, q + 1)
                 if q % p == 0 and all(p % d for d in range(2, math.isqrt(p) + 1)))


def direct_rank(kappa, p):
    a, b = 0, 1
    for n in range(1, p + 2):
        a, b = b, (a + kappa * b) % p
        if a == 0:
            return n
    raise AssertionError((kappa, p, "no first zero within p+1"))


def direct_record(state, times, q, kappa):
    a, b = state
    found = {}
    wanted = set(times)
    for time in range(max(times) + 1):
        if time in wanted:
            found[time] = a
        a, b = b, (a + kappa * b) % q
    return tuple(found[t] for t in times)


def main():
    sys.dont_write_bytecode = True
    spec = importlib.util.spec_from_file_location("pub02_distance_source", SOURCE)
    if spec is None or spec.loader is None:
        raise RuntimeError("Source distance helpers cannot be loaded")
    source = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(source)
    counts = {"prime_divisors": 0, "ranks": 0, "composite_rejections": 0,
              "distance_settings": 0, "witness_settings": 0,
              "optimal_settings": 0, "optimal_validation_controls": 0}

    for q in range(2, 251):
        assert source.prime_divisors(q) == direct_primes(q), q
        counts["prime_divisors"] += 1
    for p in (p for p in range(2, 200) if direct_primes(p) == (p,)):
        for kappa in range(1, 9):
            assert source.rank_of_apparition(kappa, p) == direct_rank(kappa, p), (kappa, p)
            counts["ranks"] += 1
    for p in range(4, 80):
        if direct_primes(p) == (p,):
            continue
        try:
            source.rank_of_apparition(1, p)
        except ValueError:
            counts["composite_rejections"] += 1
        else:
            raise AssertionError((p, "composite accepted"))

    for q in range(2, 19):
        for kappa in (1, 2, 3):
            schedules = [(0,), (5, 2, 0)]
            schedules += list(itertools.combinations(range(6), 2))
            schedules += list(itertools.combinations(range(6), 3))
            for times in schedules:
                records = (direct_record((a, b), times, q, kappa)
                           for a in range(q) for b in range(q) if (a, b) != (0, 0))
                largest = max(sum(value == 0 for value in record) for record in records)
                expected = len(times) - largest
                assert source.state_distance(times, q, kappa) == expected, (q, kappa, times)
                counts["distance_settings"] += 1
                witness = source.distance_witness(times, q, kappa)
                assert witness != (0, 0)
                assert sum(value != 0 for value in direct_record(witness, times, q, kappa)) == expected
                counts["witness_settings"] += 1

    for q in range(2, 26):
        for kappa in (1, 2, 3):
            for count in range(1, 11):
                for start in (0, 3):
                    times = tuple(range(start, start + count))
                    expected = min(sum(value != 0 for value in direct_record((a, b), times, q, kappa))
                                   for a in range(q) for b in range(q) if (a, b) != (0, 0))
                    assert source.optimal_distance(count, q, kappa) == expected, (count, q, kappa, start)
                    counts["optimal_settings"] += 1

    for args in ((0, 7, 1), (1, 1, 1), (1, 7, 0),
                 (True, 7, 1), (1, True, 1), (1, 7, True)):
        try:
            source.optimal_distance(*args)
        except ValueError:
            counts["optimal_validation_controls"] += 1
        else:
            raise AssertionError((args, "invalid optimum request accepted"))

    OUTPUT.write_text(json.dumps({
        "success": True,
        "source_tex_sha256": sha(PAPER),
        "implementation_source_sha256": sha(SOURCE),
        "lean_source_sha256": sha(LEAN),
        "lean_bucket_source_sha256": sha(BUCKET_LEAN),
        "lean_trial_source_sha256": sha(TRIAL_LEAN),
        "lean_optimal_source_sha256": sha(OPTIMAL_LEAN),
        "checker_sha256": sha(Path(__file__)),
        "counts": counts,
        "scope": "Finite differential evidence: q=2..250 prime factors; primes under 200 and kappa=1..8 ranks; composite p=4..79 rejection; q=2..18, kappa=1..3 and 37 schedule shapes for distance/witness; optimal_distance q=2..25, kappa=1..3, m=1..10, consecutive starts 0 and 3; six invalid controls. Direct recurrence and every nonzero state difference form the independent oracle. No all-input Python refinement.",
    }, indent=2) + "\n")
    print("PASS:", counts)


if __name__ == "__main__":
    main()
