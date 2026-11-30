#!/usr/bin/env python3
"""Compare the unchanged PUB02 decoder to independent direct enumeration."""

from __future__ import annotations

import hashlib
import importlib.util
import itertools
import json
import sys
from datetime import datetime, timezone
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "sources/PUB02/code/recovery.py"
OUTPUT = ROOT / "verification/pub02-decoder-audit.json"
CHECKER = Path(__file__).resolve()
LEAN = ROOT / "Continuance/ScheduledRecovery/DecoderLoop.lean"
LEAN_BRIDGE = ROOT / "Continuance/ScheduledRecovery/DecoderSourceBridge.lean"
LEAN_VALIDATION = ROOT / "Continuance/ScheduledRecovery/DecoderValidation.lean"


def direct_record(state: tuple[int, int], times: tuple[int, ...], q: int,
                  kappa: int) -> tuple[int, ...]:
    a, f = state
    values: dict[int, int] = {}
    for time in range(max(times) + 1):
        if time in times:
            values[time] = a
        a, f = f, (a + kappa * f) % q
    return tuple(values[time] for time in times)


def expected(record: tuple[int, ...], observation: tuple[int | None, ...],
             errors: int) -> bool:
    return sum(value is not None and value != seen
               for seen, value in zip(record, observation)) <= errors


def classify(rows: dict[tuple[int, int], tuple[int, ...]],
             observation: tuple[int | None, ...], errors: int):
    matches = [state for state, record in rows.items()
               if expected(record, observation, errors)]
    if not matches:
        return ("inconsistent", None)
    if len(matches) > 1:
        return ("ambiguous", None)
    return ("unique", matches[0])


def main() -> None:
    sys.dont_write_bytecode = True
    spec = importlib.util.spec_from_file_location("pub02_source_recovery", SOURCE)
    if spec is None or spec.loader is None:
        raise RuntimeError("source decoder cannot be loaded")
    source = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(source)
    source_sha = hashlib.sha256(SOURCE.read_bytes()).hexdigest()
    counts = {"all_cases": 0, "unique": 0, "inconsistent": 0,
              "ambiguous": 0, "erasure_cases": 0, "positive_error_cases": 0,
              "unsorted_schedule_cases": 0, "cap_boundary_cases": 0,
              "noncanonical_residue_cases": 0, "validation_controls": 0}

    def compare(times: tuple[int, ...], observation: tuple[int | None, ...],
                q: int, kappa: int, errors: int,
                rows: dict[tuple[int, int], tuple[int, ...]]) -> None:
        normalized = tuple(None if value is None else value % q
                           for value in observation)
        want = classify(rows, normalized, errors)
        try:
            got = ("unique", source.decode(times, observation, q,
                                           kappa=kappa, errors=errors))
        except source.InconsistentRecord:
            got = ("inconsistent", None)
        except source.AmbiguousRecord:
            got = ("ambiguous", None)
        if got != want:
            raise AssertionError((q, kappa, times, observation, errors,
                                  want, got))
        counts["all_cases"] += 1
        counts[got[0]] += 1
        counts["erasure_cases"] += any(x is None for x in observation)
        counts["positive_error_cases"] += errors > 0
        counts["unsorted_schedule_cases"] += times != tuple(sorted(times))
        counts["noncanonical_residue_cases"] += any(
            value is not None and not 0 <= value < q for value in observation)

    for q in range(2, 6):
        for kappa in (1, 2):
            schedules = [tuple(times)
                         for length in range(1, 4)
                         for times in itertools.combinations(range(5), length)]
            schedules.append((4, 1, 0))
            for times in schedules:
                rows = {(a, f): direct_record((a, f), times, q, kappa)
                        for a in range(q) for f in range(q)}
                for observation in itertools.product((*range(q), None),
                                                     repeat=len(times)):
                    for errors in range(4):
                        compare(times, observation, q, kappa, errors, rows)
            times = (2, 0, 1)
            rows = {(a, f): direct_record((a, f), times, q, kappa)
                    for a in range(q) for f in range(q)}
            for observation in ((-1, q, None), (q + 1, -2, 3 * q + 2)):
                for errors in range(4):
                    compare(times, observation, q, kappa, errors, rows)
            for cap in (q * q - 1, q * q, q * q + 1):
                observation = (0, None, 1)
                if cap < q * q:
                    try:
                        source.decode(times, observation, q, kappa=kappa,
                                      max_states=cap)
                    except source.WorkLimit:
                        pass
                    else:
                        raise AssertionError(("cap did not refuse", q, cap))
                else:
                    normal = classify(rows, observation, 0)
                    try:
                        got = ("unique", source.decode(times, observation, q,
                                         kappa=kappa, max_states=cap))
                    except source.InconsistentRecord:
                        got = ("inconsistent", None)
                    except source.AmbiguousRecord:
                        got = ("ambiguous", None)
                    if got != normal:
                        raise AssertionError(("cap changed result", q, cap))
                counts["cap_boundary_cases"] += 1

    validation_controls = [
        ("q first", (), (True,), True, False, True, False,
         ValueError, "q must be an integer >= 2"),
        ("kappa second", (), (True,), 2, False, True, False,
         ValueError, "kappa must be an integer >= 1"),
        ("errors third", (), (True,), 2, 1, True, False,
         ValueError, "errors must be an integer >= 0"),
        ("cap fourth", (), (True,), 2, 1, 0, False,
         ValueError, "max_states must be an integer >= 1"),
        ("empty schedule", (), (True,), 2, 1, 0, 4,
         ValueError, "A nonempty acquisition schedule is required"),
        ("bad time before count", (-1,), (), 2, 1, 0, 4,
         ValueError, "time must be an integer >= 0"),
        ("boolean time", (True,), (0,), 2, 1, 0, 4,
         ValueError, "time must be an integer >= 0"),
        ("duplicate time before count", (0, 0), (), 2, 1, 0, 4,
         ValueError, "Acquisition times must be distinct"),
        ("count before reading", (0,), (True, None), 2, 1, 0, 4,
         ValueError, "One observation per time is required"),
        ("boolean reading before cap", (0,), (True,), 2, 1, 0, 3,
         ValueError, "A reading or state coordinate must be an integer"),
        ("other reading", (0,), ("bad",), 2, 1, 0, 4,
         ValueError, "A reading or state coordinate must be an integer"),
        ("negative errors", (0,), (0,), 2, 1, -1, 4,
         ValueError, "errors must be an integer >= 0"),
        ("negative cap", (0,), (0,), 2, 1, 0, -1,
         ValueError, "max_states must be an integer >= 1"),
    ]
    for name, times, observation, q, kappa, errors, cap, exc_type, message in validation_controls:
        try:
            source.decode(times, observation, q, kappa=kappa,
                          errors=errors, max_states=cap)
        except Exception as exc:
            if type(exc) is not exc_type or str(exc) != message:
                raise AssertionError((name, type(exc).__name__, str(exc))) from exc
        else:
            raise AssertionError((name, "validation did not reject"))
        counts["validation_controls"] += 1

    receipt = {
        "created_utc": datetime.now(timezone.utc).isoformat(),
        "source": str(SOURCE.relative_to(ROOT)),
        "source_sha256": source_sha,
        "checker_sha256": hashlib.sha256(CHECKER.read_bytes()).hexdigest(),
        "lean_source_sha256": hashlib.sha256(LEAN.read_bytes()).hexdigest(),
        "lean_bridge_source_sha256": hashlib.sha256(LEAN_BRIDGE.read_bytes()).hexdigest(),
        "lean_validation_source_sha256": hashlib.sha256(LEAN_VALIDATION.read_bytes()).hexdigest(),
        "oracle": "Direct pair recurrence to each labelled time; enumerate all q² canonical states and count visible disagreements. Does not call source encode/row/sequence_pair.",
        "domain": "q=2..5; kappa=1,2; all combinations of 1..3 times from 0..4 plus (4,1,0); all canonical observed residue/None words; errors=0..3; extra noncanonical residues; cap q²-1,q²,q²+1; 13 invalid-input precedence controls.",
        "counts": counts,
        "success": True,
        "limitation": "Finite source-bound differential audit, not a formal proof of Python semantics or correctness on arbitrary unbounded inputs.",
    }
    OUTPUT.write_text(json.dumps(receipt, indent=2) + "\n")
    print(f"PASS: {counts['all_cases']} decoder decisions, "
          f"{counts['cap_boundary_cases']} cap controls and "
          f"{counts['validation_controls']} validation controls")


if __name__ == "__main__":
    main()
