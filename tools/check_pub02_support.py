#!/usr/bin/env python3
"""Independently audit PUB02's finite figure/table data and test-count provenance.

This uses direct pair iteration and complete state enumeration. It does not
import the paper's fast-doubling, fibre, distance or decoder implementation.
The archived test counters are reconciled with source call sites; only the
listed structural counts are independently derived here.
"""

from __future__ import annotations

import ast
import csv
import hashlib
import itertools
import json
import math
import re
from collections import Counter
from datetime import datetime, timezone
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "sources/PUB02"
OUT = ROOT / "verification/pub02-support-audit.json"


def sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def rows(name: str) -> list[dict[str, str]]:
    with (SOURCE / "data" / name).open(newline="") as stream:
        return list(csv.DictReader(stream))


def direct_record(state: tuple[int, int], times: tuple[int, ...], modulus: int) -> tuple[int, ...]:
    """Read the first coordinate while iterating (a,b) -> (b,a+b)."""
    if not times:
        return ()
    wanted = set(times)
    found: dict[int, int] = {}
    a, b = state
    for time in range(max(times) + 1):
        if time in wanted:
            found[time] = a % modulus
        a, b = b % modulus, (a + b) % modulus
    return tuple(found[time] for time in times)


def zero_fibre(times: tuple[int, ...], modulus: int) -> int:
    return sum(
        all(value == 0 for value in direct_record(state, times, modulus))
        for state in itertools.product(range(modulus), repeat=2)
    )


def rank(modulus: int) -> int:
    a, b = 0, 1
    for index in range(1, modulus * modulus + 2):
        a, b = b, (a + b) % modulus
        if a % modulus == 0:
            return index
    raise AssertionError(f"rank search failed for {modulus}")


def state_period(modulus: int) -> int:
    a, b = 0, 1
    for index in range(1, modulus * modulus * modulus + 2):
        a, b = b % modulus, (a + b) % modulus
        if (a, b) == (0, 1):
            return index
    raise AssertionError(f"period search failed for {modulus}")


def audit_figures() -> dict:
    strobe = rows("sampling_ambiguity.csv")
    assert [int(row["number_readings"]) for row in strobe] == list(range(1, 11))
    five = tuple(5 * index for index in range(10))
    repaired = (0, 5, 6) + tuple(5 * index for index in range(2, 9))
    for count, row in enumerate(strobe, 1):
        assert int(row["five_step_fibre"]) == zero_fibre(five[:count], 30)
        assert int(row["repaired_fibre"]) == zero_fibre(repaired[:count], 30)

    damaged = rows("corrupted_record.csv")
    times = tuple(range(9))
    assert [int(row["time"]) for row in damaged] == list(times)
    original = direct_record((7, 11), times, 30)
    received = tuple(int(row["received"]) for row in damaged)
    assert tuple(int(row["original"]) for row in damaged) == original
    assert tuple(int(row["reconstructed"]) for row in damaged) == original
    assert tuple(index for index, (a, b) in enumerate(zip(original, received)) if a != b) == (2, 6)
    assert received[2] == 1 and received[6] == 10
    candidates = [
        state for state in itertools.product(range(30), repeat=2)
        if sum(a != b for a, b in zip(direct_record(state, times, 30), received)) <= 2
    ]
    assert candidates == [(7, 11)]

    manuscript = (SOURCE / "source/paper.tex").read_text()
    captions = {label: caption for caption, label in re.findall(
        r"\\caption\{(.*?)\}\\label\{(fig:[^}]+)\}", manuscript, re.S
    )}
    assert "0,5,6" in captions["fig:strobe"] and "five-state plateau" in captions["fig:strobe"]
    assert "2 and 6" in captions["fig:damaged"] and "exact residues" in captions["fig:damaged"]
    ledger = json.loads((SOURCE / "audit/FIGURE_LEDGER.json").read_text())
    assert {item["label"] for item in ledger} == {"fig:strobe", "fig:damaged"}
    for item in ledger:
        assert sha(SOURCE / item["input"]) == item["input_sha256"]
        assert sha(SOURCE / item["generator"]) == item["generator_sha256"]
        for asset in item["formats"].values():
            assert sha(SOURCE / asset["path"]) == asset["sha256"]

    return {
        "strobe_series": [
            {key: int(value) for key, value in row.items()} for row in strobe
        ],
        "damaged_series": [
            {key: int(value) for key, value in row.items()} for row in damaged
        ],
        "damaged_two_error_candidates": [list(state) for state in candidates],
        "caption_labels": sorted(captions),
        "asset_hashes_verified": sum(len(item["formats"]) for item in ledger),
    }


def audit_prime_table() -> dict:
    table = rows("prime_period_comparisons.csv")
    assert len(table) == 8
    result: dict[str, dict] = {}
    for modulus, length in ((7, 16), (11, 10), (19, 18)):
        histogram = Counter(
            sum(value != 0 for value in direct_record(state, tuple(range(length)), modulus))
            for state in itertools.product(range(modulus), repeat=2)
        )
        reported = {
            int(row["weight"]): int(row["multiplicity"])
            for row in table if int(row["prime"]) == modulus
        }
        assert reported == dict(histogram)
        assert sum(histogram.values()) == modulus * modulus
        assert all(int(row["length"]) == length and int(row["rank"]) == rank(modulus)
                   and int(row["distance"]) == min(weight for weight in histogram if weight)
                   for row in table if int(row["prime"]) == modulus)
        assert state_period(modulus) == length
        result[str(modulus)] = {
            "period": length, "rank": rank(modulus),
            "distance": min(weight for weight in histogram if weight),
            "weight_multiplicities": dict(sorted(histogram.items())),
            "states_enumerated": modulus * modulus,
        }
    assert {int(row["prime"]) for row in table} == {7, 11, 19}
    return result


def audit_test_counts() -> dict:
    test_file = SOURCE / "code/test_recovery.py"
    tree = ast.parse(test_file.read_text())
    classes = [node for node in tree.body if isinstance(node, ast.ClassDef) and node.name == "Checks"]
    assert len(classes) == 1
    methods = [node for node in classes[0].body if isinstance(node, ast.FunctionDef)
               and node.name.startswith("test_")]
    assert len(methods) == 26
    counter_methods: dict[str, str] = {}
    for method in methods:
        for node in ast.walk(method):
            if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "count":
                assert node.args and isinstance(node.args[0], ast.Constant)
                label = node.args[0].value
                assert isinstance(label, str) and label not in counter_methods
                counter_methods[label] = method.name

    normal = json.loads((SOURCE / "audit/tests_normal.json").read_text())
    optimized = json.loads((SOURCE / "audit/tests_optimized.json").read_text())
    assert normal["successful"] and optimized["successful"]
    assert normal["methods"] == optimized["methods"] == len(methods)
    assert normal["counts"] == optimized["counts"]
    assert set(normal["counts"]) == set(counter_methods)
    fresh_methods = {}
    for mode in (0, 1):
        receipt = json.loads((ROOT / f"verification/computations/PUB02-opt{mode}.json").read_text())
        assert receipt["success"] and receipt["method_count"] == len(methods)
        assert receipt["source_sha256"]["sources/PUB02/code/test_recovery.py"] == sha(test_file)
        names = {entry["method"].split(".")[-1] for entry in receipt["methods"]}
        assert all(entry["passed"] for entry in receipt["methods"])
        assert names == {method.name for method in methods}
        fresh_methods[str(mode)] = sorted(names)

    independent = {
        "row comparisons": 34 * 5 * 31,
        "integer determinant comparisons": 5 * sum(20 - index for index in range(15)),
        "strong divisibility comparisons": 4 * 81 * 81,
        "fibre systems": 23 * 3 * 9,
        "states enumerated for fibres": 9 * 3 * sum(q * q for q in range(2, 25)),
        "distance systems": 23 * 3 * 9,
        "nonzero differences in distance checks": 9 * 3 * sum(q * q - 1 for q in range(2, 25)),
        "sensor systems": 3 * sum(q * q for q in range(2, 13)),
        "candidate schedules for optimality": 5 * sum(math.comb(11, size) for size in range(1, 7)),
        "radical invariance comparisons": 178 * 3,
        "five-erasure decodings": 4 * math.comb(9, 5),
        "published complete-period weight comparisons": 3,
        "syndrome word checks": 2 * sum(q ** 4 for q in range(2, 8)),
    }
    for label, expected in independent.items():
        assert normal["counts"][label] == expected, (label, expected, normal["counts"][label])
    paper_text = (SOURCE / "source/paper.tex").read_text()
    supplement_text = (SOURCE / "source/supplement.tex").read_text()
    assert "26 named methods" in paper_text and "26 named methods" in supplement_text
    assert "621 systems per task" in supplement_text
    assert "132,273 state records and 131,652 difference records" in supplement_text
    assert "7,425 schedules" in supplement_text
    assert "9,350 syndrome word comparisons" in supplement_text
    return {
        "named_methods": len(methods),
        "archived_modes": ["normal", "optimized"],
        "fresh_source_bound_method_passes": {mode: len(names) for mode, names in fresh_methods.items()},
        "archived_counter_ledger": [
            {"label": label, "method": counter_methods[label], "count_per_mode": value,
             "independently_derived_from_loop_bounds": label in independent}
            for label, value in sorted(normal["counts"].items())
        ],
        "independent_domain_counts": independent,
        "printed_summary_totals_reconciled": True,
    }


def main() -> None:
    figures = audit_figures()
    table = audit_prime_table()
    counts = audit_test_counts()
    receipt = {
        "success": True,
        "finished_utc": datetime.now(timezone.utc).isoformat(),
        "scope": "PUB02 exact finite data and archived-count provenance; not an infinite-family proof or software refinement proof",
        "source_sha256": {
            str(path.relative_to(ROOT)): sha(path)
            for path in (
                ROOT / "tools/check_pub02_support.py",
                SOURCE / "source/paper.tex", SOURCE / "source/supplement.tex",
                SOURCE / "code/test_recovery.py", SOURCE / "code/generate_data.py",
                SOURCE / "code/make_figures.py", SOURCE / "data/sampling_ambiguity.csv",
                SOURCE / "data/corrupted_record.csv", SOURCE / "data/prime_period_comparisons.csv",
            )
        },
        "figures": figures,
        "prime_period_table": table,
        "test_counts": counts,
        "limitations": [
            "The direct enumerator is an independent finite implementation of the stated recurrence, not Lean certification of Table 2.",
            "Archived counter values were compared across modes and mapped to source methods; only labelled independent_domain_counts were recomputed from loop bounds here.",
            "Fresh source-bound receipts verify method pass status but do not themselves reproduce the archived instrumentation counters.",
            "Visual inspection of the figure assets and software-refinement proofs remain separate gates.",
        ],
    }
    OUT.write_text(json.dumps(receipt, indent=2, ensure_ascii=False) + "\n")
    print(f"PASS: {len(figures['strobe_series']) + len(figures['damaged_series'])} plotted rows; "
          f"3 exact prime tables; {counts['named_methods']} test methods; "
          f"{len(counts['archived_counter_ledger'])} counters")


if __name__ == "__main__":
    main()
