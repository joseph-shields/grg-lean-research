#!/usr/bin/env python3
"""Bind PUB01's modulo-89 printed vectors and carry CSV to exact arithmetic."""

import csv
import hashlib
import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "sources/PUB01/source/paper.tex"
DATA = ROOT / "sources/PUB01/data/carry_89.csv"
RECEIPT = ROOT / "verification/computations/PUB01-carry-89-exact.json"


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def source_vector(text, label):
    match = re.search(rf"{label}:&([^\n]+)", text)
    if match is None:
        raise RuntimeError(f"Missing source vector {label}")
    return [int(cell) for cell in re.findall(r"(?<![A-Za-z])\d+", match.group(1))]


def source_carry_rows(text):
    table = text.split(r"\caption{Two exact carry corrections in the printed series.}", 1)[1]
    table = table.split(r"\end{tabular}", 1)[0]
    parsed = {}
    for line in table.splitlines():
        line = line.strip()
        if not re.match(r"^[45]\s*&", line):
            continue
        cells = [cell.strip().replace("$", "").replace("\\", "")
                 for cell in line.split("&")]
        n = int(cells[0])
        digits = tuple(int(x) for x in re.findall(r"-?\d+", cells[1]))
        parsed[n] = {"digits": digits, "C0": int(cells[2]),
                     "C1": int(cells[3]), "both_sides": int(re.search(r"-?\d+", cells[4]).group())}
    if set(parsed) != {4, 5}:
        raise RuntimeError("Printed carry table rows changed")
    return parsed


def main():
    source = SOURCE.read_text()
    states = [1]
    digits = []
    for _ in range(15):
        product = 10 * states[-1]
        digits.append(product // 89)
        states.append(product % 89)
    if source_vector(source, "r_n") != states[:10]:
        raise RuntimeError("Printed remainder vector differs from recurrence")
    if source_vector(source, "d_n") != digits[:10]:
        raise RuntimeError("Printed digit vector differs from recurrence")
    if 10**2 - 10 - 1 != 89:
        raise RuntimeError("Printed polynomial residual differs")

    with DATA.open(newline="") as stream:
        raw = list(csv.DictReader(stream))
    expected_columns = ["n", "r0", "r1", "r2", "d0", "d1", "d2",
                        "C0", "C1", "digit_residual"]
    if not raw or list(raw[0]) != expected_columns or len(raw) != 12:
        raise RuntimeError("Carry CSV shape changed")
    printed_table = source_carry_rows(source)
    rows = []
    for expected_n, row in enumerate(raw):
        values = {key: int(value) for key, value in row.items()}
        if values["n"] != expected_n:
            raise RuntimeError("Carry CSV positions changed")
        n = expected_n
        current_carry_num = states[n] + states[n + 1] - states[n + 2]
        next_carry_num = states[n + 1] + states[n + 2] - states[n + 3]
        if current_carry_num % 89 or next_carry_num % 89:
            raise RuntimeError(f"Nonintegral carry at position {n}")
        expected = {"n": n, "r0": states[n], "r1": states[n + 1],
                    "r2": states[n + 2], "d0": digits[n], "d1": digits[n + 1],
                    "d2": digits[n + 2], "C0": current_carry_num // 89,
                    "C1": next_carry_num // 89,
                    "digit_residual": digits[n + 2] - digits[n + 1] - digits[n]}
        if values != expected or expected["digit_residual"] != expected["C1"] - 10 * expected["C0"]:
            raise RuntimeError(f"Carry CSV differs from actual recurrence at position {n}")
        if n in printed_table:
            table = printed_table[n]
            if table != {"digits": (expected["d0"], expected["d1"], expected["d2"]),
                         "C0": expected["C0"], "C1": expected["C1"],
                         "both_sides": expected["digit_residual"]}:
                raise RuntimeError(f"Printed table differs at position {n}")
        rows.append(expected)

    receipt = {"success": True,
               "method": "Python standard-library exact integer recurrence and source table parsing",
               "source_tex_sha256": sha(SOURCE), "source_csv_sha256": sha(DATA),
               "base": 10, "modulus": 89, "start_state": 1,
               "printed_states": states[:10], "printed_digits": digits[:10],
               "printed_table_positions": sorted(printed_table), "rows": rows,
               "scope": "Exact check of all twelve supplied CSV rows and two printed source table rows; general carry law is Lean proof."}
    RECEIPT.write_text(json.dumps(receipt, indent=2) + "\n")
    print("PASS: ten printed states, ten digits, two table rows and twelve CSV rows.")


if __name__ == "__main__":
    main()
