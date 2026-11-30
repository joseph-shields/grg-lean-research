#!/usr/bin/env python3
"""Bind PUB01's printed binary de Bruijn examples to exact orbit arithmetic."""

import hashlib
import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "sources/PUB01/source/paper.tex"
RECEIPT = ROOT / "verification/computations/PUB01-debruijn-examples-exact.json"


def main():
    source = SOURCE.read_text()
    figure = source.split(r"\subsection{A complete local language in one rational cycle}", 1)[1]
    figure = figure.split(r"\subsection{What continuing prefixes determine}", 1)[0]
    match3 = re.search(r"\{00010111\}.*?\$23/255\$", figure, re.S)
    match4 = re.search(r"\$2479/65535\$ prints \$([01]{16})\$", figure)
    if not match3 or not match4:
        raise RuntimeError("Printed binary words or fractions changed")
    printed_windows3 = re.findall(r"\d+(?:\.\d+)?/([01]{3})", figure)
    if len(printed_windows3) != 8:
        raise RuntimeError("Printed three-bit figure windows changed")
    cases = []
    for order, bits, numerator, denominator in (
        (3, "00010111", 23, 255),
        (4, match4.group(1), 2479, 65535),
    ):
        length = 2**order
        if len(bits) != length or int(bits, 2) != numerator or denominator != 2**length - 1:
            raise RuntimeError(f"Order-{order} source word or rational value changed")
        states, digits = [], []
        state = numerator
        for _ in range(length):
            if state in states:
                raise RuntimeError(f"Order-{order} state cycle repeats early")
            states.append(state)
            digit, state = divmod(2 * state, denominator)
            digits.append(digit)
        if state != numerator or "".join(map(str, digits)) != bits:
            raise RuntimeError(f"Order-{order} source is not the actual remainder stream")
        windows = ["".join(bits[(position + offset) % length] for offset in range(order))
                   for position in range(length)]
        if {int(window, 2) for window in windows} != set(range(2**order)):
            raise RuntimeError(f"Order-{order} cyclic windows incomplete")
        if order == 3 and windows != printed_windows3:
            raise RuntimeError("Three-bit figure window labels differ from actual cycle")
        cases.append({"order": order, "word": bits, "numerator": numerator,
                      "denominator": denominator, "states": states,
                      "windows": windows, "count": length})
    receipt = {"success": True,
               "source_tex_sha256": hashlib.sha256(SOURCE.read_bytes()).hexdigest(),
               "method": "Python standard-library exact integer recurrence and source-word parsing",
               "cases": cases,
               "scope": "Two printed binary examples and every displayed order-three window; general Euler existence is not checked here."}
    RECEIPT.write_text(json.dumps(receipt, indent=2) + "\n")
    print("PASS: both printed rational streams and all 8+16 cyclic windows")


if __name__ == "__main__":
    main()
