#!/usr/bin/env python3
"""Cross-check PUB01's printed dual-reading examples with exact integers."""

import hashlib
import json
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "sources/PUB01/source/paper.tex"
RECEIPT = ROOT / "verification/computations/PUB01-dual-examples-exact.json"


def readings(pair, beta, gamma, modulus):
    a, f = pair
    return ((a + beta * f) % modulus, (a + gamma * f) % modulus)


def check_89():
    coefficient, beta, modulus, gamma, inverse = 1, 10, 89, 80, 14
    assert (beta * beta - coefficient * beta - 1) % modulus == 0
    assert gamma == (coefficient - beta) % modulus
    assert (inverse * (gamma - beta)) % modulus == 1
    pairs = [(a, f) for a in range(modulus) for f in range(modulus)]
    outputs = [readings(pair, beta, gamma, modulus) for pair in pairs]
    assert len(pairs) == 7921 and len(set(outputs)) == 7921
    for pair, (r, s) in zip(pairs, outputs):
        f = (inverse * (s - r)) % modulus
        a = (r - beta * f) % modulus
        assert (a, f) == pair
    return {"modulus": modulus, "root": beta, "complement": gamma,
            "gap_inverse": inverse, "pair_count": len(pairs),
            "distinct_joint_outputs": len(set(outputs)),
            "inverse_checks": len(pairs)}


def check_5():
    coefficient, beta, modulus = 1, 3, 5
    gamma = (coefficient - beta) % modulus
    assert (beta * beta - coefficient * beta - 1) % modulus == 0
    assert gamma == beta
    pairs = [(a, f) for a in range(modulus) for f in range(modulus)]
    outputs = Counter(readings(pair, beta, gamma, modulus) for pair in pairs)
    assert len(pairs) == 25 and len(outputs) == 5
    assert set(outputs.values()) == {5} and all(r == s for r, s in outputs)
    retained = set()
    for a, f in pairs:
        r = (a + beta * f) % modulus
        retained.add((r, f))
        next_a, next_f = f, (a + coefficient * f) % modulus
        next_r = (next_a + beta * next_f) % modulus
        assert next_r == (beta * r) % modulus
        assert next_f == (r + gamma * f) % modulus
        assert ((r - beta * f) % modulus, f) == (a, f)
    assert len(retained) == 25
    return {"modulus": modulus, "root": beta, "complement": gamma,
            "pair_count": len(pairs), "distinct_joint_outputs": len(outputs),
            "preimages_per_output": 5, "distinct_retained_pairs": len(retained),
            "triangular_rule_checks": len(pairs)}


def main():
    source = SOURCE.read_text()
    line = source.splitlines()[552]
    required = (r"$(\kappa,\beta,q)=(1,10,89)$", r"$\gamma=80$",
                r"$\Delta^{-1}=14$", r"$89^2=7,921$", r"$\beta=3$",
                r"$\gamma=3$", "five joint outputs", r"$r'=3r$",
                r"$f'=r+3f$", "all 25 pairs")
    if any(item not in line for item in required):
        raise RuntimeError("Printed PUB01 dual example sentence changed")
    cases = [check_89(), check_5()]
    RECEIPT.write_text(json.dumps({
        "success": True,
        "source_tex_sha256": hashlib.sha256(SOURCE.read_bytes()).hexdigest(),
        "source_line": 553,
        "method": "Python standard-library exact enumeration of all 7921 + 25 pairs",
        "cases": cases,
        "scope": "Both printed finite examples; general recovery theorems are proved separately in Lean."
    }, indent=2) + "\n")
    print("PASS: modulo-89 and modulo-5 printed dual examples; 7946 pairs checked")


if __name__ == "__main__":
    main()
