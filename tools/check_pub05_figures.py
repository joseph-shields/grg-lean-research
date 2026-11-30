#!/usr/bin/env python3
"""Rehash PUB05's four calculated figures against their source registry."""

import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PACKAGE = ROOT / "sources/PUB05"
REGISTRY = PACKAGE / "registry/figures.json"
RECEIPT = ROOT / "verification/PUB05-figure-provenance-2026-10-20.json"


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    figures = json.loads(REGISTRY.read_text())
    claims = json.loads((ROOT / "claim-registry.json").read_text())
    claim_ids = {item["id"] for item in claims["results"]}
    if len(figures) != 4 or len({row["id"] for row in figures}) != 4:
        raise RuntimeError("PUB05 figure registry must contain four distinct figures")
    checks = []
    for row in figures:
        for claim in row["claims"]:
            if claim not in claim_ids:
                raise RuntimeError(f"Unknown figure claim: {row['id']} -> {claim}")
        caption = PACKAGE / row["caption_source"]
        if f"figures/{row['stem']}.pdf" not in caption.read_text():
            raise RuntimeError(f"Caption source lacks figure inclusion: {row['id']}")
        items = [(row["data_file"], row["data_sha256"]),
                 (row["generator"], row["generator_sha256"])]
        items.extend((output["path"], output["sha256"])
                     for output in row["outputs"].values())
        if len(items) != 5 or set(row["outputs"]) != {"pdf", "svg", "png"}:
            raise RuntimeError(f"Figure file list is incomplete: {row['id']}")
        for relative, expected in items:
            path = PACKAGE / relative
            actual = digest(path)
            if actual != expected:
                raise RuntimeError(f"PUB05 figure hash mismatch: {row['id']} {relative}")
            checks.append((row["id"], relative))
    report = {
        "status": "PASS",
        "scope": "Four calculated-model figures; 20 registered data/generator/PDF/SVG/PNG hash checks and caption inclusion. No regeneration, measured data or new mathematical proof claimed.",
        "figure_ids": [row["id"] for row in figures],
        "registry_path": str(REGISTRY.relative_to(ROOT)),
        "registry_sha256": digest(REGISTRY),
        "checked_file_hashes": len(checks),
        "unique_files": len({relative for _, relative in checks}),
    }
    RECEIPT.write_text(json.dumps(report, indent=2) + "\n")
    print(f"PASS: PUB05 figure provenance; {len(checks)} hashes, {report['unique_files']} unique files")


if __name__ == "__main__":
    main()
