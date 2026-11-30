#!/usr/bin/env python3
"""Rehash a working PDF edition without rebuilding or changing its evidence."""

import hashlib
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
GROUPS = ("inputs_sha256", "outputs_sha256", "receipts_and_patches_sha256",
          "preserved_originals_sha256")


def main() -> None:
    if len(sys.argv) != 2:
        raise SystemExit("usage: python3 tools/check_pdf_manifest.py MANIFEST.json")
    manifest_path = Path(sys.argv[1]).resolve(strict=True)
    if not manifest_path.is_relative_to(ROOT):
        raise SystemExit("manifest must be inside the proof tree")
    manifest = json.loads(manifest_path.read_text())
    count = 0
    for group in GROUPS:
        for relative, expected in manifest[group].items():
            path = (ROOT / relative).resolve(strict=True)
            if not path.is_relative_to(ROOT):
                raise SystemExit(f"path escapes proof tree: {relative}")
            actual = hashlib.sha256(path.read_bytes()).hexdigest()
            if actual != expected:
                raise SystemExit(f"hash mismatch: {relative}")
            count += 1
    for kind in ("parent", "supplement"):
        relative = manifest[f"{kind}_pdf"]
        expected = manifest[f"{kind}_pdf_sha256"]
        if manifest["outputs_sha256"].get(relative) != expected:
            raise SystemExit(f"{kind} identity disagrees with outputs")
    print(f"PASS: {count} working-edition file hashes and parent/supplement identities")


if __name__ == "__main__":
    main()
