#!/usr/bin/env python3
"""Prepare impersonal manuscript sources from the original archive members."""

import hashlib
import json
import re
import zipfile
from pathlib import Path

from prepare_reading import HEADINGS, neutral_prose

ROOT = Path(__file__).resolve().parents[1]
REVIEW = Path("/home/joe/Work/Continuance_Seven_Paper_Review_Set_v0.1")


def digest(data):
    return hashlib.sha256(data).hexdigest()


def main():
    imported = json.loads((ROOT / "verification/source-import.json").read_text())["files"]
    previous = json.loads((ROOT / "project-records/working-source-changes.json").read_text())
    if previous.get("edition_history"):
        raise RuntimeError("Versioned working source edits exist; use their recorded checkpoint/edition update instead of replaying the archive bootstrap.")
    expected = {e["path"]: e["after_sha256"] for e in previous["changes"]}
    passages = []
    changes = []
    for item in imported:
        relative = item["working_file"]
        if not (relative.endswith("/source/paper.tex") or relative.endswith("/Reciprocal_Radiation_Consistency_v1_4_1.tex")):
            continue
        path = ROOT / relative
        if digest(path.read_bytes()) != expected.get(relative, item["sha256"]):
            raise RuntimeError(f"Source changed outside the recorded edits: {relative}")
        with zipfile.ZipFile(REVIEW / item["archive"]) as archive:
            original = archive.read(item["member"])
        if digest(original) != item["sha256"]:
            raise RuntimeError("Archive identity differs from the import receipt")
        text = original.decode()
        paper = item["paper"]
        if paper == "PUB02":
            old = r"$\ee\geq0$"
            if old not in text:
                raise RuntimeError("PUB02 error-budget clarification target missing")
            text = text.replace(old, r"$\ee\in\mathbb Z_{\geq0}$", 1)
        if paper == "PUB04":
            for label in ("prop:pure", "prop:pinning"):
                text = text.replace(r"\label{" + label + "}", r"\label[proposition]{" + label + "}", 1)
        text = neutral_prose(text)
        for old, new in HEADINGS.items():
            text = re.sub(r"(\\(?:subsection|section)\{)" + re.escape(old) + r"\}",
                          lambda m: m.group(1) + new + "}", text)
        pattern = r"(?ms)^\\(subsection|section\*)\{Availability and (?:assistance|declarations)\}\n.*?(?=^\\(?:subsection|section|clearpage|Needspace|printbibliography)\b|\Z)"
        def move_section(match):
            passages.append({"paper": paper, "passage": match.group(0)})
            return "\\" + match.group(1) + "{Reproducibility}\nSource editions, formal coverage and computational receipts are indexed in the accompanying proof package.\n\n"
        text = re.sub(pattern, move_section, text)
        for pattern in [r"(?m)^\{\\small\\color\{Slate\}\\textbf\{Assistance and review\.\}.*$",
                        r"(?m)^No empirical dataset is introduced\. Joseph Shields.*$",
                        r"The author's working name for this hypothesis-dependency protocol is \\emph\{Ductus\}; its role is discovery and bookkeeping, not evidence for the result\."]:
            def move_paragraph(match):
                passages.append({"paper": paper, "passage": match.group(0)})
                return "" if "Ductus" in match.group(0) else "Source editions, formal coverage and computational receipts are indexed in the accompanying proof package."
            text = re.sub(pattern, move_paragraph, text)
        path.write_text(text)
        changes.append({
            "path": relative, "before_sha256": item["sha256"],
            "after_sha256": digest(path.read_bytes()),
            "reason": "Impersonal prose, neutral headings and relocated declarations; PUB02 integer-count clarification and PUB04 label-kind repairs also retained.",
        })
    (ROOT / "project-records/source-declarations.json").write_text(json.dumps({
        "passages": passages,
        "role": "Preserved source declarations outside mathematical exposition; authorship and bibliography retained.",
    }, indent=2) + "\n")
    (ROOT / "project-records/working-source-changes.json").write_text(json.dumps({
        "changes": changes, "archived_manifests": "Historical records of the unmodified supplied source editions.",
    }, indent=2) + "\n")
    print(f"Prepared {len(changes)} working manuscript sources; preserved {len(passages)} declaration passages.")


if __name__ == "__main__":
    main()
