#!/usr/bin/env python3
"""Apply the recorded PUB05 numerical working-edition overlay to Markdown."""

import hashlib
import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
READING = Path("/home/joe/Work/Continuance_Papers_Obsidian")
PAPER = "Papers/PUB05 - Two-Spin State Reconstruction from One-Spin Readout.md"
SUPPLEMENT = "Supplements/PUB05 - Verification Supplement.md"
OVERLAY = ROOT / "project-records/PUB05-reading-numerics-overlay.json"


def prose(text):
    text = text.replace(r"\cite{smolin2012}", "[[#^ref-smolin2012|Smolin et al. (2012)]]")
    text = re.sub(r"\\norm\{([^{}]*)\}", lambda m: r"\lVert "+m[1]+r"\rVert", text)
    text = re.sub(r"\\tr\b", lambda _: r"\operatorname{tr}", text)
    text = re.sub(r"\\diag\b", lambda _: r"\operatorname{diag}", text)
    text = text.replace(r"\[", "\n$$").replace(r"\]", "$$\n")
    text = re.sub(r"\\subsection\{([^{}]+)\}", r"### \1\n", text)
    return text.strip()


def main():
    paper_text = (ROOT / "sources/PUB05/source/paper.tex").read_text()
    supplement_text = (ROOT / "sources/PUB05/source/supplement.tex").read_text()
    current = {p: (READING / p).read_text() for p in (PAPER, SUPPLEMENT)}
    replacements = {p: [] for p in current}
    for path in current:
        replacements[path] += [{"old": 'version: "0.1"', "new": 'version: "0.1c"'},
                               {"old": "date: 2026-10-11", "new": "date: 2026-10-14"}]
    old_intro = next(line for line in current[PAPER].splitlines() if line.startswith("Imagine a pair"))
    new_intro = next(line for line in paper_text.splitlines() if line.startswith("The model comprises"))
    replacements[PAPER].append({"old": old_intro, "new": new_intro})
    old_projection = next(p for p in current[PAPER].split("\n\n") if p.startswith("The projection is implemented"))
    projection = "In exact arithmetic,"+paper_text.split("In exact arithmetic,", 1)[1].split("For $N_i$", 1)[0]
    replacements[PAPER].append({"old": old_projection, "new": prose(projection)+
        "\n\n[[PUB05 - Spectral simplex projection proof|Exact projection proof]] · "
        "[[PUB05 - Hermitian input tolerance proof|Numerical admission and tolerance proof]]."})
    confidence = next(line for line in paper_text.splitlines() if line.startswith("This confidence statement concerns"))
    allocation = "#### Proposition 7.3 — Minimax allocation for the fixed linear inverse"
    replacements[PAPER].append({"old": allocation, "new": confidence+"\n\n"+allocation})
    old_sup_intro = next(line for line in current[SUPPLEMENT].splitlines() if line.startswith("This companion records"))
    new_sup_intro = next(line for line in supplement_text.splitlines() if line.startswith(r"\noindent This companion records"))
    replacements[SUPPLEMENT].append({"old": old_sup_intro, "new": new_sup_intro.removeprefix(r"\noindent ")})
    numerical = r"\subsection{Exact projection and numerical admission}"+supplement_text.split(
        r"\subsection{Exact projection and numerical admission}", 1)[1].split(r"\subsection{A direct bounded-outcome proof}", 1)[0]
    heading = "### A direct bounded-outcome proof"
    replacements[SUPPLEMENT].append({"old": heading, "new": prose(numerical)+
        "\n\n[[PUB05 - Numerical projection certificates proof|Posterior proof and trace defect]] · "
        "[[PUB05 - Runtime projection certificate proof|Runtime records]] · "
        "[[PUB05 - Hermitian input tolerance proof|Tolerance and rejection policy]].\n\n"+heading})
    replacements[SUPPLEMENT] += [
        {"old": "We have not reconstructed or relied on unseen figure details.", "new": "Unseen figure details have not been reconstructed or used."},
        {"old": "## Actual execution record", "new": "## Archived source-edition execution record"},
        {"old": "The dedicated suite has 32 named methods, run in normal and optimized Python. Both runs passed without errors or failures.",
         "new": "The source-edition suite has 32 named methods, run in normal and optimized Python. Both archived runs passed without errors or failures."}]
    overlay = {"edition": "PUB05 working review 0.1c", "files": replacements,
               "scope": "Numerical scope alignment and neutral prose; numbered statement bodies and originals retained."}
    OVERLAY.write_text(json.dumps(overlay, indent=2)+"\n")
    receipt_path = ROOT / "verification/reading-edit-receipt.json"
    receipt = json.loads(receipt_path.read_text())
    for path, changes in replacements.items():
        text = current[path]
        for change in changes:
            if text.count(change["old"]) != 1:
                raise RuntimeError(f"Missing/ambiguous reading overlay target: {path}: {change['old'][:60]}")
            text = text.replace(change["old"], change["new"], 1)
        target = READING / path
        entry = next(x for x in receipt["files"] if x["path"] == path)
        old_sha = hashlib.sha256(target.read_bytes()).hexdigest()
        if entry["after_sha256"] != old_sha:
            raise RuntimeError(f"Reading file changed outside its receipt: {path}")
        target.write_text(text)
        entry["after_sha256"] = hashlib.sha256(target.read_bytes()).hexdigest()
        receipt.setdefault("edition_history", []).append({"path": path, "before_working_sha256": old_sha,
            "after_working_sha256": entry["after_sha256"], "reason": "PUB05 0.1c numerical contract; checkpoint preserved."})
    receipt_path.write_text(json.dumps(receipt, indent=2)+"\n")
    print("Aligned PUB05 paper/supplement Markdown and recorded reproducible overlay/reading hashes.")


if __name__ == "__main__":
    main()
