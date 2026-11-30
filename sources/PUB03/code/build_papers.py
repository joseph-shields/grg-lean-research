#!/usr/bin/env python3
"""Build the reviewed paper and supplement in a disposable LaTeX workspace.

This does not run scientific tests, edit ancestor inputs, or publish anything.
It replaces generated PDFs and parent-identity metadata in this local package.
"""
from __future__ import annotations
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import tempfile
from datetime import datetime, timezone

ROOT = Path(__file__).resolve().parents[1]


def sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def build() -> None:
    for tool in ("xelatex", "biber"):
        if not shutil.which(tool):
            raise SystemExit(f"Required build tool is unavailable: {tool}")
    (ROOT / "audit").mkdir(exist_ok=True)
    records = []
    with tempfile.TemporaryDirectory(prefix="tidal-reconstruction-build-") as tmp:
        for stem, target in [("paper", "Tidal_Reconstruction_v0.1.pdf"),
                             ("supplement", "Verification_Supplement_v0.1.pdf")]:
            work = Path(tmp) / stem
            work.mkdir()
            latex = ["xelatex", "-interaction=nonstopmode", "-halt-on-error",
                     f"-output-directory={work}", f"source/{stem}.tex"]
            jobs = [latex, ["biber", f"--input-directory={work}",
                            f"--output-directory={work}", stem], latex, latex]
            for number, command in enumerate(jobs, 1):
                started = datetime.now(timezone.utc).isoformat()
                result = subprocess.run(command, cwd=ROOT, text=True,
                                        capture_output=True, timeout=90)
                log_path = ROOT / f"audit/build_{stem}_{number}.txt"
                log_path.write_text(result.stdout + result.stderr)
                records.append({"document": stem, "step": number,
                                "command": command, "started_utc": started,
                                "finished_utc": datetime.now(timezone.utc).isoformat(),
                                "exit_code": result.returncode,
                                "log_sha256": sha(log_path)})
                if result.returncode:
                    (ROOT / "audit/build_execution.json").write_text(
                        json.dumps({"successful": False, "jobs": records}, indent=2)+"\n")
                    raise SystemExit(f"Build failed: inspect {log_path}")
            final_log = (work / f"{stem}.log").read_text()
            forbidden = ["Overfull \\hbox", "Overfull \\vbox", "Missing character:",
                         "There were undefined references", "undefined citations"]
            found = [term for term in forbidden if term in final_log]
            if found:
                raise SystemExit(f"Final {stem} build requires review: {found}")
            shutil.copy2(work / f"{stem}.pdf", ROOT / target)
            shutil.copy2(work / f"{stem}.aux", ROOT / f"audit/{stem}_labels.aux")
            shutil.copy2(work / f"{stem}.log", ROOT / f"audit/{stem}_final.log")
            shutil.copy2(work / f"{stem}.bbl", ROOT / f"source/{stem}.bbl")
            if stem == "paper":
                info = {"manuscript_id": "PUB03", "version": "0.1",
                        "manuscript_date": "2026-10-11",
                        "title": "Tidal Reconstruction from Distance Histories and a Conserved Relative-Motion Record",
                        "pdf_sha256": sha(ROOT / target),
                        "source_sha256": sha(ROOT / "source/paper.tex"),
                        "bib_sha256": sha(ROOT / "source/references.bib"),
                        "status": "author_review_draft", "published": False,
                        "submitted": False, "doi": None}
                (ROOT / "audit/parent_manuscript.json").write_text(json.dumps(info, indent=2)+"\n")
                (ROOT / "source/parent_identity.tex").write_text(
                    "\\newcommand{\\ParentHash}{"+info["pdf_sha256"]+"}\n")
    (ROOT / "audit/build_execution.json").write_text(
        json.dumps({"successful": True, "jobs": records}, indent=2)+"\n")
    print("Paper and supplement compiled; scientific tests and human review remain separate.")

if __name__ == "__main__":
    build()
