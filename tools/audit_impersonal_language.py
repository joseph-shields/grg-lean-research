#!/usr/bin/env python3
"""Audit personal prose in live papers, supplements and proof-package notes.

This is a lexical gate, not a substitute for an editorial reading. Mathematical
formulae and fenced code are masked before prose is scanned.
"""

from __future__ import annotations

import hashlib
import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
READING = Path("/home/joe/Work/Continuance_Papers_Obsidian")
RECEIPT = ROOT / "verification/impersonal-language-audit.json"
DOC_QUOTES = {
    "PUB02 - Supporting claims and evidence.md": '("Our complete-period modulo-11 generator")',
    "Seven-paper language audit.md": "“Joseph's”",
}
PERSONAL = re.compile(r"\b(?:we|our|us|you|your|my)\b|\bJoseph['’]s\b", re.I)
FENCE = re.compile(r"^\s*```.*?^\s*```\s*$", re.M | re.S)
TEX_MATH_ENV = re.compile(
    r"\\begin\{(?:equation\*?|align\*?|gather\*?|multline\*?|displaymath)\}"
    r".*?\\end\{(?:equation\*?|align\*?|gather\*?|multline\*?|displaymath)\}",
    re.S,
)
MATH = re.compile(r"(?<!\\)\$\$.*?(?<!\\)\$\$|(?<!\\)\$.*?(?<!\\)\$|"
                  r"\\\[.*?\\\]|\\\(.*?\\\)", re.S)
CODE = re.compile(r"(?<!`)`[^`\n]*`(?!`)")


def mask(match: re.Match[str]) -> str:
    return re.sub(r"[^\n]", " ", match.group())


def prose(text: str) -> str:
    for pattern in (FENCE, TEX_MATH_ENV, MATH, CODE):
        text = pattern.sub(mask, text)
    return text


def sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run_audit() -> dict:
    papers = sorted((READING / "Papers").glob("*.md"))
    supplements = sorted((READING / "Supplements").glob("*.md"))
    tex = sorted((ROOT / "sources").glob("PUB*/source/paper.tex"))
    tex += sorted((ROOT / "sources").glob("PUB*/source/supplement.tex"))
    tex += [ROOT / "sources/PUB07/Reciprocal_Radiation_Consistency_v1_4_1.tex"]
    if (len(papers), len(supplements), len(tex)) != (7, 8, 13):
        raise RuntimeError("Seven-paper language-audit file coverage changed")
    files = []
    hits = []
    for path in papers + supplements + tex:
        base = READING if path.is_relative_to(READING) else ROOT
        relative = str(path.relative_to(base))
        kind = "reading" if base == READING else "source"
        raw = path.read_text()
        body = prose(raw)
        files.append({"kind": kind, "path": relative, "sha256": sha(path)})
        for found in PERSONAL.finditer(body):
            line = body.count("\n", 0, found.start()) + 1
            hits.append({"kind": kind, "path": relative, "line": line,
                         "phrase": found.group()})
    proof_files = []
    proof_hits = []
    quoted_exceptions = []
    for path in sorted((ROOT / "docs").glob("*.md")):
        raw = path.read_text()
        quote = DOC_QUOTES.get(path.name)
        if quote is not None:
            if raw.count(quote) != 1:
                raise RuntimeError(f"Expected historical quotation changed: {path.name}")
            quoted_exceptions.append({"path": str(path.relative_to(ROOT)),
                                      "quotation": quote})
            raw = raw.replace(quote, " " * len(quote))
        body = prose(raw)
        proof_files.append({"path": str(path.relative_to(ROOT)), "sha256": sha(path)})
        for found in PERSONAL.finditer(body):
            proof_hits.append({"path": str(path.relative_to(ROOT)),
                               "line": body.count("\n", 0, found.start()) + 1,
                               "phrase": found.group()})
    receipt = {
        "scope": "Lexical first/second-person and named possessive prose in 28 live reader/TeX papers and supplements plus every top-level Markdown proof-package note. Formulae and fenced code are masked; two exact historical/pattern quotations are reported separately. A human editorial review remains separate.",
        "reading_papers": len(papers),
        "reading_supplements": len(supplements),
        "working_tex": len(tex),
        "files": files,
        "personal_prose_hits": hits,
        "proof_package_files": proof_files,
        "proof_package_personal_prose_hits": proof_hits,
        "proof_package_quoted_exceptions": quoted_exceptions,
        "passed": not hits and not proof_hits,
    }
    RECEIPT.write_text(json.dumps(receipt, indent=2, ensure_ascii=False) + "\n")
    if hits or proof_hits:
        raise RuntimeError(f"Personal prose found: {hits + proof_hits}")
    return receipt


if __name__ == "__main__":
    result = run_audit()
    print(f"PASS: impersonal prose lexical audit, {len(result['files'])} live files, "
          f"{len(result['proof_package_files'])} proof notes, zero unquoted hits.")
