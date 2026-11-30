#!/usr/bin/env python3
"""Prepare legible working reading copies from preserved originals.

Only presentation, navigation and recorded editorial clarifications change.
Mathematical proofs remain those of the supplied source editions.
"""

import hashlib
import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
ORIGINAL = ROOT / "originals/markdown"
READING = Path("/home/joe/Work/Continuance_Papers_Obsidian")

HEADINGS = {
    "The question posed by a damaged record": "Model and recovery problem",
    "What an expanding shape can hide": "Distance histories and motion ambiguity",
    "A relation that neither source has separately": "Source preparations and field response",
    "One fixed field response": "Field-response model",
    "An interaction can read a relation that either spin hides": "Exchange dynamics and retained correlations",
    "What every free readout determines": "Free-readout equivalence",
    "Which rotation angle protects the weakest hidden direction?": "Rotation-angle sensitivity",
    "An exact inverse does not test its own controls": "Linear consistency and calibration",
    "What a turning orbit reveals": "Secular quadrupole readouts",
    "Which directions are hidden from plane turns?": "Plane-turn null space",
    "What happens when entire orbit records are lost?": "Orbit-record erasures",
    "What the matching prescription selects": "Reciprocal matching constraint",
    "What changes, and what does not": "Alternative normalization",
    "Why adding a dust era is a new problem": "Dust extension",
}


def sha(data):
    return hashlib.sha256(data).hexdigest()


PERSONAL = {
    "We first quantify instantaneous recovery, then examine whole future histories.": "Instantaneous recovery is quantified before whole future histories are examined.",
    "We do not claim the first use of Fibonacci recurrences for coding.": "No priority claim is made for the use of Fibonacci recurrences in coding.",
    "We do not claim that": "No claim is made that",
    "Nor do we assert that": "There is no assertion that",
    "we keep": "the convention is",
    "We study": "The analysis concerns",
    "We derive": "The derivation establishes",
    "we derive": "the derivation establishes",
    "We give": "The analysis gives",
    "we give": "the analysis gives",
    "We then compute": "The analysis then computes",
    "We also characterize": "The classification also covers",
    "We distinguish": "The analysis distinguishes",
    "We seek": "The analysis seeks",
    "We construct": "The construction gives",
    "We answer": "The result answers",
    "We use": "The construction uses",
    "we determine": "the analysis determines",
    "We ask": "The question is",
    "We prove": "The proof establishes",
    "we classify": "the analysis classifies",
    "We calculate": "The analysis calculates",
    "We combine": "The argument combines",
    "We test": "The test concerns",
    "Our contribution": "The contribution",
    "Our plane-turn map": "The plane-turn map",
    "Our $": "The $",
    "our construction": "the construction",
    "our direct": "the direct",
    "our statement": "the statement",
    "our universe": "the universe",
    "Our derivative readout": "The derivative readout",
}


def neutral_prose(text):
    for old, new in PERSONAL.items():
        text = text.replace(old, new)
    for old, new in {
        "identities, classify cycle and mirror conditions, and characterize recovery": "identities, classifies cycle and mirror conditions, and characterizes recovery",
        "contrast and construct its extremizers": "contrast and constructs its extremizers",
        "readouts, then classify their ability": "readouts, then classifies their ability",
        "directly, identify its normalization assumptions, and give explicit solutions": "directly, identifies its normalization assumptions, and gives explicit solutions",
        "requirement and exhibit the resulting incompatibility": "requirement and exhibits the resulting incompatibility",
    }.items():
        text = text.replace(old, new)
    return text


def source_tables(paper, filename="supplement.tex"):
    sources = list((ROOT / "sources" / paper).rglob(filename))
    if len(sources) != 1:
        return []
    text = sources[0].read_text()
    tables = []
    for match in re.finditer(r"\\begin\{(tabular|tabularx|longtable)\}(.*?)\\end\{\1\}", text, re.S):
        body = match.group(2).split(r"\toprule", 1)[1].split(r"\bottomrule", 1)[0]
        body = re.sub(r"\\(?:midrule|endhead)\b", "", body)
        rows = []
        for row in re.split(r"\\\\(?:\[[^\]]*\])?", body):
            if not row.strip():
                continue
            cells = []
            for cell in re.split(r"(?<!\\)&", row):
                cell = " ".join(cell.split())
                span = re.fullmatch(r"\\multicolumn\{(\d+)\}\{[^{}]*\}\{(.*)\}", cell)
                if span:
                    cell = span.group(2)
                cell = cell.replace(r"B\'ezout", "Bézout").replace(r"\S", "§")
                cell = re.sub(r"\\(?:emph|textit)\{([^{}]*)\}", r"*\1*", cell)
                cell = re.sub(r"\\textbf\{([^{}]*)\}", r"**\1**", cell)
                cell = re.sub(r"\\(?:path|texttt)\{([^{}]*)\}", r"`\1`", cell)
                cell = cell.replace(r"\MM", r"\mathcal{M}")
                cell = cell.replace(r"\,", " ")
                cell = re.sub(r"\\cite(?:\[[^]]*\])?\{([^}]+)\}",
                              lambda m: "; ".join("[[#^ref-" + key + "|" + key + "]]"
                                                   for key in m.group(1).split(",")), cell)
                cell = re.sub(r"^\{(\[\d+\])\}$", r"\1", cell)
                cells.append(cell.replace("|", r"\|"))
                if span:
                    cells.extend([""] * (int(span.group(1)) - 1))
            rows.append(cells)
        if not rows or any(len(row) != len(rows[0]) for row in rows):
            raise ValueError(f"Nonrectangular source table in {paper}")
        output = ["| " + " | ".join(rows[0]) + " |",
                  "| " + " | ".join(["---"] * len(rows[0])) + " |"]
        output += ["| " + " | ".join(row) + " |" for row in rows[1:]]
        tables.append("\n".join(output))
    return tables


def restore_tables(text, tables):
    pattern = (r"(?ms)^::: tabularx\n.*?^:::\s*$|"
               r"(?m:^  [^\n]+\n  -[^\n]*\n(?:  [^\n]+\n)+)|"
               r"(?m:^\|[^\n]+\n\|[ :|-]+\|[ \t]*\n(?:\|[^\n]*\n)+)")
    matches = list(re.finditer(pattern, text))
    if len(matches) != len(tables):
        raise ValueError(f"Table count mismatch: {len(matches)} converted, {len(tables)} source")
    iterator = iter(tables)
    return re.sub(pattern, lambda _: next(iterator) + "\n", text)


def fix_heading_links(text):
    headings = re.findall(r"(?m)^#{1,6}\s+(.+)$", text)
    aliases = {}
    for heading in headings:
        plain = re.sub(r"\s+\{#.*\}$", "", heading)
        plain = re.sub(r"\s+(?:---|—)\s+", " ", plain)
        slug = re.sub(r"[^\w. -]", "", plain.lower()).replace(" ", "-")
        slug = re.sub(r"-+", "-", slug)
        aliases[slug] = heading
    def replace(match):
        target = match.group(1)
        if target.startswith("^"):
            return match.group(0)
        if target not in aliases:
            raise ValueError(f"Unmatched heading target: {target}")
        return "[[#" + aliases[target]
    return re.sub(r"\[\[#([^]|]+)", replace, text)


def main():
    previous_path = ROOT / "verification/reading-edit-receipt.json"
    previous = json.loads(previous_path.read_text()) if previous_path.exists() else {"files": []}
    if previous.get("edition_history"):
        raise RuntimeError("Versioned working reading edits exist; preserve them and use the recorded edition overlay instead of replaying the archive bootstrap.")
    expected = {x["path"]: x["after_sha256"] for x in previous["files"]}
    declarations = ["# Source declarations and editorial records", "",
                    "The following passages are preserved from the supplied editions.",
                    "They record authorship, assistance and the original review/release stage.", ""]
    changes = []
    for original in sorted(ORIGINAL.rglob("*.md")):
        relative = original.relative_to(ORIGINAL)
        destination = READING / relative
        before = original.read_text()
        current = destination.read_bytes()
        if sha(current) != expected.get(str(relative), sha(original.read_bytes())):
            raise RuntimeError(f"Reading copy changed outside this script: {relative}")
        text = before
        if relative.parts[0] == "Papers":
            paper = original.name[:5]
            text = re.sub(r"(?m)^\*\*(Theorem|Proposition|Lemma|Corollary) (\d+)\*\* \(([^)]+)\)\. ",
                          r"#### \1 \2 — \3\n\n", text)
            text = re.sub(r"(?m)^(#### .+?) --- ", r"\1 — ", text)
            text = fix_heading_links(text)
            for old, new in HEADINGS.items():
                text = re.sub(r"(?m)^(#{1,6} )" + re.escape(old) + r"$", r"\g<1>" + new, text)
            pattern = r"(?ms)^(#{2,3}) Availability and (?:assistance|declarations)\n(.*?)(?=^#{1,3} |\Z)"
            def move_section(match):
                declarations.extend(["## " + paper, "", match.group(0).strip(), ""])
                return match.group(1) + " Reproducibility\n\nThe source edition, proof coverage and computational evidence are indexed in [[" + paper + " - Proof Package]].\n\n"
            text = re.sub(pattern, move_section, text)
            for pattern in [r"(?m)^\*\*Assistance and review\.\*\*.*$",
                            r"(?m)^No empirical dataset is introduced\. Joseph Shields.*$"]:
                def move_paragraph(match):
                    declarations.extend(["## " + paper, "", match.group(0), ""])
                    return "Source and proof coverage: [[" + paper + " - Proof Package]]."
                text = re.sub(pattern, move_paragraph, text)
            text = text.replace("status: author-review\n", "status: author-review\nreading_edition: proof-package-working-copy\n")
            if paper == "PUB02":
                old = r"$\varepsilon\geq0$ be the maximum number of substitutions"
                new = r"$\varepsilon\in\mathbb Z_{\geq0}$ be the maximum number of substitutions"
                if old not in text:
                    raise ValueError("PUB02 integer-count clarification target missing")
                text = text.replace(old, new, 1)
            if paper == "PUB03":
                # The supplied converter fused a macro expansion with the
                # preceding command. Restore the original lambda/ell times I_d.
                text = text.replace(r"\lambdaI_d", r"\lambda I_d")
                text = text.replace(r"\ellI_d", r"\ell I_d")
            if paper != "PUB07":
                text = restore_tables(text, source_tables(paper, "paper.tex"))
            text = neutral_prose(text)
            if paper == "PUB07":
                pattern = r"The author's working name for this hypothesis-dependency protocol is \*Ductus\*; its role is discovery and bookkeeping, not evidence for the result\."
                match = re.search(pattern, text)
                if match:
                    declarations.extend(["## PUB07 — discovery protocol", "", match.group(0), ""])
                    text = text[:match.start()] + text[match.end():]
        elif relative.parts[0] == "Supplements":
            paper = original.name[:5]
            tables = source_tables(paper)
            if paper == "PUB01":
                replacements = {
                    "Its final result is .": "Its final result is `audit/reproduction/summary.json`.",
                    "identifiers are in .": "identifiers are in `audit/ENVIRONMENT.json`.",
                    "nine methods in .": "nine methods in `code/test_paper.py`.",
                    "Figure 2 reads . Figure 3 reads .": "Figure 2 reads `data/language_1553.csv`. Figure 3 reads `data/spectrum_65.csv`.",
                    "graphics defined in ;": "graphics defined in `source/paper.tex`;",
                    "sequence recorded in .": "sequence recorded in `data/carry_89.csv`.",
                }
                for old, new in replacements.items():
                    if old not in text:
                        raise ValueError(f"Missing restoration target: {old}")
                    text = text.replace(old, new, 1)
            text = restore_tables(text, tables)
            text = re.sub(r"(?m)^::: center\s*\n", "", text)
            text = re.sub(r"(?m)^(#{1,6} .+?) \{#.*\}$", r"\1", text)
            text = text.replace("**Fresh execution:", "**Archived source-edition execution:")
            text = fix_heading_links(text)
            text = neutral_prose(text)
        elif relative.name == "00 - Papers Index.md":
            text = text.replace("## The papers", "## Proof packages\n\n[[00 - Proof Packages|Formal coverage, readable proofs and computational evidence]].\n\n## The papers", 1)
            text = text.replace("it does not amend original theorem statements.", "Working edits are recorded in the proof-package evidence; PUB02 explicitly treats the error budget as an integer count.")
        destination.write_text(text)
        changes.append({"path": str(relative), "before_sha256": sha(original.read_bytes()),
                        "after_sha256": sha(destination.read_bytes()), "changed": before != text})
    records = ROOT / "project-records"
    records.mkdir(exist_ok=True)
    (records / "Declarations.md").write_text("\n".join(declarations) + "\n")
    previous_path.write_text(json.dumps({"files": changes, "scope": "Working reading edition; original copies retained. General proofs not re-certified by editing."}, indent=2) + "\n")
    print(f"Prepared {len(changes)} reading notes; changed {sum(c['changed'] for c in changes)}.")


if __name__ == "__main__":
    main()
