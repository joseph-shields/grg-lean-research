#!/usr/bin/env python3
"""Build, audit and verify the current proof package; fail on missing evidence."""

import csv
import datetime
import hashlib
import json
import re
import shutil
import subprocess
import sys
import zipfile
from fractions import Fraction
from pathlib import Path
from lean_declarations import source_declarations
from check_pub05_projection_rounding import run_check as projection_rounding_check
from certify_pub05_projection import run_check as projection_runtime_certificate_check
from certify_pub05_input_tolerance import run_check as projection_input_tolerance_check

ROOT = Path(__file__).resolve().parents[1]
READING = Path("/home/joe/Work/Continuance_Papers_Obsidian")
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


def parse_axioms(output):
    pattern = re.compile(
        r"'([^'\n]+)' (?:depends on axioms:\s*\[([A-Za-z0-9_.,\s]*)\]|"
        r"does not depend on any axioms)"
    )
    axioms = {}
    position = 0
    for match in pattern.finditer(output):
        if output[position:match.start()].strip():
            raise RuntimeError(f"Unparsed axiom audit output: {output[position:match.start()]}")
        name = match.group(1)
        if name in axioms:
            raise RuntimeError(f"Duplicate axiom audit declaration: {name}")
        used = [] if not match.group(2) else [a.strip() for a in match.group(2).split(",")]
        if set(used) - ALLOWED_AXIOMS:
            raise RuntimeError(f"Unaccepted axiom dependency: {name}: {used}")
        axioms[name] = used
        position = match.end()
    if output[position:].strip():
        raise RuntimeError(f"Unparsed axiom audit output: {output[position:]}")
    return axioms


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def pub05_allocation_source_binding():
    """Bind the Lean example to every labeled source table count and weight."""
    source = ROOT / "sources/PUB05/source/supplement.tex"
    lean = ROOT / "Continuance/SpinReadout/AllocationNumerics.lean"
    table = source.read_text().split(
        "The allocation weights and a concrete rounding", 1)[1].split(
        r"\end{tabular}", 1)[0]
    entries = re.findall(r"(\d+)\s*&\s*\$([^$]+)\$\s*&\s*(\d+)", table)
    if len(entries) != 15 or {int(i) for i, _, _ in entries} != set(range(1, 16)):
        raise RuntimeError("PUB05 allocation source table labels are incomplete")
    entries = sorted(entries, key=lambda row: int(row[0]))
    counts = [int(n) for _, _, n in entries]
    weights = [Fraction(w) for _, w, _ in entries]
    match = re.search(r"def sourceRoundedAllocation[^=]*:=\s*!\[([^]]+)\]", lean.read_text())
    if not match or [int(n.strip()) for n in match[1].split(",")] != counts:
        raise RuntimeError("PUB05 Lean allocation does not match the frozen table")
    inverse_path = ROOT / "sources/PUB05/data/inverse_matrix_exact.csv"
    with inverse_path.open(newline="") as handle:
        rows = list(csv.reader(handle))
    inverse = [[Fraction(v) for v in row] for row in rows[1:]]
    if len(inverse) != 15 or any(len(row) != 15 for row in inverse):
        raise RuntimeError("PUB05 inverse CSV has an unexpected shape")
    if weights != [sum((row[i] ** 2 for row in inverse), Fraction()) for i in range(15)]:
        raise RuntimeError("PUB05 allocation table weights differ from the exact inverse")
    return {"source_sha256": sha(source), "lean_sha256": sha(lean),
            "inverse_csv_sha256": sha(inverse_path), "counts": counts,
            "weights": [str(w) for w in weights], "success": True,
            "scope": "Exact source transcription; Lean proves budget, risk and decimal intervals."}


def run(command, logfile):
    result = subprocess.run(command, cwd=ROOT, text=True, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT)
    (ROOT / "verification" / logfile).write_text(result.stdout)
    if result.returncode:
        raise RuntimeError(f"{command} exited {result.returncode}; inspect verification/{logfile}")
    return result.stdout


def navigation():
    notes = sorted(READING.rglob("*.md")) + sorted((ROOT / "docs").glob("*.md"))
    notes = list(dict.fromkeys(p.resolve() for p in notes))
    files = list(READING.rglob("*")) + list((ROOT / "docs").glob("*"))
    by_name = {}
    for p in files:
        if p.is_file():
            by_name.setdefault(p.name, set()).add(p.resolve())
            by_name.setdefault(p.stem, set()).add(p.resolve())
    checked = 0
    errors = []
    tables = 0
    for note in notes:
        text = note.read_text()
        for match in re.finditer(r"\[\[([^]\n]+)\]\]", text):
            reference = match.group(1).replace(r"\|", "|").split("|", 1)[0]
            filename, sep, anchor = reference.partition("#")
            targets = {note} if not filename else by_name.get(Path(filename).name, set())
            if len(targets) != 1:
                errors.append(f"{note.name}: missing/ambiguous {reference}")
                continue
            target = next(iter(targets))
            if sep:
                destination = target.read_text()
                if anchor.startswith("^"):
                    found = re.search(r"(?m)(?:^|\s)\^" + re.escape(anchor[1:]) + r"\s*$", destination)
                else:
                    headings = [re.sub(r"\s+\{#.*\}$", "", h).strip()
                                for h in re.findall(r"(?m)^#{1,6}\s+(.+)$", destination)]
                    found = anchor in headings
                if not found:
                    errors.append(f"{note.name}: missing anchor {reference}")
            checked += 1
        if re.search(r"(?m)^:::", text):
            errors.append(f"{note.name}: leftover conversion directive")
        if re.search(r"(?m)^ {2,}\S.*\n {2,}-{3,}", text):
            errors.append(f"{note.name}: unconverted ASCII table")
        table_rows = []
        for line in text.splitlines() + [""]:
            if line.startswith("|"):
                table_rows.append(len(re.split(r"(?<!\\)\|", line)) - 2)
            elif table_rows:
                tables += 1
                if len(set(table_rows)) != 1:
                    errors.append(f"{note.name}: inconsistent table columns {table_rows}")
                table_rows = []
    if errors:
        raise RuntimeError("Reading/navigation check failed:\n" + "\n".join(errors))
    return {"wiki_references": checked, "rectangular_markdown_tables": tables,
            "notes": len(notes), "scope": "File, exact heading, block target and table structure; visible rendering is a separate check."}


def source_integrity():
    imports = json.loads((ROOT / "verification/source-import.json").read_text())
    edits = json.loads((ROOT / "project-records/working-source-changes.json").read_text())
    authorised = {e["path"]: e for e in edits["changes"]}
    changed = []
    for item in imports["files"]:
        path = item["working_file"]
        actual = sha(ROOT / path)
        if actual != item["sha256"]:
            edit = authorised.get(path)
            if not edit or edit["before_sha256"] != item["sha256"] or edit["after_sha256"] != actual:
                raise RuntimeError(f"Unrecorded source change: {path}")
            changed.append(path)
    if set(changed) != set(authorised):
        raise RuntimeError("Working source change record contains an unapplied edit")
    archive = Path("/home/joe/Downloads/Continuance_Seven_Papers_Obsidian_Markdown.zip")
    original_count = 0
    with zipfile.ZipFile(archive) as z:
        for info in z.infolist():
            if info.is_dir():
                continue
            parts = Path(info.filename).parts
            # The archive has a single top-level collection directory.
            relative = Path(*parts[1:])
            path = ROOT / "originals/markdown" / relative
            if not path.exists() or path.read_bytes() != z.read(info):
                raise RuntimeError(f"Preserved Markdown source differs: {relative}")
            original_count += 1
    receipt = json.loads((ROOT / "verification/reading-edit-receipt.json").read_text())
    for item in receipt["files"]:
        if sha(READING / item["path"]) != item["after_sha256"]:
            raise RuntimeError(f"Unrecorded reading edition edit: {item['path']}")
    return {"source_files_checked": len(imports["files"]), "recorded_source_changes": changed,
            "preserved_markdown_archive_members": original_count,
            "reading_notes_bound_to_edit_receipt": len(receipt["files"])}

def scientific_receipts():
    executions = 0
    methods = 0
    for i in range(1, 7):
        paper = f"PUB{i:02d}"
        signatures = []
        for optimization in (0, 1):
            path = ROOT / "verification/computations" / f"{paper}-opt{optimization}.json"
            receipt = json.loads(path.read_text())
            if not receipt["success"] or not all(m["passed"] for m in receipt["methods"]):
                raise RuntimeError(f"Failed scientific receipt: {path}")
            if receipt["method_count"] != len(receipt["methods"]) or receipt["optimization"] != optimization:
                raise RuntimeError("Scientific receipt method count or mode differs")
            for source, digest in receipt["source_sha256"].items():
                if sha(ROOT / source) != digest:
                    raise RuntimeError(f"Stale scientific receipt for {source}")
            signatures.append({m["method"] for m in receipt["methods"]})
            executions += receipt["method_count"]
        if signatures[0] != signatures[1]:
            raise RuntimeError(f"Normal and optimized suites differ for {paper}")
        methods += len(signatures[0])
    symbolic = ROOT / "verification/computations/PUB07/verification_results.json"
    receipt = json.loads(symbolic.read_text())
    copied = symbolic.parent / "verification_checks.py"
    if sha(copied) != sha(ROOT / "sources/PUB07/verification_checks.py"):
        raise RuntimeError("PUB07 check source differs from its supplied input")
    if receipt["passed"] != receipt["total"] or not all(c["passed"] for c in receipt["checks"]):
        raise RuntimeError("PUB07 symbolic check failed")
    independent = json.loads((ROOT / "verification/computations/independent-review-controls.json").read_text())
    if not independent["success"] or not all(m["passed"] for m in independent["methods"]):
        raise RuntimeError("Independent controls failed")
    source = Path("/home/joe/Work/Continuance_Seven_Paper_Review_Set_v0.1/reproduction/test_review_controls.py")
    if sha(source) != independent["source_sha256"]:
        raise RuntimeError("Independent control receipt is stale")
    return {"supplied_unittest_methods": methods, "normal_and_optimized_executions": executions,
            "PUB07_symbolic_groups": receipt["total"], "independent_review_methods": independent["count"],
            "scope": "Source-bound finite/symbolic/numerical checks; no unrestricted proof or empirical claim."}


def main():
    started = datetime.datetime.now(datetime.timezone.utc).isoformat()
    receipt_path = ROOT / "verification/current-proof-receipt.json"
    try:
        lake = shutil.which("lake") or str(Path.home() / ".elan/bin/lake")
        version = run([lake, "env", "lean", "--version"], "lean-version.log").strip()
        build = run([lake, "build"], "current-build.log")
        output = run([lake, "env", "lean", "AxiomAudit.lean"], "current-axioms.log")
        expected = re.findall(r"(?m)^#print axioms (\S+)$", (ROOT / "AxiomAudit.lean").read_text())
        if set(expected) != set(source_declarations()):
            raise RuntimeError("Axiom list does not cover all current named public declarations; run tools/lean_declarations.py")
        axioms = parse_axioms(output)
        if set(axioms) != set(expected):
            raise RuntimeError("Axiom audit coverage differs from its declaration list")
        registry = json.loads((ROOT / "claim-registry.json").read_text())
        covered = []
        supporting_covered = []
        for claims, coverage in [(registry["results"], covered),
                                 (registry.get("supporting_results", []), supporting_covered)]:
            for claim in claims:
                if claim["formal_status"] == "pending":
                    continue
                declarations = claim["lean_declarations"]
                if not declarations or set(declarations) - set(axioms):
                    raise RuntimeError(f"Missing audited declarations: {claim['id']}")
                if claim["formal_status"] == "lean_checked" and (
                    not claim.get("statement_correspondence_review") or
                    not claim.get("formal_subclaims") or
                    any(v["status"] != "checked" for v in claim["formal_subclaims"].values())
                ):
                    raise RuntimeError(f"Incomplete statement correspondence: {claim['id']}")
                coverage.append({"id": claim["id"], "status": claim["formal_status"],
                                 "declarations": declarations})
        for claim in registry.get("supporting_results", []):
            source = ROOT / claim["working_source"]
            if sha(source) != claim["working_source_sha256"] or \
                    claim["source_statement"] not in source.read_text():
                raise RuntimeError(f"Stale supporting statement binding: {claim['id']}")
            if claim.get("implementation_source"):
                implementation = ROOT / claim["implementation_source"]
                if sha(implementation) != claim["implementation_source_sha256"] or \
                        claim["implementation_statement"] not in implementation.read_text():
                    raise RuntimeError(f"Stale implementation source binding: {claim['id']}")
        run([sys.executable, "tools/render_indexes.py"], "current-index-render.log")
        integrity = source_integrity()
        bindings = json.loads((ROOT / "verification/statement-bindings.json").read_text())["results"]
        if {b["id"] for b in bindings} != {c["id"] for c in registry["results"]}:
            raise RuntimeError("Working statement binding coverage differs from the inventory")
        for binding in bindings:
            if sha(ROOT / binding["working_source"]) != binding["working_source_sha256"]:
                raise RuntimeError(f"Stale working statement binding: {binding['id']}")
        nav = navigation()
        scientific = scientific_receipts()
        allocation_binding = pub05_allocation_source_binding()
        projection_rounding = projection_rounding_check()
        projection_runtime = projection_runtime_certificate_check(verify_existing=True)
        certificate_names = [f"Continuance.SpinReadout.source_runtime_certificate_{name}_sound"
                             for name in projection_runtime["cases"]]
        if set(certificate_names) - set(axioms):
            raise RuntimeError("Runtime projection certificates lack audited kernel soundness proofs")
        projection_runtime["kernel_soundness_declarations"] = certificate_names
        projection_runtime["kernel_gate"] = "Full build and transitive axiom audit passed in this verification run."
        projection_tolerance = projection_input_tolerance_check(verify_existing=True)
        tolerance_names = [f"Continuance.SpinReadout.source_tolerance_{name}_sound"
                           for name in projection_tolerance["cases"]]
        tolerance_names += ["Continuance.SpinReadout.source_outside_tolerance_certificate_impossible"]
        if set(tolerance_names) - set(axioms):
            raise RuntimeError("Input-tolerance observations lack audited kernel proofs")
        projection_tolerance["kernel_soundness_declarations"] = tolerance_names
        projection_tolerance["kernel_gate"] = "Full build and transitive axiom audit passed in this verification run."
        inputs = [ROOT / "lean-toolchain", ROOT / "lakefile.toml", ROOT / "lake-manifest.json",
                  ROOT / "Continuance.lean", ROOT / "AxiomAudit.lean", ROOT / "claim-registry.json"]
        inputs += sorted((ROOT / "Continuance").rglob("*.lean"))
        inputs += sorted((ROOT / "docs").glob("*.md"))
        inputs += sorted((ROOT / "tools").glob("*.py"))
        inputs += sorted((ROOT / "project-records").glob("*.json"))
        inputs += [ROOT / "verification/source-import.json",
                   ROOT / "verification/reading-edit-receipt.json",
                   ROOT / "verification/statement-bindings.json"]
        inputs += [ROOT / "verification/computations/PUB05-projection-rounding.json"]
        inputs += [ROOT / "verification/computations/PUB05-projection-certificates.json"]
        inputs += [ROOT / "verification/computations/PUB05-input-tolerance-certificates.json"]
        report = {"success": True, "started_utc": started,
                  "finished_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
                  "lean_version": version, "allowed_axioms": sorted(ALLOWED_AXIOMS),
                  "audited_declarations": axioms, "result_coverage": covered,
                  "supporting_coverage": supporting_covered,
                  "navigation": nav, "source_integrity": integrity,
                  "computational_receipts": scientific,
                  "pub05_allocation_source_binding": allocation_binding,
                  "pub05_projection_rounding_witness": projection_rounding,
                  "pub05_projection_runtime_certificates": projection_runtime,
                  "pub05_projection_input_tolerance_certificates": projection_tolerance,
                  "numbered_statement_bindings_checked": len(bindings),
                  "input_sha256": {str(p.relative_to(ROOT)): sha(p) for p in inputs},
                  "limitations": ["Statement correspondence is reviewed, not itself a formal theorem.",
                                  "Unnumbered claims and many numbered results remain open.",
                                  "No visible Obsidian rendering or new empirical validation is claimed."]}
        receipt_path.write_text(json.dumps(report, indent=2) + "\n")
        print(f"PASS: build; {len(axioms)} axiom audits; {nav['wiki_references']} links; source integrity.")
    except Exception as error:
        failed = ROOT / "verification/latest-verification-failure.json"
        failed.write_text(json.dumps({"success": False, "started_utc": started,
                                     "error": str(error)}, indent=2) + "\n")
        raise


if __name__ == "__main__":
    main()
