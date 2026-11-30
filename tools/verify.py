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
from check_pub05_opening_figure import run_check as pub05_opening_figure_check
from certify_pub05_condition import run_check as pub05_condition_check
from audit_impersonal_language import run_audit as impersonal_language_audit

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


def pub05_inventory_source_binding():
    """Keep the readable first-pass inventory bound to its two source editions."""
    note = ROOT / "docs/PUB05 - Unnumbered assertions inventory.md"
    paper = ROOT / "sources/PUB05/source/paper.tex"
    companion = ROOT / "sources/PUB05/source/supplement.tex"
    content = note.read_text()
    paper_hash, companion_hash = sha(paper), sha(companion)
    if paper_hash not in content or companion_hash not in content:
        raise RuntimeError("PUB05 unnumbered inventory source identity is stale")
    rows = re.findall(r"(?m)^### (Paper|Companion) (\d+)(?:[–-]\d+)?", content)
    if len(rows) != 21:
        raise RuntimeError("PUB05 unnumbered inventory row count changed; review its scope")
    limits = {"Paper": len(paper.read_text().splitlines()),
              "Companion": len(companion.read_text().splitlines())}
    if any(int(line) > limits[kind] for kind, line in rows):
        raise RuntimeError("PUB05 unnumbered inventory source locator is outside its file")
    if "PUB05/OPPOSITE-PHASE-CONTRAST" not in content:
        raise RuntimeError("PUB05 inventory omits the checked optional phase contrast")
    return {"paper_source_sha256": paper_hash,
            "companion_source_sha256": companion_hash,
            "inventory_sha256": sha(note), "source_line_entries": len(rows),
            "scope": "First-pass human-classified source-line inventory; hashes and locator bounds checked, not machine proof of exhaustive coverage."}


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

def reading_abstract_alignment():
    titles = {
        "PUB01": "Number Ocean",
        "PUB02": "Scheduled Scalar Recovery and Error Correction for Modular Recurrences",
        "PUB03": "Tidal Reconstruction from Distance Histories",
        "PUB04": "Positive Source-Pair Preparations for Separating Screened Field Responses",
        "PUB05": "Two-Spin State Reconstruction from One-Spin Readout",
        "PUB06": "Quadrupole Recovery from Orbital Precession",
        "PUB07": "A Global Consistency Test for Reciprocal Radiation Cosmologies",
    }
    rows = []
    for paper, title in titles.items():
        source = ROOT / ("sources/PUB07/Reciprocal_Radiation_Consistency_v1_4_1.tex"
                         if paper == "PUB07" else f"sources/{paper}/source/paper.tex")
        reading = READING / "Papers" / f"{paper} - {title}.md"
        tex = source.read_text()
        if paper == "PUB01":
            abstract = tex.split(r"\labelword{ABSTRACT}\par", 1)[1].split(r"\vspace{3mm}", 1)[0].strip()
        elif paper == "PUB07":
            abstract = tex.split(r"\paperabstract{", 1)[1].split("}\n\n" + r"\begin{physicalsummary}", 1)[0]
        else:
            abstract = tex.split(r"\begin{CPAbstract}", 1)[1].split(r"\end{CPAbstract}", 1)[0].strip()
        abstract = abstract.replace(r"B\'ezout", "Bézout")
        if abstract not in reading.read_text():
            raise RuntimeError(f"TeX/Obsidian abstract mismatch: {paper}")
        rows.append({"paper": paper, "words": len(abstract.split()),
                     "source_sha256": sha(source), "reading_sha256": sha(reading)})
    return rows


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
    pub06_exact = {}
    for script, receipt_name, key, expected_count in [
        ("pub06_four_plane_exact.py", "PUB06-four-plane-exact.json", "pairs", 15),
        ("pub06_three_plane_exact.py", "PUB06-three-plane-exact.json", "triples", 20),
    ]:
        run([sys.executable, str(ROOT / "tools" / script)],
            "computations/" + script + ".log")
        exact = json.loads((ROOT / "verification/computations" / receipt_name).read_text())
        if not exact["success"] or len(exact[key]) != expected_count or \
                exact["source_sha256"] != sha(ROOT / "sources/PUB06/source/paper.tex"):
            raise RuntimeError(f"Failed or stale exact PUB06 certificate: {receipt_name}")
        if key == "triples" and exact["supplement_sha256"] != \
                sha(ROOT / "sources/PUB06/source/supplement.tex"):
            raise RuntimeError("Stale PUB06 triple spectral formula source")
        pub06_exact[key] = expected_count
    run([sys.executable, "tools/check_pub06_figure_data.py"],
        "computations/pub06_figure_data_audit.log")
    pub06_figures = json.loads((ROOT / "verification/computations/PUB06-figure-data-audit.json").read_text())
    if (not pub06_figures["success"] or
        pub06_figures["source_paper_sha256"] != sha(ROOT / "sources/PUB06/source/paper.tex") or
        pub06_figures["figure_registry_sha256"] != sha(ROOT / "sources/PUB06/registry/figures.json") or
        pub06_figures["two_full_angle_rows"] != 180 or
        pub06_figures["plane_information_rows"] != 15 or
        pub06_figures["erasure_subset_rows"] != 63 or
        pub06_figures["reversal_control_rows"] != 81 or
        any(digest != sha(ROOT / "sources/PUB06/data" / name)
            for name, digest in pub06_figures["data_sha256"].items())):
        raise RuntimeError("Failed or stale PUB06 saved figure-data audit")
    run([sys.executable, "tools/pub01_language_1553_exact.py"],
        "computations/pub01_language_1553_exact.log")
    pub01_language = json.loads((ROOT / "verification/computations/PUB01-language-1553-exact.json").read_text())
    if (not pub01_language["success"] or pub01_language["cycle_states"] != 1552 or
        len(pub01_language["rows"]) != 8 or
        pub01_language["source_tex_sha256"] != sha(ROOT / "sources/PUB01/source/paper.tex") or
        pub01_language["source_csv_sha256"] != sha(ROOT / "sources/PUB01/data/language_1553.csv")):
        raise RuntimeError("Failed or stale exact PUB01 language-figure cross-check")
    run([sys.executable, "tools/pub01_carry_89_exact.py"],
        "computations/pub01_carry_89_exact.log")
    pub01_carry = json.loads((ROOT / "verification/computations/PUB01-carry-89-exact.json").read_text())
    if (not pub01_carry["success"] or len(pub01_carry["rows"]) != 12 or
        pub01_carry["printed_table_positions"] != [4, 5] or
        len(pub01_carry["printed_states"]) != 10 or
        len(pub01_carry["printed_digits"]) != 10 or
        pub01_carry["source_tex_sha256"] != sha(ROOT / "sources/PUB01/source/paper.tex") or
        pub01_carry["source_csv_sha256"] != sha(ROOT / "sources/PUB01/data/carry_89.csv")):
        raise RuntimeError("Failed or stale exact PUB01 carry-table cross-check")
    run([sys.executable, "tools/pub01_binary65_spectral_exact.py"],
        "computations/pub01_binary65_spectral_exact.log")
    pub01_spectral = json.loads((ROOT / "verification/computations/PUB01-binary65-spectral-exact.json").read_text())
    if (not pub01_spectral["success"] or pub01_spectral["csv_rows"] != 12 or
        len(pub01_spectral["cycle_states"]) != 12 or
        pub01_spectral["exact_gcd_checks"] != ["state", "word1", "word2", "word3", "word4"] or
        pub01_spectral["exact_monic_gcd_coefficients_low_to_high"] != [-1, 0, 0, 0, 0, 0, 1] or
        pub01_spectral["source_tex_sha256"] != sha(ROOT / "sources/PUB01/source/paper.tex") or
        pub01_spectral["source_csv_sha256"] != sha(ROOT / "sources/PUB01/data/spectrum_65.csv")):
        raise RuntimeError("Failed or stale exact PUB01 binary-65 spectrum cross-check")
    run([sys.executable, "tools/pub01_debruijn_examples_exact.py"],
        "computations/pub01_debruijn_examples_exact.log")
    pub01_debruijn = json.loads((ROOT / "verification/computations/PUB01-debruijn-examples-exact.json").read_text())
    if (not pub01_debruijn["success"] or
        [case["order"] for case in pub01_debruijn["cases"]] != [3, 4] or
        [case["count"] for case in pub01_debruijn["cases"]] != [8, 16] or
        pub01_debruijn["source_tex_sha256"] != sha(ROOT / "sources/PUB01/source/paper.tex")):
        raise RuntimeError("Failed or stale PUB01 de Bruijn example cross-check")
    run([sys.executable, "tools/pub01_dual_examples_exact.py"],
        "computations/pub01_dual_examples_exact.log")
    pub01_dual = json.loads((ROOT / "verification/computations/PUB01-dual-examples-exact.json").read_text())
    if (not pub01_dual["success"] or pub01_dual["source_line"] != 553 or
        [case["modulus"] for case in pub01_dual["cases"]] != [89, 5] or
        [case["pair_count"] for case in pub01_dual["cases"]] != [7921, 25] or
        [case["distinct_joint_outputs"] for case in pub01_dual["cases"]] != [7921, 5] or
        pub01_dual["source_tex_sha256"] != sha(ROOT / "sources/PUB01/source/paper.tex")):
        raise RuntimeError("Failed or stale PUB01 dual-example cross-check")
    run([sys.executable, "tools/check_pub02_fast_doubling.py"],
        "computations/pub02_fast_doubling_exact.log")
    pub02_doubling = json.loads((ROOT / "verification/computations/PUB02-fast-doubling-exact.json").read_text())
    if (not pub02_doubling["success"] or pub02_doubling["exact_cases"] != 771 or
        pub02_doubling["modular_cases"] != 4065 or
        pub02_doubling["largest_index_bits"] != 128 or
        pub02_doubling["source_tex_sha256"] != sha(ROOT / "sources/PUB02/source/paper.tex") or
        pub02_doubling["implementation_source_sha256"] != sha(ROOT / "sources/PUB02/code/recovery.py") or
        pub02_doubling["lean_source_sha256"] != sha(ROOT / "Continuance/ScheduledRecovery/FastDoubling.lean")):
        raise RuntimeError("Failed or stale exact PUB02 fast-doubling cross-check")
    run([sys.executable, "tools/check_pub02_bezout.py"],
        "computations/pub02_bezout_exact.log")
    pub02_bezout = json.loads((ROOT / "verification/computations/PUB02-bezout-exact.json").read_text())
    if (not pub02_bezout["success"] or
        pub02_bezout["exhaustive_nonnegative_lists"] != 7380 or
        pub02_bezout["large_cases"] != 4 or
        pub02_bezout["source_tex_sha256"] != sha(ROOT / "sources/PUB02/source/paper.tex") or
        pub02_bezout["implementation_source_sha256"] != sha(ROOT / "sources/PUB02/code/recovery.py") or
        pub02_bezout["lean_source_sha256"] != sha(ROOT / "Continuance/ScheduledRecovery/BezoutLoop.lean")):
        raise RuntimeError("Failed or stale exact PUB02 Bezout cross-check")
    run([sys.executable, "tools/check_pub02_recover_exact.py"],
        "computations/pub02_recover_exact_outcomes.log")
    pub02_recover = json.loads((ROOT / "verification/computations/PUB02-recover-exact-outcomes.json").read_text())
    if (not pub02_recover["success"] or
        pub02_recover["counts"] != {
            "schedule_settings": 240, "ambiguous": 601, "outcome_cases": 2140,
            "unique_return": 1272, "inconsistent": 267, "validation_controls": 11} or
        pub02_recover["source_tex_sha256"] != sha(ROOT / "sources/PUB02/source/paper.tex") or
        pub02_recover["implementation_source_sha256"] != sha(ROOT / "sources/PUB02/code/recovery.py") or
        pub02_recover["lean_source_sha256"] != sha(ROOT / "Continuance/ScheduledRecovery/RecoveryWrapper.lean") or
        pub02_recover["checker_sha256"] != sha(ROOT / "tools/check_pub02_recover_exact.py")):
        raise RuntimeError("Failed or stale PUB02 exact-recovery outcome cross-check")
    run([sys.executable, "tools/check_pub02_distance_helpers.py"],
        "computations/pub02_distance_helpers_exact.log")
    pub02_distance = json.loads((ROOT / "verification/computations/PUB02-distance-helpers-exact.json").read_text())
    if (not pub02_distance["success"] or
        pub02_distance["counts"] != {
            "prime_divisors": 249, "ranks": 368, "composite_rejections": 56,
            "distance_settings": 1887, "witness_settings": 1887,
            "optimal_settings": 1440, "optimal_validation_controls": 6} or
        pub02_distance["source_tex_sha256"] != sha(ROOT / "sources/PUB02/source/paper.tex") or
        pub02_distance["implementation_source_sha256"] != sha(ROOT / "sources/PUB02/code/recovery.py") or
        pub02_distance["lean_source_sha256"] != sha(ROOT / "Continuance/ScheduledRecovery/RankSearchLoop.lean") or
        pub02_distance["lean_bucket_source_sha256"] != sha(ROOT / "Continuance/ScheduledRecovery/DistanceBucketList.lean") or
        pub02_distance["lean_trial_source_sha256"] != sha(ROOT / "Continuance/ScheduledRecovery/TrialDivision.lean") or
        pub02_distance["lean_optimal_source_sha256"] != sha(ROOT / "Continuance/ScheduledRecovery/OptimalDistanceRunner.lean") or
        pub02_distance["checker_sha256"] != sha(ROOT / "tools/check_pub02_distance_helpers.py")):
        raise RuntimeError("Failed or stale PUB02 distance-helper cross-check")
    run([sys.executable, "tools/check_pub02_decoder.py"],
        "computations/pub02_decoder_exact.log")
    pub02_decoder = json.loads((ROOT / "verification/pub02-decoder-audit.json").read_text())
    if (not pub02_decoder["success"] or
        pub02_decoder["counts"]["all_cases"] != 45680 or
        pub02_decoder["counts"]["cap_boundary_cases"] != 24 or
        pub02_decoder["counts"]["validation_controls"] != 13 or
        pub02_decoder["source_sha256"] != sha(ROOT / "sources/PUB02/code/recovery.py") or
        pub02_decoder["lean_source_sha256"] != sha(ROOT / "Continuance/ScheduledRecovery/DecoderLoop.lean") or
        pub02_decoder["lean_bridge_source_sha256"] != sha(ROOT / "Continuance/ScheduledRecovery/DecoderSourceBridge.lean") or
        pub02_decoder["lean_validation_source_sha256"] != sha(ROOT / "Continuance/ScheduledRecovery/DecoderValidation.lean") or
        pub02_decoder["checker_sha256"] != sha(ROOT / "tools/check_pub02_decoder.py")):
        raise RuntimeError("Failed or stale PUB02 decoder cross-check")
    run([sys.executable, "tools/check_pub02_decoder_object_boundary.py"],
        "computations/pub02_decoder_object_boundary.log")
    pub02_boundary = json.loads(
        (ROOT / "verification/pub02-decoder-object-boundary.json").read_text())
    if (not pub02_boundary["success"] or
        pub02_boundary["case_count"] != 10 or
        len(pub02_boundary["cases"]) != 10 or
        pub02_boundary["source_sha256"] != sha(ROOT / "sources/PUB02/code/recovery.py") or
        pub02_boundary["checker_sha256"] != sha(ROOT / "tools/check_pub02_decoder_object_boundary.py")):
        raise RuntimeError("Failed or stale PUB02 decoder object-boundary audit")
    run([sys.executable, "tools/check_pub03_caustic_figure.py"],
        "computations/pub03_caustic_figure.log")
    pub03_caustic = json.loads(
        (ROOT / "verification/computations/PUB03-caustic-figure.json").read_text())
    if (not pub03_caustic["success"] or pub03_caustic["rows"] != 303 or
        pub03_caustic["frozen_source_sha256"] != sha(Path(
            "/home/joe/Work/Continuance_Seven_Paper_Review_Set_v0.1/"
            "review/source_snapshots/PUB03/paper.tex"))):
        raise RuntimeError("Failed or stale PUB03 caustic figure audit")
    run([sys.executable, "tools/check_pub03_finite_grid_figure.py"],
        "computations/pub03_finite_grid_figure.log")
    pub03_grid = json.loads(
        (ROOT / "verification/computations/PUB03-finite-grid-figure.json").read_text())
    if (not pub03_grid["success"] or pub03_grid["rows"] != 401 or
        pub03_grid["integer_sample_rows"] != [0, 100, 200, 300, 400] or
        pub03_grid["frozen_source_sha256"] != pub03_caustic["frozen_source_sha256"]):
        raise RuntimeError("Failed or stale PUB03 finite-grid figure audit")
    run([sys.executable, "tools/check_pub03_same_shape_figure.py"],
        "computations/pub03_same_shape_figure.log")
    pub03_same_shape = json.loads(
        (ROOT / "verification/computations/PUB03-same-shape-figure.json").read_text())
    if (not pub03_same_shape["success"] or pub03_same_shape["rows"] != 201 or
        pub03_same_shape["source_sha256"] != sha(ROOT / "sources/PUB03/source/paper.tex")):
        raise RuntimeError("Failed or stale PUB03 same-shape figure audit")
    run([sys.executable, "tools/check_pub03_provenance.py"],
        "computations/pub03_provenance_audit.log")
    pub03_provenance = json.loads(
        (ROOT / "verification/computations/PUB03-provenance-audit.json").read_text())
    if (not pub03_provenance["success"] or
        pub03_provenance["archived_method_count_each_mode"] != 30 or
        pub03_provenance["archived_selected_inherited_methods"] != 14 or
        pub03_provenance["frozen_source_sha256"] != pub03_caustic["frozen_source_sha256"]):
        raise RuntimeError("Failed or stale PUB03 source-provenance audit")
    run([sys.executable, "tools/check_pub04_variance_example.py"],
        "computations/pub04_variance_example.log")
    pub04_variance = json.loads(
        (ROOT / "verification/computations/PUB04-variance-example.json").read_text())
    if (not pub04_variance["success"] or pub04_variance["root_count"] != 240 or
        pub04_variance["source_sha256"] != sha(ROOT / "sources/PUB04/source/paper.tex")):
        raise RuntimeError("Failed or stale PUB04 finite variance-example audit")
    return {"supplied_unittest_methods": methods, "normal_and_optimized_executions": executions,
            "PUB07_symbolic_groups": receipt["total"], "independent_review_methods": independent["count"],
            "PUB01_exact_language_figure_rows": len(pub01_language["rows"]),
            "PUB01_exact_carry_csv_rows": len(pub01_carry["rows"]),
            "PUB01_exact_spectral_csv_rows": pub01_spectral["csv_rows"],
            "PUB01_exact_spectral_gcd_checks": len(pub01_spectral["exact_gcd_checks"]),
            "PUB01_exact_debruijn_examples": len(pub01_debruijn["cases"]),
            "PUB01_exact_dual_examples": len(pub01_dual["cases"]),
            "PUB02_fast_doubling_direct_cases": pub02_doubling["exact_cases"],
            "PUB02_fast_doubling_modular_cases": pub02_doubling["modular_cases"],
            "PUB02_bezout_exhaustive_lists": pub02_bezout["exhaustive_nonnegative_lists"],
            "PUB02_bezout_large_cases": pub02_bezout["large_cases"],
            "PUB02_recover_exact_outcomes": pub02_recover["counts"]["outcome_cases"],
            "PUB02_recover_exact_validation_controls": pub02_recover["counts"]["validation_controls"],
            "PUB02_distance_helper_checks": pub02_distance["counts"],
            "PUB02_decoder_object_boundary_cases": pub02_boundary["case_count"],
            "PUB03_caustic_figure_rows": pub03_caustic["rows"],
            "PUB03_caustic_max_relative_spectral_roundoff":
                pub03_caustic["max_relative_spectral_roundoff"],
            "PUB03_finite_grid_figure_rows": pub03_grid["rows"],
            "PUB03_same_shape_figure_rows": pub03_same_shape["rows"],
            "PUB03_archived_selected_inherited_methods":
                pub03_provenance["archived_selected_inherited_methods"],
            "PUB04_finite_variance_example": {
                "balanced": pub04_variance["balanced_coefficient"],
                "optimal": pub04_variance["optimal_coefficient"],
                "ratio": pub04_variance["ratio"],
                "receipt_sha256": sha(ROOT / "verification/computations/PUB04-variance-example.json")},
            "PUB06_exact_erasure_certificates": pub06_exact,
            "PUB06_saved_figure_data_audit": {
                "rows": [pub06_figures["two_full_angle_rows"],
                         pub06_figures["plane_information_rows"],
                         pub06_figures["erasure_subset_rows"],
                         pub06_figures["reversal_control_rows"]],
                "receipt_sha256": sha(ROOT / "verification/computations/PUB06-figure-data-audit.json"),
                "scope": "Saved calculated-model rows checked against printed analytic endpoints; no figure regeneration or observation."},
            "scope": "Source-bound finite/symbolic/numerical checks; no unrestricted proof or empirical claim."}


def main():
    started = datetime.datetime.now(datetime.timezone.utc).isoformat()
    receipt_path = ROOT / "verification/current-proof-receipt.json"
    try:
        lake = shutil.which("lake") or str(Path.home() / ".elan/bin/lake")
        version = run([lake, "env", "lean", "--version"], "lean-version.log").strip()
        root_binding_check = run(
            [sys.executable, "tools/generate_pub04_root_geometry.py", "--check"],
            "current-pub04-root-binding.log").strip()
        root_regularities_check = run(
            [sys.executable, "tools/generate_pub04_root_regularities.py", "--check"],
            "current-pub04-root-regularities.log").strip()
        root_diagonal_check = run(
            [sys.executable, "tools/generate_pub04_root_diagonal.py", "--check"],
            "current-pub04-root-diagonal.log").strip()
        root_coordinate_eigen_check = run(
            [sys.executable, "tools/generate_pub04_coordinate_eigen.py", "--check"],
            "current-pub04-coordinate-eigen.log").strip()
        root_first_table_check = run(
            [sys.executable, "tools/generate_pub04_first_table.py", "--check"],
            "current-pub04-first-table.log").strip()
        root_intersection_zero_check = run(
            [sys.executable, "tools/generate_pub04_intersection_first_row.py", "--check"],
            "current-pub04-intersection-zero.log").strip()
        root_reflection_one_check = run(
            [sys.executable, "tools/check_pub04_reflection_one.py"],
            "current-pub04-reflection-one.log").strip()
        root_reflection_generators_check = run(
            [sys.executable, "tools/generate_pub04_reflection_generators.py", "--check"],
            "current-pub04-reflection-generators.log").strip()
        root_reflection_orbit_check = run(
            [sys.executable, "tools/generate_pub04_reflection_orbit.py", "--check"],
            "current-pub04-reflection-orbit.log").strip()
        root_intersection_exact_output = run(
            [sys.executable, "tools/pub04_intersection_exact.py"],
            "computations/pub04_intersection_exact.log").strip()
        root_reflection_exact_output = run(
            [sys.executable, "tools/pub04_reflection_exact.py"],
            "computations/pub04_reflection_exact.log").strip()
        root_intersection_exact = json.loads((ROOT /
            "verification/computations/PUB04-intersection-exact.json").read_text())
        root_reflection_exact = json.loads((ROOT /
            "verification/computations/PUB04-reflection-exact.json").read_text())
        root_csv_sha = sha(ROOT / "sources/PUB04/data/roots_doubled.csv")
        if (not root_intersection_exact["success"] or
            root_intersection_exact["source_sha256"] != root_csv_sha or
            root_intersection_exact["ordered_pairs"] != 57600 or
            root_intersection_exact["intersection_table"] !=
                [[0, 56, 0, 0, 0], [1, 27, 27, 1, 0],
                 [0, 12, 32, 12, 0], [0, 1, 27, 27, 1], [0, 0, 0, 56, 0]]):
            raise RuntimeError("PUB04 exact intersection receipt failed or changed")
        if (not root_reflection_exact["success"] or
            root_reflection_exact["source_sha256"] != root_csv_sha or
            root_reflection_exact["orbit_size"] != 240 or
            root_reflection_exact["generator_root_indices"] !=
                [160, 190, 195, 162, 164, 167, 15, 175]):
            raise RuntimeError("PUB04 exact reflection receipt failed or changed")
        build = run([lake, "build"], "current-build.log")
        pub02_typed_cap = run(
            [lake, "env", "lean", "verification/PUB02-decoder-typed-cap.lean"],
            "computations/pub02_decoder_typed_cap.log").strip()
        if pub02_typed_cap != "true\ntrue":
            raise RuntimeError("PUB02 typed decoder cap boundary execution failed")
        pub02_validation = run(
            [lake, "env", "lean", "verification/PUB02-decoder-validation-eval.lean"],
            "computations/pub02_decoder_validation.log").strip()
        if pub02_validation.splitlines() != ["true"] * 15:
            raise RuntimeError("PUB02 typed decoder validation execution failed")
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
        language = impersonal_language_audit()
        abstracts = reading_abstract_alignment()
        pub02_pdf_manifest_path = (
            ROOT / "verification/pdf-build/PUB02-working-2026-10-20-0.1b/WORKING_EDITION_MANIFEST.json"
        )
        pub02_pdf_manifest_check = run(
            [sys.executable, "tools/check_pdf_manifest.py",
             str(pub02_pdf_manifest_path.relative_to(ROOT))],
            "current-pub02-supplement-manifest.log",
        ).strip()
        pub03_pdf_manifest_path = (
            ROOT / "verification/pdf-build/PUB03-working-2026-10-20-0.1r/WORKING_EDITION_MANIFEST.json"
        )
        pub03_pdf_manifest_check = run(
            [sys.executable, "tools/check_pdf_manifest.py",
             str(pub03_pdf_manifest_path.relative_to(ROOT))],
            "current-pub03-supplement-manifest.log",
        ).strip()
        pub04_pdf_manifest_path = (
            ROOT / "verification/pdf-build/PUB04-working-supplement-2026-10-20-0.1d/WORKING_EDITION_MANIFEST.json"
        )
        pub04_pdf_manifest_check = run(
            [sys.executable, "tools/check_pdf_manifest.py",
             str(pub04_pdf_manifest_path.relative_to(ROOT))],
            "current-pub04-supplement-manifest.log",
        ).strip()
        pub07_pdf_manifest_path = (
            ROOT / "verification/pdf-build/PUB07-working-2026-10-20/WORKING_EDITION_MANIFEST.json"
        )
        pub07_pdf_manifest_check = run(
            [sys.executable, "tools/check_pdf_manifest.py",
             str(pub07_pdf_manifest_path.relative_to(ROOT))],
            "current-pub07-supplement-manifest.log",
        ).strip()
        bindings = json.loads((ROOT / "verification/statement-bindings.json").read_text())["results"]
        if {b["id"] for b in bindings} != {c["id"] for c in registry["results"]}:
            raise RuntimeError("Working statement binding coverage differs from the inventory")
        for binding in bindings:
            if sha(ROOT / binding["working_source"]) != binding["working_source_sha256"]:
                raise RuntimeError(f"Stale working statement binding: {binding['id']}")
        nav = navigation()
        scientific = scientific_receipts()
        allocation_binding = pub05_allocation_source_binding()
        pub05_inventory = pub05_inventory_source_binding()
        pub05_condition = pub05_condition_check()
        pub05_figure_check = run([sys.executable, "tools/check_pub05_figures.py"],
                                 "current-pub05-figure-provenance.log").strip()
        pub05_figures_path = ROOT / "verification/PUB05-figure-provenance-2026-10-20.json"
        pub05_opening_figure = pub05_opening_figure_check()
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
        inputs += [ROOT / "sources/PUB04/data/roots_doubled.csv"]
        inputs += [ROOT / "verification/source-import.json",
                   ROOT / "verification/reading-edit-receipt.json",
                   ROOT / "verification/impersonal-language-audit.json",
                   ROOT / "verification/statement-bindings.json"]
        inputs += [pub02_pdf_manifest_path,
                   ROOT / "docs/PUB02 - Working supplement 2026-10-16.pdf"]
        inputs += [ROOT / "verification/computations/PUB05-projection-rounding.json"]
        inputs += [pub05_figures_path, ROOT / "sources/PUB05/registry/figures.json"]
        inputs += [ROOT / "verification/computations/PUB05-opening-pair-figure.json"]
        inputs += [ROOT / "verification/computations/PUB05-projection-certificates.json"]
        inputs += [ROOT / "verification/computations/PUB05-input-tolerance-certificates.json"]
        inputs += [ROOT / "verification/computations/PUB01-carry-89-exact.json"]
        inputs += [ROOT / "verification/computations/PUB01-binary65-spectral-exact.json"]
        inputs += [ROOT / "verification/computations/PUB01-debruijn-examples-exact.json"]
        inputs += [ROOT / "verification/computations/PUB02-fast-doubling-exact.json"]
        inputs += [ROOT / "verification/computations/PUB02-bezout-exact.json"]
        inputs += [ROOT / "verification/computations/PUB02-recover-exact-outcomes.json"]
        inputs += [ROOT / "verification/computations/PUB03-caustic-figure.json"]
        inputs += [ROOT / "verification/computations/PUB03-finite-grid-figure.json"]
        inputs += [ROOT / "verification/computations/PUB03-same-shape-figure.json"]
        inputs += [ROOT / "verification/computations/PUB03-provenance-audit.json"]
        inputs += [ROOT / "verification/computations/PUB04-variance-example.json"]
        inputs += [ROOT / "verification/PUB02-decoder-typed-cap.lean"]
        inputs += [ROOT / "verification/PUB02-decoder-validation-eval.lean"]
        inputs += [ROOT / "verification/pub02-decoder-object-boundary.json"]
        inputs += [ROOT / "verification/computations/PUB06-four-plane-exact.json"]
        inputs += [ROOT / "verification/computations/PUB06-three-plane-exact.json"]
        inputs += [ROOT / "verification/computations/PUB06-figure-data-audit.json"]
        inputs += [ROOT / "verification/computations/PUB04-intersection-exact.json"]
        inputs += [ROOT / "verification/computations/PUB04-reflection-exact.json"]
        report = {"success": True, "started_utc": started,
                  "finished_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
                  "lean_version": version, "allowed_axioms": sorted(ALLOWED_AXIOMS),
                  "audited_declarations": axioms, "result_coverage": covered,
                  "supporting_coverage": supporting_covered,
                  "navigation": nav, "source_integrity": integrity,
                  "pub02_decoder_typed_cap": {
                      "output": pub02_typed_cap.splitlines(),
                      "input_sha256": sha(ROOT / "verification/PUB02-decoder-typed-cap.lean"),
                      "scope": "Direct execution at q=2, one time-zero zero observation, budget zero and caps three/four; refusal then ambiguity."},
                  "pub02_decoder_validation": {
                      "output": pub02_validation.splitlines(),
                      "input_sha256": sha(ROOT / "verification/PUB02-decoder-validation-eval.lean"),
                      "scope": "Thirteen typed invalid-input and precedence controls, followed by two accepted-input cap outcomes."},
                  "impersonal_language_audit": {
                      "receipt": "verification/impersonal-language-audit.json",
                      "files": len(language["files"]),
                      "personal_prose_hits": len(language["personal_prose_hits"]),
                      "proof_package_files": len(language["proof_package_files"]),
                      "proof_package_personal_prose_hits": len(language["proof_package_personal_prose_hits"]),
                      "proof_package_quoted_exceptions": len(language["proof_package_quoted_exceptions"]),
                      "scope": language["scope"]},
                  "reading_abstract_alignment": abstracts,
                  "pub02_current_supplement_pdf": {
                      "manifest_check": pub02_pdf_manifest_check,
                      "manifest_sha256": sha(pub02_pdf_manifest_path),
                      "pdf_sha256": sha(ROOT / "docs/PUB02 - Working supplement 2026-10-20-0.1b.pdf"),
                      "scope": "Rehashed current 20 October matched 0.1b paper and supplement. PDF text and changed page were checked at build; delivered and prior working PDFs remain archival."},
                  "pub04_current_supplement_pdf": {
                      "check": pub04_pdf_manifest_check,
                      "manifest_sha256": sha(pub04_pdf_manifest_path),
                      "pdf_sha256": sha(ROOT / "docs/PUB04 - Working supplement 2026-10-20-0.1d.pdf"),
                      "scope": "Rehashed current 0.1d supplement against authoritative 0.1g parent and preserved prior inputs; first page and printed parent hash inspected."},
                  "pub03_current_matched_pdfs": {
                      "check": pub03_pdf_manifest_check,
                      "manifest_sha256": sha(pub03_pdf_manifest_path),
                      "parent_pdf_sha256": sha(ROOT / "docs/PUB03 - Working manuscript 2026-10-20-0.1r.pdf"),
                      "supplement_pdf_sha256": sha(ROOT / "docs/PUB03 - Working supplement 2026-10-20-0.1r.pdf"),
                      "scope": "Rehashed matched current 0.1r paper and supplement; corrected source clause, paper page 7, supplement pages 1–2 and printed parent hash inspected."},
                  "pub07_current_matched_pdfs": {
                      "check": pub07_pdf_manifest_check,
                      "manifest_sha256": sha(pub07_pdf_manifest_path),
                      "parent_pdf_sha256": sha(ROOT / "docs/PUB07 - Working manuscript 2026-10-20-1.4.3.pdf"),
                      "supplement_pdf_sha256": sha(ROOT / "docs/PUB07 - Working supplement 2026-10-20-0.1b.pdf"),
                      "scope": "Rehashed matched current 1.4.3 paper and 0.1b companion; title, abstract and companion pages and printed parent hash inspected."},
                  "pub04_root_geometry_source_binding": {
                      "check": root_binding_check,
                      "csv_sha256": sha(ROOT / "sources/PUB04/data/roots_doubled.csv"),
                      "lean_sha256": sha(ROOT / "Continuance/SourcePairFiltering/RootGeometry.lean"),
                      "connectivity_lean_sha256": sha(ROOT / "Continuance/SourcePairFiltering/RootConnectivity.lean"),
                      "scope": "All 240 doubled-coordinate rows and generated parent paths encoded exactly; Lean verifies code count, squared norms, distinct codes, first-row populations, every parent edge and all-pairs graph connectivity."},
                  "pub04_root_regularities_source_binding": {
                      "check": root_regularities_check,
                      "csv_sha256": sha(ROOT / "sources/PUB04/data/roots_doubled.csv"),
                      "assembly_sha256": sha(ROOT / "Continuance/SourcePairFiltering/RootClassRegularity.lean"),
                      "blocks": 15,
                      "scope": "Fifteen source-bound 16-row kernel certificates cover all five relation counts at each root; Lean assembly derives all-column counts and 56-regularity."},
                  "pub04_root_diagonal_source_binding": {
                      "check": root_diagonal_check,
                      "csv_sha256": sha(ROOT / "sources/PUB04/data/roots_doubled.csv"),
                      "assembly_sha256": sha(ROOT / "Continuance/SourcePairFiltering/RootDiagonal.lean"),
                      "blocks": 15,
                      "scope": "Fifteen source-bound 16-row kernel certificates prove relation class zero is exactly equality for all 57,600 ordered root pairs."},
                  "pub04_root_coordinate_eigen_source_binding": {
                      "check": root_coordinate_eigen_check,
                      "csv_sha256": sha(ROOT / "sources/PUB04/data/roots_doubled.csv"),
                      "assembly_sha256": sha(ROOT / "Continuance/SourcePairFiltering/RootCoordinateEigen.lean"),
                      "blocks": 15,
                      "scope": "Fifteen source-bound 16-row kernel certificates prove the graph neighbour sum equals 28 times each of eight doubled-coordinate signals for all roots."},
                  "pub04_root_first_table_source_binding": {
                      "check": root_first_table_check,
                      "csv_sha256": sha(ROOT / "sources/PUB04/data/roots_doubled.csv"),
                      "assembly_sha256": sha(ROOT / "Continuance/SourcePairFiltering/RootFirstTable.lean"),
                      "blocks": 15,
                      "scope": "Fifteen source-bound 16-row kernel certificates bind the level-28 coefficient row to doubled-root dot products on all ordered root pairs."},
                  "pub04_root_intersection_zero_source_binding": {
                      "check": root_intersection_zero_check,
                      "csv_sha256": root_csv_sha,
                      "assembly_sha256": sha(ROOT / "Continuance/SourcePairFiltering/RootIntersectionZeroRow.lean"),
                      "blocks": 15,
                      "scope": "Fifteen source-bound 16-column kernel certificates prove all five neighbour-intersection counts for every pair starting at root zero."},
                  "pub04_root_reflection_one_source_binding": {
                      "check": root_reflection_one_check,
                      "csv_sha256": root_csv_sha,
                      "lean_sha256": sha(ROOT / "Continuance/SourcePairFiltering/RootReflectionOne.lean"),
                      "scope": "The index-160 reflection array matches source coordinates; Lean checks involution, dot/relation preservation and one-row intersection transfer."},
                  "pub04_root_reflection_orbit_source_binding": {
                      "generators_check": root_reflection_generators_check,
                      "orbit_check": root_reflection_orbit_check,
                      "csv_sha256": root_csv_sha,
                      "orbit_lean_sha256": sha(ROOT / "Continuance/SourcePairFiltering/RootReflectionOrbit.lean"),
                      "scope": "Seven generated source-root reflections are checked by Lean for coordinate identities and relation preservation. Lean checks every one of 239 orbit parent steps and transports the kernel-checked root-zero neighbour table to all 240 roots."},
                  "pub04_intersection_exact_crosscheck": {
                      "check": root_intersection_exact_output,
                      "receipt_sha256": sha(ROOT / "verification/computations/PUB04-intersection-exact.json"),
                      "scope": "Independent exact Python scan of all 57,600 pairs and 3,225,600 neighbour memberships; uniformity is also proved in Lean by reflection transport."},
                  "pub04_reflection_exact_crosscheck": {
                      "check": root_reflection_exact_output,
                      "receipt_sha256": sha(ROOT / "verification/computations/PUB04-reflection-exact.json"),
                      "scope": "Independent exact Python scan: eight reflections preserve dots and reach all roots; all eight coordinate reflections and the transitive orbit transfer are checked in Lean."},
                  "computational_receipts": scientific,
                  "pub05_allocation_source_binding": allocation_binding,
                  "pub05_unnumbered_assertion_inventory": pub05_inventory,
                  "pub05_condition_number_certificate": {
                      "success": pub05_condition["success"],
                      "receipt_sha256": sha(ROOT / "verification/computations/PUB05-condition-rational.json"),
                      "evidence_level": pub05_condition["evidence_level"],
                      "scope": "Independent exact rational LDL and Rayleigh bracket for the 15-by-15 source matrix and printed 9.3191; Lean spectral interval is separately audited."},
                  "pub05_figure_provenance": {
                      "check": pub05_figure_check,
                      "receipt_sha256": sha(pub05_figures_path),
                      "scope": "Twenty hash checks across four calculated figures; distinct from Lean analytic proofs and measurements."},
                  "pub05_opening_pair_figure": pub05_opening_figure,
                  "pub05_projection_rounding_witness": projection_rounding,
                  "pub05_projection_runtime_certificates": projection_runtime,
                  "pub05_projection_input_tolerance_certificates": projection_tolerance,
                  "numbered_statement_bindings_checked": len(bindings),
                  "input_sha256": {str(p.relative_to(ROOT)): sha(p) for p in inputs},
                  "limitations": ["Statement correspondence is reviewed, not itself a formal theorem.",
                                  "All current numbered statements are Lean checked; independent specialist review remains open.",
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
