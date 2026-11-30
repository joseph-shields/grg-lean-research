#!/usr/bin/env python3
"""Render short paper indexes from the claim registry."""

import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
READING = Path("/home/joe/Work/Continuance_Papers_Obsidian")

MODELS = {
    "PUB01": "Integer quotient–remainder updates with a declared base, modulus and canonical remainder. Future-state results use explicitly specified deterministic updates and readouts.",
    "PUB02": "A two-register modular recurrence, a fixed scalar sensor and known acquisition times. Substitution and erasure budgets are integer counts.",
    "PUB03": "A twice differentiable positive-definite Gram history and a constant skew relative-motion record on the stated interval. The reconstruction concerns invertible Jacobi motions.",
    "PUB04": "The specified root graph, linear field response and admissible nonnegative source preparations. Finite-source claims require fixed profiles and their stated separation conditions.",
    "PUB05": "Positive unit-trace two-qubit states, known isotropic exchange, fixed first-spin pre-rotations and repeated-copy first-spin readout. Each minimum and bound uses this measurement contract.",
    "PUB06": "A fixed leading stationary quadrupole with separated, normalised secular readings. Noise, calibration and nuisance assumptions are stated for each statistical result.",
    "PUB07": "Whole-history radiation in the stated FLRW model, positive parameters and a specified reciprocal matching prescription. The incompatibility is conditional on those exact requirements.",
}

PROOFS = {
    "PUB01": ["PUB01 - Quotient and remainder proofs", "PUB01 - Polynomial state-law proof", "PUB01 - First-valid-step proof", "PUB01 - Component mirror synchronization proof", "PUB01 - Word resolution and joint recovery proof", "PUB01 - Projected block graph proof", "PUB01 - Future equivalence proof",
              "PUB01 - Carry transfer proof",
              "PUB01 - Invertible sliding-word transfer proof",
              "PUB01 - Quadratic carrier proofs",
              "PUB01 - Polynomial quotient proof", "PUB01 - Dual recovery proof"],
    "PUB02": ["PUB02 - Recurrence and sampling proof", "PUB02 - Scheduled recovery proof",
              "PUB02 - Lag reduction proof", "PUB02 - Sensor recovery proof",
              "PUB02 - Sampling directions proof", "PUB02 - Prime support reduction proof",
              "PUB02 - State separation proof", "PUB02 - Prime powers and separation proof",
              "PUB02 - Optimal schedule proof", "PUB02 - Optimal schedule characterization proof",
              "PUB02 - Damage correction proof", "PUB02 - Complete period table proof",
              "PUB02 - Decoder contract proof", "PUB02 - Symbol rate proof"],
    "PUB03": ["PUB03 - Conserved motion pairing proof", "PUB03 - Complete inverse proof",
              "PUB03 - Motion ambiguity proof", "PUB03 - Material tide and spectrum proof",
              "PUB03 - Covariance proof", "PUB03 - Sharp trace minimum proof",
              "PUB03 - Equal shapes and tidal focusing proof",
              "PUB03 - Local Lorentzian realization proof",
              "PUB03 - One-channel perturbation bounds proof",
              "PUB03 - Simultaneous-data spectral bound proof",
              "PUB03 - Finite sampling and stability proof"],
    "PUB04": ["PUB04 - Spectral Green function proof",
              "PUB04 - Balanced fixed-marginal sector filter proof",
              "PUB04 - Class preparation and exact inverse proof",
              "PUB04 - Individually pure preparations proof",
              "PUB04 - Largest cancelling contrast proof",
              "PUB04 - Spectral preservation under finite pinning proof",
              "PUB04 - Fixed finite-source range preservation proof",
              "PUB04 - Deterministic two-distance error bound proof",
              "PUB04 - Class allocation and covariance proof",
              "PUB04 - Preparation leakage bound proof",
              "PUB04 - Range residuals and kinetic extension proof"],
    "PUB05": ["PUB05 - Free first-spin readout class proof",
              "PUB05 - Angle-resolved hidden direction proof",
              "PUB05 - Four pre-rotations proof",
              "PUB05 - Explicit fifteen-mean inverse proof",
              "PUB05 - Common-angle sensitivity spectrum proof",
              "PUB05 - Orthogonal-axis sensitivity optimum proof",
              "PUB05 - Calibration error bound proof",
              "PUB05 - Physical projection proof",
              "PUB05 - Minimax allocation proof",
              "PUB05 - Linear consistency and residual covariance proof",
              "PUB05 - Product stationarity and singlet preparation proof",
              "PUB05 - Finite-shot confidence proof",
              "PUB05 - Physical residual blind spot proof",
              "PUB05 - Single-row deletion rank proof",
              "PUB05 - Allocation numerical certificates proof",
              "PUB05 - Spectral simplex projection proof",
              "PUB05 - Numerical projection certificates proof",
              "PUB05 - Runtime projection certificate proof",
              "PUB05 - Hermitian input tolerance proof"],
    "PUB06": ["PUB06 - Normalized secular channels proof",
              "PUB06 - Positive-source realization proof",
              "PUB06 - Plane-turn null space proof",
              "PUB06 - Two full orbital readings proof",
              "PUB06 - Two-orbit sensitivity proof",
              "PUB06 - Isotropic plane-turn reconstruction proof",
              "PUB06 - Orbit-record erasure proof",
              "PUB06 - Triple orientation classes proof",
              "PUB06 - Matched orientation separation proof",
              "PUB06 - Nuisance removal and rank proof",
              "PUB06 - Calibration and reconstruction error proof"],
    "PUB07": ["PUB07 - Endpoint criterion proof",
              "PUB07 - Conditional incompatibility proof"],
}


def main():
    registry = json.loads((ROOT / "claim-registry.json").read_text())
    docs = ROOT / "docs"
    docs.mkdir(exist_ok=True)
    index = ["# Continuance — proof packages", "",
             "Choose a paper, then follow its model, results, proofs and evidence.", "",
             "| Paper | Numbered results | Lean coverage |", "| --- | --- | --- |"]
    for paper in MODELS:
        claims = [r for r in registry["results"] if r["paper"] == paper]
        note = next((READING / "Papers").glob(paper + "*.md"))
        title = note.stem.split(" - ", 1)[1]
        complete = sum(r["formal_status"] == "lean_checked" for r in claims)
        partial = sum(r["formal_status"] == "partially_formalised" for r in claims)
        summary = f"{complete} complete; {partial} partial; {len(claims) - complete - partial} pending"
        index.append(f"| [[{paper} - Proof Package\\|{paper} — {title}]] | {len(claims)} | {summary} |")
        body = [f"# {paper} — {title}", "", f"**Formal coverage:** {summary}.", "",
                f"**Manuscript:** [[{note.stem}]].", "", "## Model and scope", "",
                MODELS[paper], "", "The manuscript gives the full definitions. Each result retains its own hypotheses.", "",
                "## Readable proof explanations", ""]
        if complete == len(claims):
            body[4:4] = ["All numbered results are Lean checked. Supporting claims, examples,",
                          "algorithms and independent review remain separate paper-level gates.", ""]
        body += ["- [[" + name + "]]" for name in PROOFS.get(paper, [])]
        if paper not in PROOFS:
            body += ["Step-by-step formal correspondence is pending for this paper."]
        working_pdf_note = docs / f"{paper} - Working PDF and build evidence.md"
        if working_pdf_note.exists():
            body += ["", "## Working edition PDFs", "",
                     f"[[{working_pdf_note.stem}|Open the working PDFs and their build evidence]].",
                     "Its edition and proof status are stated on that page."]
        body += ["", "## Results", "", "| Result | Statement | Formal proof |", "| --- | --- | --- |"]
        for claim in claims:
            label = {"pending": "Pending", "lean_checked": "Lean checked", "partially_formalised": "Partial"}[claim["formal_status"]]
            heading = f"{claim['kind'].title()} {claim['display_number']} — {claim['title']}"
            body.append(f"| {claim['display_number']} | [[{note.stem}#{heading}\\|{claim['title']}]] | {label} |")
        body += ["", "## Inspecting the formal proofs", "",
                 "Verified declarations and remaining subclaims are listed by result in `claim-registry.json`.",
                 "Fresh receipts live in `verification/`. An unfinished subclaim keeps the parent result partial.", "",
                 "## Computational evidence", ""]
        for optimization in (0, 1):
            receipt = ROOT / "verification/computations" / f"{paper}-opt{optimization}.json"
            if receipt.exists():
                evidence = json.loads(receipt.read_text())
                result = "passed" if evidence["success"] else "FAILED"
                body += [f"Fresh supplied-suite run: {evidence['method_count']} methods {result}; "
                         f"Python optimization {optimization}.",
                         "Receipt: " + chr(96) + "verification/computations/" + receipt.name + chr(96) + ".", ""]
        if paper == "PUB07":
            receipt = ROOT / "verification/computations/PUB07/verification_results.json"
            if receipt.exists():
                evidence = json.loads(receipt.read_text())
                body += [f"Fresh symbolic check: {evidence['passed']} of {evidence['total']} specified groups passed.",
                         "Receipt: " + chr(96) + "verification/computations/PUB07/verification_results.json" + chr(96) + ".", ""]
        if paper == "PUB02":
            body += ["## Supporting claims", "",
                     "[[PUB02 - Supporting claims and evidence|Claim-by-claim evidence map]] tracks the worked examples,",
                     "algorithm statements and checks outside the eleven numbered results.", ""]
        if paper == "PUB03":
            body += ["## Supporting claims", "",
                     "[[PUB03 - Supporting claims and evidence|Supporting claim map]] tracks mathematical obligations",
                     "outside the eleven numbered results; the inventory is still being expanded.", ""]
        if paper == "PUB05":
            body += ["## Supporting claims", "",
                     "[[PUB05 - Explicit fifteen-mean inverse proof#Supporting claim: why fifteen scalar means are necessary|Fifteen scalar linear-mean lower bound]] is Lean checked separately from Theorem 5.1.", "",
                     "[[PUB05 - Supporting claims and evidence|Expanded supporting-claim map]] tracks the checked preparation, confidence, physical residual-neighborhood, deletion-rank and allocation certificates",
                     "and the checked exact spectral algorithm with its quantitative numerical-admission contract.",
                     "Source and supplement review remains open beyond the ten numbered results.", ""]
        body += [
                 "The supplied source package includes mathematical checks and archived execution records.",
                 "Fresh checks must state the input domain, method, environment and result. Exact certificates,",
                 "certified bounds and numerical simulations receive distinct evidence labels.", "",
                 "## Navigation", "", "[[00 - Proof Packages|All seven proof packages]] · [[00 - Papers Index|Manuscript index]] · [[Proof standard|Evidence labels]]", ""]
        (docs / f"{paper} - Proof Package.md").write_text("\n".join(body))
    index += ["", "## Coverage standard", "",
              "The numbered results are the initial inventory. Supporting derivations, compound subclaims,",
              "algorithms and counterexamples also require coverage before an entire paper is complete.", "",
              "Each accepted formal result must match its manuscript statement, build successfully and pass",
              "the transitive axiom audit under the documented foundations.", "",
              "**Manuscripts:** [[00 - Papers Index]].", ""]
    (docs / "00 - Proof Packages.md").write_text("\n".join(index))
    link = READING / "Proof Packages"
    if not link.exists() and not link.is_symlink():
        link.symlink_to(docs, target_is_directory=True)
    if link.resolve() != docs:
        raise RuntimeError("Obsidian proof-package folder points elsewhere")
    print("Rendered seven proof-package indexes and their collection index.")


if __name__ == "__main__":
    main()
