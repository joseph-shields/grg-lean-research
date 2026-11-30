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
    "PUB04": (
        "The model uses the specified 240-root graph, a linear spatial field response "
        "and nonnegative source preparations. Lean checks the graph, its spectral "
        "projectors and kinetic factors.\n\n"
        "Current authoritative working Proposition 2.1 (0.1g) states the concrete "
        "distributional point Green matrix and pointwise uniqueness only for a "
        "same-source difference that is globally continuous and decays to zero. "
        "Lean checks the point-source identity, screened sectors, weak harmonic "
        "mollifier and maximum-principle step, and pointwise matrix conclusion. "
        "The following global L¹ theorem is separate and concludes equality almost "
        "everywhere. Arbitrary distributional competitors and arbitrary pointwise "
        "representatives are outside those statements. The regular-source action "
        "variation has a separate compact-test Lean proof under explicit "
        "integrability conditions.\n\n"
        "The source geometry, positive fixed-marginal preparations, sharp contrast, "
        "finite pinning and two-distance ideal response have checked proofs below. "
        "Experimental source realization and independent physical review remain open."
    ),
    "PUB05": "Positive unit-trace two-qubit states, known isotropic exchange, fixed first-spin pre-rotations and repeated-copy first-spin readout. Each minimum and bound uses this measurement contract.",
    "PUB06": "A fixed leading stationary quadrupole with separated, normalised secular readings. Noise, calibration and nuisance assumptions are stated for each statistical result.",
    "PUB07": "Whole-history radiation in the stated FLRW model, positive parameters and a specified reciprocal matching prescription. The incompatibility is conditional on those exact requirements.",
}

PROOFS = {
    "PUB01": ["PUB01 - Supporting claim inventory", "PUB01 - Source sweep and verification claims", "PUB01 - Quotient and remainder proofs", "PUB01 - Canonical division and state distinction proof", "PUB01 - Word arithmetic and reflection proof", "PUB01 - Polynomial state-law proof", "PUB01 - State-law table and onset examples proof", "PUB01 - Prime-power transient proof", "PUB01 - Trajectory merging and image proof", "PUB01 - Unit-base shell cycles proof", "PUB01 - First-valid-step proof", "PUB01 - Component mirror synchronization proof", "PUB01 - Local mirror conditions and examples proof", "PUB01 - Normalized fraction and additive maps proof", "PUB01 - Affine and graph centralizers proof", "PUB01 - Unimodular pair transformations proof", "PUB01 - Word resolution and joint recovery proof", "PUB01 - Word bins and balance proof", "PUB01 - Word and joint reading examples proof", "PUB01 - Modulo 1553 orbit and language proof", "PUB01 - Finite word-history lift proof", "PUB01 - Encoding descent proof", "PUB01 - Finite partition-refinement proof", "PUB01 - Projected block graph proof", "PUB01 - Finite carrier word growth proof", "PUB01 - Future equivalence proof",
              "PUB01 - Carry transfer proof", "PUB01 - Signed carry and shift operator proof", "PUB01 - Modulo 89 carry example proof", "PUB01 - Binary 65 spectral mirror proof", "PUB01 - Periodic digit inverse and decimation proof", "PUB01 - Eventually periodic series and endpoint proof", "PUB01 - De Bruijn graph and binary examples proof", "PUB01 - Continuing prefixes and real values proof",
              "PUB01 - Invertible sliding-word transfer proof",
              "PUB01 - Quadratic carrier proofs",
              "PUB01 - Polynomial quotient proof", "PUB01 - Quadratic evaluation and scalar fibres proof", "PUB01 - Complementary roots and signed readings proof", "PUB01 - Dual recovery proof"],
    "PUB02": ["PUB02 - Recurrence and sampling proof", "PUB02 - Scheduled recovery proof",
              "PUB02 - Fast doubling implementation proof", "PUB02 - Labelled schedule and replay proof",
              "PUB02 - Bezout loop implementation proof",
              "PUB02 - Validated exact recovery wrapper proof",
              "PUB02 - Exact recovery control-flow audit",
              "PUB02 - Exact recovery outcome proof",
              "PUB02 - Typed input validation proof",
              "PUB02 - Sorted labelled recovery bridge proof",
              "PUB02 - Distance helper rank search proof",
              "PUB02 - Distance bucket and witness proof",
              "PUB02 - Trial division implementation proof",
              "PUB02 - Optimal distance runner proof",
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
              "PUB03 - Reversed rotation proof",
              "PUB03 - Local Lorentzian realization proof",
              "PUB03 - One-channel perturbation bounds proof",
              "PUB03 - Simultaneous-data spectral bound proof",
              "PUB03 - Finite sampling and stability proof"],
    "PUB04": ["PUB04 - Spectral Green function proof",
              "PUB04 - Green admissibility and equality contracts",
              "PUB04 - Weak harmonic decay proof map",
              "PUB04 - Compact-test density bridge proof",
              "PUB04 - Tempered matrix-sector projection proof",
              "PUB04 - Balanced fixed-marginal sector filter proof",
              "PUB04 - General projector filter proof",
              "PUB04 - Unnumbered assertions inventory",
              "PUB04 - Class preparation and exact inverse proof",
              "PUB04 - Root intersection symmetry proof",
              "PUB04 - Individually pure preparations proof",
              "PUB04 - Largest cancelling contrast proof",
              "PUB04 - Spectral preservation under finite pinning proof",
              "PUB04 - Pinning endpoint profiles proof",
              "PUB04 - Single-defect eigenstate proof",
              "PUB04 - Amplitude drift rate proof",
              "PUB04 - Fixed-sector force proof",
              "PUB04 - Calibrated phase readout algebra",
              "PUB04 - Fixed finite-source range preservation proof",
              "PUB04 - Deterministic two-distance error bound proof",
              "PUB04 - Class allocation and covariance proof",
              "PUB04 - Preparation leakage bound proof",
              "PUB04 - Range residuals and kinetic extension proof"],
    "PUB05": ["PUB05 - Free first-spin readout class proof",
              "PUB05 - Swap-sector energies proof",
              "PUB05 - Opposite-phase contrast proof",
              "PUB05 - Opening mixed-state pair proof",
              "PUB05 - Pure complex-phase pair proof",
              "PUB05 - Hermitian positivity radius proof",
              "PUB05 - Coordinate half-turn rank proof",
              "PUB05 - Condition number certificate",
              "PUB05 - Unnumbered assertions inventory",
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
    "PUB06": ["PUB06 - Unnumbered assertions inventory",
              "PUB06 - Opening diagonal example proof",
              "PUB06 - Mixed plane and apsidal ranks proof",
              "PUB06 - Tangential gradient proof",
              "PUB06 - Rank table and figure data audit",
              "PUB06 - Normalized secular channels proof",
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
              "PUB07 - Conditional incompatibility proof",
              "PUB07 - Signed critical bridge proof",
              "PUB07 - Subcritical turning proof",
              "PUB07 - Supercritical source formula proof",
              "PUB07 - Alternative normalization proof",
              "PUB07 - Local signed continuation proof",
              "PUB07 - Reciprocal dust and fluid powers proof",
              "PUB07 - Global branch conformal pullback proof",
              "PUB07 - Old conformal coordinate proof",
              "PUB07 - Old conformal image inverse proof",
              "PUB07 - Old conformal endpoint derivative proof",
              "PUB07 - Global old and local signed correspondence proof",
              "PUB07 - Supporting claims and evidence"],
}


def main():
    registry = json.loads((ROOT / "claim-registry.json").read_text())
    docs = ROOT / "docs"
    docs.mkdir(exist_ok=True)
    index = ["# Continuance — proof packages", "",
             "Choose a paper, then follow its model, results, proofs and evidence.",
             "Start with the [[Seven-paper Reader's Guide|plain-language reader's guide]] for the question, result and boundary of each paper.", "",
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
            body[4:4] = ["All current numbered results are Lean checked. Registered supporting claims",
                          "are tracked separately; unregistered examples and independent review",
                          "remain paper-level gates.", ""]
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
            checked_supporting = sum(
                r["formal_status"] == "lean_checked"
                for r in registry["supporting_results"] if r["paper"] == paper
            )
            body += ["## Supporting claims", "",
                     f"[[PUB03 - Supporting claims and evidence|Supporting claim map]] records {checked_supporting} source-bound,",
                     "Lean-checked supporting claims outside the eleven numbered results.",
                     "[[PUB03 - Unnumbered assertions inventory|Source-line inventory]] separates the other mathematical clauses, calculated figures and physical premises.",
                     "The three saved calculated figures have distinct source-hashed finite audits;",
                     "paper-level review is still open.", ""]
        if paper == "PUB04":
            body += ["## Supporting claims", "",
                     "[[PUB04 - Unnumbered assertions inventory|Source-line inventory]] links the checked supporting mathematics to the manuscript clauses.",
                     "[[PUB04 - Static action variation proof|The static quadratic action]] now has a compact-test variational proof for the exact displayed operator, with its integrability and source-regularity boundaries explicit.",
                     "[[PUB04 - Finite variance example audit|The printed R=0.2 variance example]] has a separate source-hashed high-precision calculation.",
                     "Physical source preparation, calibration and the distributional point-source Green statement remain distinct.", ""]
        if paper == "PUB05":
            body += ["## Supporting claims", "",
                     "[[PUB05 - Explicit fifteen-mean inverse proof#Supporting claim: why fifteen scalar means are necessary|Fifteen scalar linear-mean lower bound]] is Lean checked separately from Theorem 5.1.", "",
                     "[[PUB05 - Supporting claims and evidence|Expanded supporting-claim map]] tracks the checked preparation, confidence, physical residual-neighborhood, deletion-rank and allocation certificates",
                     "and the checked exact spectral algorithm with its quantitative numerical-admission contract.",
                     "[[PUB05 - Unnumbered assertions inventory|Source-line inventory]] separates checked exact printed instances, finite computations and physical premises.",
                     f"The dated 0.1d companion reports eight supporting claims at issue; the live registry now has {sum(r['paper'] == 'PUB05' for r in registry['supporting_results'])}, including the later opposite-phase contrast, swap-sector energies, opening mixed-state pair, pure phase pair, Hermitian positivity radius and coordinate half-turn rank.",
                     "[[PUB05 - Condition number certificate|The printed 9.3191 condition-number decimal]] has a source-bound Lean interval proof and an independent exact rational computational check.", ""]
            body += ["## Figure evidence", "",
                     "All four images are calculated model illustrations. The source registry binds their saved CSVs, generator and PDF/SVG/PNG outputs; the 20-hash provenance check passed (`verification/PUB05-figure-provenance-2026-10-20.json`). The analytic status of each plotted claim is separate from its finite samples.", "",
                     "| Figure | Saved data | Analytic status |",
                     "| --- | --- | --- |",
                     "| [[PUB05-fourth_preparation.png\\|Opening mixed-state pair]] | `data/hidden_pair.csv` | [[PUB05 - Opening mixed-state pair proof\\|Exact pair and physical histories Lean checked; 241 rows cross-checked]] |",
                     "| [[PUB05-angle_sensitivity.png\\|Angle sensitivity]] | `data/angle_sensitivity.csv` | [[PUB05 - Common-angle sensitivity spectrum proof\\|Exact spectrum checked]] |",
                     "| [[PUB05-calibration_control.png\\|Calibration control]] | `data/calibration_control.csv` | [[PUB05 - Calibration error bound proof\\|General bound checked]]; plotted perturbation computed |",
                     "| [[PUB05-shot_allocation.png\\|Shot allocation]] | `data/measurement_schedule.csv` | [[PUB05 - Minimax allocation proof\\|Continuous optimum checked]]; rounded design separately certified |", ""]
        if paper == "PUB06":
            body += ["## Figure evidence", "",
                     "The four plots are calculated model illustrations, not observations. Their CSV inputs,",
                     "generator and PDF/SVG/PNG hashes are in `sources/PUB06/registry/figures.json`.",
                     "The linked Lean proofs establish the analytic claims; the plotted samples retain",
                     "their separate finite-computation status. A 20-file provenance hash check passed",
                     "(`verification/PUB06-figure-provenance-2026-10-20.json`).",
                     "[[PUB06 - Rank table and figure data audit|The saved CSV audit]] checks the printed endpoints, ranks and calculated controls separately.", "",
                     "| Figure | Saved data | Analytic proof |",
                     "| --- | --- | --- |",
                     "| Two-plane conditioning | `data/two_full_angle.csv` | [[PUB06 - Two-orbit sensitivity proof\\|Five-value spectrum and optimum]] |",
                     "| Plane information | `data/information_spectra.csv` | [[PUB06 - Plane-turn null space proof\\|Perpendicular null space]] and [[PUB06 - Isotropic plane-turn reconstruction proof\\|balanced inverse]] |",
                     "| Lost orbits | `data/erasure_spectra.csv` | [[PUB06 - Orbit-record erasure proof\\|Retained-set boundary]] |",
                     "| Reversed pairs | `data/reversed_pair_control.csv` | [[PUB06 - Matched orientation separation proof\\|Common-rotation cancellation]] |", ""]
        body += [
                 "The supplied source package includes mathematical checks and archived execution records.",
                 "Fresh checks must state the input domain, method, environment and result. Exact certificates,",
                 "certified bounds and numerical simulations receive distinct evidence labels.", "",
                 "## Navigation", "", "[[00 - Proof Packages|All seven proof packages]] · [[00 - Papers Index|Manuscript index]] · [[Proof standard|Evidence labels]] · [[Seven-paper language audit|Language audit]]", ""]
        (docs / f"{paper} - Proof Package.md").write_text("\n".join(body))
    index += ["", "## Coverage standard", "",
              f"The current working inventory has {sum(r['formal_status'] == 'lean_checked' for r in registry['results'])} numbered and {sum(r['formal_status'] == 'lean_checked' for r in registry['supporting_results'])} registered supporting claims Lean checked.",
              "Additional unnumbered derivations, algorithms and examples may still require inventory;",
              "independent specialist and physical review remain separate gates.", "",
              "Each accepted formal result must match its manuscript statement, build successfully and pass",
              "the transitive axiom audit under the documented foundations.", "",
              "**Manuscripts:** [[00 - Papers Index]]. **Reader's guide:** [[Seven-paper Reader's Guide]]. **Open gates:** [[00 - Coverage and open gates]]. **Current prose check:** [[Seven-paper language audit]].", ""]
    (docs / "00 - Proof Packages.md").write_text("\n".join(index))
    link = READING / "Proof Packages"
    if not link.exists() and not link.is_symlink():
        link.symlink_to(docs, target_is_directory=True)
    if link.resolve() != docs:
        raise RuntimeError("Obsidian proof-package folder points elsewhere")
    print("Rendered seven proof-package indexes and their collection index.")


if __name__ == "__main__":
    main()
