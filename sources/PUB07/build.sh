#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")"
command -v pdflatex >/dev/null || { echo 'pdfLaTeX is required.' >&2; exit 1; }
command -v python3 >/dev/null || { echo 'Python 3 is required.' >&2; exit 1; }
python3 verification_checks.py
for pass in 1 2 3; do
  pdflatex -interaction=nonstopmode -halt-on-error Reciprocal_Radiation_Consistency_v1_4_1.tex > "build-pass-${pass}.txt"
done
printf 'Built Reciprocal_Radiation_Consistency_v1_4_1.pdf. Render and inspect after any source change.\n'
