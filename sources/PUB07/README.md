# A global consistency test for reciprocal radiation cosmologies
## Focused Research Paper 1.4.1 — abstract-only update

The mathematical body is unchanged from v1.4. The new abstract brings the exact local branch exchange into the summary.

## Read

- `Reciprocal_Radiation_Consistency_v1_4_1.pdf`: revised manuscript (11 pages).
- `SOURCE_NOTES.md`: primary-source notes including the new Eddington and Camara da Silva checks.
- `BRANCH_EXCHANGE_CHECK.md`: detailed branch-exchange calculation retained from v1.4.
- `CHANGELOG.md` and `abstract_only.patch`: exact scope of the update.

## Reproduce the symbolic checks

Use Python 3 in a virtual environment:

```sh
python3 -m venv .venv
. .venv/bin/activate
python3 -m pip install -r requirements.txt
python3 verification_checks.py
```

Expected output: `34/34 scoped checks passed.` The script writes `verification_results.json` next to itself. It is unchanged from v1.4; its internal version label has intentionally not been altered.

## Build the paper

With pdfLaTeX and the packages used by the supplied styles installed:

```sh
bash build.sh
```

Render and inspect after changing the source. No font files are bundled.

## Scope

These checks verify their stated algebra, not generic CCC, observational realization, exhaustive priority or formal peer-review acceptance. The global endpoint proof is given analytically in the paper.

The earlier extended reconstruction manuscript is not duplicated in this small update package. Its existing files and the original v1.4 package remain unchanged.
