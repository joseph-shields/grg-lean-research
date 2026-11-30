#!/usr/bin/env python3
"""Render the proof walkthroughs with the existing local MathJax bundle."""
import hashlib
import html
import json
import re
import subprocess
from pathlib import Path

import markdown

ROOT = Path(__file__).resolve().parents[1]
DEST = ROOT / 'verification/proof-preview'


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def main():
    DEST.mkdir(exist_ok=True)
    template = (ROOT / 'verification/reading-preview/PUB01-carry.html').read_text().split('<body>', 1)[0].replace('max-width:1040px', 'max-width:880px')
    files = []
    sources = set((ROOT / 'docs').glob('PUB?? - *proof*.md'))
    sources.update((ROOT / 'docs').glob('PUB?? - *audit.md'))
    sources.update((ROOT / 'docs').glob('PUB?? - *contracts.md'))
    sources.update((ROOT / 'docs').glob('PUB?? - Supporting claims and evidence.md'))
    sources.update((ROOT / 'docs').glob('PUB?? - Unnumbered assertions inventory.md'))
    sources.add(ROOT / 'docs/PUB04 - Calibrated phase readout algebra.md')
    sources.add(ROOT / "docs/Seven-paper Reader's Guide.md")
    for source in sorted(sources):
        text = source.read_text()
        text = re.sub(r'\[\[([^]\n]+)\]\]', lambda m: m[1].split('|')[-1], text)
        expressions = []
        def protect(match):
            expressions.append(match[0])
            return f'CONTINUANCEMATH{len(expressions)-1}TOKEN'
        text = re.sub(r'\$\$[\s\S]*?\$\$|(?<!\$)\$(?!\$)[^$\n]+\$', protect, text)
        body = markdown.markdown(text, extensions=['tables', 'fenced_code'])
        for index, expression in enumerate(expressions):
            body = body.replace(f'CONTINUANCEMATH{index}TOKEN', html.escape(expression))
        output = DEST / (source.stem + '.html')
        header = re.sub(r'<title>.*?</title>', '<title>' + html.escape(source.stem) + '</title>', template)
        output.write_text(header + '<body>' + body + '</body></html>')
        result = subprocess.run([
            '/usr/bin/chromium', '--headless', '--no-sandbox', '--disable-gpu',
            '--allow-file-access-from-files', '--virtual-time-budget=10000', '--dump-dom',
            output.as_uri()], text=True, capture_output=True, timeout=45)
        dom = output.with_suffix('.dom.html')
        dom.write_text(result.stdout)
        dom.with_suffix('.log').write_text(result.stderr)
        ready = 'data-math-ready="true"' in result.stdout
        errors = re.findall(r'<g\b[^>]*data-mml-node="merror"|<mtext\b[^>]*mathcolor="red"', result.stdout)
        row = {'source':str(source), 'source_sha256':sha(source), 'preview':str(output),
               'math_expressions':len(expressions), 'chromium_exit':result.returncode,
               'math_ready':ready, 'math_error_count':len(errors)}
        files.append(row)
        if result.returncode or not ready or errors:
            raise RuntimeError(f'Preview failed: {row}')
    receipt = {'renderer':f'Python Markdown {markdown.__version__}',
               'mathjax_version':'3.2.2', 'mathjax_sha256':sha(ROOT / 'verification/mathjax-3.2.2-tex-svg.js'),
               'files':files, 'success':True,
               'limitation':'Standalone rendering; actual Obsidian visual QA remains separate.'}
    (DEST / 'render-receipt.json').write_text(json.dumps(receipt,indent=2)+'\n')
    print(f'PASS: {len(files)} proof previews, math ready and no reported math errors.')


if __name__ == '__main__':
    main()
