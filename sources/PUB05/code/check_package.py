#!/usr/bin/env python3
"""Read-only structural checks. Does not prove the science or authorize publication."""
from __future__ import annotations
import argparse
import hashlib
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]

def load(name: str):
    return json.loads((ROOT / name).read_text())

def sha(name: str) -> str:
    return hashlib.sha256((ROOT / name).read_bytes()).hexdigest()

def require(condition: bool, message: str) -> None:
    if not condition:
        raise ValueError(message)

def check(skip_manifest: bool = False) -> dict:
    claims = load('registry/claims.json')
    ids = {c['id'] for c in claims}
    require(len(ids) == len(claims), 'Duplicate claim identity')
    graph = {c['id']: c['depends_on'] for c in claims}
    seen, active = set(), set()
    def visit(node: str) -> None:
        require(node in graph, f'Missing dependency: {node}')
        require(node not in active, f'Dependency cycle at {node}')
        if node in seen:
            return
        active.add(node)
        for parent in graph[node]:
            visit(parent)
        active.remove(node)
        seen.add(node)
    for c in claims:
        visit(c['id'])
        require((ROOT / c['proof_file']).is_file(), f'Missing proof file for {c["id"]}')
        require(all(isinstance(n, int) and 1 <= n <= 32 for n in c['test_methods']),
                'Invalid test method pointer')
    parent = load('audit/parent_manuscript.json')
    require(parent['pdf_sha256'] == sha('Controlled_Two_Spin_Reconstruction_v0.1.pdf'), 'Stale parent PDF identity')
    require(parent['source_sha256'] == sha('source/paper.tex'), 'Stale parent source identity')
    require(parent['bib_sha256'] == sha('source/references.bib'), 'Stale bibliography identity')
    for name in ['audit/checks_normal.json', 'audit/checks_optimized.json']:
        run = load(name)
        require(run['passed'] and run['methods'] == 32, f'Unexpected result in {name}')
        for p, h in run['source_sha256'].items():
            require(h == sha('code/'+p), f'Stale execution for {p}')
    old = load('audit/inherited_selected.json')
    require(old['passed'] and old['selected_methods'] == 18 and old['unchanged'], 'Inherited replay mismatch')
    for p, h in old['source_hashes_before'].items():
        require(h == sha('provenance/pass06/src/'+p), f'Ancestor changed: {p}')
    for fig in load('registry/figures.json'):
        require(set(fig['claims']) <= ids, 'Missing figure claim')
        require(sha(fig['data_file']) == fig['data_sha256'], 'Stale figure data')
        require(sha(fig['generator']) == fig['generator_sha256'], 'Stale figure generator')
        for value in fig['outputs'].values():
            require(sha(value['path']) == value['sha256'], 'Changed figure output')
    status = load('audit/publication_status.json')
    for key in ['published','submitted','github_push','zenodo_deposition','external_peer_review','final_author_approval']:
        require(status[key] is False, f'Unexpected status promotion: {key}')
    source = (ROOT/'source/paper.tex').read_text()
    results = re.findall(r'\\begin\{(?:theorem|lemma|proposition|corollary)\}', source)
    proofs = re.findall(r'\\begin\{proof\}', source)
    require(len(results) == len(proofs) == 10, 'Numbered result/proof count changed')
    fonts = [str(p.relative_to(ROOT)) for p in ROOT.rglob('*')
             if p.is_file() and p.suffix.lower() in {'.ttf','.otf','.woff','.woff2','.pfb','.ttc'}]
    require(not fonts, 'Font binaries may not be distributed')
    for stem in ['paper','supplement']:
        text = (ROOT/f'audit/{stem}_final.log').read_text()
        forbidden = ['Overfull \\hbox','Overfull \\vbox','Missing character:',
                     'There were undefined references','undefined citations']
        require(not any(term in text for term in forbidden), f'Unresolved build diagnostic: {stem}')
    count = 0
    if not skip_manifest:
        listed = set()
        for line in (ROOT/'SHA256SUMS').read_text().splitlines():
            digest, name = line.split('  ',1)
            path = Path(name)
            require(not path.is_absolute() and '..' not in path.parts, 'Unsafe manifest path')
            require(name not in listed, 'Duplicate manifest member')
            require(sha(name) == digest, f'Manifest mismatch: {name}')
            listed.add(name);count += 1
        actual = {str(p.relative_to(ROOT)) for p in ROOT.rglob('*')
                  if p.is_file() and '__pycache__' not in p.parts and p.name != 'SHA256SUMS'}
        require(listed == actual, 'Unlisted or missing package files')
    return {'passed': True, 'claim_records': len(claims), 'numbered_results': len(results),
            'proofs': len(proofs), 'figures': 4, 'manifest_checked': not skip_manifest,
            'manifest_entries': count, 'scope': 'Structural consistency and byte checks only; not scientific approval'}

if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--skip-manifest', action='store_true')
    args = parser.parse_args()
    print(json.dumps(check(args.skip_manifest), indent=2))
