#!/usr/bin/env python3
"""Read-only integrity and reference checks; not a proof or release approval."""
from __future__ import annotations
import argparse
import ast
import hashlib
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]

def require(value: bool, message: str) -> None:
    if not value:
        raise ValueError(message)

def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()

def load(path: str):
    return json.loads((ROOT/path).read_text())

def check(skip_manifest: bool = False) -> dict:
    claims = load('registry/claims.json')
    ids = {x['id'] for x in claims}
    require(len(ids)==len(claims)==10, 'Claim identity count changed')
    graph = {x['id']:x['depends_on'] for x in claims}
    visited, active = set(), set()
    def visit(key: str) -> None:
        require(key in graph, 'Missing dependency '+key)
        require(key not in active, 'Dependency cycle '+key)
        if key in visited:
            return
        active.add(key)
        for parent in graph[key]:
            visit(parent)
        active.remove(key); visited.add(key)
    text=(ROOT/'source/paper.tex').read_text()
    for claim in claims:
        visit(claim['id'])
        require('{'+claim['tex_label']+'}' in text, 'Missing theorem locator')
        require(all(isinstance(x,int) and 1<=x<=34 for x in claim['test_methods']), 'Test locator out of range')
        require((ROOT/claim['proof_file']).is_file(), 'Missing proof file')
    result_count=len(re.findall(r'\\begin\{(?:theorem|proposition|lemma|corollary)\}', text))
    proof_count=len(re.findall(r'\\begin\{proof\}', text))
    require(result_count==proof_count==10, 'Result/proof environment count changed')
    for mode in ['normal','optimized']:
        run=load(f'audit/execution_{mode}.json')
        require(run['success'] and run['count']==34 and not run['failures'] and not run['errors'], 'Unexpected scientific execution record')
        for path, sha in run['source_hashes'].items():
            require(digest(ROOT/path)==sha, 'Stale execution source '+path)
    old=load('audit/inherited_selected.json')
    require(old['success'] and old['count']==21 and old['unchanged'], 'Inherited replay status mismatch')
    for path, sha in old['source_hashes_before'].items():
        require(digest(ROOT/'provenance/pass07/src'/path)==sha, 'Ancestor source changed')
    for item in load('registry/preserved_sources.json'):
        require(digest(ROOT/item['path'])==item['sha256'], 'Preserved input mismatch '+item['path'])
    parent=load('audit/parent_manuscript.json')
    require(parent['pdf_sha256']==digest(ROOT/'Orbital_Quadrupole_Recovery_v0.1.pdf'), 'Parent PDF identity stale')
    require(parent['source_sha256']==digest(ROOT/'source/paper.tex'), 'Parent source stale')
    require(parent['bib_sha256']==digest(ROOT/'source/references.bib'), 'Bibliography stale')
    require(parent['pdf_sha256'] in (ROOT/'source/parent_identity.tex').read_text(), 'Supplement parent identity stale')
    for fig in load('registry/figures.json'):
        require(set(fig['claims'])<=ids, 'Figure has undefined claim')
        require(digest(ROOT/fig['data_file'])==fig['data_sha256'], 'Figure data changed')
        require(digest(ROOT/fig['generator'])==fig['generator_sha256'], 'Figure generator changed')
        for item in fig['outputs'].values():
            require(digest(ROOT/item['path'])==item['sha256'], 'Figure output changed')
    status=load('audit/publication_status.json')
    for key in ['published','submitted','github_push','zenodo_deposition','external_peer_review','final_author_approval','local_pc_reproduction']:
        require(status[key] is False, 'Unexpected status promotion '+key)
    for stem in ['paper','supplement']:
        log=(ROOT/f'audit/{stem}_final.log').read_text()
        for token in ['Overfull \\hbox','Overfull \\vbox','Missing character:','There were undefined references','undefined citations']:
            require(token not in log, f'Unresolved build condition {stem}: {token}')
    for path in (ROOT/'code').glob('*.py'):
        ast.parse(path.read_text())
    require(not any(p.is_file() and p.suffix.lower() in {'.ttf','.otf','.woff','.woff2','.ttc','.pfb'} for p in ROOT.rglob('*')), 'Font binary included')
    manifest_count=0
    if not skip_manifest:
        expected={}
        for line in (ROOT/'MANIFEST.sha256').read_text().splitlines():
            sha, name=line.split('  ',1)
            require(name not in expected,'Duplicate manifest path')
            path=(ROOT/name).resolve()
            require(path.is_relative_to(ROOT.resolve()), 'Unsafe manifest path')
            require(path.is_file() and digest(path)==sha,'Manifest mismatch '+name)
            expected[name]=sha
        actual={str(p.relative_to(ROOT)) for p in ROOT.rglob('*') if p.is_file() and p.name!='MANIFEST.sha256' and '__pycache__' not in p.parts}
        require(set(expected)==actual,'Missing or extra distributed file')
        manifest_count=len(expected)
    return {'passed':True,'scope':'file, reference, recorded-status and execution-source consistency; not scientific or human approval','claim_records':len(claims),'numbered_results':result_count,'dedicated_methods':34,'selected_inherited_methods':21,'manifest_entries':manifest_count}

if __name__=='__main__':
    parser=argparse.ArgumentParser();parser.add_argument('--skip-manifest',action='store_true')
    print(json.dumps(check(parser.parse_args().skip_manifest),indent=2))
