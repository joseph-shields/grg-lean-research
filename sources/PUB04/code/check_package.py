#!/usr/bin/env python3
"""Check custody and semantic links, not mathematical truth or release approval."""
from __future__ import annotations
import hashlib,json,re,sys
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]
def sha(p:Path)->str:return hashlib.sha256(p.read_bytes()).hexdigest()
def require(condition:bool,message:str)->None:
    if not condition:raise ValueError(message)
def check()->dict:
    count=0
    for name in ('immutable_sources.json','additional_source_hashes.json'):
        for item in json.loads((ROOT/'provenance'/name).read_text()):
            p=ROOT/item['path'];require(p.is_file(),'Missing inherited file: '+item['path'])
            require(sha(p)==item['sha256'],'Changed inherited file: '+item['path']);count+=1
    claims=json.loads((ROOT/'review/claims.json').read_text());ids=[x['id'] for x in claims]
    require(len(ids)==11 and len(set(ids))==11,'Claim identity/count failure')
    old={x['id'] for x in json.loads((ROOT/'provenance/pass04/audit_claims_unchanged.json').read_text())}
    paper=(ROOT/'source/paper.tex').read_text();bib=(ROOT/'source/references.bib').read_text()
    for c in claims:
        require('\\label{'+c['label']+'}' in paper,'Missing proof locator '+c['id'])
        require(set(c['upstream_audit_ids'])<=old,'Unresolved upstream identity '+c['id'])
        require(c['empirical_status']=='no_new_measurement','Unexpected empirical promotion')
    keys=set(re.findall(r'@\w+\{([^,]+),',bib))
    for stem in ('paper','supplement'):
        tex=(ROOT/f'source/{stem}.tex').read_text()
        for call in re.findall(r'\\(?:cite|parencite|textcite)(?:\[[^\]]*\])*\{([^}]+)\}',tex):
            require(set(call.split(','))<=keys,'Missing bibliography key')
        for token in ('[TO COMPLETE:','\\CPPlaceholder','\\TODO'):
            require(token not in tex,'Unfinished template token')
        log=(ROOT/f'audit/{stem}_final.log').read_text()
        require(not any(s in log for s in ('Overfull \\hbox','Overfull \\vbox','Missing character:',
                                         'There were undefined references','undefined citations')),'Unresolved build diagnostic')
    for item in json.loads((ROOT/'review/figures.json').read_text()):
        require(set(item['claims'])<=set(ids),'Unknown figure claim')
        require(sha(ROOT/item['data'])==item['data_sha256'],'Figure data changed')
        require(sha(ROOT/item['generator'])==item['generator_sha256'],'Figure generator changed')
        for obj in item['outputs'].values():require(sha(ROOT/obj['path'])==obj['sha256'],'Figure output changed')
    parent=json.loads((ROOT/'audit/parent_manuscript.json').read_text())
    require(parent['pdf_sha256']==sha(ROOT/'Source_Pair_Filtering_v0.1.pdf'),'Parent PDF mismatch')
    require(parent['source_sha256']==sha(ROOT/'source/paper.tex'),'Parent source mismatch')
    require(parent['bib_sha256']==sha(ROOT/'source/references.bib'),'Parent bibliography mismatch')
    for name,mode in [('dedicated_normal.json',0),('dedicated_optimized.json',1)]:
        run=json.loads((ROOT/'audit'/name).read_text());require(run['passed'] and run['methods_run']==32,'Dedicated run not passed')
        require(run['optimization']==mode,'Wrong execution mode')
        for p in (ROOT/'code').glob('*.py'):
            require(run['code_sha256'].get(p.name)==sha(p),'Code differs from execution: '+p.name)
    prior=json.loads((ROOT/'audit/inherited_selected.json').read_text())
    require(prior['passed'] and prior['methods_run']==21 and prior['source_unchanged'],'Inherited replay mismatch')
    release=json.loads((ROOT/'review/release_status.json').read_text())
    require(not release['published'] and not release['publication_authorized'],'Unexpected release promotion')
    files=[p for p in ROOT.rglob('*') if p.is_file() and '__pycache__' not in p.parts]
    require(not any(p.suffix.lower() in {'.otf','.ttf','.woff','.woff2','.ttc'} for p in files),'Font binary found')
    checked=0;manifest=ROOT/'SHA256SUMS'
    if manifest.exists():
        names=set()
        for line in manifest.read_text().splitlines():
            digest,name=line.split('  ',1);p=ROOT/name
            require('..' not in Path(name).parts and not Path(name).is_absolute(),'Unsafe manifest path')
            require(p.is_file() and sha(p)==digest,'Manifest mismatch: '+name);names.add(name);checked+=1
        present={str(p.relative_to(ROOT)) for p in files if p!=manifest}
        require(names==present,'Manifest coverage differs from delivered files')
    return {'passed':True,'scope':'Custody and mechanical consistency only','preserved_source_checks':count,
            'claim_records':11,'figure_records':5,'manifest_entries_checked':checked,
            'publication_authorized':False}
if __name__=='__main__':
    try:print(json.dumps(check(),indent=2))
    except (ValueError,KeyError,OSError) as e:print(str(e),file=sys.stderr);raise SystemExit(1)
