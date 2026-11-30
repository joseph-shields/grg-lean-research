#!/usr/bin/env python3
"""Refresh generated figure records and the local manifest after reviewed reruns.

This is a custody operation, not scientific validation or publication approval.
It does not alter sources, expected scientific outputs, or earlier log records.
"""
from __future__ import annotations
from pathlib import Path
import argparse
import hashlib
import json
ROOT=Path(__file__).resolve().parents[1]
def sha(p:Path)->str:return hashlib.sha256(p.read_bytes()).hexdigest()
def figures()->None:
    specifications=[
        ('plane_information','information_spectra.csv',['PLANE-KERNEL','BALANCED-INVERSE'],'Normalized information per orbit: perpendicular, oblique and balanced directions.'),
        ('two_plane_conditioning','two_full_angle.csv',['TWO-FULL-SENSITIVITY'],'Smallest full-readout information eigenvalue against the angle of two unoriented normals.'),
        ('lost_orbits','erasure_spectra.csv',['WHOLE-ORBIT-ERASURE'],'Best and worst retained-set smallest information eigenvalues among all subsets of the six prescribed axes.'),
        ('reversed_pairs','reversed_pair_control.csv',['MATCHED-REVERSAL'],'Bias from a specified common-rotation nuisance, before and after matched direction-reversed subtraction.')]
    out=[]
    for name,data,claims,description in specifications:
        out.append({'id':'PUB06/FIG/'+name,'claims':['PUB06/'+x for x in claims],'evidence_type':'calculated_model','description_and_alt_text':description,'data_file':'data/'+data,'data_sha256':sha(ROOT/'data'/data),'generator':'code/make_figures.py','generator_sha256':sha(ROOT/'code/make_figures.py'),'outputs':{ext:{'path':f'figures/{name}.{ext}','sha256':sha(ROOT/f'figures/{name}.{ext}')} for ext in ['pdf','svg','png']},'empirical':False})
    (ROOT/'registry/figures.json').write_text(json.dumps(out,indent=2)+'\n')
def manifest()->None:
    entries=[]
    for p in sorted(ROOT.rglob('*')):
        if p.is_file() and p.name!='MANIFEST.sha256' and '__pycache__' not in p.parts:
            entries.append(sha(p)+'  '+str(p.relative_to(ROOT)))
    (ROOT/'MANIFEST.sha256').write_text('\n'.join(entries)+'\n')
if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--manifest-only',action='store_true');args=ap.parse_args()
    if not args.manifest_only:figures()
    manifest();print('Generated custody records updated; this does not approve the content.')
