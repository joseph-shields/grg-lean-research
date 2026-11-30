#!/usr/bin/env python3
"""Re-run all four mathematical suites without modifying preserved inputs.

Usage: python code/reproduce.py
Requires NumPy and SymPy. No network access or external files are required.
Fresh logs and JSON summaries are written to audit/reproduction/.
"""
from __future__ import annotations
import hashlib,json,shutil,subprocess,sys,tempfile,time
from pathlib import Path

ROOT=Path(__file__).resolve().parents[1]

def main() -> int:
    out=ROOT/'audit/reproduction';out.mkdir(parents=True,exist_ok=True)
    rows=json.loads((ROOT/'audit/INPUT_MANIFEST.json').read_text())
    for row in rows:
        p=ROOT/row['copied_path']
        if not p.is_file() or hashlib.sha256(p.read_bytes()).hexdigest()!=row['sha256']:
            raise ValueError(f"Preserved input does not match its recorded hash: {p}")
    results=[]
    with tempfile.TemporaryDirectory(prefix='number_ocean_checks_') as td:
        work=Path(td)
        shutil.copytree(ROOT/'inputs',work/'inputs')
        (work/'code').mkdir();(work/'data').mkdir();(work/'audit').mkdir()
        for name in ('ocean.py','test_paper.py'):shutil.copyfile(ROOT/'code'/name,work/'code'/name)
        old=work/'inputs/Number_Ocean_Integrated_Audit_v0_5/audit/source_research_zip/Number_Ocean_Lawbook_v0_4'
        integrated=work/'inputs/Number_Ocean_Integrated_Audit_v0_5'
        bridge=work/'inputs/Continuance_1_10_Expansion'
        suites=[
            ('v04',24,[sys.executable,'-m','unittest','discover','-s','.','-p','test_number_ocean_laws.py','-v'],old),
            ('v05',15,[sys.executable,'code/test_integrated_ocean.py'],integrated),
            ('bridge',16,[sys.executable,'code/test_expansion.py'],bridge),
            ('paper',9,[sys.executable,'code/test_paper.py'],work),
            ('paper_optimized',0,[sys.executable,'-O','code/test_paper.py'],work),
        ]
        for name,distinct,cmd,cwd in suites:
            start=time.perf_counter()
            p=subprocess.run(cmd,cwd=cwd,capture_output=True,text=True,timeout=180)
            (out/(name+'.txt')).write_text(p.stdout+p.stderr)
            results.append({'suite':name,'distinct_methods':distinct,'exit_code':p.returncode,'seconds':time.perf_counter()-start})
            if p.returncode:
                (out/'summary.json').write_text(json.dumps(results,indent=2)+'\n')
                print(p.stdout+p.stderr,file=sys.stderr);return p.returncode
            print(f"{name}: passed")
        for src,name in [(integrated/'data/integrated_test_results.json','integrated.json'),(bridge/'audit/expansion_checks_opt0.json','bridge.json'),(work/'audit/paper_checks_opt0.json','paper.json'),(work/'audit/paper_checks_opt1.json','paper_optimized.json')]:
            shutil.copyfile(src,out/name)
        for f in (work/'data').glob('*.csv'):shutil.copyfile(f,out/f.name)
    summary={'distinct_test_methods':sum(r['distinct_methods'] for r in results),'all_passed':True,'input_hashes_match':True,'runs':results}
    (out/'summary.json').write_text(json.dumps(summary,indent=2)+'\n')
    print('64 distinct methods passed; optimized publication run also passed. Preserved inputs unchanged.')
    return 0

if __name__=='__main__':raise SystemExit(main())
