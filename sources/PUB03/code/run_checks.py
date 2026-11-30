"""Execute the supported scientific verification, recording literal process evidence."""
from pathlib import Path
from datetime import datetime,timezone
import hashlib,json,platform,subprocess,sys
ROOT=Path(__file__).resolve().parents[1]
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def main():
    out=ROOT/'audit';out.mkdir(exist_ok=True)
    sources=list((ROOT/'code').glob('*.py'))+list((ROOT/'provenance/pass05').glob('*.py'))
    before={str(p.relative_to(ROOT)):sha(p) for p in sources}
    jobs=[('normal',[sys.executable,'code/test_tidal.py','--output','audit/tests_normal.json']),
          ('optimized',[sys.executable,'-O','code/test_tidal.py','--output','audit/tests_optimized.json']),
          ('inherited',[sys.executable,'code/replay_inherited.py']),
          ('data',[sys.executable,'code/generate_data.py'])]
    logs=[]
    for label,command in jobs:
        start=datetime.now(timezone.utc).isoformat();r=subprocess.run(command,cwd=ROOT,capture_output=True,text=True)
        end=datetime.now(timezone.utc).isoformat()
        stdout=out/f'run_{label}.stdout';stderr=out/f'run_{label}.stderr';stdout.write_text(r.stdout);stderr.write_text(r.stderr)
        logs.append({'label':label,'command':command,'started_utc':start,'finished_utc':end,'returncode':r.returncode,
                     'stdout_sha256':sha(stdout),'stderr_sha256':sha(stderr)})
        report={'jobs':logs,'source_hashes_before':before,'source_hashes_after':{str(p.relative_to(ROOT)):sha(p) for p in sources}}
        report['sources_unchanged']=report['source_hashes_before']==report['source_hashes_after']
        (out/'execution.json').write_text(json.dumps(report,indent=2)+'\n')
        if r.returncode:raise SystemExit(r.returncode)
        print(label,'passed')
    import numpy,scipy,sympy,matplotlib
    (out/'environment.json').write_text(json.dumps({'python':sys.version,'platform':platform.platform(),'numpy':numpy.__version__,
       'scipy':scipy.__version__,'sympy':sympy.__version__,'matplotlib':matplotlib.__version__,'local_PC_run':False,
       'recorded_utc':datetime.now(timezone.utc).isoformat()},indent=2)+'\n')
if __name__=='__main__':main()
