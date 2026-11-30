#!/usr/bin/env python3
"""Run exact manuscript checks and preserve actual invocation records."""
from pathlib import Path
from datetime import datetime,timezone
import hashlib,json,platform,subprocess,sys,time
ROOT=Path(__file__).resolve().parents[1]
def hashes():
 return {str(p.relative_to(ROOT)):hashlib.sha256(p.read_bytes()).hexdigest()
         for directory in ['code','provenance/pass08'] for p in (ROOT/directory).glob('*.py')}
def run():
 before=hashes();records=[]
 jobs=[('normal',[sys.executable,'code/test_recovery.py','--report','audit/tests_normal.json']),
       ('optimized',[sys.executable,'-O','code/test_recovery.py','--report','audit/tests_optimized.json']),
       ('inherited',[sys.executable,'code/replay_inherited.py']),
       ('data',[sys.executable,'code/generate_data.py'])]
 for name,command in jobs:
  stamp=datetime.now(timezone.utc).isoformat();start=time.monotonic()
  result=subprocess.run(command,cwd=ROOT,text=True,capture_output=True,timeout=120)
  (ROOT/f'audit/run_{name}.stdout').write_text(result.stdout)
  (ROOT/f'audit/run_{name}.stderr').write_text(result.stderr)
  records.append({'job':name,'command':command,'started_utc':stamp,
   'finished_utc':datetime.now(timezone.utc).isoformat(),'seconds':time.monotonic()-start,
   'exit_code':result.returncode,'stdout_sha256':hashlib.sha256(result.stdout.encode()).hexdigest(),
   'stderr_sha256':hashlib.sha256(result.stderr.encode()).hexdigest()})
  if result.returncode:
   (ROOT/'audit/execution.json').write_text(json.dumps({'jobs':records,'successful':False},indent=2)+'\n')
   raise SystemExit(result.returncode)
 after=hashes()
 if before!=after:raise RuntimeError('Scientific code changed during execution')
 output={'successful':True,'jobs':records,'code_sha256':before,'code_unchanged':True,
  'python':sys.version,'platform':platform.platform(),
  'scope':'26 dedicated methods in two modes; 19 selected unchanged ancestor methods once; exact data generation.'}
 (ROOT/'audit/execution.json').write_text(json.dumps(output,indent=2)+'\n')
 print(output['scope'])
if __name__=='__main__':run()
