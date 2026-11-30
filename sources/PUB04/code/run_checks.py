#!/usr/bin/env python3
"""Execute dedicated checks and save literal results with code hashes."""
from pathlib import Path
from datetime import datetime,timezone
import argparse,hashlib,io,json,platform,sys,time,unittest
import numpy,scipy,sympy
import test_filtering as T
ROOT=Path(__file__).resolve().parents[1]
def main():
 p=argparse.ArgumentParser();p.add_argument('--record',default='dedicated_normal.json');a=p.parse_args()
 started=datetime.now(timezone.utc).isoformat();t=time.perf_counter()
 suite=unittest.defaultTestLoader.loadTestsFromTestCase(T.FilteringTests);names=[x.id() for x in suite]
 stream=io.StringIO();result=unittest.TextTestRunner(stream=stream,verbosity=2).run(suite)
 (ROOT/'audit').mkdir(exist_ok=True);log=ROOT/'audit'/a.record.replace('.json','.log');log.write_text(stream.getvalue())
 rec={'started_utc':started,'finished_utc':datetime.now(timezone.utc).isoformat(),'elapsed_seconds':time.perf_counter()-t,
 'python':platform.python_version(),'optimization':sys.flags.optimize,'platform':platform.platform(),
 'numpy':numpy.__version__,'scipy':scipy.__version__,'sympy':sympy.__version__,'methods':names,'methods_run':result.testsRun,
 'passed':result.wasSuccessful(),'failures':len(result.failures),'errors':len(result.errors),'scopes':T.SCOPES,'metrics':T.METRICS,
 'code_sha256':{x.name:hashlib.sha256(x.read_bytes()).hexdigest() for x in (ROOT/'code').glob('*.py')}}
 (ROOT/'audit'/a.record).write_text(json.dumps(rec,indent=2)+'\n');print(stream.getvalue());print(json.dumps(rec['metrics'],indent=2))
 return 0 if result.wasSuccessful() else 1
if __name__=='__main__':raise SystemExit(main())
