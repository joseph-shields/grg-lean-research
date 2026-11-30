#!/usr/bin/env python3
"""Execute the manuscript-specific suite and record literal run evidence."""
from pathlib import Path
from datetime import datetime,timezone
import argparse,hashlib,io,json,platform,sys,time,unittest
import numpy,scipy,sympy
import test_two_spin as tests
ROOT=Path(__file__).resolve().parents[1]
if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--out',default='audit/checks_normal.json');args=ap.parse_args()
    start=datetime.now(timezone.utc).isoformat();tic=time.monotonic();stream=io.StringIO()
    suite=unittest.defaultTestLoader.loadTestsFromTestCase(tests.TwoSpinChecks)
    names=[t.id() for t in suite]
    result=unittest.TextTestRunner(stream=stream,verbosity=2).run(suite)
    report={'started_utc':start,'finished_utc':datetime.now(timezone.utc).isoformat(),'duration_s':time.monotonic()-tic,
    'command':[sys.executable]+(['-O']if not __debug__ else [])+sys.argv,'passed':result.wasSuccessful(),'methods':result.testsRun,
    'method_names':names,'failures':len(result.failures),'errors':len(result.errors),'optimized':not __debug__,'metrics':tests.METRICS,
    'environment':{'python':sys.version,'platform':platform.platform(),'numpy':numpy.__version__,'scipy':scipy.__version__,'sympy':sympy.__version__},
    'source_sha256':{p.name:hashlib.sha256(p.read_bytes()).hexdigest()for p in (ROOT/'code').glob('*.py')},
    'scope':'Supplied proofs plus bounded exact/numerical controls; no formal certificate or empirical confirmation.'}
    path=ROOT/args.out;path.parent.mkdir(parents=True,exist_ok=True);path.with_suffix('.txt').write_text(stream.getvalue());path.write_text(json.dumps(report,indent=2)+'\n')
    print(stream.getvalue());print(json.dumps(report['metrics'],indent=2))
    raise SystemExit(0 if result.wasSuccessful()else 1)
