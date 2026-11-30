#!/usr/bin/env python3
"""Replay 21 unchanged, relevant Pass04 methods; skip unrelated binding/contact tests."""
from pathlib import Path
from datetime import datetime,timezone
import hashlib,importlib,io,json,sys,time,unittest
ROOT=Path(__file__).resolve().parents[1]
def main():
    sys.dont_write_bytecode=True;folder=ROOT/'provenance/pass04'
    before={p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in folder.glob('*.py')}
    sys.path.insert(0,str(folder));m=importlib.import_module('verify_pass04')
    omitted=('test_17_','test_18_','test_19_')
    names=[n for n in unittest.defaultTestLoader.getTestCaseNames(m.Pass04Tests) if not n.startswith(omitted)]
    suite=unittest.TestSuite(m.Pass04Tests(n) for n in names);stream=io.StringIO()
    started=datetime.now(timezone.utc).isoformat();t=time.perf_counter()
    result=unittest.TextTestRunner(stream=stream,verbosity=2).run(suite)
    after={p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in folder.glob('*.py')}
    (ROOT/'audit/inherited_selected.log').write_text(stream.getvalue())
    record={'scope':'Selected unchanged Pass04 methods, not all original ancestral suites',
            'started_utc':started,'finished_utc':datetime.now(timezone.utc).isoformat(),'elapsed_seconds':time.perf_counter()-t,
            'methods':names,'methods_run':result.testsRun,'passed':result.wasSuccessful(),'source_unchanged':before==after,
            'source_sha256':before,'scopes':m.SCOPES,'omitted':['17 stability thresholds','18 contact moment invariant','19 low-momentum confounding']}
    (ROOT/'audit/inherited_selected.json').write_text(json.dumps(record,indent=2)+'\n');print(stream.getvalue())
    return 0 if result.wasSuccessful() and before==after else 1
if __name__=='__main__':raise SystemExit(main())
