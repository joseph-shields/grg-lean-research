#!/usr/bin/env python3
"""Replay selected unchanged Pass06 tests, not the full atomic/environment suite."""
from pathlib import Path
from datetime import datetime,timezone
import hashlib,importlib.util,io,json,sys,time,unittest,tempfile,shutil
ROOT=Path(__file__).resolve().parents[1]
if __name__=='__main__':
    parent=ROOT/'provenance/pass06/src'
    before={p.name:hashlib.sha256(p.read_bytes()).hexdigest()for p in parent.glob('*.py')}
    temporary=tempfile.TemporaryDirectory(prefix='spin-inherited-')
    work=Path(temporary.name);(work/'data').mkdir();shutil.copytree(parent,work/'src')
    sys.path.insert(0,str(work/'src'));import verify_quantum as old
    selected=list(range(1,16))+[17,18,19]
    names=[n for n in unittest.defaultTestLoader.getTestCaseNames(old.Checks)if int(n.split('_')[1])in selected]
    suite=unittest.TestSuite(old.Checks(n)for n in names);stream=io.StringIO();start=datetime.now(timezone.utc).isoformat();tic=time.monotonic()
    result=unittest.TextTestRunner(stream=stream,verbosity=2).run(suite)
    after={p.name:hashlib.sha256(p.read_bytes()).hexdigest()for p in parent.glob('*.py')}
    record={'started_utc':start,'finished_utc':datetime.now(timezone.utc).isoformat(),'duration_s':time.monotonic()-tic,
      'command':[sys.executable]+sys.argv,'passed':result.wasSuccessful(),'selected_methods':result.testsRun,'method_names':names,
      'source_hashes_before':before,'source_hashes_after':after,'unchanged':before==after,'metrics':old.METRICS,
      'scope':'18 unchanged Pass06 methods; overlap with dedicated checks is explicit. No atomic 216-check, environmental, or orbital suite replay implied.'}
    (ROOT/'audit/inherited_selected.txt').write_text(stream.getvalue());(ROOT/'audit/inherited_selected.json').write_text(json.dumps(record,indent=2)+'\n')
    shutil.copytree(work/'data',ROOT/'audit/inherited_outputs',dirs_exist_ok=True)
    temporary.cleanup()
    print(stream.getvalue());raise SystemExit(0 if result.wasSuccessful()and before==after else 1)
