"""Replay only selected unchanged Pass07 quadrupole tests in a temporary copy."""
from pathlib import Path
from datetime import datetime,timezone
import hashlib,io,json,sys,time,unittest,tempfile,shutil
ROOT=Path(__file__).resolve().parents[1]
def main():
    parent=ROOT/'provenance/pass07/src';before={p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in parent.glob('*.py')}
    with tempfile.TemporaryDirectory(prefix='orbital-inherited-') as temp:
        work=Path(temp);shutil.copytree(parent,work/'src');sys.path.insert(0,str(work/'src'));import verify as old
        ids=list(range(1,21))+[34];names=[n for n in unittest.defaultTestLoader.getTestCaseNames(old.Checks) if int(n.split('_')[1]) in ids]
        suite=unittest.TestSuite(old.Checks(n) for n in names);stream=io.StringIO();start=datetime.now(timezone.utc).isoformat();tic=time.monotonic()
        result=unittest.TextTestRunner(stream=stream,verbosity=2).run(suite)
        after={p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in parent.glob('*.py')}
        record={'started_utc':start,'finished_utc':datetime.now(timezone.utc).isoformat(),'duration_s':time.monotonic()-tic,'command':[sys.executable]+sys.argv,'success':result.wasSuccessful(),'count':result.testsRun,'method_names':names,'source_hashes_before':before,'source_hashes_after':after,'unchanged':before==after,'scopes':old.SCOPES,'scope':'21 selected unchanged Pass07 methods (1-20 and 34); no S301 replay, cosmological run, planetary inverse, or ancestral gravity execution.'}
        (ROOT/'audit/inherited_selected.log').write_text(stream.getvalue());(ROOT/'audit/inherited_selected.json').write_text(json.dumps(record,indent=2)+'\n');print(stream.getvalue())
        raise SystemExit(0 if result.wasSuccessful() and before==after else 1)
if __name__=='__main__':main()
