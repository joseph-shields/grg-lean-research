"""Record real manuscript-suite execution; no publication action."""
from pathlib import Path
from datetime import datetime, timezone
import hashlib, json, platform, sys, time, unittest
import numpy, scipy, sympy
import test_orbital
ROOT=Path(__file__).resolve().parents[1]
def digest(p):return hashlib.sha256(p.read_bytes()).hexdigest()
def main():
    start=datetime.now(timezone.utc).isoformat();t=time.perf_counter()
    suite=unittest.defaultTestLoader.loadTestsFromTestCase(test_orbital.Checks)
    names=[x.id() for x in suite]
    result=unittest.TextTestRunner(verbosity=2).run(suite)
    out={'manuscript':'PUB06','version':'0.1','started_utc':start,'finished_utc':datetime.now(timezone.utc).isoformat(),'duration_s':time.perf_counter()-t,'command':sys.argv,'optimized':not __debug__,'success':result.wasSuccessful(),'methods':names,'count':result.testsRun,'failures':[(t.id(),trace) for t,trace in result.failures],'errors':[(t.id(),trace) for t,trace in result.errors],'scopes':test_orbital.SCOPES,'environment':{'python':sys.version,'platform':platform.platform(),'numpy':numpy.__version__,'scipy':scipy.__version__,'sympy':sympy.__version__},'source_hashes':{str(p.relative_to(ROOT)):digest(p) for p in sorted((ROOT/'code').glob('*.py'))}}
    (ROOT/'audit').mkdir(exist_ok=True)
    path=ROOT/'audit'/('execution_optimized.json' if not __debug__ else 'execution_normal.json');path.write_text(json.dumps(out,indent=2,default=lambda x: x.item() if isinstance(x,numpy.generic) else str(x))+'\n')
    raise SystemExit(0 if result.wasSuccessful() else 1)
if __name__=='__main__':main()
