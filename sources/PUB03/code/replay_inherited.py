"""Run fourteen unchanged, selected Pass05 methods on disposable copies."""
import argparse,hashlib,importlib.util,json,shutil,sys,tempfile,time
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]
SELECTED=['exact_gram','spectrum_basis','right_evolution','numerical_reconstruction',
          'identical_shapes','metric_realization','ruler_invariance','time_units',
          'W_noise','Gdd_noise','caustic','camera','drifting_ruler','trace_lower_bound']

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--output',type=Path,default=ROOT/'audit/inherited_selected.json');args=ap.parse_args()
    records=[]
    with tempfile.TemporaryDirectory(prefix='tidal-pass05-') as tmp:
        work=Path(tmp);src=work/'src';src.mkdir()
        for name in ('geometry_recovery.py','verify_pass05.py'):
            shutil.copy2(ROOT/'provenance/pass05'/name,src/name)
        before={p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in src.glob('*.py')}
        sys.path.insert(0,str(src))
        spec=importlib.util.spec_from_file_location('inherited_verify05',src/'verify_pass05.py');mod=importlib.util.module_from_spec(spec);spec.loader.exec_module(mod)
        for name in SELECTED:
            start=time.perf_counter();result=getattr(mod,name)()
            records.append({'method':name,'passed':True,'seconds':time.perf_counter()-start,'result':result})
        after={p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in src.glob('*.py')}
        if before!=after:raise RuntimeError('Inherited source bytes changed.')
    args.output.parent.mkdir(exist_ok=True,parents=True)
    args.output.write_text(json.dumps({'selected_methods':len(records),'passed':True,'records':records,'source_hashes_before':before,'source_hashes_after':after,
        'scope':'selected methods; not the whole 32-method Pass05 or any ancestral package','external_replication':False},indent=2)+'\n')
    print(f'{len(records)} unchanged selected Pass05 methods passed.')
if __name__=='__main__':main()
