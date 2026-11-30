"""Generate theoretical examples from the declared observation maps."""
from pathlib import Path
from datetime import datetime, timezone
import csv, hashlib, itertools, json
import numpy as np
from orbital import *
ROOT=Path(__file__).resolve().parents[1]

def write(name,fields,rows):
    with (ROOT/'data'/name).open('w',newline='') as f:
        w=csv.writer(f);w.writerow(fields);w.writerows(rows)

def main():
    (ROOT/'data').mkdir(exist_ok=True)
    sets={'perpendicular':np.eye(3),'oblique':normals([[1,0,0],[1,1,0],[1,1,1]]),'balanced':icosahedron()}
    rows=[]
    for name,ns in sets.items():
        d=design(ns)
        for j,lam in enumerate(np.linalg.eigvalsh(d.T@d)/len(ns),1):rows.append([name,j,float(max(0.,lam))])
    write('information_spectra.csv',['design','tensor_direction','information_per_orbit'],rows)
    rows=[]
    for degrees in np.linspace(1,90,180):
        c=np.cos(np.deg2rad(degrees));v=full_pair_spectrum(c)
        rows.append([float(degrees),*map(float,v),float(np.sqrt(v[-1]/v[0]))])
    write('two_full_angle.csv',['angle_degrees','lambda1','lambda2','lambda3','lambda4','lambda5','condition'],rows)
    rows=[];ns=icosahedron()
    for k in range(1,7):
        for ids in itertools.combinations(range(6),k):
            d=design(ns[list(ids)]);vals=np.linalg.eigvalsh(d.T@d)
            rows.append([k,'-'.join(map(str,ids)),int(np.linalg.matrix_rank(d)),*map(float,vals)])
    write('erasure_spectra.csv',['retained','indices','rank','lambda1','lambda2','lambda3','lambda4','lambda5'],rows)
    q=tensor([.2,-.1,.07,.12,-.06]);omega_dir=unit([.2,-.3,.5]);sc=np.ones(6);rows=[]
    for strength in np.linspace(0,.08,81):
        omega=strength*omega_dir;plus,minus=reversal_data(q,ns,omega,sc)
        unpaired=balanced_inverse(ns,plus);paired=balanced_inverse(ns,(plus-minus)/2)
        inferred_rotation=recover_common_rotation(ns,(plus+minus)/2,sc)
        rows.append([float(strength),float(np.linalg.norm(unpaired-q)),float(np.linalg.norm(paired-q)),float(np.linalg.norm(inferred_rotation-omega))])
    write('reversed_pair_control.csv',['rotation_amplitude','unpaired_tensor_error','paired_tensor_error','rotation_recovery_error'],rows)
    example_q=tensor([.2,-.1,.07,.12,-.06]);examples={}
    for ids in [[0,1,2,3,4,5],[0,1,2],[0,1]]:
        d=design(ns[ids]);y=d@coefficients(example_q)
        try:
            ans=fit(d,y);out={'status':'unique','coefficients':ans.coefficients.tolist(),'residual_norm':float(np.linalg.norm(ans.residual))}
        except ValueError as ex:out={'status':'ambiguous','reason':str(ex)}
        examples[str(ids)]=out
    (ROOT/'data/demo_reconstruction.json').write_text(json.dumps({'input_Q':example_q.tolist(),'input_coefficients':coefficients(example_q).tolist(),'examples':examples},indent=2)+'\n')
    hashes={p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in sorted((ROOT/'data').glob('*')) if p.is_file()}
    (ROOT/'audit/data_generation.json').write_text(json.dumps({'created_utc':datetime.now(timezone.utc).isoformat(),'evidence_type':'theoretical_exact_formulas_evaluated_numerically','measured_data':False,'source_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),'data_hashes':hashes},indent=2)+'\n')
    print('Four reproducible calculated figure datasets and a reconstruction example generated.')
if __name__=='__main__':main()
