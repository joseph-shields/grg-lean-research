#!/usr/bin/env python3
"""Generate exact preparation records and declared synthetic response data."""
from pathlib import Path
from datetime import datetime,timezone
import csv,hashlib,json
import numpy as np
import filtering as M
ROOT=Path(__file__).resolve().parents[1]
def write_csv(path,headers,rows):
    with path.open('w',newline='') as f:
        w=csv.writer(f);w.writerow(headers);w.writerows(rows)
def main():
    out=ROOT/'data';out.mkdir(exist_ok=True)
    roots,rel,L,Ps,counts,dims,C=M.geometry()
    write_csv(out/'roots_doubled.csv',[f'x{i}' for i in range(1,9)],roots)
    write_csv(out/'projector_class_table.csv',['level','rank',*map(str,M.RELATIONS)],[[l,d,*row] for l,d,row in zip(M.LEVELS,dims,C)])
    records=[]
    for l in M.LEVELS[1:]:
        pp,pm,D=M.optimal_pair(l);bp,bm,Db=M.balanced_pair(l)
        records.append({'level':l,'relations':M.RELATIONS,'optimal_plus':list(map(str,pp)),
        'optimal_minus':list(map(str,pm)),'optimal_contrast':str(D),'balanced_plus':list(map(str,bp)),
        'balanced_minus':list(map(str,bm)),'balanced_contrast':str(Db),'pure_mode_interval':list(map(str,M.pure_mode_interval(l))),
        'coefficient_row':list(map(str,M.coefficients(l))),
        'contrast_gain_over_balanced':str(D/Db)})
    (out/'preparations_exact.json').write_text(json.dumps(records,indent=2)+'\n')
    kw=dict(mu=1.,eta=.05,a=10,b=10,radius_a=.05,radius_b=.05)
    rows=[];endpoint=[]
    pp,pm,D=M.optimal_pair(58);pp=np.array(pp,float);pm=np.array(pm,float)
    for R in np.linspace(.15,1.4,151):
        Y=M.class_means(R,**kw)
        got=[M.paired_signal(l,R,**kw) for l in M.LEVELS[1:]]
        rows.append([R,*got,float(pp@Y),float(pm@Y),float((pp-pm)@Y),float(np.array(dims[1:])@M.responses(R,**kw))])
    write_csv(out/'isolated_modes.csv',['R','F28','F48','F58','F60','plus58','minus58','difference58','matched_screened_sum'],rows)
    for j,l in enumerate(M.LEVELS[1:]):
        f1=M.paired_signal(l,.2,**kw);f2=M.paired_signal(l,.6,**kw)
        endpoint.append({'level':l,'signal_at_0p2':f1,'signal_at_0p6':f2,
        'rate_recovered':M.rate_from_pair(.2,.6,f1,f2),'rate_reference':float(M.rates(1.,.05)[j]),
        'balanced_total_trial_variance_coefficient':M.paired_variance(l,.2,design='balanced',**kw),
        'optimal_random_total_trial_variance_coefficient':M.paired_variance(l,.2,design='optimal',**kw)})
    (out/'endpoint_recovery.json').write_text(json.dumps(endpoint,indent=2)+'\n')
    write_csv(out/'contrast_comparison.csv',['level','balanced','pure_ensemble_max_difference','optimal'],
              [[l,2,float(M.pure_mode_interval(l)[1]-M.pure_mode_interval(l)[0]),float(M.optimal_pair(l)[2])] for l in M.LEVELS[1:]])
    write_csv(out/'kinetic_residual.csv',['zeta','R1','R2'],[[z,*M.range_residuals(M.rates(1.,.05,z))] for z in np.linspace(0,.004,81)])
    # A fixed-depth scan and a scan in which only the second preparation depth drifts.
    rows=[]
    for depth in np.linspace(5,15,101):
        f1=M.paired_signal(28,.2,**kw)
        drift=dict(kw);drift['a']=float(depth)
        f2=M.paired_signal(28,.6,**drift)
        rows.append([depth,M.rate_from_pair(.2,.6,f1,f2),M.rates(1.,.05)[0]])
    write_csv(out/'pinning_drift.csv',['second_depth_a','apparent_rate','true_rate'],rows)
    record={'generated_utc':datetime.now(timezone.utc).isoformat(),'source':'calculated model; no measurements',
    'parameters':kw,'geometry':'240 exact doubled E8 root coordinates; adjacency dot(root_i,root_j)=1',
    'files':{p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in out.iterdir() if p.is_file()}}
    (ROOT/'audit/data_generation.json').write_text(json.dumps(record,indent=2)+'\n')
    print('Generated exact pair preparations and finite-source model data.')
if __name__=='__main__':main()
