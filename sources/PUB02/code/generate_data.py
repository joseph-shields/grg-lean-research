#!/usr/bin/env python3
"""Generate the exact, non-empirical tables used in the manuscript."""
from pathlib import Path
from itertools import combinations
from collections import Counter
import csv,json
from recovery import encode,decode,recover_exact,fibre_count,state_distance,rank_of_apparition
ROOT=Path(__file__).resolve().parents[1]
DATA=ROOT/'data';DATA.mkdir(exist_ok=True)
def csvwrite(name,headers,rows):
 with (DATA/name).open('w',newline='') as f:
  w=csv.writer(f);w.writerow(headers);w.writerows(rows)
def generate():
 x=(7,11);ts=tuple(range(9));original=encode(x,ts,30);received=list(original)
 received[2]=1;received[6]=10
 recovered=decode(ts,received,30,errors=2)
 if recovered!=x:raise ArithmeticError('Central damaged example failed')
 regenerated=encode(recovered,ts,30)
 csvwrite('corrupted_record.csv',['time','original','received','reconstructed'],
          [(t,a,b,c) for t,a,b,c in zip(ts,original,received,regenerated)])
 first=[5*i for i in range(10)];second=[0,5,6]+[5*i for i in range(2,9)]
 csvwrite('sampling_ambiguity.csv',['number_readings','five_step_fibre','repaired_fibre'],
    [(m,fibre_count(first[:m],30),fibre_count(second[:m],30)) for m in range(1,11)])
 triple=encode(x,(0,3,8),30)
 csvwrite('triple_fibres.csv',['times','states_per_record','distinct_records'],
    [(' '.join(map(str,s)),fibre_count(s,30),900//fibre_count(s,30)) for s in [(0,3),(0,8),(3,8),(0,3,8)]])
 prior=[]
 for p,L in [(7,16),(11,10),(19,18)]:
  weights=Counter(sum(v!=0 for v in encode((a,b),tuple(range(L)),p)) for a in range(p) for b in range(p))
  for wt,n in sorted(weights.items()):prior.append((p,L,rank_of_apparition(1,p),state_distance(tuple(range(L)),p),wt,n))
 csvwrite('prime_period_comparisons.csv',['prime','length','rank','distance','weight','multiplicity'],prior)
 vs=encode((0,15),ts,30);ambiguous=list(encode((0,0),ts,30))
 differing=[i for i,v in enumerate(vs) if v]
 for i in differing[:3]:ambiguous[i]=vs[i]
 summary={'q':30,'kappa':1,'input':x,'times':ts,'original':original,'received':received,
  'recovered':recovered,'distance':state_distance(ts,30),'triple_record':triple,
  'triple_recovered':recover_exact((0,3,8),triple,30),'sharp_difference_state':[0,15],
  'sharp_difference_record':vs,'three_error_ambiguous_record':ambiguous}
 (DATA/'examples.json').write_text(json.dumps(summary,indent=2)+'\n')
 print('Generated exact tables and examples; no measured data.')
if __name__=='__main__':generate()
