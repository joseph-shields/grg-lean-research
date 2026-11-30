"""Generate exact-formula illustrations and one forward/inverse comparison."""
from pathlib import Path
import csv,json
import numpy as np
from tidal import material_tide,spectrum,lift
from test_tidal import forward_example
ROOT=Path(__file__).resolve().parents[1]

def save(name,header,rows):
    (ROOT/'data').mkdir(exist_ok=True)
    with (ROOT/'data'/name).open('w',newline='') as f:
        w=csv.writer(f);w.writerow(header);w.writerows(rows)

def main():
    save('same_shape_tides.csv',['time','relative_length','trace_w0','trace_w02','trace_w05'],
         [[t,1+.2*t,0,2*.2**2/(1+.2*t)**4,2*.5**2/(1+.2*t)**4] for t in np.linspace(0,5,201)])
    rows=[]
    for s in np.geomspace(.002,1.,101):
        g=np.diag([s*s,1.,1.]);h=np.diag([-2*s,0.,0.]);k=np.diag([2.,0.,0.]);w=np.zeros((3,3))
        for eps in (1e-8,1e-6,1e-4):
            actual=float(max(abs(spectrum(g,h,k+np.diag([eps,0,0]),w)-spectrum(g,h,k,w))))
            rows.append([s,s*s,eps,actual,eps/(2*s*s)])
    save('caustic_sensitivity.csv',['remaining_scale','minimum_G_eigenvalue','Gdd_error','tidal_error','bound'],rows)
    save('finite_samples.csv',['time','constant_length','ripple_length','constant_tidal_trace','ripple_tidal_trace'],
         [[t,1,1+.04*np.sin(np.pi*t)**2,0,-6*.04*np.pi**2*np.cos(2*np.pi*t)/(1+.04*np.sin(np.pi*t)**2)]
          for t in np.linspace(0,4,401)])
    tide,x0,v0,sol,rec=forward_example();w=x0.T@v0-v0.T@x0;ts=np.linspace(0,3,301)
    xs=lift(lambda t:rec(t)[0],lambda t:rec(t)[1],w,x0,ts);rows=[]
    for t,x in zip(ts,xs):
        orig=sol.sol(t)[:9].reshape(3,3);g,h,k,_=rec(t)
        b=material_tide(g,h,k,w);tr=np.linalg.solve(x.T,b)@np.linalg.inv(x)
        rows.append([t,float(np.max(abs(x-orig))),float(np.max(abs(tr-tide(t)))),*np.linalg.eigvalsh(tr),*np.linalg.eigvalsh(tide(t))])
    save('forward_inverse.csv',['time','max_X_error','max_T_error','recovered_1','recovered_2','recovered_3','input_1','input_2','input_3'],rows)
    (ROOT/'data/parameters.json').write_text(json.dumps({
      'evidence_type':'calculated infinitesimal Jacobi systems; no measured data',
      'isotropic':{'alpha':.2,'omega':[0,.2,.5],'time_range':[0,5],'time_samples':201},
      'finite_samples':{'epsilon':.04,'sample_times':[0,1,2,3,4],'dense_times':401,'constant_W':0},
      'caustic':{'smallest_scale_range':[.002,1],'samples_per_budget':101,'Gdd_error_budgets':[1e-8,1e-6,1e-4]},
      'forward_inverse':{'time_range':[0,3],'sample_times':301,'source':'test_tidal.forward_example',
          'forward_max_step':.025,'inverse_max_step':.03,'forward_rtol':2e-12,'forward_atol':2e-14,'inverse_rtol':2e-11,'inverse_atol':2e-13},
      'no_uncertainty_estimate_for_real_instrument':True},indent=2)+'\n')
if __name__=='__main__':main()
