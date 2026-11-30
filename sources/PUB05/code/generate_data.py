#!/usr/bin/env python3
"""Generate theoretical figures and exact matrices from the specified model."""
from pathlib import Path
import csv,json,math
import numpy as np
import sympy as sp
import two_spin as q
from test_two_spin import exact_design
ROOT=Path(__file__).resolve().parents[1]
def write(name,header,rows):
    with (ROOT/'data'/name).open('w',newline='')as f:w=csv.writer(f);w.writerow(header);w.writerows(rows)
def generate():
    (ROOT/'data').mkdir(exist_ok=True)
    eps=.2;vp=np.r_[np.zeros(6),eps*np.diag([1,1,-1]).ravel()];vm=-vp
    q.density_from_coefficients(vp,physical=True);q.density_from_coefficients(vm,physical=True)
    rs=q.rotations();rows=[]
    for tau in np.linspace(0,2*math.pi,241):
        hidden=max(np.linalg.norm(q.bloch_readout(vp,rs[l],tau))for l in ['I','X','Y'])
        rows.append([tau,hidden,q.bloch_readout(vp,rs['Z'],tau)[2],q.bloch_readout(vm,rs['Z'],tau)[2]])
    write('hidden_pair.csv',['exchange_phase','first_three_norm','fourth_plus_z','fourth_minus_z'],rows)
    rows=[]
    for theta in np.linspace(0,math.pi,241):
        d=q.symmetric_design([theta]*3);eig=np.linalg.eigvalsh(d.T@d)
        rows.append([theta/math.pi,math.sin(theta)**2/4,(1-math.cos(theta))/2,math.sin(theta)**2,eig[0]])
    write('angle_sensitivity.csv',['angle_over_pi','diagonal_traceless','off_diagonal','scalar','weakest'],rows)
    rng=np.random.default_rng(26);rho=q.random_density(rng);v=q.coefficients(rho);m=q.measurement_matrix();h=q.consistency_operator();rows=[]
    for e in np.linspace(-.08,.08,81):
        actual=q.measurement_matrix(angles=np.full(3,math.pi/2)+np.array([1,-.7,.5])*e,phase_offset=.4*e,extended=True);y=actual@v
        estimate=q.density_from_coefficients(q.recover(y[:15]));bias=np.linalg.svd(estimate-rho,compute_uv=False).sum()/2
        corrected=q.density_from_coefficients(np.linalg.solve(actual[:15],y[:15]));err=np.max(abs(corrected-rho))
        rows.append([e,bias,np.linalg.norm(h@y),err])
    write('calibration_control.csv',['angle_error','ideal_inverse_trace_discrepancy','consistency_residual_norm','calibrated_inverse_entry_error'],rows)
    m=exact_design();k=m.inv();e=exact_design(True)[15:,:];h=(-e*k).row_join(sp.eye(3))
    for name,mat in [('measurement_matrix_exact.csv',m),('inverse_matrix_exact.csv',k),('consistency_matrix_exact.csv',h)]:
        write(name,[f'c{j+1}'for j in range(mat.cols)],[[str(x)for x in mat.row(i)]for i in range(mat.rows)])
    weights=[sum(x*x for x in k[:,j])for j in range(15)];wf=np.array(weights,float);alloc=q.minimax_allocation(30000)
    write('measurement_schedule.csv',['index','preparation','exchange_phase_over_pi','measured_axis','column_weight','continuous_shot_fraction','integer_shots_B30000'],
          [[i+1,s.label,s.phase/math.pi,'xyz'[s.axis],str(weights[i]),float(math.sqrt(wf[i])/np.sqrt(wf).sum()),int(alloc[i])]for i,s in enumerate(q.SCHEDULE)])
    spec=np.linalg.svd(np.asarray(m,float),compute_uv=False)
    info={'epsilon_hidden_pair':eps,'hidden_state_eigenvalues':np.linalg.eigvalsh(q.density_from_coefficients(vp)).tolist(),
    'measurement_singular_values':spec.tolist(),'condition_number':float(spec[0]/spec[-1]),'smin':float(spec[-1]),
    'worst_case_continuous_mse_B30000':float(np.sqrt(wf).sum()**2/120000),'equal_allocation_mse_B30000':q.worst_case_mse(np.full(15,2000)),
    'rounded_allocation_mse_B30000':q.worst_case_mse(alloc),'determinant':str(m.det()),'source':'Calculated from model; no measured data'}
    (ROOT/'data/model_summary.json').write_text(json.dumps(info,indent=2)+'\n')
    print(json.dumps(info,indent=2))
if __name__=='__main__':generate()
