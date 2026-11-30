"""One-spin readout under isotropic exchange; theoretical, dimensionless model.

State order is a_x,a_y,a_z,b_x,b_y,b_z,T_xx,T_xy,...,T_zz.
Every expectation is measured on an independently prepared copy. No apparatus,
absolute hyperfine coupling, or experimental calibration is inferred here.
"""
from __future__ import annotations
from dataclasses import dataclass
import math
import numpy as np
from numpy.typing import ArrayLike, NDArray

I2 = np.eye(2, dtype=complex)
SIGMA = (np.array([[0,1],[1,0]],complex),
         np.array([[0,-1j],[1j,0]],complex),
         np.diag([1,-1]).astype(complex))
SWAP = np.array([[1,0,0,0],[0,0,1,0],[0,1,0,0],[0,0,0,1]],complex)
BASIS = tuple(np.kron(s,I2) for s in SIGMA)+tuple(np.kron(I2,s) for s in SIGMA)+tuple(np.kron(s,t) for s in SIGMA for t in SIGMA)
LABELS = tuple('a'+i for i in 'xyz')+tuple('b'+i for i in 'xyz')+tuple('T'+i+j for i in 'xyz' for j in 'xyz')

def _real(x:ArrayLike, shape:tuple[int,...], name:str)->NDArray:
    a=np.asarray(x)
    if np.iscomplexobj(a) and np.any(np.abs(a.imag)>1e-12):
        raise ValueError(name+' must be real')
    a=np.asarray(a.real,dtype=float)
    if a.shape!=shape or not np.isfinite(a).all():
        raise ValueError(f'{name} must be finite with shape {shape}')
    return a

def density_from_coefficients(v:ArrayLike, *, physical:bool=False)->NDArray:
    v=_real(v,(15,),'coefficients')
    rho=(np.eye(4,dtype=complex)+sum(x*b for x,b in zip(v,BASIS)))/4
    if physical and np.linalg.eigvalsh(rho).min() < -1e-11:
        raise ValueError('Coefficients do not define a positive state')
    return rho

def coefficients(rho:ArrayLike, *, physical:bool=True)->NDArray:
    rho=np.asarray(rho,complex)
    if rho.shape!=(4,4) or not np.isfinite(rho).all():raise ValueError('Expected finite 4x4 state')
    if np.linalg.norm(rho-rho.conj().T)>1e-10 or abs(np.trace(rho)-1)>1e-10:
        raise ValueError('State must be Hermitian with unit trace')
    if physical and np.linalg.eigvalsh(rho).min() < -1e-11:raise ValueError('State must be positive')
    return np.array([np.trace(rho@b).real for b in BASIS])

def skew_record(t:ArrayLike)->NDArray:
    t=_real(t,(3,3),'correlation matrix')
    return np.array([t[2,1]-t[1,2],t[0,2]-t[2,0],t[1,0]-t[0,1]])/2

def rotation(axis:ArrayLike, angle:float)->NDArray:
    n=_real(axis,(3,),'axis'); length=np.linalg.norm(n)
    if not length or not math.isfinite(angle):raise ValueError('Nonzero axis and finite angle required')
    n=n/length
    j=np.array([[0,-n[2],n[1]],[n[2],0,-n[0]],[-n[1],n[0],0]],float)
    return np.eye(3)+math.sin(angle)*j+(1-math.cos(angle))*(j@j)

def spin_rotation(axis:ArrayLike, angle:float)->NDArray:
    n=_real(axis,(3,),'axis');length=np.linalg.norm(n)
    if not length or not math.isfinite(angle):raise ValueError('Nonzero axis and finite angle required')
    n=n/length
    return math.cos(angle/2)*I2-1j*math.sin(angle/2)*sum(n[i]*SIGMA[i] for i in range(3))

def exchange(phase:float)->NDArray:
    if not math.isfinite(phase):raise ValueError('Phase must be finite')
    return math.cos(phase/2)*np.eye(4)-1j*math.sin(phase/2)*SWAP

def bloch_readout(v:ArrayLike, r:ArrayLike, phase:float)->NDArray:
    v=_real(v,(15,),'coefficients');r=_real(r,(3,3),'rotation')
    if np.linalg.norm(r.T@r-np.eye(3))>1e-9 or abs(np.linalg.det(r)-1)>1e-9:
        raise ValueError('Expected proper orthogonal rotation')
    if not math.isfinite(phase):raise ValueError('Phase must be finite')
    return ((1+math.cos(phase))/2)*(r@v[:3])+((1-math.cos(phase))/2)*v[3:6]+math.sin(phase)*skew_record(r@v[6:].reshape(3,3))

@dataclass(frozen=True)
class Setting:
    label:str
    phase:float
    axis:int

SCHEDULE = tuple([Setting('I',0.0,i) for i in range(3)]+
                 [Setting('I',math.pi,i) for i in range(3)]+
                 [Setting('I',math.pi/2,i) for i in range(3)]+
                 [Setting('X',math.pi/2,i) for i in range(3)]+
                 [Setting('Y',math.pi/2,i) for i in (0,1)]+
                 [Setting('Z',math.pi/2,2)])
EXTRAS = (Setting('Y',math.pi/2,2),Setting('Z',math.pi/2,0),Setting('Z',math.pi/2,1))

def rotations(angles:ArrayLike|None=None)->dict[str,NDArray]:
    angles=np.full(3,math.pi/2) if angles is None else _real(angles,(3,),'angles')
    return {'I':np.eye(3),**{l:rotation(np.eye(3)[i],angles[i]) for i,l in enumerate('XYZ')}}

def measurement_matrix(*, angles:ArrayLike|None=None, phase_offset:float=0.0, extended:bool=False)->NDArray:
    rs=rotations(angles);basis=np.eye(15);rows=[]
    for s in SCHEDULE+(EXTRAS if extended else ()):
        phase=s.phase+(phase_offset if s.phase else 0.0)
        rows.append([bloch_readout(v,rs[s.label],phase)[s.axis] for v in basis])
    return np.asarray(rows)

def direct_mean(rho:ArrayLike, axis:ArrayLike, angle:float, phase:float, measured_axis:int)->float:
    coefficients(rho)
    if measured_axis not in (0,1,2):raise ValueError('Measurement axis must be 0,1,2')
    v=exchange(phase)@np.kron(spin_rotation(axis,angle),I2)
    return float(np.trace(np.asarray(rho)@v.conj().T@np.kron(SIGMA[measured_axis],I2)@v).real)

def recover(means:ArrayLike)->NDArray:
    """Explicit fifteen-mean inverse; no projection or clipping is applied."""
    y=_real(means,(15,),'means');a=y[:3];b=y[3:6];c=y[6:9]-(a+b)/2
    rs=rotations();u=y[9:12]-(rs['X']@a+b)/2
    vx,vy=y[12:14]-(rs['Y']@a+b)[:2]/2;wz=y[14]-(rs['Z']@a+b)[2]/2
    xx,yy,zz=vy+wz-u[0],u[0]+wz-vy,u[0]+vy-wz
    sxz=u[1]-u[2]+c[2];sxy=c[1]-u[1]-u[2];syz=-2*vx-sxy+c[2]+c[0]
    t=np.array([[xx,sxy-c[2],sxz+c[1]],[sxy+c[2],yy,syz-c[0]],[sxz-c[1],syz+c[0],zz]])
    return np.r_[a,b,t.ravel()]

def correlation_design(rs:list[NDArray])->NDArray:
    bs=np.eye(9).reshape(9,3,3)
    return np.vstack([np.column_stack([skew_record(r@b) for b in bs]) for r in rs])

def symmetric_basis()->NDArray:
    out=[np.diag(np.eye(3)[i]) for i in range(3)]
    for i,j in [(0,1),(0,2),(1,2)]:
        b=np.zeros((3,3));b[i,j]=b[j,i]=1/math.sqrt(2);out.append(b)
    return np.array(out)

def symmetric_design(angles:ArrayLike)->NDArray:
    rs=rotations(angles);bs=symmetric_basis()
    return np.vstack([np.column_stack([skew_record(rs[l]@b) for b in bs]) for l in 'XYZ'])

def angular_norm_squared(s:ArrayLike,n:ArrayLike,angle:float)->float:
    s=_real(s,(3,3),'symmetric correlation');n=_real(n,(3,),'axis')
    if np.linalg.norm(s-s.T)>1e-9 or not np.linalg.norm(n):raise ValueError('Symmetric matrix and nonzero axis required')
    n=n/np.linalg.norm(n);sn=s@n;mixed=sn-n*(n@sn)
    return float((1-math.cos(angle))/2*(mixed@mixed)+math.sin(angle)**2/4*(np.trace(s)-n@sn)**2)

def project_density(rho:ArrayLike)->NDArray:
    """Frobenius projection onto density matrices; not binomial maximum likelihood."""
    h=np.asarray(rho,complex)
    if h.shape!=(4,4) or not np.isfinite(h).all() or np.linalg.norm(h-h.conj().T)>1e-9:
        raise ValueError('Expected finite Hermitian 4x4 matrix')
    eig,u=np.linalg.eigh(h);descending=np.sort(eig)[::-1]
    c=np.cumsum(descending)-1;k=np.nonzero(descending-c/np.arange(1,5)>0)[0][-1]
    threshold=c[k]/(k+1);p=np.maximum(eig-threshold,0)
    return (u*p)@u.conj().T

def covariance(means:ArrayLike, shots:ArrayLike)->NDArray:
    y=_real(means,(15,),'means');n=_real(shots,(15,),'shots')
    if np.any(np.abs(y)>1+1e-10) or np.any(n<=0):raise ValueError('Means outside [-1,1] or nonpositive shot count')
    k=np.linalg.inv(measurement_matrix())
    return (k*((1-y*y)/n))@k.T

def shot_weights()->NDArray:
    return np.sum(np.linalg.inv(measurement_matrix())**2,axis=0)

def minimax_allocation(total:int)->NDArray:
    """Integer allocation by rounding the continuous minimax proportions.

    This is not an integer-optimality claim. At least one shot per mean is kept.
    """
    if not isinstance(total,int) or total<15:raise ValueError('Integer total >= 15 required')
    w=np.sqrt(shot_weights());target=(total-15)*w/w.sum();out=np.floor(target).astype(int)+1
    idx=np.argsort(-(target-np.floor(target)))[:total-int(out.sum())];out[idx]+=1
    return out

def worst_case_mse(shots:ArrayLike)->float:
    n=_real(shots,(15,),'shots')
    if np.any(n<=0):raise ValueError('Positive allocations required')
    return float(np.sum(shot_weights()/n)/4)

def consistency_operator()->NDArray:
    mat=measurement_matrix(extended=True);k=np.linalg.inv(mat[:15])
    return np.column_stack([-mat[15:]@k,np.eye(3)])

def systematic_error_bound(e_norm:float,matrix_error_norm:float)->float:
    if min(e_norm,matrix_error_norm)<0:raise ValueError('Nonnegative norms required')
    s=np.linalg.svd(measurement_matrix(),compute_uv=False)[-1]
    return (e_norm+math.sqrt(3)*matrix_error_norm)/(2*s)

def confidence_radius(shots:int,failure_probability:float)->float:
    if not isinstance(shots,int) or shots<=0 or not 0<failure_probability<1:raise ValueError('Invalid confidence inputs')
    eps=math.sqrt(2*math.log(30/failure_probability)/shots)
    return min(1.0,systematic_error_bound(math.sqrt(15)*eps,0))

def random_density(rng:np.random.Generator,rank:int=4)->NDArray:
    if rank not in (1,2,3,4):raise ValueError('Rank must lie in 1..4')
    z=rng.normal(size=(4,rank))+1j*rng.normal(size=(4,rank));rho=z@z.conj().T
    return rho/np.trace(rho)
