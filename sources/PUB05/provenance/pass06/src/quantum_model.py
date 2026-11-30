"""Pass06: specified exchange and retained-environment models.

All spin times are dimensionless tau=A*t/hbar unless omega is supplied.
No measured atom, coupling, or physical implementation is inferred by this code.
"""
from __future__ import annotations
import math
import numpy as np
from numpy.typing import ArrayLike, NDArray
from scipy.linalg import expm

I2=np.eye(2,dtype=complex)
PAULI=(np.array([[0,1],[1,0]],complex),np.array([[0,-1j],[1j,0]],complex),np.diag([1,-1]).astype(complex))
SWAP=np.array([[1,0,0,0],[0,0,1,0],[0,1,0,0],[0,0,0,1]],complex)
EA=tuple(np.kron(p,I2) for p in PAULI)
EB=tuple(np.kron(I2,p) for p in PAULI)
CORR=tuple(np.kron(p,q) for p in PAULI for q in PAULI)
BASIS=EA+EB+CORR
LABELS=('ax','ay','az','bx','by','bz')+tuple('T'+i+j for i in 'xyz' for j in 'xyz')
H_EX=sum(CORR[3*i+i] for i in range(3))/4


def density(x:ArrayLike,dimension:int=4)->NDArray:
    r=np.asarray(x,dtype=complex)
    if r.shape!=(dimension,dimension) or not np.all(np.isfinite(r)):
        raise ValueError('Invalid density matrix dimensions or nonfinite entries')
    if np.max(np.abs(r-r.conj().T))>1e-10 or abs(np.trace(r)-1)>1e-10:
        raise ValueError('Density matrix must be Hermitian with unit trace')
    if np.linalg.eigvalsh(r).min() < -1e-10:
        raise ValueError('Density matrix is not positive')
    return r


def coordinates(rho:ArrayLike):
    r=np.asarray(rho,complex)
    return np.array([np.trace(r@o).real for o in BASIS])


def from_coordinates(v:ArrayLike)->NDArray:
    v=np.asarray(v,float)
    if v.shape!=(15,) or not np.all(np.isfinite(v)):raise ValueError('Expected 15 finite real coefficients')
    return (np.eye(4)+sum(t*p for t,p in zip(v,BASIS)))/4


def exchange(tau:float)->NDArray:
    """Physical hyperfine exchange up to an irrelevant common phase."""
    return math.cos(tau/2)*np.eye(4)-1j*math.sin(tau/2)*SWAP


def rotation(axis:ArrayLike,angle:float)->NDArray:
    n=np.asarray(axis,float)
    if n.shape!=(3,) or not np.isfinite(n).all() or np.linalg.norm(n)==0:
        raise ValueError('Rotation axis must be finite and nonzero')
    n=n/np.linalg.norm(n)
    return math.cos(angle/2)*I2-1j*math.sin(angle/2)*sum(n[i]*PAULI[i] for i in range(3))


def rotate_correlation_matrix(axis:ArrayLike,angle:float)->NDArray:
    r=rotation(axis,angle)
    return np.array([[np.trace(PAULI[i]@r@PAULI[j]@r.conj().T).real/2 for j in range(3)] for i in range(3)])


def evolve(rho:ArrayLike,tau:float,local_rotation:NDArray|None=None):
    r=np.asarray(rho,complex)
    if local_rotation is not None:
        v=np.kron(local_rotation,I2);r=v@r@v.conj().T
    u=exchange(tau)
    return u@r@u.conj().T


def local_bloch(rho:ArrayLike,side:int=0):
    return np.array([np.trace(np.asarray(rho)@o).real for o in (EA if side==0 else EB)])


def chirality(T:ArrayLike):
    t=np.asarray(T,float)
    return np.array([t[2,1]-t[1,2],t[0,2]-t[2,0],t[1,0]-t[0,1]])/2


def predicted_local(rho:ArrayLike,tau:float):
    v=coordinates(rho);a,b,T=v[:3],v[3:6],v[6:].reshape(3,3)
    return (1+math.cos(tau))*a/2+(1-math.cos(tau))*b/2+math.sin(tau)*chirality(T)

# Fifteen scalar expectation values from four preparation settings. Each is
# estimated on a separate ensemble, not sequentially measured on one atom.
MEASUREMENTS=tuple(
    [('I',0.0,i) for i in range(3)]+
    [('I',math.pi,i) for i in range(3)]+
    [('I',math.pi/2,i) for i in range(3)]+
    [('Rx',math.pi/2,i) for i in range(3)]+
    [('Ry',math.pi/2,i) for i in (0,1)]+
    [('Rz',math.pi/2,2)]
)
ROTATIONS={'I':I2,'Rx':rotation([1,0,0],math.pi/2),
           'Ry':rotation([0,1,0],math.pi/2),'Rz':rotation([0,0,1],math.pi/2)}


def measurement_operators():
    result=[]
    for label,tau,axis in MEASUREMENTS:
        v=exchange(tau)@np.kron(ROTATIONS[label],I2)
        result.append(v.conj().T@EA[axis]@v)
    return tuple(result)


def tomography_matrix():
    return np.array([[np.trace(o@p).real/4 for p in BASIS] for o in measurement_operators()])


def measure(rho:ArrayLike):
    return np.array([np.trace(np.asarray(rho)@o).real for o in measurement_operators()])


def recover_coordinates(y:ArrayLike):
    y=np.asarray(y,float)
    if y.shape!=(15,) or not np.isfinite(y).all():raise ValueError('Expected 15 finite mean values')
    a,b=y[:3],y[3:6]
    c=y[6:9]-(a+b)/2
    rx=rotate_correlation_matrix([1,0,0],math.pi/2)
    ry=rotate_correlation_matrix([0,1,0],math.pi/2)
    rz=rotate_correlation_matrix([0,0,1],math.pi/2)
    u=y[9:12]-(rx@a+b)/2
    vx,vy=y[12:14]-(ry@a+b)[:2]/2
    wz=y[14]-(rz@a+b)[2]/2
    sx,sy,sz=vy+wz-u[0],u[0]+wz-vy,u[0]+vy-wz
    s13=u[1]-u[2]+c[2]
    s12=c[1]-u[1]-u[2]
    s23=-2*vx-s12+c[2]+c[0]
    t=np.array([[sx,s12-c[2],s13+c[1]],
                [s12+c[2],sy,s23-c[0]],
                [s13-c[1],s23+c[0],sz]])
    return np.r_[a,b,t.ravel()]


def detuned_hamiltonian(omega:float,delta:float):
    return omega*H_EX+delta*(EA[2]-EB[2])/4


def environment_unitary(lam:float):
    if not -1<=lam<=1:raise ValueError('Coherence multiplier must lie in [-1,1]')
    r=np.array([[lam,math.sqrt(max(0,1-lam*lam))],[math.sqrt(max(0,1-lam*lam)),-lam]],complex)
    return np.kron(np.diag([1,0]),I2)+np.kron(np.diag([0,1]),r)


def partial_trace_environment(rho):
    return np.einsum('abcb->ac',np.asarray(rho).reshape(2,2,2,2))


def reset_environment(rho,p:float):
    if not 0<=p<=1:raise ValueError('Reset probability must lie in [0,1]')
    return (1-p)*rho+p*np.kron(partial_trace_environment(rho),np.diag([1,0]))


def environment_history(lam:float,p:float,steps:int,rho0:ArrayLike|None=None):
    if steps<0:raise ValueError('Nonnegative step count required')
    state=np.ones((2,2),complex)/2 if rho0 is None else density(rho0,2)
    u=environment_unitary(lam)
    whole=np.kron(state,np.diag([1,0]))
    out=[partial_trace_environment(whole)]
    for n in range(steps):
        if n:whole=reset_environment(whole,p)
        whole=u@whole@u.conj().T
        out.append(partial_trace_environment(whole))
    return np.array(out)


def coherence_recurrence(lam:float,p:float,steps:int):
    if not (-1<=lam<=1 and 0<=p<=1 and steps>=0):raise ValueError('Parameters out of domain')
    m=np.zeros(steps+1);m[0]=1
    if steps:m[1]=lam
    for n in range(steps-1):m[n+2]=p*lam*m[n+1]+(1-p)*m[n]
    return m


def reset_from_two_ticks(lam:float,m2:float):
    if abs(lam)>=1:raise ValueError('Reset unidentifiable at |lambda|=1')
    return (1-m2)/(1-lam*lam)


def s3_kernel(nodes:ArrayLike,N:int):
    x=np.asarray(nodes,float)
    if x.ndim!=2 or x.shape[1]!=4 or N<0:raise ValueError('Expected S3 node array and nonnegative degree')
    q=x@x.T
    u0=np.ones_like(q)
    if N==0:return u0/len(x)
    u1=2*q
    for _ in range(2,N+1):u0,u1=u1,2*q*u1-u0
    return (N+1)*u1/len(x)
