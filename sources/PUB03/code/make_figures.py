"""Render numerical figures from saved data; no empirical curves are implied."""
from pathlib import Path
import argparse
import numpy as np
import matplotlib.pyplot as plt
ROOT=Path(__file__).resolve().parents[1]

def finish(fig,ax,name,show):
    ax.tick_params(labelsize=12.5);ax.grid(True,alpha=.22)
    ax.legend(fontsize=12.5,frameon=True,
              loc='upper right' if name=='finite_samples' else 'best')
    fig.tight_layout()
    for ext in ('pdf','svg','png'):
        fig.savefig(ROOT/'figures'/f'{name}.{ext}',dpi=190)
    if show:plt.show()
    plt.close(fig)

def main(show=False):
    plt.rcParams['svg.fonttype']='none'
    out=ROOT/'figures';out.mkdir(exist_ok=True)
    d=np.genfromtxt(ROOT/'data/same_shape_tides.csv',delimiter=',',names=True)
    fig,ax=plt.subplots(figsize=(7.2,4.3))
    for col,label,ls,m in [('trace_w0',r'$\omega=0$','-','o'),('trace_w02',r'$\omega=0.2$','--','s'),('trace_w05',r'$\omega=0.5$','-.','^')]:
        ax.plot(d['time'],d[col],linestyle=ls,marker=m,markevery=40,label=label)
    ax.set_title('Identical shape histories, different tides',fontsize=15)
    ax.set_xlabel('Proper time (model time units)',fontsize=13)
    ax.set_ylabel('Tidal trace (model time units$^{-2}$)',fontsize=13)
    finish(fig,ax,'same_shape_tides',show)
    d=np.genfromtxt(ROOT/'data/caustic_sensitivity.csv',delimiter=',',names=True)
    fig,ax=plt.subplots(figsize=(7.2,4.3))
    for eps,ls,m in [(1e-8,'-','o'),(1e-6,'--','s'),(1e-4,'-.','^')]:
        e=d[d['Gdd_error']==eps]
        ax.loglog(e['minimum_G_eigenvalue'],e['tidal_error'],linestyle=ls,marker=m,markevery=15,
                  label=rf'$\epsilon=10^{{{int(np.log10(eps))}}}$')
        # The evaluated generalized spectrum is plotted; the exact bound is saved
        # alongside it and checked independently in test_22.
    ax.set_title('A flat caustic amplifies derivative error',fontsize=15)
    ax.set_xlabel('Smallest Gram eigenvalue (model length$^2$)',fontsize=13)
    ax.set_ylabel('Tidal eigenvalue error (model time$^{-2}$)',fontsize=13)
    finish(fig,ax,'caustic_sensitivity',show)
    d=np.genfromtxt(ROOT/'data/finite_samples.csv',delimiter=',',names=True)
    fig,ax=plt.subplots(figsize=(7.2,4.3))
    ax.plot(d['time'],d['constant_length'],linestyle='--',label='Constant separation')
    ax.plot(d['time'],d['ripple_length'],linestyle='-',label='Intersample expansion')
    nodes=np.arange(5,dtype=float)
    ax.plot(nodes,np.ones(5),linestyle='none',marker='o',markersize=7,label='Identical sampled data')
    ax.set_title('Equal snapshots do not determine a tide',fontsize=15)
    ax.set_xlabel('Proper time (model time units)',fontsize=13)
    ax.set_ylabel('Relative separation',fontsize=13)
    ax.set_ylim(.996,1.075)
    finish(fig,ax,'finite_samples',show)
    print('Three calculated figures rendered from the saved CSV files.')
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--show',action='store_true');a=p.parse_args();main(a.show)
