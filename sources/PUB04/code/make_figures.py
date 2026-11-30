#!/usr/bin/env python3
"""Create separate, reproducible figures from saved exact/model data."""
from pathlib import Path
import argparse,csv,json
import numpy as np
import matplotlib.pyplot as plt
ROOT=Path(__file__).resolve().parents[1]
def save(fig,name,show=False):
    fig.tight_layout()
    for ext in ('pdf','svg','png'):
        fig.savefig(ROOT/'figures'/f'{name}.{ext}',dpi=190)
    if show:plt.show()
    plt.close(fig)
def main(show=False):
    # Typography is sized for the final 5.6--5.8 inch manuscript figures.
    plt.rcParams['font.size']=12
    (ROOT/'figures').mkdir(exist_ok=True)
    prep=json.loads((ROOT/'data/preparations_exact.json').read_text())[2]
    from fractions import Fraction
    pp=np.array([float(Fraction(x)) for x in prep['optimal_plus']]);pm=np.array([float(Fraction(x)) for x in prep['optimal_minus']])
    x=np.arange(5);fig,ax=plt.subplots(figsize=(7.2,3.5))
    ax.bar(x-.18,pp,width=.36,label='Preparation +',hatch='//')
    ax.bar(x+.18,pm,width=.36,label='Preparation −',hatch='..')
    for offset,vals,symbol in [(-.18,pp,'+'),(.18,pm,'−')]:
        for i,v in enumerate(vals):
            if v>0:ax.text(i+offset,v+.02,symbol,ha='center',va='bottom',fontsize=11)
    ax.set_xticks(x,['2','1','0','−1','−2']);ax.set(xlabel='Inner product of the two internal root labels',ylabel='Class probability',ylim=(0,1.0))
    ax.legend(loc='upper center',ncol=2);ax.grid(axis='y',alpha=.2);save(fig,'positive_preparations',show)
    data=np.genfromtxt(ROOT/'data/isolated_modes.csv',delimiter=',',names=True)
    fig,ax=plt.subplots(figsize=(7.2,3.8))
    for l,style,marker in zip((28,48,58,60),('-','--','-.',':'),('o','s','^','D')):
        ax.semilogy(data['R'],data[f'F{l}'],style,label=fr'$\lambda={l}$',marker=marker,markevery=30,markersize=4)
    ax.set(xlabel='Centre separation R (model length units)',ylabel='Isolated normalized\npotential response')
    ax.legend(ncol=2);ax.grid(True,alpha=.2);save(fig,'isolated_modes',show)
    data=np.genfromtxt(ROOT/'data/contrast_comparison.csv',delimiter=',',names=True)
    fig,ax=plt.subplots(figsize=(7.2,3.8));x=np.arange(4)
    for offset,key,label,hatch in [(-.24,'balanced','Symmetric pure-mode pair','//'),(0,'pure_ensemble_max_difference','Best individually pure pair','..'),(.24,'optimal','Best cancelling pair','xx')]:
        ax.bar(x+offset,data[key],width=.24,label=label,hatch=hatch)
        for xi,yi in zip(x+offset,data[key]):ax.text(xi,yi+1.4,f'{yi:.3g}',ha='center',fontsize=11)
    ax.set_xticks(x,['28','48','58','60']);ax.set(xlabel='Selected Laplacian level',ylabel='Response-difference coefficient D',ylim=(0,95))
    ax.legend(fontsize=11.5);ax.grid(axis='y',alpha=.2);save(fig,'contrast_limits',show)
    data=np.genfromtxt(ROOT/'data/kinetic_residual.csv',delimiter=',',names=True)
    fig,ax=plt.subplots(figsize=(7.0,3.6))
    ax.plot(data['zeta'],data['R1'],label=r'$R_1=150\zeta/\mu^2$')
    ax.plot(data['zeta'],data['R2'],'--',label=r'$R_2=10\zeta/\mu^2$')
    ax.set(xlabel=r'Added kinetic coefficient $\zeta$',ylabel='Range residual\n(model length squared)');ax.legend();ax.grid(alpha=.2)
    save(fig,'kinetic_residual',False)
    data=np.genfromtxt(ROOT/'data/pinning_drift.csv',delimiter=',',names=True)
    fig,ax=plt.subplots(figsize=(7.0,3.6))
    ax.plot(data['second_depth_a'],data['apparent_rate'],label='Inferred rate when source pinning changes')
    ax.plot(data['second_depth_a'],data['true_rate'],'--',label='Actual fixed field rate')
    ax.set(xlabel='Pinning depth at the second separation',ylabel='Inverse range\n(model length inverse)');ax.legend(fontsize=11.5);ax.grid(alpha=.2)
    save(fig,'source_drift',False)
    print('Five calculated figures saved as PDF, SVG and PNG; no measured data used.')
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--show',action='store_true');args=p.parse_args();main(args.show)
