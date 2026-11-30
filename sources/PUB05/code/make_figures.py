#!/usr/bin/env python3
"""Render supplied CSVs; no empirical data and no automatic regeneration of inputs."""
from pathlib import Path
import argparse,csv
import numpy as np
import matplotlib.pyplot as plt
plt.rcParams.update({"font.size": 12, "axes.titlesize": 13, "axes.labelsize": 12, "xtick.labelsize": 11, "ytick.labelsize": 11})
ROOT=Path(__file__).resolve().parents[1]
def read(name):return np.genfromtxt(ROOT/'data'/name,delimiter=',',names=True)
def save(fig,name,show):
    fig.tight_layout()
    for ext in ['pdf','svg','png']:fig.savefig(ROOT/'figures'/f'{name}.{ext}',dpi=180)
    if show:plt.show()
    plt.close(fig)
def make(show=False):
    (ROOT/'figures').mkdir(exist_ok=True)
    x=read('hidden_pair.csv');fig,ax=plt.subplots(figsize=(7.2,4.7))
    ax.plot(x['exchange_phase'],x['first_three_norm'],ls='--',label='First three preparations: all means vanish')
    ax.plot(x['exchange_phase'],x['fourth_plus_z'],marker='o',markevery=30,label='Fourth preparation: state +')
    ax.plot(x['exchange_phase'],x['fourth_minus_z'],ls='-.',marker='s',markevery=30,label='Fourth preparation: state −')
    ax.set(xlabel='Exchange phase At/ℏ',ylabel='First-spin z mean',title='The fourth preparation exposes the hidden state')
    ax.legend(fontsize=11,loc='lower center',bbox_to_anchor=(.5,1.08),ncol=1);ax.set_title('The fourth preparation exposes the hidden state',pad=76);ax.grid(alpha=.22);save(fig,'fourth_preparation',show)
    x=read('angle_sensitivity.csv');fig,ax=plt.subplots(figsize=(7.2,3.75))
    for name,label,ls in [('diagonal_traceless','Diagonal trace-free (2 directions)','-'),('off_diagonal','Off-diagonal (3 directions)','--'),('scalar','Scalar (1 direction)','-.')]:
        ax.plot(x['angle_over_pi'],x[name],ls=ls,label=label)
    ax.axvline(.5,ls=':',lw=1);ax.set(xlabel='Common rotation angle / π',ylabel='Squared singular value',title='Rotation angle controls the weakest sensitivity')
    ax.legend(fontsize=11,loc='upper left');ax.grid(alpha=.22);save(fig,'angle_sensitivity',show)
    x=read('calibration_control.csv');fig,ax=plt.subplots(figsize=(7.2,3.75))
    ax.plot(x['angle_error'],x['ideal_inverse_trace_discrepancy'],label='Error from assuming ideal controls')
    ax.plot(x['angle_error'],x['consistency_residual_norm'],ls='--',label='Norm of three additional-readout residuals')
    ax.set(xlabel='Specified control-error amplitude (radians)',ylabel='Dimensionless discrepancy',title='Additional readings test the assumed controls')
    ax.legend(fontsize=11);ax.grid(alpha=.22);save(fig,'calibration_control',show)
    x=read('measurement_schedule.csv');fig,ax=plt.subplots(figsize=(7.2,3.75))
    i=np.arange(1,16);ax.bar(i,x['continuous_shot_fraction'],label='Minimax allocation for this fixed inverse',hatch='//')
    ax.axhline(1/15,ls='--',label='Equal allocation');ax.set(xlabel='Scalar measurement index',ylabel='Fraction of total shots',title='Minimax shot allocation for the fixed inverse')
    ax.set_xticks(i);ax.legend(fontsize=11);save(fig,'shot_allocation',show)
    print('Four calculated figures saved as PDF, SVG and PNG.')
if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('--show',action='store_true');args=ap.parse_args();make(args.show)
