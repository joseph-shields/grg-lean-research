"""Render saved calculation tables. Colours use matplotlib defaults."""
from pathlib import Path
import argparse, csv
import numpy as np
import matplotlib.pyplot as plt
ROOT=Path(__file__).resolve().parents[1]
def read(name):
    with (ROOT/'data'/name).open() as f:return list(csv.DictReader(f))
def save(fig,name,show):
    fig.tight_layout()
    for ext in ['pdf','svg','png']:fig.savefig(ROOT/'figures'/f'{name}.{ext}',dpi=190)
    if show:plt.show()
    plt.close(fig)
def main(show=False):
    (ROOT/'figures').mkdir(exist_ok=True)
    rows=read('information_spectra.csv');fig,ax=plt.subplots(figsize=(7.2,3.8))
    for key,label,ls,marker in [('perpendicular','Three perpendicular planes','--','o'),('oblique','Three spanning oblique planes','-.','s'),('balanced','Six balanced planes','-','^')]:
        r=[x for x in rows if x['design']==key];ax.plot([int(x['tensor_direction']) for x in r],[float(x['information_per_orbit']) for x in r],ls=ls,marker=marker,label=label)
    ax.set(xlabel='Independent tensor direction, weakest to strongest',ylabel='Normalized information per orbit',xticks=range(1,6));ax.grid(alpha=.22);ax.legend(fontsize=10)
    save(fig,'plane_information',show)
    rows=read('two_full_angle.csv');angles=[float(x['angle_degrees']) for x in rows]
    fig,ax=plt.subplots(figsize=(7.2,3.7));ax.plot(angles,[float(x['lambda1']) for x in rows],label='Weakest full-readout direction')
    ax.axhline(1/3,ls='--',label='Perpendicular optimum: 1/3');ax.set(xlabel='Angle between the two unoriented orbit normals (degrees)',ylabel='Smallest information eigenvalue');ax.set_xlim(0,90);ax.grid(alpha=.22);ax.legend(fontsize=10)
    save(fig,'two_plane_conditioning',show)
    rows=read('erasure_spectra.csv');fig,ax=plt.subplots(figsize=(7.2,3.7))
    mins=[];maxs=[]
    for k in range(1,7):
        vals=[max(0.,float(x['lambda1'])) for x in rows if int(x['retained'])==k];mins.append(min(vals));maxs.append(max(vals))
    ax.plot(range(1,7),mins,marker='o',label='Worst retained subset');ax.plot(range(1,7),maxs,ls='--',marker='s',label='Best retained subset')
    ax.set(xlabel='Number of balanced-design orbital planes retained',ylabel='Smallest information eigenvalue',xticks=range(1,7));ax.grid(alpha=.22);ax.legend(fontsize=10)
    save(fig,'lost_orbits',show)
    rows=read('reversed_pair_control.csv');fig,ax=plt.subplots(figsize=(7.2,3.7))
    ax.plot([float(x['rotation_amplitude']) for x in rows],[float(x['unpaired_tensor_error']) for x in rows],label='Unpaired data; nuisance ignored',marker='o',markevery=16)
    ax.plot([float(x['rotation_amplitude']) for x in rows],[float(x['paired_tensor_error']) for x in rows],ls='--',marker='s',markevery=16,label='Matched reversed pairs; nuisance separated')
    ax.set(xlabel='Common rotation rate (model time$^{-1}$)',ylabel='Tensor error (model units)');ax.grid(alpha=.22);ax.legend(fontsize=10)
    save(fig,'reversed_pairs',show)
    print('Four calculated figures saved in PDF, SVG and PNG formats; no measured data used.')
if __name__=='__main__':
    p=argparse.ArgumentParser();p.add_argument('--show',action='store_true');a=p.parse_args();main(a.show)
