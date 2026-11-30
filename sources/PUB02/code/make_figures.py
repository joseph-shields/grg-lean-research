#!/usr/bin/env python3
"""Render the manuscript's exact data; colors use matplotlib defaults."""
import argparse,csv
from pathlib import Path
import matplotlib.pyplot as plt
ROOT=Path(__file__).resolve().parents[1]
def read(name):
 with (ROOT/'data'/name).open() as f:return list(csv.DictReader(f))
def make(show=False):
 out=ROOT/'figures';out.mkdir(exist_ok=True)
 d=read('sampling_ambiguity.csv');fig,ax=plt.subplots(figsize=(6.5,3.75))
 x=[int(a['number_readings']) for a in d]
 ax.plot(x,[int(a['five_step_fibre']) for a in d],marker='o',label='Every fifth update')
 ax.plot(x,[int(a['repaired_fibre']) for a in d],marker='s',linestyle='--',label='Third sample moved to time 6')
 ax.set(xlabel='Number of retained readings',ylabel='Compatible initial states',xticks=[1,2,3,5,7,10],yticks=[1,5,15,30])
 ax.xaxis.label.set_size(11);ax.yaxis.label.set_size(11)
 ax.legend(fontsize=11);ax.grid(True,alpha=.22);ax.tick_params(labelsize=11)
 fig.tight_layout()
 for ext in ['pdf','svg','png']:fig.savefig(out/f'sampling_ambiguity.{ext}',dpi=200)
 if show:plt.show()
 plt.close(fig)
 d=read('corrupted_record.csv');fig,ax=plt.subplots(figsize=(6.5,3.75))
 x=[int(a['time']) for a in d];truth=[int(a['original']) for a in d]
 ax.plot(x,truth,label='Original record',linewidth=1.3)
 ax.plot(x,[int(a['received']) for a in d],linestyle='none',marker='x',markersize=8,label='Received record')
 ax.plot(x,[int(a['reconstructed']) for a in d],linestyle='none',marker='o',fillstyle='none',markersize=7,label='Reconstructed record')
 ax.set(xlabel='Known update index',ylabel='Scalar residue modulo 30',xticks=list(range(9)),ylim=(-1,31))
 ax.xaxis.label.set_size(11);ax.yaxis.label.set_size(11)
 ax.legend(fontsize=11);ax.grid(True,alpha=.22);ax.tick_params(labelsize=11)
 fig.tight_layout()
 for ext in ['pdf','svg','png']:fig.savefig(out/f'corrupted_record.{ext}',dpi=200)
 if show:plt.show()
 plt.close(fig)
 print('Two figures generated from saved CSVs in PDF, SVG and PNG formats.')
if __name__=='__main__':
 ap=argparse.ArgumentParser();ap.add_argument('--show',action='store_true');args=ap.parse_args();make(args.show)
