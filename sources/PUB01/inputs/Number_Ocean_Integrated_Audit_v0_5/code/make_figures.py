#!/usr/bin/env python3
"""Reproduce the two v0.5 numerical figures. No data-driven claims rely on pixels."""
from pathlib import Path
import csv
import numpy as np
import matplotlib.pyplot as plt
from integrated_ocean import orbit, word
ROOT=Path(__file__).resolve().parents[1]
with (ROOT/'data/q1553_word_complexity.csv').open() as f:
    rows=list(csv.DictReader(f))
xs=[int(r['digits']) for r in rows]
fig,ax=plt.subplots(figsize=(9,5))
ax.plot(xs,[int(r['actual_words']) for r in rows],'o-',label='Actual words in the 1,552-state cycle')
ax.plot(xs,[int(r['unrestricted_words']) for r in rows],'--',label='All possible decimal words')
ax.set_yscale('log');ax.set_xticks(xs)
ax.set_xlabel('Consecutive digits read');ax.set_ylabel('Number of different words (logarithmic scale)')
ax.set_title('Modulo 1553: complete short-word coverage, then exact saturation')
ax.grid(True,which='major',alpha=.25);ax.legend();fig.tight_layout()
fig.savefig(ROOT/'figures/word_language_boundary.png',dpi=180);plt.close(fig)
_,states=orbit(2,65,1)
signals={'Retained remainder':np.asarray(states,dtype=float),
         'One-bit readout':np.asarray([word(2,65,r,1) for r in states],dtype=float),
         'Three-bit sliding readout':np.asarray([word(2,65,r,3) for r in states],dtype=float)}
fig,ax=plt.subplots(figsize=(9,5))
for label,signal in signals.items():
    spec=np.abs(np.fft.fft(signal-signal.mean()))
    ax.plot(range(len(states)),spec/spec.max(),'o-',label=label)
ax.set_xticks(range(len(states)))
ax.set_xlabel('Fourier harmonic index over the same 12-state cycle')
ax.set_ylabel('Magnitude, normalized separately for each signal')
ax.set_title('Different readouts preserve exactly the same harmonic zeros')
ax.grid(True,alpha=.25);ax.legend();fig.tight_layout()
fig.savefig(ROOT/'figures/spectral_support_bridge.png',dpi=180);plt.close(fig)
