#!/usr/bin/env python3
"""A complete two-preparation example; no network or publication actions."""
from __future__ import annotations
import argparse
import json
from pathlib import Path
import filtering as f

def main() -> None:
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--level',type=int,choices=f.LEVELS[1:],default=58)
    parser.add_argument('--json',type=Path,help='Optional new local JSON output')
    args=parser.parse_args()
    plus,minus,contrast=f.optimal_pair(args.level)
    params=dict(mu=1.,eta=.05,a=10,b=10,radius_a=.05,radius_b=.05)
    first=f.paired_signal(args.level,.2,**params)
    second=f.paired_signal(args.level,.6,**params)
    record={'scope':'Calculated static model, not measured data','level':args.level,
            'relations':f.RELATIONS,'plus':[str(x) for x in plus],
            'minus':[str(x) for x in minus],'contrast':str(contrast),
            'input_parameters':params,'R1':.2,'R2':.6,
            'first_filtered_response':float(first),'second_filtered_response':float(second),
            'recovered_inverse_range':f.rate_from_pair(.2,.6,first,second),
            'field_inverse_range':float(f.rates(1.,.05)[f.mode_index(args.level)-1])}
    text=json.dumps(record,indent=2)+'\n'
    if args.json:
        if args.json.exists():parser.error('Output exists; choose a new path to preserve the previous run.')
        args.json.parent.mkdir(parents=True,exist_ok=True);args.json.write_text(text)
    print(text,end='')
if __name__=='__main__':main()
