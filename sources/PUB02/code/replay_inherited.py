#!/usr/bin/env python3
"""Replay only the 19 inherited modular-recovery methods; no Collatz jobs."""
from pathlib import Path
import importlib, json, sys, unittest
ROOT=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(ROOT/'provenance/pass08'))
m=importlib.import_module('test_arithmetic')
names=[n for n in unittest.defaultTestLoader.getTestCaseNames(m.ArithmeticChecks)
       if int(n.split('_')[1]) <= 18 or n.startswith('test_35_')]
suite=unittest.TestSuite(m.ArithmeticChecks(n) for n in names)
result=unittest.TextTestRunner(verbosity=2).run(suite)
output={'selected_methods':names,'methods':result.testsRun,'successful':result.wasSuccessful(),
 'counts':m.COUNTS,'note':'Selected unchanged ancestor methods; outside-article Collatz and stored replay checks excluded.'}
(ROOT/'audit/inherited_selected.json').write_text(json.dumps(output,indent=2)+'\n')
raise SystemExit(0 if result.wasSuccessful() else 1)
