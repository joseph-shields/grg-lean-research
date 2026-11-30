#!/usr/bin/env python3
"""Independent bounded checks of the Pass08 general proofs.

Each method records its actual case count. Repeating with -O is not counted
as additional methods. Historical billion-start runs are not replayed.
"""
import hashlib,itertools,json,math,os,platform,random,sys,time,unittest
from collections import Counter
from fractions import Fraction
from pathlib import Path
from arithmetic import *
ROOT=Path(__file__).resolve().parents[1]
COUNTS={}

def record(name,count):COUNTS[name]=count

def words(h):return itertools.product((0,1),repeat=h)

class ArithmeticChecks(unittest.TestCase):
 def test_01_companion_powers(self):
  c=0
  for k in range(1,5):
   a,b,c0,d=1,0,0,1
   for n in range(61):
    u,v=row(n,1000000007,k)
    self.assertEqual((u,v),(a%1000000007,b%1000000007))
    self.assertEqual(a*d-b*c0,(-1)**n)
    a,b,c0,d=b,a+k*b,d,c0+k*d;c+=1
  record('companion powers',c)
 def test_02_pair_determinant(self):
  c=0
  for k in range(1,5):
   for i in range(13):
    for j in range(i+1,18):
     ai,bi=recurrence_pair(k,i);aj,bj=recurrence_pair(k,j)
     det=(bi-k*ai)*aj-ai*(bj-k*aj)
     self.assertEqual(det,(-1)**i*recurrence_pair(k,j-i)[0]);c+=1
  record('pair determinants',c)
 def test_03_strong_divisibility(self):
  c=0
  for k in range(1,5):
   for m in range(1,61):
    for n in range(1,61):
     self.assertEqual(gcd(recurrence_pair(k,m)[0],recurrence_pair(k,n)[0]),recurrence_pair(k,gcd(m,n))[0]);c+=1
  record('strong divisibility',c)
 def test_04_fibre_counts(self):
  c=states=0
  sets=[(0,d) for d in range(1,13)]+[(0,3,8),(1,4,9),(0,5,10),(0,2,7)]
  for q in range(2,19):
   for k in range(1,4):
    for times in sets:
     rows=[row(t,q,k) for t in times]
     images=Counter(tuple((u*a+v*f)%q for u,v in rows) for a in range(q) for f in range(q))
     self.assertEqual(set(images.values()),{ambiguity_count(times,q,k)})
     c+=1;states+=q*q
  record('exact fibre systems',c);record('state/schedule comparisons for fibres',states)
 def test_05_gcd_of_lags(self):
  rng=random.Random(80805)
  for _ in range(1000):
   q=rng.randrange(2,200);k=rng.randrange(1,5);t=sorted(rng.sample(range(100),rng.randrange(2,9)))
   d=0
   for ti in t:d=gcd(d,ti-t[0])
   self.assertEqual(ambiguity_count(t,q,k),gcd(q,recurrence_pair(k,d,q)[0]))
  record('irregular lag systems',1000)
 def test_06_joint_nonunit_recovery(self):
  self.assertEqual([ambiguity_count(t,30) for t in itertools.combinations((0,3,8),2)],[2,3,5])
  c=0
  for a in range(30):
   for f in range(30):
    for times in [(0,3,8),(4,7,12)]:
     ys=codeword((a,f),times,30);self.assertEqual(recover_exact(times,ys,30),(a,f));c+=1
    y=codeword((a,f),(0,3,8),30)
    self.assertEqual((y[2]-10*y[1]-3*y[0])%30,f)
  record('joint three-reading full reconstructions',c)
 def test_07_indefinitely_blind_strobe(self):
  for n in range(2,41):
   self.assertEqual(ambiguity_count(tuple(5*j for j in range(n)),30),5)
   self.assertEqual(ambiguity_count(tuple(5*j for j in range(n))+(6,),30),1)
  record('strobe and one-timing repairs',78)
 def test_08_general_sensor(self):
  systems=0
  for q in range(2,12):
   for k in (1,2):
    for u,v in itertools.product(range(q),repeat=2):
     det=u*u+k*u*v-v*v
     images={((u*a+v*f)%q,(v*a+(u+k*v)*f)%q) for a,f in itertools.product(range(q),repeat=2)}
     self.assertEqual(len(images)==q*q,gcd(q,det)==1);systems+=1
  record('general sensors',systems)
 def test_09_eigen_readout_cannot_self_repair(self):
  q,beta=89,10
  images=Counter()
  for a,f in itertools.product(range(q),repeat=2):
   vals=[];x,y=a,f
   for t in range(9):vals.append((x+beta*y)%q);x,y=y,(x+y)%q
   expected=tuple(pow(beta,t,q)*((a+beta*f)%q)%q for t in range(9))
   self.assertEqual(tuple(vals),expected);images[tuple(vals)]+=1
  self.assertEqual(len(images),q);self.assertEqual(set(images.values()),{q})
  record('eigen-readout histories',q*q)
 def test_10_rank_of_apparition(self):
  cases=0
  for k in range(1,5):
   for p in [2,3,5,7,11,13,17,19,23,29,31,37]:
    z=rank_apparition(k,p)
    for n in range(1,6*z+1):
     self.assertEqual(recurrence_pair(k,n,p)[0]==0,n%z==0);cases+=1
  record('rank-of-apparition multiples',cases)
 def test_11_exact_hamming_distance(self):
  c=states=0
  for q in range(2,26):
   for k in (1,2,3):
    for times in [(0,3,8),tuple(range(9)),(0,5,10),(0,7,11,18)]:
     rows=[row(t,q,k) for t in times]
     actual=min(sum((u*a+v*f)%q!=0 for u,v in rows) for a,f in itertools.product(range(q),repeat=2) if a or f)
     self.assertEqual(actual,separation_distance(times,q,k));c+=1;states+=q*q-1
  record('exhaustive distance systems',c);record('nonzero difference records',states)
 def test_12_distance_attaining_witness(self):
  c=0
  for q in range(2,101):
   for k in (1,2,3):
    for times in [tuple(range(12)),(0,3,8),tuple(5*i for i in range(8))]:
     witness=distance_witness(times,q,k);self.assertNotEqual(witness,(0,0))
     self.assertEqual(sum(v!=0 for v in codeword(witness,times,q,k)),separation_distance(times,q,k));c+=1
  record('distance-attaining witnesses',c)
 def test_13_prime_power_distinction(self):
  for n in range(2,21):
   ds=[separation_distance(tuple(range(n)),q) for q in (5,25,125)]
   self.assertEqual(len(set(ds)),1)
  self.assertEqual(ambiguity_count((0,25),5),5)
  self.assertEqual(ambiguity_count((0,25),25),25)
  self.assertEqual(ambiguity_count((0,25),125),25)
  record('prime-power distance systems',57)
 def test_14_two_corrupted_symbols(self):
  rng=random.Random(80814);times=tuple(range(9));self.assertEqual(separation_distance(times,30),6)
  for _ in range(160):
   state=(rng.randrange(30),rng.randrange(30));obs=list(codeword(state,times,30))
   for i in rng.sample(range(9),2):obs[i]=(obs[i]+rng.randrange(1,30))%30
   self.assertEqual(decode_bounded(times,obs,30,errors=2),state)
  record('two-substitution decodings',160)
 def test_15_five_erased_symbols(self):
  times=tuple(range(9));count=0
  for state in [(0,0),(7,11),(29,29),(15,10)]:
   for erase in itertools.combinations(range(9),5):
    obs=list(codeword(state,times,30))
    for i in erase:obs[i]=None
    self.assertEqual(decode_bounded(times,obs,30),state);count+=1
  record('five-erasure decodings',count)
 def test_16_mixed_corruption_erasure(self):
  rng=random.Random(80816);times=tuple(range(9))
  for _ in range(160):
   state=(rng.randrange(30),rng.randrange(30));obs=list(codeword(state,times,30));ids=rng.sample(range(9),4)
   for i in ids[:3]:obs[i]=None
   obs[ids[3]]=(obs[ids[3]]+rng.randrange(1,30))%30
   self.assertEqual(decode_bounded(times,obs,30,errors=1),state)
  record('one-error three-erasure decodings',160)
 def test_17_sharp_distance_boundary(self):
  times=tuple(range(9));w=distance_witness(times,30);cw=codeword(w,times,30);where=[i for i,x in enumerate(cw) if x]
  obs=[0]*9
  for i in where[:3]:obs[i]=cw[i]
  self.assertEqual(sum(x!=y for x,y in zip(obs,cw)),3)
  with self.assertRaisesRegex(ValueError,'Ambiguous'):decode_bounded(times,obs,30,errors=3)
  erased=[None if i in where else 0 for i in range(9)]
  with self.assertRaisesRegex(ValueError,'Ambiguous'):decode_bounded(times,erased,30)
  record('sharp corruption and erasure ambiguity controls',2)
 def test_18_inconsistent_records_and_inputs(self):
  values=list(codeword((7,11),tuple(range(6)),30));values[-1]=(values[-1]+1)%30
  with self.assertRaisesRegex(ValueError,'Inconsistent'):recover_exact(tuple(range(6)),values,30)
  with self.assertRaises(ValueError):recover_exact((0,5),(7,2),30)
  with self.assertRaises(ValueError):codeword((0,0),(0,0),5)
  with self.assertRaises(ValueError):decode_bounded((0,1),(0,0),2000)
  with self.assertRaises(ValueError):recurrence_pair(0,1)
  record('invalid/ambiguous input rejection controls',5)
 def test_19_collatz_affine_forward(self):
  cases=0
  for n in range(4096):
   for h in (0,1,2,3,5,8,12,16):
    bits,end=parity_record(n,h);A,B,M=word_affine(bits)
    self.assertEqual(A*n+B,M*end);self.assertEqual(word_residue(bits),n%M);cases+=1
  record('direct Collatz prefix comparisons',cases)
 def test_20_all_finite_parity_cylinders(self):
  count=0
  for h in range(15):
   residues=set()
   for bits in words(h):
    n=word_residue(bits);self.assertEqual(parity_record(n,h)[0],bits);residues.add(n);count+=1
   self.assertEqual(residues,set(range(1<<h)))
  record('all parity-word cylinders through length14',count)
 def test_21_all_positive_cylinder_lifts(self):
  count=0
  for h in range(11):
   for bits in words(h):
    c=prefix_certificate(bits)
    for k in (0,1,2,7):
     n=c.least_positive+c.modulus*k;b,end=parity_record(n,h)
     self.assertEqual(b,bits);self.assertEqual(c.multiplier*n+c.carry,c.modulus*end);count+=1
  record('positive cylinder lifts',count)
 def test_22_prefix_survivor_compiler(self):
  count=0
  for h in range(1,13):
   for bits in words(h):
    c=prefix_certificate(bits)
    for k in range(5):
     n=c.least_positive+c.modulus*k;m=n;survives=True
     for _ in bits:m=shortcut(m);survives=survives and m>=n
     predicted=c.survivor_upper is None or n<=c.survivor_upper
     self.assertEqual(survives,predicted);count+=1
    self.assertTrue(check_prefix_certificate(c.as_dict()))
  record('all-prefix non-descent checks',count)
 def test_23_affine_composition_retains_order(self):
  seq=[b for h in range(6) for b in words(h)];count=0
  for a in seq:
   for b in seq:
    self.assertEqual(concatenate_affine(a,b),word_affine(a+b));count+=1
  self.assertNotEqual(word_affine((1,1,0,0))[1],word_affine((1,0,1,0))[1])
  record('ordered affine compositions',count)
 def test_24_infinite_residue_class_descent_tails(self):
  count=0
  for h in range(1,13):
   for bits in words(h):
    c=prefix_certificate(bits)
    if c.survivor_upper is None:continue
    first=c.least_positive+c.modulus*c.survivor_lifts
    n=first+c.modulus*(10**30+7)
    end=n;minimum=n
    for _ in bits:end=shortcut(end);minimum=min(minimum,end)
    self.assertLess(minimum,n);count+=1
  record('large representatives of certified descent tails',count)
 def test_25_periodic_110_positive_families(self):
  count=0
  for m in range(1,41):
   for t in (1,4,19):
    n=t*8**m-5;bits,end=parity_record(n,3*m)
    self.assertEqual(bits,(1,1,0)*m);self.assertEqual(end,t*9**m-5)
    self.assertGreater(end,n);self.assertEqual(word_residue(bits),8**m-5);count+=1
  self.assertEqual(parity_record(-5,300)[0],(1,1,0)*100)
  self.assertEqual(parity_record(-5,300)[1],-5)
  record('positive expanding 110 block families',count)
 def test_26_fixed_start_not_changing_witness(self):
  count=0
  for n in range(1,2001):
   # Once modulus exceeds n+5, n cannot equal -5 modulo that modulus.
   m=1
   while 8**m<=n+5:m+=1
   self.assertNotEqual(parity_record(n,3*m)[0],(1,1,0)*m);count+=1
  record('fixed-start exclusions for periodic110',count)
 def test_27_no_fixed_congruence_quotient(self):
  for m in range(2,1001):
   n1,n2=2*m,3*m
   self.assertEqual(n1%m,n2%m)
   self.assertNotEqual(shortcut(n1)%m,shortcut(n2)%m)
  record('fixed-congruence quotient counterexamples',999)
 def test_28_binary_precision_is_consumed(self):
  rng=random.Random(80828)
  for _ in range(2000):
   h=rng.randrange(0,30);n=rng.randrange(1<<40);k=rng.randrange(1,100)
   self.assertEqual(shortcut(n)%(1<<h),shortcut(n+k*(1<<(h+1)))%(1<<h))
  record('finite-precision Collatz handoffs',2000)
 def test_29_canonical_common_future(self):
  count=0
  for n in range(1,30000,2):
   if (n+1)%3==0:continue
   st=canonical_step(n);left=n;right=st['next_n']
   for _ in range(st['k']):left=odd_step(left)
   for _ in range(st['d']):right=odd_step(right)
   self.assertEqual(left,right);self.assertEqual(left,st['e']);count+=1
  record('canonical common-future identities',count)
 def test_30_nonresonant_infinite_family(self):
  count=0
  for base in (2796331,7514923):
   for j in range(1000):
    mu=base+14155776*j;lam=((1<<34)*mu-1)//9;n=4*lam-1
    a=canonical_step(n);b=canonical_step(a['next_n'])
    self.assertEqual((a['k'],a['t'],a['p'],a['d']),(2,1,33,0))
    self.assertEqual((b['k'],b['t'],b['d']),(33,18,3))
    self.assertEqual((n-b['next_n'])*294912,398779624833407*mu-218453)
    self.assertLess(b['next_n'],n);count+=1
  record('CRT-family members, independent implementation',count)
 def test_31_first_crossing_defect_certificate(self):
  count=0
  for h in range(1,15):
   for bits in words(h):
    A,B,M=word_affine(bits);D=M-A
    if D<=0:continue
    n=word_residue(bits) or M;end=(A*n+B)//M;delta=end-n
    residue=(B*pow(M,-1,D))%D if D>1 else 0
    self.assertEqual((delta-residue)%D,0)
    self.assertGreaterEqual(M*delta,B-M*D);self.assertLess(M*delta,B)
    self.assertEqual(delta>=0,M*residue<B);count+=1
  record('contractive-word endpoint winding tests',count)
 def test_32_certificate_mutation(self):
  count=0
  for h in range(1,9):
   for bits in words(h):
    cert=prefix_certificate(bits).as_dict();self.assertTrue(check_prefix_certificate(cert))
    cert['carry']+=1;self.assertFalse(check_prefix_certificate(cert));count+=1
  record('tampered certificate rejections',count)
 def test_33_number_ocean_whole_history_control(self):
  q=1553;r=1;digits=[];seen=set()
  while r not in seen:
   seen.add(r);d,r=divmod(10*r,q);digits.append(d)
  self.assertEqual(len(seen),1552)
  text=''.join(map(str,digits));cyc=text+text[:3]
  self.assertIn('000',cyc);self.assertNotIn('0000',cyc)
  self.assertEqual(len({cyc[j:j+3] for j in range(1552)}),1000)
  record('complete number-ocean cycle states',len(seen))
 def test_34_source_integrity_and_replay(self):
  inputs=json.loads((ROOT/'audit/INPUT_HASHES.json').read_text());count=0
  for row0 in inputs:
   p=ROOT/row0['path'];self.assertEqual(hashlib.sha256(p.read_bytes()).hexdigest(),row0['sha256']);count+=1
  ocean=json.loads((ROOT/'audit/replays/number_ocean/summary.json').read_text())
  self.assertTrue(ocean['all_passed']);self.assertEqual(ocean['distinct_test_methods'],64)
  original=ROOT/'inherited/collatz_selected/collatz_master_winding_certificate_result.json'
  replay=ROOT/'audit/replays/collatz/collatz_master_winding_certificate/collatz_master_winding_certificate_result.json'
  a=json.loads(original.read_text());b=json.loads(replay.read_text())
  self.assertEqual(a['finite_first_passage_check'],b['finite_first_passage_check'])
  self.assertEqual(a['rotation_linear_bound'],b['rotation_linear_bound'])
  record('unchanged source/extracted files',count)


 def test_35_consecutive_schedule_optimality(self):
  count=0
  for q in range(2,21):
   for k in (1,2):
    zmin=min(rank_apparition(k,p) for p in prime_factors(q))
    for n in range(2,7):
     optimum=n-(n+zmin-1)//zmin
     self.assertEqual(separation_distance(tuple(range(n)),q,k),optimum)
     for times in itertools.combinations(range(10),n):
      self.assertLessEqual(separation_distance(times,q,k),optimum);count+=1
  record('candidate schedules in optimality control',count)

if __name__=='__main__':
 start=time.perf_counter();suite=unittest.defaultTestLoader.loadTestsFromTestCase(ArithmeticChecks)
 result=unittest.TextTestRunner(verbosity=2).run(suite)
 report={'status':'PASS' if result.wasSuccessful() else 'FAIL','methods':result.testsRun,'failures':len(result.failures),'errors':len(result.errors),'optimization':sys.flags.optimize,'seconds':time.perf_counter()-start,'counts':COUNTS,'python':sys.version,'platform':platform.platform(),'code_sha256':hashlib.sha256((ROOT/'src/arithmetic.py').read_bytes()).hexdigest(),'tests_sha256':hashlib.sha256(Path(__file__).read_bytes()).hexdigest()}
 (ROOT/f'audit/fresh_checks_opt{sys.flags.optimize}.json').write_text(json.dumps(report,indent=2)+'\n')
 raise SystemExit(0 if result.wasSuccessful() else 1)
