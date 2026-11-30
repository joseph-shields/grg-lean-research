#!/usr/bin/env python3
"""Independent finite checks of the manuscript's proved infinite families."""
import argparse, itertools, json, math, platform, random, sys, time, unittest
from collections import Counter
from pathlib import Path
import recovery as r
COUNTS={}
def count(name,n): COUNTS[name]=n

def direct_row(t,q,k):
    a,b=1,0
    for _ in range(t): a,b=b,(a+k*b)%q
    return a%q,b%q

def direct_record(state,ts,q,k):
    wanted=set(ts);a,b=state;out={}
    for n in range(max(ts)+1):
        if n in wanted:out[n]=a%q
        a,b=b,(a+k*b)%q
    return tuple(out[n] for n in ts)

def brute_distance(ts,q,k):
    rows=[direct_row(t,q,k) for t in ts]
    return min(sum((u*a+v*b)%q!=0 for u,v in rows)
               for a,b in itertools.product(range(q),repeat=2) if (a,b)!=(0,0))

class Checks(unittest.TestCase):
 def test_01_rows_against_iteration(self):
    n=0
    for q in range(2,36):
     for k in range(1,6):
      for t in range(31):
       self.assertEqual(r.row(t,q,k),direct_row(t,q,k));n+=1
    count('row comparisons',n)
 def test_02_integer_determinants(self):
    n=0
    for k in range(1,6):
     for i in range(15):
      for j in range(i+1,21):
       ai,bi=r.sequence_pair(k,i);aj,bj=r.sequence_pair(k,j)
       self.assertEqual((bi-k*ai)*aj-ai*(bj-k*aj),(-1)**i*r.sequence_pair(k,j-i)[0]);n+=1
    count('integer determinant comparisons',n)
 def test_03_strong_divisibility(self):
    n=0
    for k in range(1,5):
     vals=[r.sequence_pair(k,t)[0] for t in range(81)]
     for a in range(81):
      for b in range(81):
       self.assertEqual(math.gcd(vals[a],vals[b]),vals[math.gcd(a,b)]);n+=1
    count('strong divisibility comparisons',n)
 def test_04_fibres_by_enumeration(self):
    n=states=0
    schedules=[(0,),(0,1),(0,3),(0,5),(0,3,8),(2,5,10),(0,5,10),(0,5,6),(1,4,7)]
    for q in range(2,25):
     for k in range(1,4):
      for ts in schedules:
       rows=[direct_row(t,q,k) for t in ts]
       images=Counter(tuple((u*a+v*b)%q for u,v in rows) for a,b in itertools.product(range(q),repeat=2))
       g=r.fibre_count(ts,q,k)
       self.assertEqual(set(images.values()),{g});self.assertEqual(len(images),q*q//g)
       n+=1;states+=q*q
    count('fibre systems',n);count('states enumerated for fibres',states)
 def test_05_general_irregular_inverse(self):
    rng=random.Random(2026101005);n=0
    for _ in range(2400):
     q=rng.randrange(2,300);k=rng.randrange(1,8);ts=tuple(rng.sample(range(50),rng.randrange(2,9)))
     x=(rng.randrange(q),rng.randrange(q));ys=direct_record(x,ts,q,k)
     if r.fibre_count(ts,q,k)==1:self.assertEqual(r.recover_exact(ts,ys,q,k),x);n+=1
    count('irregular injective reconstructions',n)
 def test_06_triple_all_states(self):
    for a,b in itertools.product(range(30),repeat=2):
     ys=direct_record((a,b),(0,3,8),30,1)
     self.assertEqual(r.recover_exact((0,3,8),ys,30),(a,b))
     self.assertEqual((ys[2]-10*ys[1]-3*ys[0])%30,b)
    count('complete triple reconstructions',900)
 def test_07_pairwise_ambiguity(self):
    self.assertEqual([r.fibre_count(ts,30) for ts in [(0,3),(0,8),(3,8)]],[2,3,5])
    self.assertEqual(r.encode((7,11),(0,3,8),30),(7,29,22))
    count('pairwise ambiguity examples',3)
 def test_08_strobe_and_repair(self):
    for m in range(2,62):
     ts=tuple(5*i for i in range(m));self.assertEqual(r.fibre_count(ts,30),5)
     self.assertEqual(r.fibre_count(ts+(6,),30),1)
    count('strobe and repair cases',120)
 def test_09_sensor_criterion(self):
    n=0
    for q in range(2,13):
     for k in (1,2,3):
      for u,v in itertools.product(range(q),repeat=2):
       images={((u*a+v*b)%q,(v*a+(u+k*v)*b)%q) for a,b in itertools.product(range(q),repeat=2)}
       self.assertEqual(len(images)==q*q,math.gcd(q,u*u+k*u*v-v*v)==1);n+=1
    count('sensor systems',n)
 def test_10_sensor_conjugacy(self):
    rng=random.Random(2026101010);n=0
    for _ in range(800):
     q=rng.randrange(2,101);k=rng.randrange(1,7);u,v=rng.randrange(q),rng.randrange(q)
     if math.gcd(q,u*u+k*u*v-v*v)!=1:continue
     a,b=rng.randrange(q),rng.randrange(q);ts=(0,3,8,11)
     transformed=((u*a+v*b)%q,(v*a+(u+k*v)*b)%q)
     original=[(u*x+v*y)%q for x,y in [
         (direct_record((a,b),(t,t+1),q,k)) for t in ts]]
     self.assertEqual(tuple(original),r.encode(transformed,ts,q,k));n+=1
    count('unit-sensor conjugacy checks',n)
 def test_11_prime_projective_periods(self):
    n=0;primes=[p for p in range(2,104) if r.prime_divisors(p)==(p,)]
    for k in range(1,9):
     for p in primes:
      z=r.rank_of_apparition(k,p);self.assertLessEqual(z,p+1)
      for t in range(3*(p+1)):
       self.assertEqual(direct_row(t,p,k)[1]==0,t%z==0);n+=1
    count('prime zero-index comparisons',n)
 def test_12_distance_by_enumeration(self):
    n=states=0
    schedules=[(0,),(0,1),(0,3),(0,5),(0,3,8),(0,5,10),(0,5,6),tuple(range(9)),(2,4,9,13)]
    for q in range(2,25):
     for k in range(1,4):
      for ts in schedules:
       self.assertEqual(r.state_distance(ts,q,k),brute_distance(ts,q,k));n+=1;states+=q*q-1
    count('distance systems',n);count('nonzero differences in distance checks',states)
 def test_13_distance_attainers(self):
    rng=random.Random(2026101013)
    for _ in range(1500):
     q=rng.randrange(2,201);k=rng.randrange(1,8);ts=tuple(rng.sample(range(70),rng.randrange(1,13)))
     x=r.distance_witness(ts,q,k);self.assertNotEqual(x,(0,0))
     self.assertEqual(sum(v!=0 for v in direct_record(x,ts,q,k)),r.state_distance(ts,q,k))
    count('distance attaining witnesses',1500)
 def test_14_optimality_all_schedules(self):
    n=0
    for q,k in [(6,1),(10,1),(30,1),(30,2),(15,3)]:
     for m in range(1,7):
      best=-1
      for ts in itertools.combinations(range(11),m):
       d=r.state_distance(ts,q,k);self.assertLessEqual(d,r.optimal_distance(m,q,k));best=max(best,d);n+=1
      self.assertEqual(best,r.state_distance(tuple(range(m)),q,k))
    count('candidate schedules for optimality',n)
 def test_15_radical_invariance(self):
    n=0
    for q in range(2,180):
     rad=math.prod(r.prime_divisors(q))
     for k in (1,2,5):
      self.assertEqual(r.state_distance((0,2,5,8,13,21),q,k),r.state_distance((0,2,5,8,13,21),rad,k));n+=1
    count('radical invariance comparisons',n)
 def test_16_prime_power_fibres(self):
    self.assertEqual(r.fibre_count((0,25),5),5);self.assertEqual(r.fibre_count((0,25),25),25)
    self.assertEqual(r.state_distance((0,25),5),0);self.assertEqual(r.state_distance((0,25),25),0)
    count('prime-power contrast',2)
 def test_17_all_five_erasure_positions(self):
    n=0;ts=tuple(range(9))
    for x in [(0,0),(7,11),(29,29),(15,0)]:
     base=r.encode(x,ts,30)
     for missing in itertools.combinations(range(9),5):
      obs=[None if i in missing else y for i,y in enumerate(base)]
      self.assertEqual(r.decode(ts,obs,30),x);n+=1
    count('five-erasure decodings',n)
 def test_18_two_errors(self):
    rng=random.Random(2026101018);ts=tuple(range(9))
    for _ in range(180):
     x=(rng.randrange(30),rng.randrange(30));obs=list(r.encode(x,ts,30))
     for i in rng.sample(range(9),2):obs[i]=(obs[i]+rng.randrange(1,30))%30
     self.assertEqual(r.decode(ts,obs,30,errors=2),x)
    count('two-error decodings',180)
 def test_19_mixed_damage(self):
    rng=random.Random(2026101019);ts=tuple(range(9))
    for _ in range(180):
     x=(rng.randrange(30),rng.randrange(30));obs=list(r.encode(x,ts,30));pos=rng.sample(range(9),4)
     for i in pos[:3]:obs[i]=None
     obs[pos[3]]=(obs[pos[3]]+rng.randrange(1,30))%30
     self.assertEqual(r.decode(ts,obs,30,errors=1),x)
    count('mixed-damage decodings',180)
 def test_20_sharp_ambiguity(self):
    ts=tuple(range(9));u=r.encode((0,0),ts,30);v=r.encode((0,15),ts,30)
    changed=[i for i in range(9) if u[i]!=v[i]];self.assertEqual(len(changed),6)
    received=list(u)
    for i in changed[:3]:received[i]=v[i]
    with self.assertRaises(r.AmbiguousRecord):r.decode(ts,received,30,errors=3)
    erased=[None if i in changed else u[i] for i in range(9)]
    with self.assertRaises(r.AmbiguousRecord):r.decode(ts,erased,30)
    count('sharp ambiguous records',2)
 def test_21_inconsistent_record(self):
    with self.assertRaises(r.InconsistentRecord):r.recover_exact((0,3,8),(0,0,1),30)
    with self.assertRaises(r.InconsistentRecord):r.decode((0,3,8),(0,0,1),30)
    count('inconsistent record controls',2)
 def test_22_work_limit(self):
    with self.assertRaises(r.WorkLimit):r.decode((0,1),(0,0),1001)
    with self.assertRaises(r.AmbiguousRecord):r.recover_exact((0,5),(0,0),30)
    count('work and ambiguity controls',2)
 def test_23_eigen_sensor(self):
    q=89;delta=(79,1)
    for t in range(80):
     a,b=direct_record(delta,(t,t+1),q,1);self.assertEqual((a+10*b)%q,0)
    count('permanently blind readings',80)
 def test_24_reject_invalid_requests(self):
    calls=[lambda:r.encode((0,0),(),30),lambda:r.row(-1,30),lambda:r.row(0,1),
      lambda:r.row(0,30,0),lambda:r.encode((1,2),(0,0),30),lambda:r.encode((True,2),(0,1),30),
      lambda:r.encode((1,2),(False,1),30),lambda:r.recover_exact((0,1),(1,),30),
      lambda:r.decode((0,1),(1,2),30,errors=-1),lambda:r.rank_of_apparition(1,15)]
    for f in calls:
     with self.assertRaises(ValueError):f()
    count('invalid request controls',len(calls))
 def test_25_published_prime_period_examples(self):
    for p,L,expected in [(7,16,{0:1,14:48}),(11,10,{0:1,9:100,10:20}),(19,18,{0:1,17:324,18:36})]:
     hist=Counter(sum(y!=0 for y in direct_record((a,b),tuple(range(L)),p,1)) for a,b in itertools.product(range(p),repeat=2))
     self.assertEqual(dict(hist),expected)
    count('published complete-period weight comparisons',3)
 def test_26_consecutive_syndrome(self):
    n=0
    for q in range(2,8):
     for k in (1,2):
      valid=0
      for word in itertools.product(range(q),repeat=4):
       ok=all((word[j+2]-k*word[j+1]-word[j])%q==0 for j in range(2))
       if ok:self.assertEqual(r.encode(word[:2],(0,1,2,3),q,k),word);valid+=1
       n+=1
      self.assertEqual(valid,q*q)
    count('syndrome word checks',n)

if __name__=='__main__':
    parser=argparse.ArgumentParser();parser.add_argument('--report',default='audit/tests_normal.json');args=parser.parse_args()
    started=time.time();suite=unittest.defaultTestLoader.loadTestsFromTestCase(Checks)
    result=unittest.TextTestRunner(verbosity=2).run(suite)
    report={'methods':result.testsRun,'successful':result.wasSuccessful(),'failures':len(result.failures),
      'errors':len(result.errors),'optimized':not __debug__,'elapsed_seconds':time.time()-started,
      'python':sys.version,'platform':platform.platform(),'counts':COUNTS}
    path=Path(args.report);path.parent.mkdir(parents=True,exist_ok=True);path.write_text(json.dumps(report,indent=2)+'\n')
    raise SystemExit(0 if result.wasSuccessful() else 1)
