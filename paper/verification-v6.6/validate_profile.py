from pathlib import Path
from math import gcd
from functools import lru_cache
import csv
import hashlib
import json
import random

ROOT = Path(__file__).resolve().parent

@lru_cache(maxsize=None)
def factor(n):
    out = []
    q = 2
    while q * q <= n:
        if n % q == 0:
            e = 0
            while n % q == 0:
                e += 1
                n //= q
            out.append((q, e))
        q = 3 if q == 2 else q + 2
    if n > 1:
        out.append((n, 1))
    return tuple(out)

def full_divisor_verdict(p, j):
    d = 4*j - 1
    x = (p+d)//4
    divisors = [(1, 0)]
    for q, e in factor(x):
        divisors = [(a*q**k, s+(k != e))
                    for a, s in divisors for k in range(2*e+1)]
    flags = [False, False]
    for a, support in divisors:
        if support <= 2 and ((a+x)%d == 0 or (a+p*x)%d == 0):
            flags[1] = True
            if support <= 1:
                flags[0] = True
    return flags

rows = [{k:int(v) for k,v in r.items()} for r in csv.DictReader((ROOT/'profile_first_witnesses.csv').open())]
assert len(rows) == 20513
assert len({r['p'] for r in rows}) == 20513
positive = 0
for r in rows:
    p = r['p']
    assert p%840 in (1,121,169,289,361,529)
    assert len(factor(p))==1 and factor(p)[0]==(p,1)
    for s in (1,2):
        j,u,v,ch = (r[f'first_j_s{s}'],r[f'u_s{s}'],r[f'v_s{s}'],r[f'channel_s{s}'])
        if not j:
            assert (u,v,ch)==(0,0,0)
            continue
        d=4*j-1
        x=(p+d)//4
        assert gcd(u,v)==1 and x%(u*v)==0
        assert len(factor(u))+len(factor(v))<=s
        m=x//(u*v)
        if ch==2:
            assert (u+v)%d==0
            h=(u+v)//d
            y,z=p*m*u*h,p*m*v*h
        else:
            assert ch==1 and (u+p*v)%d==0
            h=(u+p*v)//d
            y,z=m*u*h,p*m*v*h
        assert min(x,y,z)>0 and 4*x*y*z==p*(x*y+x*z+y*z)
        positive+=1

rng=random.Random(20261103)
chosen=rows[:32]+rng.sample(rows[32:],32)
stress=(196561,1977361,5516281,8803369)
by_p={r['p']:r for r in rows}
chosen={r['p']:r for r in chosen}
chosen.update({p:by_p[p] for p in stress})
point_checks=0
for p,r in chosen.items():
    seen=[0,0]
    for j in range(1,121):
        flags=full_divisor_verdict(p,j)
        point_checks+=1
        for s in (1,2):
            if flags[s-1] and not seen[s-1]:seen[s-1]=j
    assert seen==[r['first_j_s1'],r['first_j_s2']],(p,seen,r)

extra={}
for p in stress:
    B=min((p-1)//2,p.bit_length()**2)
    first=None
    for j in range(1,1001):
        if full_divisor_verdict(p,j)[0]:
            first=j
            break
    extra[str(p)]={'B':B,'first_support_1_index':first,'first_support_1_shift':4*first-1,'within_B':first<=B}

profile=[{k:int(v) for k,v in r.items()} for r in csv.DictReader((ROOT/'profile_exact.csv').open())]
assert len(profile)==120
for s in (1,2):
    alive=len(rows)
    for j,r in enumerate(profile,1):
        new=sum(x[f'first_j_s{s}']==j for x in rows)
        assert r[f's{s}_at_risk']==alive
        assert r[f's{s}_first_success']==new
        assert new<=r[f's{s}_success']<=len(rows)
        alive-=new
    assert alive==sum(x[f'first_j_s{s}']==0 for x in rows)
result={'status':'PASS','population':len(rows),'positive_fraction_identities_checked':positive,
        'full_divisor_checked_primes':len(chosen),'full_divisor_point_checks':point_checks,
        'sample_selection':'first 32, 32 pseudorandom with seed20261103, four stress primes',
        'stress_first_support_1':extra,
        's2_rate_min_j1_40':min(r['s2_success']/len(rows) for r in profile[:40]),
        's2_rate_max_j1_40':max(r['s2_success']/len(rows) for r in profile[:40]),
        'hashes':{name:hashlib.sha256((ROOT/name).read_bytes()).hexdigest() for name in ('recompute_profile.cpp','validate_profile.py','profile_exact.csv','profile_first_witnesses.csv')}}
(ROOT/'profile_validation.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps(result,indent=2))
