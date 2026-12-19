#!/usr/bin/env python3
"""Finite exact checks of the algebraic reduction in revised Theorem U(a').
This checks a finite collection, not the analytic lower bound or six-class claims.
Python standard library only. Default run: all d=3 (mod 4), 3<=d<=255,
all coprime pairs (u,v) in [-20,20]^2, and p=4*f_d(u,v)-d prime with p>d.
"""
from collections import Counter
from hashlib import sha256
from math import gcd, isqrt
from pathlib import Path
import json


def jacobi(a, n):
    assert n > 0 and n % 2
    a %= n
    s = 1
    while a:
        while a % 2 == 0:
            a //= 2
            if n % 8 in (3, 5):
                s = -s
        a, n = n, a
        if a % 4 == n % 4 == 3:
            s = -s
        a %= n
    return s if n == 1 else 0


def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    return all(n % r for r in range(3, isqrt(n) + 1, 2))


def factors(n):
    out = {}
    q = 2
    while q * q <= n:
        while n % q == 0:
            out[q] = out.get(q, 0) + 1
            n //= q
        q = 3 if q == 2 else q + 2
    if n > 1:
        out[n] = out.get(n, 0) + 1
    return out


def divisors_of_square(f):
    ds = [1]
    for q, e in f.items():
        ds = [a * q**j for a in ds for j in range(2 * e + 1)]
    return ds


def run():
    rows = {}
    for d in range(3, 256, 4):
        for u in range(-20, 21):
            for v in range(-20, 21):
                if gcd(u, v) != 1:
                    continue
                x = u*u + u*v + ((d+1)//4)*v*v
                p = 4*x-d
                if p <= d or not is_prime(p):
                    continue
                if (d,p) in rows:
                    continue
                f = factors(x)
                assert p % 4 == 1 and gcd(x,d) == 1
                assert all(jacobi(q,d) == 1 for q in f)
                assert all((4*a+1) % d and (a+x) % d for a in divisors_of_square(f))
                rows[d,p] = {'d':d, 'p':p, 'x':x, 'u':u, 'v':v}
    ordered = [rows[k] for k in sorted(rows)]
    canonical = json.dumps(ordered,sort_keys=True,separators=(',',':'))
    counts = Counter(r['d'] for r in ordered)
    return {
        'status':'PASS',
        'scope':{'d_min':3,'d_max':255,'d_mod_4':3,'u_v_min':-20,'u_v_max':20},
        'distinct_p_d_pairs':len(ordered),
        'covered_shifts':len(counts),
        'per_shift_counts':dict(sorted(counts.items())),
        'max_prime':max(r['p'] for r in ordered),
        'certificate_sha256':sha256(canonical.encode()).hexdigest(),
        'checks':['primitive-form prime values satisfy p=1 mod4 and gcd(x,d)=1',
                  'every prime factor of x has Jacobi symbol +1 modulo d',
                  'neither divisor channel fires, by exact divisor enumeration'],
        'excluded_claims':['analytic asymptotic theorem','six-class refinements','uniformity in d'],
        'local_obstructions':[
            {'d':3,'residue':361,'modulus':35,'gcd_modulus_8d':gcd(35,24),'gcd_residue_plus_d_modulus':gcd(361+3,35)},
            {'d':3,'residue':529,'modulus':35,'gcd_modulus_8d':gcd(35,24),'gcd_residue_plus_d_modulus':gcd(529+3,35)},
            {'d':11,'residue':1,'modulus':3,'gcd_modulus_8d':gcd(3,88),'gcd_residue_plus_d_modulus':gcd(1+11,3)}
        ]
    }

if __name__ == '__main__':
    result=run()
    print(json.dumps(result,indent=2,sort_keys=True))
