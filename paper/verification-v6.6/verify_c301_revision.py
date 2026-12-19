#!/usr/bin/env python3
"""Exact, standard-library checks for the C3-01 scope correction.

The two actual-prime examples prove the stated non-determination claim.
The optional finite-field and composite-modulus checks are validation, not
claims that every formal residue configuration has an actual-prime realization.
"""
from itertools import product
from math import gcd, isqrt
import json


def is_prime(n):
    if n < 2:
        return False
    return all(n % q for q in range(2, isqrt(n) + 1))


def factor(n):
    out = {}
    q = 2
    while q * q <= n:
        while n % q == 0:
            out[q] = out.get(q, 0) + 1
            n //= q
        q += 1
    if n > 1:
        out[n] = out.get(n, 0) + 1
    return out


def divisors(n):
    out = [1]
    for q, e in factor(n).items():
        out = [u * q**j for u in out for j in range(e + 1)]
    return sorted(out)


def jacobi(a, n):
    assert n > 0 and n % 2 == 1
    a %= n
    sign = 1
    while a:
        while a % 2 == 0:
            a //= 2
            if n % 8 in (3, 5):
                sign = -sign
        a, n = n, a
        if a % 4 == n % 4 == 3:
            sign = -sign
        a %= n
    return sign if n == 1 else 0


def actual_example(p, s1, s2, expected_success):
    d, m = 19, 1
    x = (p + d) // 4
    assert all(is_prime(n) for n in (p, s1, s2))
    assert p % 4 == 1 and 0 < d < 2 * p
    assert s1 != s2 and x == s1 * s2
    assert p % 840 == 169 and p % d == 1
    assert jacobi(s1, d) == jacobi(s2, d) == -1
    ds = sorted(s1**i * s2**j for i, j in product(range(3), repeat=2))
    assert len(ds) == len(set(ds)) == 9
    assert ds == divisors(x * x)
    ci = [a for a in ds if (4 * a + 1) % d == 0]
    cii = [a for a in ds if (a + x) % d == 0]
    assert bool(ci or cii) == expected_success
    return {
        "p": p, "p_is_prime": True, "d": d, "m": m,
        "p_mod_840": p % 840, "p_mod_d": p % d,
        "x": x, "prime_factors": [s1, s2],
        "factor_residues": [s1 % d, s2 % d],
        "factor_jacobi_symbols": [jacobi(s1, d), jacobi(s2, d)],
        "channel_I_target": -pow(4, -1, d) % d,
        "channel_II_target": -x % d,
        "all_divisors_of_x_squared": ds,
        "all_divisor_residues": [a % d for a in ds],
        "channel_I_witnesses": ci, "channel_II_witnesses": cii,
        "success": bool(ci or cii),
    }


def residue_checks():
    cases = 0
    for d in (3, 7, 11, 15, 19, 23, 27, 31, 35, 39):
        nonres = [a for a in range(1, d) if jacobi(a, d) == -1]
        for m in range(1, 21):
            if gcd(m, d) != 1 or any(jacobi(q, d) != 1 for q in factor(m)):
                continue
            us = divisors(m * m)
            R = {pow(m, -1, d) * u % d for u in us}
            assert {pow(r, -1, d) for r in R} == R
            for s1, s2 in product(nonres, repeat=2):
                P = 4 * m * s1 * s2 % d
                WII = {-r % d for r in R}
                WI = {-pow(4 * m, -1, d) * r % d for r in R}
                WI |= {-pow(P, -1, d) * r % d for r in R}
                residues = {
                    u * s1**i * s2**j % d
                    for u in us for i, j in product(range(3), repeat=2)
                }
                direct_I = -pow(4, -1, d) % d in residues
                direct_II = -m * s1 * s2 % d in residues
                assert direct_I == (s1 in WI or s2 in WI)
                assert direct_II == (s1 in WII or s2 in WII)
                assert len(WI | WII) <= 3 * len(us)
                cases += 1
    return cases


def m1_classification():
    small = {}
    checked_primes = []
    for d in range(3, 201, 4):
        if not is_prime(d):
            continue
        nonres = [a for a in range(1, d) if jacobi(a, d) == -1]
        qr = [a for a in range(1, d) if jacobi(a, d) == 1]
        outcomes = {}
        for P in qr:
            W = {-1 % d, -pow(4, -1, d) % d, -pow(P, -1, d) % d}
            observed = set()
            for s1 in nonres:
                s2 = P * pow(4 * s1, -1, d) % d
                assert s2 in nonres
                observed.add(s1 in W or s2 in W)
            outcomes[str(P)] = sorted(observed)
            if d >= 19:
                assert observed == {False, True}
        if d in (3, 7, 11):
            small[str(d)] = outcomes
        checked_primes.append(d)
    assert small["3"] == {"1": [True]}
    assert small["7"] == {"1": [False, True], "2": [True], "4": [True]}
    assert small["11"] == {
        "1": [False, True], "3": [True], "4": [False, True],
        "5": [True], "9": [False, True],
    }
    return {"formal_scope_only": True, "checked_primes": checked_primes,
            "m_equals_1_small_modulus_outcomes": small}


def main():
    result = {
        "status": "PASS",
        "actual_prime_examples": [
            actual_example(60649, 29, 523, False),
            actual_example(347929, 37, 2351, True),
        ],
        "criterion_residue_cases": residue_checks(),
        "formal_m1_validation": m1_classification(),
        "scope": "No infinite prime-realization claim is made.",
    }
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
