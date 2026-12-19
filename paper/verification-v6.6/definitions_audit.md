# Exact-source audit of the bridge and open hypotheses

Verdict: **PASS**, with the domain and orientation qualifications below. This is a review against the checked-in source, not a new Lean certification.

## Bridge and inverse

Fix a natural prime \(p=4k+1\), with \(k\in\mathbb N\). On positive rational ordered ES triples, put

\[
T_p(x,y,z)=\left(\frac{y+pk}{p},\frac{x(y+pk)}y,\frac{z(y+pk)}y\right).
\]

Its ordered rational inverse, for positive coordinates with \(X>k\), is

\[
T_p^{-1}(X,Y,Z)=\left(\frac{Y(X-k)}X,p(X-k),\frac{Z(X-k)}X\right).
\]

These are exactly `ESBridge.bridge` in `lean/ES/Bridges.lean` and `ES.Matching.inverseBridge` in `lean/ES/Matching.lean`. `bridge_preserves` proves preservation of the positive rational ES equation under \(p=4k+1\), \(k\ge0\). `inverse_bridge` proves that the displayed inverse is a left inverse when \(p>0\), \(k\ge0\), and the original pivot \(y>0\). A direct substitution also verifies the right-inverse identity on the stated positive domain. Neither formula is asserted to preserve integrality in general.

For positive integer source and target triples, the exact cleared equations are

\[
pX=y+pk,\qquad yY=x(y+pk),\qquad yZ=z(y+pk).
\]

This is `ES.Matching.ClearedBridge`. Under \(p>0\), \(y>0\), it is equivalent to literal rational-map equality; the graph source proves that equivalence using `cleared_of_bridge_eq` and `bridge_eq_of_cleared`.

## Vertices, orientations, and adjacency

An ES triple means positive natural integers \(x,y,z\) satisfying

\[
4xyz=p(xy+xz+yz),
\]

equivalently \(4/p=1/x+1/y+1/z\). This is exactly `ES.IsSolution` in `lean/ES/Basic.lean`.

A graph vertex is the multiset \(\{x,y,z\}\) of an ES triple, retaining multiplicity. A directed edge from \(A\) to \(B\) exists if there are ordered listings \((x,y,z)\) of \(A\) and \((X,Y,Z)\) of \(B\), both positive integral ES triples, which satisfy the three cleared equations. Every permutation is allowed: all six ordered listings are considered, with repetitions when coordinates coincide. Undirected adjacency is the existence of such a directed edge in either direction.

This is precisely the actual-solution graph `ES.MatchingGraph.solutionGraph`, using `Vertex`, `Step`, `Directed`, and `Adjacent`. The separate `graph` definition has all natural multisets as its ambient vertex type; multisets which are not ES triples are isolated. Use `solutionGraph` when describing the paper's graph of actual solutions.

The matching conclusion says **at most one distinct adjacent vertex**, not at most one ordered witness. Multiple coordinate orderings can witness the same multiset edge. The theorem also excludes self-loops. A Type I triple has exactly one denominator divisible by \(p\), independently of ordering, as defined by `ES.Matching.IsTypeI`; `typeI_no_outgoing` excludes its directed integral outgoing edges in every orientation.

## B1 and B4 orientation

For a normalized source \((\delta,r,s,t)\), B1 is the single literal bridge step with source ordering

\[
(\delta rs,p\delta rt,prst).
\]

B4 is the **fourth literal rational iterate of the same ordered map**, with **no intervening coordinate permutations**, starting from

\[
(p\delta rt,prst,\delta rs).
\]

With \(dt=\delta+s\), \(p+d=4\delta rs\), and \(4C=pd+1\), its endpoint is

\[
(tC/s,tC/\delta,pC).
\]

These are `b1_single_iterate` and `b4_four_iterates`. `b4_rational_integral_iff` and `b4_integer_return_iff` concern the integrality of the **endpoint**. They do not claim that the three intervening rational triples are integral, so B4 is not asserted to be a path of four integral graph edges.

## Exact open hypotheses

`ES.NormalizedII p δ r s t` means \(p,\delta,r,s,t\in\mathbb N\), all positive, with

\[
\gcd(\delta,s)=1,\quad \delta\le s,\quad 4\delta rst=pt+\delta+s.
\]

The predicate itself does not require primality or \(p\equiv1\pmod4\); those enter the universal quantifier in the hypotheses below. It produces the positive ES source \((\delta rs,p\delta rt,prst)\) via `NormalizedII.isSolution`.

**\(H_D\)** (`ES.HD`): For every prime \(p\equiv1\pmod4\), there exist positive natural integers \(\delta,r,s,t\) satisfying the normalized conditions above and \(\delta=2^j\) for some \(j\in\mathbb N\). The case \(j=0\), hence \(\delta=1\), is included.

**\(H_N\)** (`ES.HN`): For every prime \(p\equiv1\pmod4\), there exist positive natural integers \(x,y,z\) satisfying the ES equation, with

\[
p<4x<3p
\]

and \(x\) a quadratic nonresidue modulo \(p\). The exact predicate is `ES.Nonresidue p x := ¬ IsSquare (x : ZMod p)`. For the quantified primes this agrees with Legendre symbol \((x/p)=-1\). There is no sorting condition on \(x,y,z\), and \(x\) is not asserted to be the smallest denominator.

The names in the Lean source are `HD` and `HN`, not `H_D` or `H_N`. The latter are suitable mathematical display labels. Both are defined open hypotheses; `hd_implies_es` and `hn_implies_es` prove conditional implications, not either existence assertion.
