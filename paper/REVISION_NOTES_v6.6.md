# Erdős–Straus paper, manuscript version 6.6

**3 November 2026.** Revision of manuscript version 6.5, submitted as a new version of **aiXiv:2611.00365**. This revision addresses the screening report on the first aiXiv version and additional inconsistencies found while checking its dependent statements.

The paper remains a record of limited results and explicit open questions. It does not prove the Erdős–Straus conjecture. The author authorized the revisions and the GitHub and aiXiv submissions. GPT coordinated three review tasks, wrote the revisions, and ran the new exact computations and separate program checks. These new checks are not represented as director-controlled reruns or new Lean certification.

## Response to the screening report

| Issue | Revision and resulting scope |
|---|---|
| C3-01 and the claim about every quadratic-residue class | The exact two-free-prime criterion is retained and proved in Appendix A.2. The overly broad class-by-class assertion is withdrawn. Actual prime inputs establish non-determination by the numerator residue in general: at fixed d = 19 and m = 1, p = 60,649 fails and p = 347,929 succeeds; both are 169 modulo 840 and 1 modulo 19. Small-modulus exceptions are stated and proved. The abstract, ledger, significance discussion, conclusion and Figure 5 agree with this scope. |
| U(a′) and unsupported six-class refinements | Section 4.4 now supplies the elementary reduction to Fuchs–Hsu–Rickards–Schindler–Stange, Theorem 1.1(1), with every relevant hypothesis checked. It asserts a lower bound for each fixed shift, with constants depending on that shift. The six-class refinements are withdrawn as unproved, not declared false. The external analytic dependency remains CONDITIONAL under the paper’s evidence protocol. No uniformity in the shift or joint failure across a finite menu is inferred. |
| Missing definitions of T, H_D and H_N | Section 4.1 gives the forward and inverse bridge formulas and their domains, denominator-cleared integral-edge equations, coordinate orientations, multiset graph, Type I/II convention, and exact H_D/H_N quantifiers. The B4 source orientation and four literal iterates are explicit. Endpoint integrality does not assert intermediate integrality. Definitions were compared with the deposited Lean sources. |
| Editorial completeness and references | The abstract now enumerates six kinds of results and the historical work dates include 27–31 October. References have been cleaned, the duplicate DeVos citation removed, Mihnea/Bogdan names resolved from arXiv metadata, and the pinned Mathlib declaration namespaces corrected. The unestablished Gao antecedent is qualified in the methodology. Public manuscript paths identify the actual archived v6.5 PDF and the new v6.6 files. |

## Additional corrections from the revision review

### Exact covering statement

The exact reformulation permits arbitrary divisors of x_d² and the full admissible range 0 < d < 2p. A suitable prime-power witness in a logarithmic window is a stronger sufficient target, not the proved equivalent formulation. Section 4.6, the abstract, conclusion, lexicon and Figure 5 now make this distinction. The polynomial-triple obstruction does not itself force the first denominator to be chosen nonpolynomially. No impossibility theorem for every sieve method is claimed.

A concrete check illustrates the distinction. For p = 1009, d = 23 and x = 258 = 2·3·43, the permitted prime-power divisor residues are {2, 3, 4, 9, 20}; they avoid the relevant targets. The composite divisor 18 nevertheless fires Channel II:

4/1009 = 1/258 + 1/12108 + 1/173548.

### Finite support profile

The new computation covers all 20,513 residual primes below 10⁷ at all indices 1 ≤ j ≤ 120. A separate Python program validates 41,024 positive first-witness fraction identities and independently checks 8,160 full-divisor inputs from 68 selected primes.

- The last S2 first success is j = 38, d = 151, at p = 8,803,369. Conditional success rates for later shifts have no surviving population to measure.
- The S1 survivors after 120 shifts are 1,977,361 and 5,516,281. The latter succeeds at j = 295, within its full window B = 529.
- The former listing of 196,561 was incorrect: its first S1 witness occurs at j = 41, within B = 324.
- The full-window S1 refutation at 1,977,361 remains: its first support-1 witness is at j = 595, beyond B = 441.
- Unconditional proportions are distinguished from conditional hazards. Independence, extrapolation beyond the measured range, and conclusions about the feasibility of finding a counterexample are not established by these data. The earlier numerical failure estimate is retained only as explicitly unvalidated historical heuristics.
- The failure-packet examples are described as two failures through the first 40 shifts, not two counterexamples to the full S1 hypothesis.

### Census table

Table 5 restores the omitted nonzero rows d = 35, 43, 51 and 55, with counts 67, 18, 5 and 8. All 16 nonzero rows sum to 444,820. Its population is all primes p ≡ 1 (mod 24) below 6·10⁷. The text explains that rounded 100.00% entries before the final depth do not mean complete coverage.

## Evidence and format

- [Verification files and reproduction commands](verification-v6.6/README.md).
- C3-01: exact primality/divisor checks of the actual examples, plus 6,990 finite criterion comparisons over prime and composite moduli.
- Density reduction: 3,694 distinct represented prime/shift pairs across 64 shifts through d = 255; this finite check does not prove the cited analytic theorem.
- The original Lean sources and historical verification receipts are unchanged. No new Lean verification is claimed for this revision.
- The supplied Word document is the template. Its style definitions, page geometry, headers and footers, and unaffected embedded figures are preserved. New paragraphs and table rows inherit their original counterparts’ formatting. Figure 5’s corrected mathematical labels retain the existing layout. The table of contents is refreshed against the revised PDF pagination.

The corresponding archive deposit remains manuscript version 6.5; this work does not claim to have updated archive.
