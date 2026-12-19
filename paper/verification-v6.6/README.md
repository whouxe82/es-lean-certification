# Verification evidence for manuscript v6.6

These files support the revisions described in [the response note](../REVISION_NOTES_v6.6.md). They were generated or checked on 3 November 2026 during the author-authorized GPT revision. They are separate program checks, not a director-controlled rerun or a new formal certification.

## Reproduce the computations

Python scripts use the standard library. The profile producer needs a C++17 compiler. From this directory, commands of the following form regenerate the reports and profile CSV files:

```bash
python3 verify_c301_revision.py > c301_verification_recomputed.json
python3 check_density_reduction.py > density_check_recomputed.json
c++ -O2 -std=c++17 recompute_profile.cpp -o /tmp/es-v66-profile
/tmp/es-v66-profile .
python3 validate_profile.py
```

The last two commands regenerate `profile_exact.csv`, `profile_first_witnesses.csv`, and `profile_validation.json` in place. Use a copy of the directory if the deposited files should be retained untouched.

| Evidence | Scope |
|---|---|
| `verify_c301_revision.py`, `c301_verification.json` | Actual prime counterexample pair at d = 19, exact channel congruences, small-modulus exceptions, and 6,990 finite residue-criterion comparisons. Formal residue configurations are distinguished from actual prime realizations. |
| `check_density_reduction.py`, `density_check_result.json` | 3,694 distinct primitive-form prime/shift pairs, 64 shifts d ≤ 255. Checks character conditions and absence of divisor witnesses. Does not test the analytic asymptotic or six-class refinements. |
| `recompute_profile.cpp`, `profile_exact.csv`, `profile_first_witnesses.csv` | All 20,513 residual primes below 10⁷ at indices j ≤ 120; per-shift counts and positive first-witness certificates for support at most one or two. |
| `validate_profile.py`, `profile_validation.json` | 41,024 exact positive fraction identities, 8,160 full-divisor point checks, and extended first S1 witnesses at four stress primes. Includes the producer, validator and CSV hashes. |
| `table5_complete.csv`, `table5_audit.json` | All nonzero channel-depth rows and their exact total, compared with the existing archived census JSON. |
| `definitions_audit.md` | Bridge, graph, B4 and H_D/H_N definitions compared with the existing Lean declarations. |
| `covering_scope_audit.json` | The exact full-range divisor formulation, its distinction from sufficient prime-power shortcuts, and the concrete p = 1009 example. |
| `bibliography_audit.json`, `bibliography_verification_summary.json` | Corrected citation metadata, primary-source links and explicit verification limitations. Bibliographic verification does not establish originality or audit every cited proof. |

The original formal proofs remain in the repository’s `lean/` directory at their existing contents. The historical user-controlled build is documented in the root README. General statements in the revised paper rely on their stated proofs or named dependencies, not on finite testing alone.
