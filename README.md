# Erdős #614 — f(12,5) = 44

Let f(n,k) be the least number of edges of an n-vertex graph in which
every set of k+2 vertices induces a subgraph with maximum degree at
least k (Erdős problem #614).

## Claim

**f(12,5) = 44.**

This is the first case beyond the band n ≤ 2k+1, where the exact values
were settled in Lean in submission 49pmyv on erdosproblemaday.com
(22 Dec 2026: f(n,k) = (n−k−1)(n+k−2)/2 for k+2 ≤ n ≤ 2k and
f(2k+1,k) = k(3k−1)/2 − 1; exact values for n > 2k+1 left open there).
Exact tables located on 25 Dec 2026 stop at n ≤ 10 (submissions
ebkjjk and ztyj4j). No value for f(12,5) was located on 25 Dec 2026;
the join construction gives f(12,5) ≤ 45 and Proposition B of ztyj4j
improves this to ≤ 44, which the witness below also shows directly.
The new content is the matching lower bound f(12,5) ≥ 44.

## Proof outline

Work in the complement H of G. Inside a 7-set, deg_G(v) = 6 − deg_H(v),
so G works iff every 7-set of H has a vertex of induced degree ≤ 1,
and e(G) = 66 − e(H). Thus f(12,5) = 66 − ex, where ex is the maximum
number of edges of a 12-vertex graph with no 7-set inducing minimum
degree ≥ 2.

- ex ≥ 22: the explicit graph H in `verify_erdos614.py` (a K6 on
  vertices 0–5 plus edges 06, 17, 6-10, 78, 8-11, 9-10, 9-11; degree
  sequence 6,6,5,5,5,5,2,2,2,2,2,2), checked on all 792 seven-sets.
- ex ≤ 22: SAT. Split by the maximum degree D of H (D ≤ 3 forces
  e(H) ≤ 18). For D = 4..11, relabel so vertex 0 has degree D with
  neighbours 1..D and vertices 1..11 have nonincreasing degrees, and
  encode: edge variables, a chosen low-degree vertex in each 7-set,
  redundant neighbourhood clauses, degree caps and e(H) ≥ 23. All
  eight cases are UNSAT (Kissat; CaDiCaL also decides them).

Hence ex = 22 and f(12,5) = 44. Scope: one exact finite value; the
general problem (exact f(n,k) for n > 2k+1, asymptotics) is untouched.

## Verification

    pip install python-sat
    python3 verify_erdos614.py

~4 minutes with Kissat (falls back to CaDiCaL). It checks the witness
directly, checks the 44-edge complement against the original
definition, runs a sensitivity control (added edges that create a bad
7-set are caught), a SAT control (the same encoding with e(H) ≥ 22 and
D = 6 is satisfiable), and then the eight UNSAT cases D = 4..11.
