#!/usr/bin/env python3
"""Verify f(12,5) = 44 for Erdos problem #614.

f(n,k) = least edges of an n-vertex graph G such that every (k+2)-set
induces a subgraph with maximum degree at least k.

Here n=12, k=5, so 7-sets and max degree >= 5. In the complement H,
deg_G(v) = 6 - deg_H(v) inside a 7-set, so G works iff every 7-set of
H has a vertex of induced degree <= 1, and e(G) = 66 - e(H). Hence
f(12,5) = 66 - ex, where ex is the most edges of a 12-vertex graph H
with no 7-set inducing minimum degree >= 2.

Claim: ex = 22, so f(12,5) = 44.
- Lower bound ex >= 22: explicit H below, checked directly on all
  C(12,7) = 792 seven-sets (and its complement checked against the
  original definition).
- Upper bound ex <= 22: SAT. No H with >= 23 edges exists. Split by
  maximum degree D of H: D <= 3 gives e(H) <= 18, so D = 4..11. By
  relabelling, vertex 0 has degree D with neighbours exactly 1..D,
  and vertices 1..11 are in nonincreasing degree order (sorting-network
  threshold variables). Encoding: edge variables; for each 7-set S an
  auxiliary choice of a vertex of induced degree <= 1 in S; redundant
  neighbourhood clauses (if v is adjacent to all of a 6-set T, some
  u in T is isolated inside T); degree caps <= D; total edges >= 23.
  All eight cases are UNSAT.

Controls: the same encoding with >= 22 edges and D = 6 is SAT (so the
encoding is not vacuous), and adding a suitable edge to the witness
creates a bad 7-set that the direct checker catches.

Requires python-sat (pip install python-sat). Uses Kissat if available,
else CaDiCaL. Runtime with Kissat ~4 minutes.
"""
import itertools
import sys
import time

N, M = 12, 7
WITNESS = [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6),
           (1, 2), (1, 3), (1, 4), (1, 5), (1, 7),
           (2, 3), (2, 4), (2, 5), (3, 4), (3, 5), (4, 5),
           (6, 10), (7, 8), (8, 11), (9, 10), (9, 11)]


def bad_sets(edges):
    adj = [set() for _ in range(N)]
    for i, j in edges:
        adj[i].add(j)
        adj[j].add(i)
    bad = []
    for S in itertools.combinations(range(N), M):
        Ss = set(S)
        if all(len(adj[v] & Ss) >= 2 for v in S):
            bad.append(S)
    return bad


def check_witness():
    assert len(WITNESS) == 22, len(WITNESS)
    assert not bad_sets(WITNESS), "witness has a bad 7-set"
    # Complement against the original definition: 44 edges, every
    # 7-set induces max degree >= 5.
    comp = [(i, j) for i in range(N) for j in range(i + 1, N)
            if (i, j) not in set(WITNESS)]
    assert len(comp) == 44
    adj = [set() for _ in range(N)]
    for i, j in comp:
        adj[i].add(j)
        adj[j].add(i)
    for S in itertools.combinations(range(N), M):
        Ss = set(S)
        assert max(len(adj[v] & Ss) for v in S) >= 5, S
    # Sensitivity control: some added edge creates a bad 7-set.
    wit = set(WITNESS)
    caught = 0
    for i in range(N):
        for j in range(i + 1, N):
            if (i, j) not in wit and bad_sets(WITNESS + [(i, j)]):
                caught += 1
    assert caught > 0, "checker never catches an added edge"
    print(f"witness OK: H 22 edges, 0 bad 7-sets of 792; complement "
          f"44 edges works; {caught} added edges are caught")


class Enc:
    def __init__(self, n):
        self.edges = [(i, j) for i in range(n) for j in range(i + 1, n)]
        self.eid = {e: k + 1 for k, e in enumerate(self.edges)}
        self.nv = len(self.edges)
        self.clauses = []

    def new(self):
        self.nv += 1
        return self.nv

    def e(self, i, j):
        return self.eid[(min(i, j), max(i, j))]

    def comparator(self, a, b):
        hi, lo = self.new(), self.new()
        self.clauses += [[-a, hi], [-b, hi], [a, b, -hi],
                         [-lo, a], [-lo, b], [lo, -a, -b]]
        return hi, lo

    def sort_desc(self, xs):
        n = 1
        while n < len(xs):
            n *= 2
        false = self.new()
        self.clauses.append([-false])
        xs = list(xs) + [false] * (n - len(xs))

        def merge(a, b):
            if len(a) == 1:
                hi, lo = self.comparator(a[0], b[0])
                return [hi, lo]
            ea = merge(a[0::2], b[0::2])
            eb = merge(a[1::2], b[1::2])
            out = [ea[0]]
            for i in range(1, len(ea)):
                hi, lo = self.comparator(eb[i - 1], ea[i])
                out += [hi, lo]
            out.append(eb[-1])
            return out

        def sort(x):
            if len(x) == 1:
                return x
            h = len(x) // 2
            return merge(sort(x[:h]), sort(x[h:]))

        return sort(xs)


def solve_case(E, D, Solver):
    from pysat.card import CardEnc, EncType
    enc = Enc(N)
    for j in range(1, N):
        enc.clauses.append([enc.e(0, j)] if j <= D else [-enc.e(0, j)])
    for S in itertools.combinations(range(N), M):
        aux = []
        for v in S:
            a = enc.new()
            aux.append(a)
            others = [x for x in S if x != v]
            for x, y in itertools.combinations(others, 2):
                enc.clauses.append([-a, -enc.e(v, x), -enc.e(v, y)])
        enc.clauses.append(aux)
    for v in range(N):
        rest = [u for u in range(N) if u != v]
        for T in itertools.combinations(rest, M - 1):
            aux = []
            for u in T:
                a = enc.new()
                aux.append(a)
                for x in T:
                    if x != u:
                        enc.clauses.append([-a, -enc.e(u, x)])
            enc.clauses.append([-enc.e(v, t) for t in T] + aux)
    for v in range(N):
        lits = [enc.e(v, u) for u in range(N) if u != v]
        card = CardEnc.atmost(lits=lits, bound=D, top_id=enc.nv,
                              encoding=EncType.seqcounter)
        enc.clauses += card.clauses
        enc.nv = card.nv
    thresh = []
    for v in range(1, N):
        xs = [enc.e(v, u) for u in range(N) if u != v]
        thresh.append(enc.sort_desc(xs)[:N - 1])
    for i in range(1, len(thresh)):
        for t in range(N - 1):
            enc.clauses.append([-thresh[i][t], thresh[i - 1][t]])
    card = CardEnc.atleast(lits=list(range(1, len(enc.edges) + 1)),
                           bound=E, top_id=enc.nv,
                           encoding=EncType.seqcounter)
    enc.clauses += card.clauses
    with Solver(bootstrap_with=enc.clauses) as s:
        return s.solve()


def main():
    t0 = time.time()
    check_witness()
    import pysat.solvers as solvers
    Solver = getattr(solvers, "Kissat404", None) or solvers.Cadical195
    print("solver:", Solver.__name__)
    assert solve_case(22, 6, Solver), "control E>=22, D=6 must be SAT"
    print("control OK: E>=22, D=6 SAT")
    for D in range(4, 12):
        t = time.time()
        sat = solve_case(23, D, Solver)
        print(f"D={D}: {'SAT' if sat else 'UNSAT'} {time.time()-t:.1f}s")
        assert not sat, f"found H with >=23 edges, max degree {D}"
    print("D<=3 gives e(H)<=18<23, so no H with >=23 edges exists.")
    print(f"PASS f(12,5) = 44  ({time.time()-t0:.0f}s total)")


if __name__ == "__main__":
    main()
