#!/usr/bin/env python3
"""Theorem 3.2 (equivariant Pfaffian presentations): independent check modulo primes (pure Python, no dependencies).

Method (different from theorem_a.py, which uses transvectants and polynomial identities over
QQ(zeta_5)): for each prime p = 1 mod 5, build the binary icosahedral group as 120 explicit matrices
in SL2(F_p), its substitution actions on Sym^4 and Sym^5, and

  1. solve the equivariance equations for skew maps by Gaussian elimination: nullity must be 2;
  2. check that the integer tensors M1, M2 of theorem_a.json satisfy them for all 120 elements
     (so they span the Hom space modulo p);
  3. find the six linear forms as the group orbit of the form fixed by gS, label them by the powers
     of gS, build s and c from the Paley signs;
  4. evaluate Pf(a N0 + b Ninf) at random points, fit it as A s + B c (pencil membership), and check
     A * 3 sqrt5 b (3a^2 + 5b^2) = B * 5 a (a^2 - 9b^2), i.e. the closed formula, for every sampled
     (a : b);
  5. count the fibres of t = 3 rho (rho^2+3)/(5 - 9 rho^2) over all of P^1(F_p): every value has
     1, 2 or 3 preimages with multiplicity summing to 3 over the algebraic closure; the values with a
     repeated root are exactly the roots of (3t^2+1)(5t^2-9).

Input: theorem_a.json (tensors only).  Deterministic: fixed seed, fixed primes.
Replay (from this directory):
  taskset -c 0-2,4-14,16-23 uv run --no-project python -I check_modp.py > check_modp.json
"""
import itertools
import json
import os
import random
from math import comb

HERE = os.path.dirname(os.path.abspath(__file__))
with open(os.path.join(HERE, "theorem_a.json")) as fh:
    CERT = json.load(fh)
T_M1, T_M2 = CERT["M1"], CERT["M2"]
T_N0, T_NINF = CERT["N0 = (5 M1 + M2)/7"], CERT["Ninf = (3 M1 - 5 M2)/7"]
PRIMES = [11, 31, 41, 61, 71, 101, 131]
SEED = 20261209


def matmul(A, B, p):
    return [[sum(A[i][k] * B[k][j] for k in range(len(B))) % p for j in range(len(B[0]))] for i in range(len(A))]


def transpose(A):
    return [list(r) for r in zip(*A)]


def polymul(P, Q, p):
    out = [0] * (len(P) + len(Q) - 1)
    for i, x in enumerate(P):
        for j, y in enumerate(Q):
            out[i + j] = (out[i + j] + x * y) % p
    return out


def sym(g, n, p):
    """Substitution action on binary forms of degree n, monomial basis u^(n-k) v^k (columns = images)."""
    (a, b), (c, d) = g
    M = [[0] * (n + 1) for _ in range(n + 1)]
    for k in range(n + 1):
        P = [1]
        for _ in range(n - k):
            P = polymul(P, [a, c], p)
        for _ in range(k):
            P = polymul(P, [b, d], p)
        for i in range(n + 1):
            M[i][k] = P[i]
    return M


def nullity(rows, ncols, p):
    rows = [r[:] for r in rows]
    rank, col = 0, 0
    while rank < len(rows) and col < ncols:
        piv = next((i for i in range(rank, len(rows)) if rows[i][col]), None)
        if piv is None:
            col += 1
            continue
        rows[rank], rows[piv] = rows[piv], rows[rank]
        inv = pow(rows[rank][col], -1, p)
        rows[rank] = [x * inv % p for x in rows[rank]]
        for i in range(len(rows)):
            if i != rank and rows[i][col]:
                f = rows[i][col]
                rows[i] = [(x - f * y) % p for x, y in zip(rows[i], rows[rank])]
        rank += 1
        col += 1
    return ncols - rank


def matchings(items):
    if not items:
        yield []
        return
    h = items[0]
    for i in range(1, len(items)):
        for m in matchings(items[1:i] + items[i + 1:]):
            yield [(h, items[i])] + m


def perm_sign(q):
    s, q = 1, list(q)
    for i in range(len(q)):
        while q[i] != i:
            j = q[i]
            q[i], q[j] = q[j], q[i]
            s = -s
    return s


MATCH = [(perm_sign([w for pr in m for w in pr]), m) for m in matchings(list(range(6)))]


def pf(M, p):
    return sum(sg * M[m[0][0]][m[0][1]] * M[m[1][0]][m[1][1]] * M[m[2][0]][m[2][1]] for sg, m in MATCH) % p


def chi5(n):
    n %= 5
    return 0 if n == 0 else (1 if n in (1, 4) else -1)


LAB = ["inf", 0, 1, 2, 3, 4]
S = [[0 if x == y else (1 if "inf" in (x, y) else chi5(x - y)) for y in LAB] for x in LAB]
PAIRS = list(itertools.combinations(range(6), 2))


def run(p):
    rng = random.Random(SEED + p)
    zeta = next(pow(g, (p - 1) // 5, p) for g in range(2, p) if pow(g, (p - 1) // 5, p) != 1)
    r5 = (1 + 2 * (zeta + pow(zeta, 4, p))) % p
    assert r5 * r5 % p == 5
    ir5 = pow(r5, -1, p)
    gS = ((pow(zeta, 3, p), 0), (0, pow(zeta, 2, p)))
    e1, e2 = (zeta - pow(zeta, 4, p)) % p, (pow(zeta, 2, p) - pow(zeta, 3, p)) % p
    gT = ((-e1 * ir5 % p, e2 * ir5 % p), (e2 * ir5 % p, e1 * ir5 % p))
    for g in (gS, gT):
        assert (g[0][0] * g[1][1] - g[0][1] * g[1][0]) % p == 1
    group, frontier = {((1, 0), (0, 1))}, [((1, 0), (0, 1))]
    while frontier:
        new = []
        for g in frontier:
            for h in (gS, gT):
                k = tuple(tuple(r) for r in matmul(h, g, p))
                if k not in group:
                    group.add(k)
                    new.append(k)
        frontier = new
        assert len(group) <= 120
    assert len(group) == 120
    D = [comb(4, k) % p for k in range(5)]
    Dinv = [pow(x, -1, p) for x in D]

    def rhoW(g):                                   # action on the coordinates x of X = sum x_k C(4,k) m_k
        S4 = sym(g, 4, p)
        return [[Dinv[i] * S4[i][k] * D[k] % p for k in range(5)] for i in range(5)]

    def equations(g):
        """Rows of the linear system  G5^T M(rhoW(g) x) G5 = M(x)  in the 75 unknowns T[k][(i<j)]."""
        G5, RW = sym(g, 5, p), rhoW(g)
        rows = []
        for l in range(5):                         # coefficient of x_l
            for (i, j) in PAIRS:                   # entry (i, j)
                row = [0] * 75
                for k in range(5):
                    if RW[k][l] == 0:
                        continue
                    for m, (c, d) in enumerate(PAIRS):
                        coef = (G5[c][i] * G5[d][j] - G5[d][i] * G5[c][j]) % p
                        row[k * 15 + m] = (row[k * 15 + m] + RW[k][l] * coef) % p
                row[l * 15 + PAIRS.index((i, j))] = (row[l * 15 + PAIRS.index((i, j))] - 1) % p
                rows.append(row)
        return rows

    null = nullity(equations(gS) + equations(gT), 75, p)
    assert null == 2

    def M_at(tensor, x):
        return [[sum(tensor[k][i][j] * x[k] for k in range(5)) % p for j in range(6)] for i in range(6)]

    for g in sorted(group):                        # equivariance of the exact tensors, all 120 elements
        G5, RW = sym(g, 5, p), rhoW(g)
        G5t = transpose(G5)
        for tensor in (T_M1, T_M2):
            for l in range(5):
                x = [1 if k == l else 0 for k in range(5)]
                gx = [RW[k][l] for k in range(5)]
                lhs = matmul(matmul(G5t, M_at(tensor, gx), p), G5, p)
                assert lhs == M_at(tensor, x)
    # M1, M2 independent mod p (so they span the two-dimensional solution space); p = 7 excluded above
    flat = lambda tns: [tns[k][i][j] % p for k in range(5) for (i, j) in PAIRS]
    assert nullity([flat(T_M1), flat(T_M2)], 75, p) == 73

    # six linear forms: orbit of l_inf = x_2 (fixed by gS) under l -> l o rhoW(g)
    def act(l, g):
        RW = rhoW(g)
        return tuple(sum(l[i] * RW[i][k] for i in range(5)) % p for k in range(5))

    l_inf = (0, 0, 1, 0, 0)
    assert act(l_inf, gS) == l_inf
    orbit = {act(l_inf, g) for g in group}
    assert len(orbit) == 6
    l0 = min(orbit - {l_inf})
    ell = [l_inf]
    cur = l0
    for _ in range(5):
        ell.append(cur)
        cur = act(cur, gS)
    assert cur == l0 and set(ell) == orbit
    assert all(sum(l[k] for l in ell) % p == 0 for k in range(5))

    def s_c(x):
        v = [sum(l[k] * x[k] for k in range(5)) % p for l in ell]
        s = sum(pow(y, 3, p) for y in v) % p
        c = sum(S[i][j] * S[j][k] * S[k][i] * v[i] * v[j] * v[k] for i, j, k in itertools.combinations(range(6), 3)) % p
        return s, c

    pts = [[rng.randrange(p) for _ in range(5)] for _ in range(24)]
    sc = [s_c(x) for x in pts]
    i0, i1 = next((i, j) for i in range(24) for j in range(i + 1, 24)
                  if (sc[i][0] * sc[j][1] - sc[i][1] * sc[j][0]) % p)
    det_inv = pow((sc[i0][0] * sc[i1][1] - sc[i0][1] * sc[i1][0]) % p, -1, p)
    ab_samples = [(1, 0), (0, 1)] + [(rng.randrange(1, p), rng.randrange(1, p)) for _ in range(12)]
    for a, b in ab_samples:
        tensor = [[[(a * T_N0[k][i][j] + b * T_NINF[k][i][j]) % p for j in range(6)] for i in range(6)]
                  for k in range(5)]
        vals = [pf(M_at(tensor, x), p) for x in pts]
        A = (vals[i0] * sc[i1][1] - vals[i1] * sc[i0][1]) * det_inv % p
        B = (sc[i0][0] * vals[i1] - sc[i1][0] * vals[i0]) * det_inv % p
        assert all((A * s + B * c - v) % p == 0 for (s, c), v in zip(sc, vals))      # in the pencil
        want_s = 5 * a * (a * a - 9 * b * b) % p
        want_c = 3 * r5 * b * (3 * a * a + 5 * b * b) % p
        assert (A * want_c - B * want_s) % p == 0                                     # closed formula
        assert (A, B) != (0, 0) or (want_s, want_c) == (0, 0)

    # fibre statistics of t(rho) on P^1(F_p)
    fib = {}
    for rho in list(range(p)) + ["inf"]:
        if rho == "inf":
            t = "inf"
        else:
            n, d = 3 * rho * (rho * rho + 3) % p, (5 - 9 * rho * rho) % p
            assert (n, d) != (0, 0)
            t = "inf" if d == 0 else n * pow(d, -1, p) % p
        fib[t] = fib.get(t, 0) + 1
    branch = sorted(t for t in range(p) if (3 * t * t + 1) * (5 * t * t - 9) % p == 0)
    repeated = []
    for t in range(p):
        # F = 3 rho^3 + 9 t rho^2 + 9 rho - 5 t has a repeated root iff its discriminant vanishes
        disc = 972 * (3 * t * t + 1) * (5 * t * t - 9) % p
        roots = [rho for rho in range(p) if (3 * rho**3 + 9 * t * rho * rho + 9 * rho - 5 * t) % p == 0]
        dbl = [rho for rho in roots if (9 * rho * rho + 18 * t * rho + 9) % p == 0]
        assert bool(dbl) == (disc == 0)
        if dbl:
            repeated.append(t)
        assert fib.get(t, 0) == len(roots)
    assert repeated == branch
    return {"p": p, "zeta5": zeta, "sqrt5": r5, "group_order": len(group), "hom_nullity": null,
            "samples_ab": len(ab_samples), "points": len(pts),
            "branch_values_in_Fp": branch,
            "fibre_size_histogram": {str(k): sum(1 for v in fib.values() if v == k) for k in (1, 2, 3)},
            "values_missed_over_Fp": (p + 1) - len(fib)}


out = {"schema": "icosahedral-cubic-pencil-theorem-a-modp-v1", "seed": SEED, "primes": [run(p) for p in PRIMES],
       "verdict": "PASS"}
print(json.dumps(out, sort_keys=True, indent=1))
