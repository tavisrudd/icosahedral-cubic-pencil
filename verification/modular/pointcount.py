#!/usr/bin/env python3
"""point counts test J(X_h) ~ R_{h^2}^5 over F_p (independent of the lattice input).

Model (sym5-fano-family, sec:cycles): X_h : (h-1) sum_q x_q^3 + 6 sum_{O} x_i x_j x_k = 0 in the
sum-zero hyperplane of F_p^{P^1(F_5)}, O the PSL2(F_5)-orbit of {inf, 0, 1}; z = h^2;
R_z : y^2 = x^3 - 27 d^2 (z+3)(z+27) x + 54 d^3 (z+27)(z^2+18z-27), d = z - 5.

If J(X_h) is F_p-isogenous to R_z^5 then by the Lefschetz trace formula and H^3(X) = H^1(J)(-1)
  #X_h(F_p) = 1 + p + p^2 + p^3 - 5 p a_p(R_z),   a_p = p + 1 - #R_z(F_p).
For each prime p and each h in F_p with X_h smooth and R_z nonsingular we compare both sides,
and record what a quadratic twist of R_z by (z-5), by h, or by -3 would predict instead.
Replay (from this directory):
  taskset -c 0-2,4-14,16-23 uv run --no-project --with numpy==2.5.4 python -I pointcount.py > pointcount.json
"""
import json

import numpy as np

PTS = list(range(5)) + ["inf"]


def mob(m, zz, P=5):
    a, b, c, d = m
    if zz == "inf":
        return "inf" if c % P == 0 else (a * pow(c, -1, P)) % P
    den = (c * zz + d) % P
    if den == 0:
        return "inf"
    return ((a * zz + b) * pow(den, -1, P)) % P


def orbit_triples():
    gens = [(1, 1, 0, 1), (0, -1, 1, 0)]
    start = frozenset([PTS.index("inf"), 0, 1])
    seen, frontier = {start}, [start]
    while frontier:
        nxt = []
        for T in frontier:
            for m in gens:
                U = frozenset(PTS.index(mob(m, PTS[i])) for i in T)
                if U not in seen:
                    seen.add(U)
                    nxt.append(U)
        frontier = nxt
    return sorted(tuple(sorted(T)) for T in seen)


O = orbit_triples()
assert len(O) == 10


def count_X(h, p):
    r = np.arange(p, dtype=np.int64)
    g = np.meshgrid(r, r, r, r, r, indexing="ij")
    xs = [a.ravel() for a in g]
    x5 = (-(xs[0] + xs[1] + xs[2] + xs[3] + xs[4])) % p
    xs.append(x5)
    s = np.zeros_like(x5)
    for v in xs:
        s = (s + v * v % p * v) % p
    c = np.zeros_like(x5)
    for (i, j, k) in O:
        c = (c + xs[i] * xs[j] % p * xs[k]) % p
    F = ((h - 1) * s + 6 * c) % p
    n_aff = int(np.count_nonzero(F == 0))
    assert (n_aff - 1) % (p - 1) == 0
    return (n_aff - 1) // (p - 1)


def is_smooth(h, p):
    """Exclude the singular members of characteristic zero: z = h^2 in {0, 5, -27} (the Segre cubic
    is h = infinity and never occurs).  Further bad reduction at small p would show as a mismatch."""
    zz = h * h % p
    return zz not in (0, 5 % p, (-27) % p)


def count_R(zz, p, twist=1):
    d = (zz - 5) % p
    A = (-27 * d * d * (zz + 3) * (zz + 27)) % p
    B = (54 * d**3 * (zz + 27) * (zz * zz + 18 * zz - 27)) % p
    A = A * twist * twist % p
    B = B * pow(twist, 3, p) % p
    disc = (4 * A**3 + 27 * B * B) % p
    if disc == 0:
        return None
    sq = [0] * p
    for y in range(p):
        sq[y * y % p] += 1
    n = 1
    for x in range(p):
        n += sq[(x**3 + A * x + B) % p]
    return n


def main():
    out = {"orbit O": O, "primes": {}}
    allok = True
    for p in (7, 11, 13, 17, 19, 23):
        rows = []
        for h in range(p):
            if not is_smooth(h, p):
                continue
            zz = h * h % p
            nR = count_R(zz, p)
            if nR is None:
                continue
            ap = p + 1 - nR
            nX = count_X(h, p)
            pred = 1 + p + p * p + p**3 - 5 * p * ap
            twists = {}
            for name, tw in (("z-5", (zz - 5) % p), ("h", h), ("-3", (-3) % p)):
                if tw == 0:
                    continue
                n2 = count_R(zz, p, tw)
                a2 = p + 1 - n2
                twists[name] = 1 + p + p * p + p**3 - 5 * p * a2
            ok = nX == pred
            allok &= ok
            rows.append({"h": h, "z": zz, "a_p(R_z)": ap, "#X": nX, "pred": pred, "ok": ok,
                         "twist preds": twists})
        out["primes"][str(p)] = {"rows": rows, "all_ok": all(r["ok"] for r in rows),
                                 "n": len(rows),
                                 "twist (z-5) would fail somewhere": any(
                                     r["twist preds"].get("z-5") not in (None, r["#X"]) for r in rows)}
    out["verdict"] = "PASS" if allok else "FAIL"
    print(json.dumps(out, indent=1))


if __name__ == "__main__":
    main()
