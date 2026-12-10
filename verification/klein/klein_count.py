#!/usr/bin/env python3
"""independent mod-p check of the Klein location (brute-force point counts).

For p with -11 a square mod p, the members with z = 5 +- 8 sqrt(-11) reduce to F_p-points h
(h^2 = z, when z is a square).  Klein's cubic K = sum x_i^2 x_{i+1} is defined over Q.  X_h and K
are isomorphic over the algebraic closure, so over F_p, K is the twist of X_h by some g in
Aut = PSL2(11), and H^3 = V_5 (x) H^1(E) (E = R_z) gives
  #K(F_p) = 1 + p + p^2 + p^3 - p * chi_5(g) * a_p(R_z),
with chi_5 the character of the five-dimensional representation; its rational values are
5 (g = 1), 1, -1, 0 (orders 2, 3 and 5 or 6).  We record #K(F_p), #X_h(F_p) for all such h, and the
prediction for X_h (chi_5 = 5).  Pass criterion: every #X_h(F_p) equals its R_z prediction,
and #K(F_p) is of the displayed form for some rational value of chi_5 (recorded).  This is a
consistency check, strongest when the matching value is 5.
Replay (from this directory):
  taskset -c 0-2,4-14,16-23 uv run --no-project --with numpy==2.5.4 python -I klein_count.py > klein_count.json
"""
import json
import os
import sys

import numpy as np

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "modular"))
import pointcount as PC  # noqa: E402


def count_klein(p):
    r = np.arange(p, dtype=np.int64)
    g = np.meshgrid(r, r, r, r, r, indexing="ij")
    xs = [a.ravel() for a in g]
    F = np.zeros_like(xs[0])
    for i in range(5):
        F = (F + xs[i] * xs[i] % p * xs[(i + 1) % 5]) % p
    n = int(np.count_nonzero(F == 0))
    return (n - 1) // (p - 1)


def main():
    out = {}
    ok_all = True
    for p in (23, 31):
        roots = [s for s in range(p) if (s * s + 11) % p == 0]
        rows = []
        for s in roots:
            zz = (5 + 8 * s) % p
            for h in range(p):
                if h * h % p == zz:
                    nX = PC.count_X(h, p)
                    nR = PC.count_R(zz, p)
                    pred = 1 + p + p * p + p**3 - 5 * p * (p + 1 - nR)
                    rows.append({"sqrt(-11)": s, "z": zz, "h": h, "#X_h": nX, "R_z prediction": pred})
        nK = count_klein(p)
        consistent = all(r["#X_h"] == r["R_z prediction"] for r in rows)
        base = 1 + p + p * p + p**3
        a = {(base - r["#X_h"]) // (5 * p) for r in rows}
        chis = sorted({chi for chi in (5, 1, -1, 0) for av in a if base - p * chi * av == nK})
        ok_all &= bool(chis) and consistent and bool(rows)
        out[str(p)] = {"#Klein": nK, "members": rows, "a_p(R_z)": sorted(a),
                       "chi_5(g) values matching #Klein": chis,
                       "members match R_z prediction": consistent}
    out["verdict"] = "PASS" if ok_all else "FAIL"
    print(json.dumps(out, indent=1))


if __name__ == "__main__":
    main()
