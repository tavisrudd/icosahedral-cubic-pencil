#!/usr/bin/env python3
"""Coordinates of the icosahedral cubic pencil (exact, SymPy).

Certifies, on the sum-zero hyperplane H of Q^Omega, Omega = P^1(F_5):
  1. s = sum x^3 and the Paley triangle cubic c are PSL_2(F_5)-invariant, and the
     invariant cubics on H form a pencil (dimension two);
  2. (h - 1) sum x^3 + 6 g_3 = h s + 3 c, where g_3 is the orbit cubic of the triple
     {inf, 0, 1}: the model X_h of the sym5 companions is s + t c with t = 3/h;
  3. the discriminant identity 972 (3t^2 + 1)(5t^2 - 9) = -3 (z - 5)(z + 27) (54/z)^2, z = 9/t^2;
  4. the Fricke identity j_1(729/z) = j_2(z) for j_1 = (z+27)(z+3)^3/z,
     j_2 = (z+27)(z+243)^3/z^3.

Replay (from this directory):
  uv run --no-project --with sympy==1.14.0 python -I dictionary.py > dictionary.json
  uv run --no-project --with sympy==1.14.0 python -I dictionary.py --check
"""
import itertools
import json
import os
import sys

import sympy as sp

OMEGA = ["inf", 0, 1, 2, 3, 4]
IDX = {w: i for i, w in enumerate(OMEGA)}


def legendre5(a):
    a %= 5
    return 0 if a == 0 else (1 if a in (1, 4) else -1)


S = sp.zeros(6, 6)
for a in OMEGA:
    for b in OMEGA:
        if a != b:
            S[IDX[a], IDX[b]] = 1 if "inf" in (a, b) else legendre5(a - b)


def mobius(a, b, c, d):
    def f(w):
        if w == "inf":
            return "inf" if c % 5 == 0 else (a * pow(c, -1, 5)) % 5
        num, den = (a * w + b) % 5, (c * w + d) % 5
        return "inf" if den == 0 else (num * pow(den, -1, 5)) % 5
    return tuple(IDX[f(w)] for w in OMEGA)


GENS = [mobius(1, 1, 0, 1), mobius(0, -1, 1, 0)]
G = {tuple(range(6))}
frontier = list(G)
while frontier:
    new = []
    for g in frontier:
        for k in GENS:
            gk = tuple(k[g[i]] for i in range(6))
            if gk not in G:
                G.add(gk)
                new.append(gk)
    frontier = new
assert len(G) == 60

x = sp.symbols("x0:6")
ONH = {x[5]: -sum(x[:5])}


def on_h(expr):
    return sp.expand(expr.subs(ONH))


def act(perm, expr):
    return expr.subs({x[i]: x[perm[i]] for i in range(6)}, simultaneous=True)


triples = [tuple(T) for T in itertools.combinations(range(6), 3)]
sign = {T: S[T[0], T[1]] * S[T[1], T[2]] * S[T[2], T[0]] for T in triples}
s = sum(v ** 3 for v in x)
c = sum(sign[T] * x[T[0]] * x[T[1]] * x[T[2]] for T in triples)
invariant = all(on_h(act(g, s) - s) == 0 and on_h(act(g, c) - c) == 0 for g in GENS)

# dimension of invariant cubics on H: average monomials of degree 3 in x0..x4 over G
y = x[:5]
monos = [sp.prod(m) for m in itertools.combinations_with_replacement(y, 3)]
rows = []
for m in monos:
    avg = sp.expand(sum(on_h(act(g, m)) for g in G))
    rows.append(sp.Poly(avg, *y).as_dict())
keys = sorted({k for r in rows for k in r})
M = sp.Matrix([[r.get(k, 0) for k in keys] for r in rows])
dim_invariant_cubics = M.rank()

orbit = {frozenset(g[i] for i in (IDX["inf"], IDX[0], IDX[1])) for g in G}
g3 = sum(sp.prod([x[i] for i in T]) for T in orbit)
h, t, z = sp.symbols("h t z")
model_identity = on_h((h - 1) * s + 6 * g3 - (h * s + 3 * c)) == 0

disc_identity = sp.simplify(
    (972 * (3 * t ** 2 + 1) * (5 * t ** 2 - 9)).subs(t, 3 / sp.sqrt(z))
    - (-3 * (z - 5) * (z + 27) * (54 / z) ** 2)) == 0
j1 = (z + 27) * (z + 3) ** 3 / z
j2 = (z + 27) * (z + 243) ** 3 / z ** 3
fricke_identity = sp.simplify(j1.subs(z, 729 / z) - j2) == 0

out = {
    "group_order": len(G),
    "s_and_c_invariant": bool(invariant),
    "dim_invariant_cubics_on_H": int(dim_invariant_cubics),
    "orbit_of_inf01_size": len(orbit),
    "model_identity_(h-1)p3+6g3=h*s+3c": bool(model_identity),
    "discriminant_identity": bool(disc_identity),
    "fricke_identity": bool(fricke_identity),
}
ok = (out["s_and_c_invariant"] and out["dim_invariant_cubics_on_H"] == 2
      and out["orbit_of_inf01_size"] == 10 and model_identity and disc_identity
      and fricke_identity)
out["verdict"] = "PASS" if ok else "FAIL"
text = json.dumps(out, indent=1, sort_keys=True) + "\n"

if "--check" in sys.argv:
    path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "dictionary.json")
    with open(path) as fh:
        stored = fh.read()
    if stored != text or not ok:
        sys.exit("dictionary.py --check: MISMATCH")
    print("dictionary.py --check: OK")
else:
    sys.stdout.write(text)
