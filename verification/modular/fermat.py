#!/usr/bin/env python3
"""exact location of the Fermat cubic in the A5 pencil (sym5 model).

W = sum-zero hyperplane of Q^{P^1(F_5)}, A5 = PSL2(F_5) permuting coordinates.  For an A4 < A5
(normalizer of a Klein four-group) the restriction W*|A4 contains each nontrivial linear character
once; let l be the omega-eigenform (V4 acts trivially, an element r of order three by omega).  The
five A5-translates l_1..l_5 (one per coset of A4) satisfy g.l_i = (cube root of unity) l_{g(i)}, so
G = sum l_i^3 is A5-invariant, hence G = alpha * sum x^3 + beta * sum_O x_i x_j x_k on W.
In the model X_h : (h-1) sum x^3 + 6 sum_O x_i x_j x_k, G = 0 is X_h with h = 1 + 6 alpha / beta, and
G = 0 is projectively the Fermat cubic once l_1..l_5 are independent.  We certify h^2 = z = -3,
and independence (5x5 determinant nonzero).
Replay (from this directory):
  taskset -c 0-2,4-14,16-23 uv run --no-project --with sympy==1.14.0 python -I fermat.py > fermat.json
"""
import itertools
import json

from sympy import Matrix, Rational, simplify, sqrt, symbols, expand, nsimplify, radsimp, I, together

PTS = list(range(5)) + ["inf"]


def mob(m, zz, P=5):
    a, b, c, d = m
    if zz == "inf":
        return "inf" if c % P == 0 else (a * pow(c, -1, P)) % P
    den = (c * zz + d) % P
    if den == 0:
        return "inf"
    return ((a * zz + b) * pow(den, -1, P)) % P


def perm(m):
    return tuple(PTS.index(mob(m, PTS[i])) for i in range(6))


def comp(g, h):  # g after h
    return tuple(g[h[i]] for i in range(6))


ID = tuple(range(6))
gens = [perm((1, 1, 0, 1)), perm((0, -1, 1, 0))]
G = {ID}
fr = [ID]
while fr:
    nx = []
    for g in fr:
        for h in gens:
            k = comp(h, g)
            if k not in G:
                G.add(k)
                nx.append(k)
    fr = nx
G = sorted(G)
assert len(G) == 60


def order(g):
    k, n = g, 1
    while k != ID:
        k, n = comp(g, k), n + 1
    return n


invs = [g for g in G if order(g) == 2]
V4 = None
for a, b in itertools.combinations(invs, 2):
    if comp(a, b) == comp(b, a):
        V4 = {ID, a, b, comp(a, b)}
        break
A4 = [g for g in G if all(comp(comp(g, v), tuple(sorted(range(6), key=lambda i: g[i]))) in V4 for v in V4)]
assert len(A4) == 12
r = next(g for g in A4 if order(g) == 3)

x = symbols("x0:6")
w = Rational(-1, 2) + sqrt(-3) / 2  # omega


def act_form(g, coeffs):
    """(g.l)(x) = l(g^{-1} x); with x permuted by g (x_{g(i)} <- x_i): coefficient of x_{g(i)} is a_i."""
    out = [0] * 6
    for i in range(6):
        out[g[i]] += coeffs[i]
    return out


# forms modulo the constant form (sum x_i vanishes on W): work in basis a_0..a_4 with a_5 = 0
def normalize(coeffs):
    return [coeffs[i] - coeffs[5] for i in range(6)]


def form_matrix(g):
    M = []
    for j in range(5):
        e = [1 if i == j else 0 for i in range(6)]
        v = normalize(act_form(g, e))
        M.append(v[:5])
    return Matrix(M).T  # columns = images of basis forms


Mr = form_matrix(r)
Mv = [form_matrix(v) for v in V4 if v != ID]
A = Matrix.vstack(Mr - w * Matrix.eye(5), *[m - Matrix.eye(5) for m in Mv])
ns = A.nullspace(simplify=True)
assert len(ns) == 1
l1 = [simplify(c) for c in ns[0]] + [0]
# coset representatives of A4
reps = []
for g in G:
    if all(comp(tuple(sorted(range(6), key=lambda i: h[i])), g) not in A4 for h in reps):
        reps.append(g)
assert len(reps) == 5
forms = [normalize(act_form(g, l1)) for g in reps]
D = Matrix([f[:5] for f in forms]).det()
D = simplify(radsimp(D))
# restrict to W: x5 = -(x0+...+x4)
y = symbols("y0:5")
sub = {x[i]: y[i] for i in range(5)}
sub[x[5]] = -sum(y)
Gpoly = expand(sum((sum(f[i] * x[i] for i in range(6)))**3 for f in forms).subs(sub))
# orbit O of {inf, 0, 1}
start = frozenset([5, 0, 1])
O = {start}
fr = [start]
while fr:
    nx = []
    for T in fr:
        for h in gens:
            U = frozenset(h[i] for i in T)
            if U not in O:
                O.add(U)
                nx.append(U)
    fr = nx
assert len(O) == 10
S3 = expand(sum(x[i]**3 for i in range(6)).subs(sub))
CO = expand(sum(x[i] * x[j] * x[k] for (i, j, k) in (tuple(T) for T in O)).subs(sub))
al, be = symbols("al be")
resid = expand(Gpoly - al * S3 - be * CO)
from sympy import Poly, solve
eqs = [radsimp(expand(c)) for c in Poly(resid, *y).coeffs()]
sol = solve(eqs[:6], [al, be], dict=True)
assert sol, "no fit"
sol = sol[0]
ok_all = all(simplify(radsimp(e.subs(sol))) == 0 for e in eqs)
h = radsimp(1 + 6 * sol[al] / sol[be])
out = {"A4 size": len(A4), "eigenform l1 (x0..x5)": [str(c) for c in l1],
       "det(l_1..l_5) on W": str(D), "independent": D != 0,
       "fit exact on all coefficients": ok_all,
       "h": str(simplify(h)), "z = h^2": str(simplify(radsimp(expand(h**2)))),
       "t^2 = 9/z": str(simplify(radsimp(9 / expand(h**2))))}
print(json.dumps(out, indent=1))
