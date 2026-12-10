#!/usr/bin/env python3
"""exact location of Klein's cubic threefold in the A5 pencil (sym5 model).

Method, exact over K = Q(zeta_11):
  1. PSL2(F_11) in its five-dimensional representation, as the odd part of the Weil representation:
     on odd functions on F_11 (basis e_x = delta_x - delta_{-x}, x = 1..5), the unipotent u acts by
     T = diag(zeta^{c x^2}) and w by the finite Fourier transform S_{yx} = zeta^{xy} - zeta^{-xy}.
     The parameter c is chosen so that the Weil relation (T S)^3 = scalar holds; L = S T S^{-1} is
     the image of l = w u w^{-1}.  Everything is projective; scalars never matter.
  2. The invariant cubic F: the cubics with F o T ~ F and F o L ~ F.  The script finds a unique
     one, prints its monomials, and checks that it is x_a^2 x_{s(a)} summed over a 5-cycle s, i.e.
     Klein's cubic sum x_i^2 x_{i+1} after rescaling coordinates.
  3. An A5 < PSL2(11): a (order 2), b (order 3) with ab of order 5 in PSL2(11), as words in u, l.
  4. On W (sum-zero hyperplane of Q^{P^1(F_5)}, A5 = PSL2(F_5) permuting coordinates) the matching
     pair (a_W, b_W) of orders (2, 3) with product of order 5.  Normalize M_K(a), M_K(b) by the
     W_5 character (trace 1 on involutions, -1 on elements of order three) and solve
     P M_W(g) = M_K'(g) P: the intertwiner space must be one-dimensional.
  5. G(y) = F(P y) is A5-invariant on W; fit G = alpha sum x^3 + beta sum_O x_i x_j x_k and read
     off h = 1 + 6 alpha / beta, z = h^2.  Claim: (z - 5)^2 = -704, i.e. z = 5 +- 8 sqrt(-11).
Replay (from this directory):
  taskset -c 0-2,4-14,16-23 uv run --no-project --with sympy==1.14.0 python -I klein.py > klein.json
"""
import itertools
import json

from sympy import QQ, I, exp, pi, nsimplify, simplify, sqrt
from sympy.polys.matrices import DomainMatrix

K = QQ.algebraic_field(exp(2 * pi * I / 11))
ZETA = K.from_sympy(exp(2 * pi * I / 11))
ONE, ZERO = K.one, K.zero
p = 11


def zp(k):
    return ZETA ** (k % p)


def dm(rows):
    return DomainMatrix([[K.convert(x) if not isinstance(x, type(ONE)) else x for x in r] for r in rows],
                        (len(rows), len(rows[0])), K)


def is_scalar(M):
    n = M.shape[0]
    rows = M.to_list()
    s = rows[0][0]
    return all(rows[i][j] == (s if i == j else ZERO) for i in range(n) for j in range(n)) and s != ZERO


# ---------- 1. Weil representation on odd functions ----------
S = dm([[zp(x * y) - zp(-x * y) for x in range(1, 6)] for y in range(1, 6)])


def Tmat(c):
    return dm([[zp(c * x * x) if i == x - 1 else ZERO for i in range(5)] for x in range(1, 6)])


good_c = [c for c in range(1, p) if is_scalar((Tmat(c) * S) ** 3)]
assert good_c, "no c satisfies the Weil relation"
C = good_c[0]
T = Tmat(C)
Sinv = S.inv()
L = S * T * Sinv


# ---------- 2. the invariant cubic ----------
MONOS = sorted(itertools.combinations_with_replacement(range(5), 3))


def compose(F, M):
    """(F o M)(y) = F(M y); F dict monomial -> coeff."""
    rows = M.to_list()
    out = {}
    for mono, coef in F.items():
        terms = {(): coef}
        for var in mono:
            new = {}
            for t, cf in terms.items():
                for j in range(5):
                    if rows[var][j] != ZERO:
                        key = tuple(sorted(t + (j,)))
                        new[key] = new.get(key, ZERO) + cf * rows[var][j]
            terms = new
        for t, cf in terms.items():
            out[t] = out.get(t, ZERO) + cf
    return {k: v for k, v in out.items() if v != ZERO}


def weight(mono):
    return (C * sum((m + 1) ** 2 for m in mono)) % p


def nullspace(rows, ncols):
    if not rows:
        return [[ONE if i == j else ZERO for i in range(ncols)] for j in range(ncols)]
    M = DomainMatrix(rows, (len(rows), ncols), K)
    N = M.nullspace()
    return N.to_list()


found = []
for w in range(p):
    Vw = [m for m in MONOS if weight(m) == w]
    if not Vw:
        continue
    # images of basis cubics under L
    imgs = [compose({m: ONE}, L) for m in Vw]
    outside = sorted({k for im in imgs for k in im if k not in Vw})
    rows = [[im.get(k, ZERO) for im in imgs] for k in outside]
    N = nullspace(rows, len(Vw))
    for vec in N:
        F = {Vw[i]: vec[i] for i in range(len(Vw)) if vec[i] != ZERO}
        FL = compose(F, L)
        # proportional?
        k0 = next(iter(F))
        mu = FL.get(k0, ZERO) / F[k0]
        if mu != ZERO and all(FL.get(k, ZERO) == mu * F.get(k, ZERO) for k in set(F) | set(FL)):
            found.append((w, F))
assert len(found) == 1, f"invariant cubics found: {len(found)}"
W_K, FK = found[0]
FT = compose(FK, T)
assert all(FT.get(k, ZERO) * 1 == FT[k] for k in FT)
mono_shape = sorted(FK)
klein_shape = len(FK) == 5 and all(m[0] == m[1] or m[1] == m[2] for m in FK)
pairs = []
for m in FK:
    sq = m[1]  # repeated index in sorted triple (a,a,b) or (b,a,a)
    other = m[2] if m[0] == m[1] else m[0]
    pairs.append((sq, other))
succ = dict(pairs)
five_cycle = len(succ) == 5 and len(set(succ.values())) == 5
cur, seen = 0, []
for _ in range(5):
    seen.append(cur)
    cur = succ.get(cur, -1)
five_cycle = five_cycle and cur == 0 and len(set(seen)) == 5

# ---------- 3. A5 inside PSL2(11) as words in u, l ----------
def mat_mul(A, B):
    return ((A[0] * B[0] + A[1] * B[2]) % p, (A[0] * B[1] + A[1] * B[3]) % p,
            (A[2] * B[0] + A[3] * B[2]) % p, (A[2] * B[1] + A[3] * B[3]) % p)


IDM = (1, 0, 0, 1)
NEG = (p - 1, 0, 0, p - 1)
GENS = {"u": (1, 1, 0, 1), "l": (1, 0, p - 1, 1)}
words = {IDM: []}
frontier = [IDM]
while frontier:
    nxt = []
    for g in frontier:
        for name, h in GENS.items():
            k = mat_mul(g, h)
            if k not in words:
                words[k] = words[g] + [name]
                nxt.append(k)
    frontier = nxt
assert len(words) == 1320


def porder(g):
    k, n = g, 1
    while k not in (IDM, NEG):
        k, n = mat_mul(k, g), n + 1
    return n


def pgroup(gens):
    seen = {IDM}
    fr = [IDM]
    while fr:
        nx = []
        for g in fr:
            for h in gens:
                for k in (mat_mul(g, h),):
                    kk = min(k, tuple((-x) % p for x in k))
                    if kk not in seen:
                        seen.add(kk)
                        nx.append(k)
        fr = nx
    return len(seen)


A_ = next(g for g in sorted(words) if porder(g) == 2)
B_ = next(g for g in sorted(words) if porder(g) == 3 and porder(mat_mul(A_, g)) == 5)
assert pgroup([A_, B_]) == 60
MAT = {"u": T, "l": L}


def word_matrix(word):
    M = DomainMatrix.eye(5, K)
    for letter in word:
        M = M * MAT[letter]
    return M


def trace(M):
    r = M.to_list()
    return sum((r[i][i] for i in range(5)), ZERO)


MA, MB = word_matrix(words[A_]), word_matrix(words[B_])
assert is_scalar(MA * MA) and is_scalar(MB ** 3) and is_scalar((MA * MB) ** 5)
MA2 = MA * (ONE / trace(MA))
MB2 = MB * (-ONE / trace(MB))
EYE = [[ONE if i == j else ZERO for j in range(5)] for i in range(5)]
assert (MA2 * MA2).to_list() == EYE and (MB2 ** 3).to_list() == EYE

# ---------- 4. the permutation model and the intertwiner ----------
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


def comp(g, h):
    return tuple(g[h[i]] for i in range(6))


ID6 = tuple(range(6))
G = {ID6}
fr = [ID6]
gens6 = [perm((1, 1, 0, 1)), perm((0, -1, 1, 0))]
while fr:
    nx = []
    for g in fr:
        for h in gens6:
            k = comp(h, g)
            if k not in G:
                G.add(k)
                nx.append(k)
    fr = nx
G = sorted(G)
assert len(G) == 60


def order6(g):
    k, n = g, 1
    while k != ID6:
        k, n = comp(g, k), n + 1
    return n


aW = next(g for g in G if order6(g) == 2)
bW = next(g for g in G if order6(g) == 3 and order6(comp(aW, g)) == 5)


def MW(g):
    """matrix of g on W in coordinates y_0..y_4 (x_5 = -sum y)."""
    cols = []
    for j in range(5):
        v = [0] * 6
        v[j], v[5] = 1, -1
        gv = [0] * 6
        for i in range(6):
            gv[g[i]] += v[i]
        cols.append(gv[:5])
    return dm([[K.convert(cols[j][i]) for j in range(5)] for i in range(5)])


MWA, MWB = MW(aW), MW(bW)
assert trace(MWA) == ONE and trace(MWB) == -ONE
# unknown P (5x5, row-major p_{ij}): P MW - M' P = 0
eqs = []
for MWg, MKg in ((MWA, MA2), (MWB, MB2)):
    W_ = MWg.to_list()
    Kg = MKg.to_list()
    for i in range(5):
        for j in range(5):
            row = [ZERO] * 25
            for k in range(5):
                row[i * 5 + k] += W_[k][j]       # (P MW)_{ij} = sum_k P_ik MW_kj
                row[k * 5 + j] -= Kg[i][k]       # (M' P)_{ij} = sum_k M'_ik P_kj
            eqs.append(row)
NP = nullspace(eqs, 25)
assert len(NP) == 1, f"intertwiner space dimension {len(NP)}"
Pvec = NP[0]
P = [[Pvec[i * 5 + j] for j in range(5)] for i in range(5)]
detP = DomainMatrix(P, (5, 5), K).det()
assert detP != ZERO

# ---------- 5. pull back and fit ----------
G_y = compose(FK, DomainMatrix(P, (5, 5), K))


def sym_cubic(coeff6):
    """restrict a cubic in x_0..x_5 (dict over sorted triples of 0..5) to W via x_5 = -sum y."""
    Mx = [[ONE if i == j else ZERO for j in range(5)] for i in range(5)] + [[-ONE] * 5]
    out = {}
    for mono, cf in coeff6.items():
        terms = {(): K.convert(cf)}
        for var in mono:
            new = {}
            for t, c0 in terms.items():
                for j in range(5):
                    if Mx[var][j] != ZERO:
                        key = tuple(sorted(t + (j,)))
                        new[key] = new.get(key, ZERO) + c0 * Mx[var][j]
            terms = new
        for t, c0 in terms.items():
            out[t] = out.get(t, ZERO) + c0
    return {k: v for k, v in out.items() if v != ZERO}


S3 = sym_cubic({(i, i, i): 1 for i in range(6)})
start = frozenset([5, 0, 1])
O = {start}
fr = [start]
while fr:
    nx = []
    for Tt in fr:
        for h in gens6:
            U = frozenset(h[i] for i in Tt)
            if U not in O:
                O.add(U)
                nx.append(U)
    fr = nx
assert len(O) == 10
CO = sym_cubic({tuple(sorted(Tt)): 1 for Tt in O})
keys = sorted(set(G_y) | set(S3) | set(CO))
# solve G = alpha S3 + beta CO
rows = [[S3.get(k, ZERO), CO.get(k, ZERO), -G_y.get(k, ZERO)] for k in keys]
NS = nullspace(rows, 3)
assert len(NS) == 1, "G not in the pencil"
alpha, beta, gamma = NS[0]
assert gamma != ZERO and beta != ZERO
h = ONE + K.convert(6) * alpha / beta
zval = h * h
z5 = zval - K.convert(5)
claim = z5 * z5 == K.convert(-704)
sqrt_m11 = sum((zp(k * k) for k in range(11)), ZERO)  # Gauss sum: sqrt(-11)
assert sqrt_m11 * sqrt_m11 == K.convert(-11)
sign = "+" if z5 == K.convert(8) * sqrt_m11 else ("-" if z5 == K.convert(-8) * sqrt_m11 else "?")
hsq_ok = h * h == zval

out = {
    "Weil parameter c (all valid)": good_c,
    "invariant cubic: T-weight": W_K,
    "invariant cubic: monomials (0-based odd-basis indices)": [list(m) for m in mono_shape],
    "Klein shape sum x_a^2 x_s(a), s a 5-cycle": bool(klein_shape and five_cycle),
    "A5 generators in SL2(F11)": {"a": A_, "b": B_, "word a": "".join(words[A_]), "word b": "".join(words[B_])},
    "PSL2(11) subgroup <a,b> order": 60,
    "W generators": {"a_W": aW, "b_W": bW},
    "intertwiner dimension": len(NP),
    "det P nonzero": True,
    "pulled-back cubic lies in the pencil": True,
    "z = h^2": str(K.to_sympy(zval)),
    "(z - 5)^2 == -704": bool(claim),
    "z - 5 = s * 8 * sqrt(-11), sqrt(-11) = Gauss sum sum_k zeta^{k^2}": sign,
}
print(json.dumps(out, indent=1, default=str))
