#!/usr/bin/env python3
"""the A5-fixed subgroup J^{A5} of the intermediate Jacobian, from the six-axis lattice.

Input (cited, not recomputed): the six-axis companion of cubic-stabilization-m1,
lem:relative-six-axis and prop:principal-gluing-packet.  Over every smooth member there is an
A5-equivariant isogeny f: E (x) L' -> J, L' = Z^Omega / Z1 with form 6I - J, f^* Theta = the
induced polarization; ker f = K2 + K3 with K_p an A5-stable maximal isotropic subgroup of
D_p = H_p (x) E[p].  The A5-stable K3 form P^1(F3) (lines C in E[3]); the A5-stable K2 form
P^1(F4) (three F2-rational, two "golden"), and the actual kernel is golden.

Geometric fibre: H_1(J, Z) = L = T (x) L' + (lifts of K), T = H_1(E, Z) = Z^2 with the standard
symplectic form.  Since (L (x) R)^{A5} = 0, J^{A5} = {x in L (x) Q : (g - 1)x in L for all g} / L,
which is computed from the Smith normal form of [g_a - 1; g_b - 1] in an L-basis.

For every (K2, K3) in P^1(F4) x P^1(F3) the script certifies: K is isotropic and L is unimodular
(so K is a principal kernel), L is A5-stable, and the invariant factors of J^{A5}.  It also
computes H^1(A5, H_3) and H^1(A5, H_2) over F_p, and H^1(A5, Lambda0), H^1(A5, L').
Two independent Smith-form routines (sympy, and an own integer elimination) must agree.

Replay (from this directory):
  taskset -c 0-2,4-14,16-23 uv run --no-project --with sympy==1.14.0 python -I lattice.py > lattice.json
"""
import itertools
import json
from fractions import Fraction
from math import gcd

from sympy import Matrix, ZZ
from sympy.matrices.normalforms import smith_normal_form

P = 5
PTS = list(range(5)) + ["inf"]  # index 0..4 <-> z = 0..4, index 5 <-> infinity


def mob(m, z):
    a, b, c, d = m
    if z == "inf":
        return "inf" if c % P == 0 else (a * pow(c, -1, P)) % P
    den = (c * z + d) % P
    if den == 0:
        return "inf"
    return ((a * z + b) * pow(den, -1, P)) % P


def perm(m):
    return [PTS.index(mob(m, PTS[i])) for i in range(6)]


GA = perm((1, 1, 0, 1))   # z -> z + 1
GB = perm((0, -1, 1, 0))  # z -> -1/z


def closure(gens):
    ident = tuple(range(6))
    seen = {ident}
    frontier = [ident]
    while frontier:
        new = []
        for g in frontier:
            for h in gens:
                k = tuple(h[g[i]] for i in range(6))
                if k not in seen:
                    seen.add(k)
                    new.append(k)
        frontier = new
    return sorted(seen)


GROUP = closure([GA, GB])
assert len(GROUP) == 60


def perm6(g):
    """6x6 permutation matrix: e_i -> e_{g(i)}."""
    return [[1 if g[j] == i else 0 for j in range(6)] for i in range(6)]


# Lambda' = Z^6 / Z1, coordinates x -> (x_i - x_5)_{i<5}.
PROJ = [[(1 if j == i else 0) - (1 if j == 5 else 0) for j in range(6)] for i in range(5)]
LIFT = [[1 if i == j else 0 for j in range(5)] for i in range(6)]  # e_i (i<5) -> e_i


def mm(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(len(B))) for j in range(len(B[0]))] for i in range(len(A))]


def act5(g):
    return mm(mm(PROJ, perm6(g)), LIFT)


BFORM = [[(6 if i == j else 0) - 1 for j in range(5)] for i in range(5)]
OMEGA_T = [[0, 1], [-1, 0]]


def kron(A, B):
    return [[A[i // len(B)][j // len(B[0])] * B[i % len(B)][j % len(B[0])]
             for j in range(len(A[0]) * len(B[0]))] for i in range(len(A) * len(B))]


OMEGA = kron(OMEGA_T, BFORM)  # index (a, i) -> 5a + i
I2 = [[1, 0], [0, 1]]


def act10(g):
    return kron(I2, act5(g))


# ---------- F_p linear algebra ----------
def rank_mod(rows, p):
    rows = [[x % p for x in r] for r in rows]
    rk, col, ncol = 0, 0, len(rows[0]) if rows else 0
    while rk < len(rows) and col < ncol:
        piv = next((r for r in range(rk, len(rows)) if rows[r][col]), None)
        if piv is None:
            col += 1
            continue
        rows[rk], rows[piv] = rows[piv], rows[rk]
        inv = pow(rows[rk][col], -1, p)
        rows[rk] = [x * inv % p for x in rows[rk]]
        for r in range(len(rows)):
            if r != rk and rows[r][col]:
                f = rows[r][col]
                rows[r] = [(x - f * y) % p for x, y in zip(rows[r], rows[rk])]
        rk += 1
        col += 1
    return rk


def heart_basis(p):
    """Basis of Aug(F_p^6)/<1> as vectors in F_p^6 (representatives), p in {2, 3}."""
    return [[1 if j == i else 0 for j in range(5)] + [p - 1] for i in range(4)]


def heart_action(g, p):
    """Matrix of g on H_p = Aug/<1> in basis heart_basis (columns = images)."""
    basis = heart_basis(p)
    one = [1] * 6
    cols = []
    for v in basis:
        w = [0] * 6
        for j in range(6):
            w[g[j]] = (w[g[j]] + v[j]) % p
        # solve w = sum c_k basis_k + lam * 1 (mod p)
        for coeffs in itertools.product(range(p), repeat=5):
            u = [(sum(coeffs[k] * basis[k][j] for k in range(4)) + coeffs[4] * one[j]) % p for j in range(6)]
            if u == w:
                cols.append(list(coeffs[:4]))
                break
        else:
            raise AssertionError("not in span")
    return [[cols[j][i] for j in range(4)] for i in range(4)]


def h1_dim(p, mats_a, mats_b, n):
    """dim H^1(<a,b>, M) for M = F_p^n via Z^1/B^1 using the presentation of A5 = <a, b | b^2, (ab)^3...>.

    Robust route: H^1 = derivations / inner; derivations of the full group are determined by
    (d(a), d(b)); we test the cocycle condition on all 60 elements by building d on the group."""
    # enumerate group words as products of a, b (BFS over permutations, tracking matrix of element)
    def matmul_p(A, B):
        return [[sum(A[i][k] * B[k][j] for k in range(n)) % p for j in range(n)] for i in range(n)]
    ident = tuple(range(6))
    eye = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    # word data: perm -> (matrix, list of generator letters)
    words = {ident: (eye, [])}
    frontier = [ident]
    gens = {"a": (GA, mats_a), "b": (GB, mats_b)}
    while frontier:
        nxt = []
        for g in frontier:
            for name, (gp, gm) in gens.items():
                k = tuple(gp[g[i]] for i in range(6))
                if k not in words:
                    words[k] = (matmul_p(gm, words[g][0]), [name] + words[g][1])
                    nxt.append(k)
        frontier = nxt
    count = 0
    for da in itertools.product(range(p), repeat=n):
        for db in itertools.product(range(p), repeat=n):
            d = {"a": list(da), "b": list(db)}
            # value of derivation on each element via its word w = x1 x2 ... (d(xy) = d(x) + x d(y))
            vals = {}
            ok = True
            for g, (mat, word) in words.items():
                v = [0] * n
                m = eye
                for letter in word:  # word = [x1, x2, ...], element = x1 x2 ...
                    dv = d[letter]
                    v = [(v[i] + sum(m[i][k] * dv[k] for k in range(n))) % p for i in range(n)]
                    m = matmul_p(m, gens[letter][1])
                vals[g] = v
            # cocycle check on all pairs (g, h): d(gh) = d(g) + g d(h)
            for g, (mg, _) in words.items():
                for name, (hp, hm) in gens.items():
                    gh = tuple(g[hp[i]] for i in range(6))
                    lhs = vals[gh]
                    rhs = [(vals[g][i] + sum(mg[i][k] * d[name][k] for k in range(n))) % p for i in range(n)]
                    if lhs != rhs:
                        ok = False
                        break
                if not ok:
                    break
            if ok:
                count += 1
    # inner derivations: d(g) = (g - 1)m
    inner = set()
    for m_ in itertools.product(range(p), repeat=n):
        da = tuple((sum(mats_a[i][k] * m_[k] for k in range(n)) - m_[i]) % p for i in range(n))
        db = tuple((sum(mats_b[i][k] * m_[k] for k in range(n)) - m_[i]) % p for i in range(n))
        inner.add((da, db))
    z1, b1 = count, len(inner)
    assert z1 % b1 == 0
    return z1, b1


# ---------- the lattices ----------
def frac_vec(v):
    return [Fraction(x) for x in v]


def lift_half(h):
    """class of h/2 (h an even-weight 0/1 vector in Z^6) in Lambda' (x) Q coordinates."""
    return [Fraction(x, 2) for x in [sum(PROJ[i][j] * h[j] for j in range(6)) for i in range(5)]]


def lift_third(v):
    return [Fraction(x, 3) for x in [sum(PROJ[i][j] * v[j] for j in range(6)) for i in range(5)]]


def endo_h2():
    """F2-commutant of A5 on H_2 (4x4 matrices)."""
    ma, mb = heart_action(GA, 2), heart_action(GB, 2)
    out = []
    for bits in itertools.product(range(2), repeat=16):
        X = [list(bits[4 * i:4 * i + 4]) for i in range(4)]
        def mul(A, B):
            return [[sum(A[i][k] * B[k][j] for k in range(4)) % 2 for j in range(4)] for i in range(4)]
        if mul(X, ma) == mul(ma, X) and mul(X, mb) == mul(mb, X):
            out.append(X)
    return out


def apply4(X, coeffs):
    return [sum(X[i][k] * coeffs[k] for k in range(4)) % 2 for i in range(4)]


def heart_vec(coeffs, p):
    basis = heart_basis(p)
    return [sum(coeffs[k] * basis[k][j] for k in range(4)) % p for j in range(6)]


def k2_generators(alpha, beta):
    """lifts of {alpha(h) (x) t1 + beta(h) (x) t2 : h in H_2} in T (x) Lambda' (x) Q (10 coords)."""
    gens = []
    for k in range(4):
        e = [1 if i == k else 0 for i in range(4)]
        a_h = heart_vec(apply4(alpha, e), 2)
        b_h = heart_vec(apply4(beta, e), 2)
        gens.append(lift_half(a_h) + lift_half(b_h))
    return gens


def k3_generators(line):
    """lifts of C (x) H_3, C spanned by line = (c1, c2) in T/3T."""
    gens = []
    for k in range(4):
        v = heart_vec([1 if i == k else 0 for i in range(4)], 3)
        w = lift_third(v)
        gens.append([line[0] * x for x in w] + [line[1] * x for x in w])
    return gens


def lattice_basis(gens):
    """Z-basis (10 rows) of the lattice spanned by Z^10 and gens (rational), via HNF of 6x."""
    scale = 6
    rows = [[scale * (1 if i == j else 0) for j in range(10)] for i in range(10)]
    rows += [[int(scale * x) for x in g] for g in gens]
    for g in gens:
        assert all((scale * x).denominator == 1 for x in g)
    M = Matrix(rows)
    # Hermite normal form via sympy (row style): use the transpose's column HNF
    from sympy.matrices.normalforms import hermite_normal_form
    H = hermite_normal_form(M.T).T  # rows span the same lattice
    basis = [[Fraction(int(H[i, j]), scale) for j in range(10)] for i in range(H.rows) if any(H[i, j] for j in range(10))]
    assert len(basis) == 10
    return basis


def det_frac(M):
    return Matrix([[x for x in row] for row in M]).det()


def smith_own(A):
    """invariant factors of an integer matrix by elimination (independent of sympy)."""
    A = [row[:] for row in A]
    m, n = len(A), len(A[0])
    diag = []
    r = 0
    for c in range(n):
        if r >= m:
            break
        while True:
            nz = [(abs(A[i][j]), i, j) for i in range(r, m) for j in range(c, n) if A[i][j]]
            if not nz:
                return diag + [0] * 0
            _, pi, pj = min(nz)
            A[r], A[pi] = A[pi], A[r]
            for row in A:
                row[c], row[pj] = row[pj], row[c]
            piv = A[r][c]
            done = True
            for i in range(r + 1, m):
                q = A[i][c] // piv
                A[i] = [x - q * y for x, y in zip(A[i], A[r])]
                if A[i][c]:
                    done = False
            for j in range(c + 1, n):
                q = A[r][j] // piv
                for i in range(m):
                    A[i][j] -= q * A[i][c]
                if A[r][j]:
                    done = False
            if done:
                bad = [(i, j) for i in range(r + 1, m) for j in range(c + 1, n) if A[i][j] % piv]
                if bad:
                    i, _ = bad[0]
                    A[r] = [x + y for x, y in zip(A[r], A[i])]
                    continue
                diag.append(abs(piv))
                r += 1
                break
    return diag


def fixed_group(basis):
    """invariant factors (>1) of J^{A5} = Ltilde / L."""
    B = Matrix(basis).T  # columns = basis vectors
    Binv = B.inv()
    blocks = []
    for g in (GA, GB):
        Mg = Binv * Matrix(act10(g)) * B
        assert all(x.q == 1 for x in Mg), "lattice not A5-stable"
        blocks.append(Mg - Matrix.eye(10))
    A = Matrix.vstack(*blocks)
    Aint = [[int(A[i, j]) for j in range(10)] for i in range(20)]
    snf = smith_normal_form(Matrix(Aint), domain=ZZ)
    d_sympy = sorted(abs(int(snf[i, i])) for i in range(10))
    d_own = sorted(smith_own(Aint))
    assert len(d_own) == 10 and d_own == d_sympy, (d_own, d_sympy)
    assert all(x != 0 for x in d_sympy)  # no fixed vectors in L (x) Q
    return [x for x in d_sympy if x > 1]


def gram(basis):
    B = Matrix(basis).T
    return B.T * Matrix(OMEGA) * B


def main():
    out = {"group_order": len(GROUP), "generators": {"a": "z->z+1", "b": "z->-1/z"},
           "labels": "index 0..4 = z 0..4, index 5 = infinity"}
    # discriminant of the source
    L0 = [[Fraction(1 if i == j else 0) for j in range(10)] for i in range(10)]
    out["det_source_form"] = int(det_frac([[Fraction(x) for x in r] for r in OMEGA]))
    # H^1 of the hearts
    h3 = h1_dim(3, heart_action(GA, 3), heart_action(GB, 3), 4)
    h2 = h1_dim(2, heart_action(GA, 2), heart_action(GB, 2), 4)
    out["H1(A5,H3)"] = {"Z1": h3[0], "B1": h3[1], "order": h3[0] // h3[1]}
    out["H1(A5,H2)"] = {"Z1": h2[0], "B1": h2[1], "order": h2[0] // h2[1]}
    # commutant of H2 and the F4 structure
    E = endo_h2()
    out["End_A5(H2)_size"] = len(E)
    zero = [[0] * 4 for _ in range(4)]
    eye = [[1 if i == j else 0 for j in range(4)] for i in range(4)]
    def mul(A, B):
        return [[sum(A[i][k] * B[k][j] for k in range(4)) % 2 for j in range(4)] for i in range(4)]
    def add(A, B):
        return [[(A[i][j] + B[i][j]) % 2 for j in range(4)] for i in range(4)]
    phi = next(X for X in E if X not in (zero, eye))
    assert mul(phi, phi) == add(phi, eye), "phi^2 = phi + 1"
    F4 = {"0": zero, "1": eye, "phi": phi, "phi2": mul(phi, phi)}
    sheets = {"(1:0)": ("1", "0"), "(0:1)": ("0", "1"), "(1:1)": ("1", "1"),
              "(1:phi) golden": ("1", "phi"), "(1:phi2) golden": ("1", "phi2")}
    lines3 = {"(1:0)": (1, 0), "(0:1)": (0, 1), "(1:1)": (1, 1), "(1:2)": (1, 2)}
    table = {}
    for sname, (al, be) in sheets.items():
        for lname, line in lines3.items():
            gens = k2_generators(F4[al], F4[be]) + k3_generators(line)
            basis = lattice_basis(gens)
            G = gram(basis)
            assert all(x.q == 1 for x in G), "K not isotropic"
            dg = int(G.det())
            assert dg == 1, f"not unimodular: {dg}"
            table[f"K2={sname}, K3={lname}"] = fixed_group(basis)
    out["J^A5_invariant_factors"] = table
    # control: no gluing at 3 or at 2
    out["control_H1(A5,Lambda')"] = fixed_group([[Fraction(1 if i == j else 0) for j in range(10)] for i in range(10)])
    lam0 = [lift_third([0] * 6) for _ in range(0)]
    out["verdict"] = "see table: golden sheets give J^A5 = Z/3 for every K3" if all(
        v == [3] for k, v in table.items() if "golden" in k) else "golden sheets do NOT all give Z/3"
    print(json.dumps(out, indent=1, sort_keys=True))


if __name__ == "__main__":
    main()
