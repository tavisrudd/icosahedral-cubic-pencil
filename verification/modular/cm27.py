#!/usr/bin/env python3
"""End(J)^{A5} at the z = 27 member (six-axis lattice model).

At z = 27 the norm axis has CM by O = Z[sqrt(-3)] and the 3-isogeny is sqrt(-3) itself (Fricke
fixed point), so the 3-primary kernel line is C = ker(sqrt(-3) on E[3]).  On T = H_1(E, Z) take
alpha = sqrt(-3) = [[0, -3], [1, 0]] (trace 0, det 3); ker(alpha mod 3) is the line (0:1).
For both golden 2-primary sheets, test which elements a + b*alpha (a, b in {0, 1}) and halves
(a + b alpha)/2 of O preserve L = H_1(J, Z) (lattice.py model).  Prediction: the preserved ring is
Z + 2O = Z[2 sqrt(-3)], discriminant -48.  For contrast, the rational sheets are tested too.
Replay (from this directory):
  taskset -c 0-2,4-14,16-23 uv run --no-project --with sympy==1.14.0 python -I cm27.py > cm27.json
"""
import json
import os
import sys

from sympy import Matrix, Rational

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))  # -I drops the script directory
import lattice as L  # noqa: E402

ALPHA = [[0, -3], [1, 0]]


def op(a, b, den=1):
    """(a + b alpha)/den acting on T (x) Lambda' as M (x) I_5."""
    M = [[Rational(a * (1 if i == j else 0) + b * ALPHA[i][j], den) for j in range(2)] for i in range(2)]
    return Matrix(L.kron(M, [[1 if i == j else 0 for j in range(5)] for i in range(5)]))


def preserves(basis, M):
    B = Matrix(basis).T
    X = B.inv() * M * B
    return all(x.q == 1 for x in X)


def main():
    E = L.endo_h2()
    zero = [[0] * 4 for _ in range(4)]
    eye = [[1 if i == j else 0 for j in range(4)] for i in range(4)]
    phi = next(X for X in E if X not in (zero, eye))
    phi2 = [[sum(phi[i][k] * phi[k][j] for k in range(4)) % 2 for j in range(4)] for i in range(4)]
    F4 = {"0": zero, "1": eye, "phi": phi, "phi2": phi2}
    sheets = {"(1:0)": ("1", "0"), "(0:1)": ("0", "1"), "(1:1)": ("1", "1"),
              "(1:phi) golden": ("1", "phi"), "(1:phi2) golden": ("1", "phi2")}
    line = (0, 1)  # ker(alpha mod 3)
    tests = {"alpha": (0, 1, 1), "1+alpha": (1, 1, 1), "2 alpha": (0, 2, 1),
             "(1+alpha)/2": (1, 1, 2), "alpha/2": (0, 1, 2)}
    out = {"alpha": ALPHA, "K3 line": "ker(alpha mod 3) = (0:1)", "sheets": {}}
    for sname, (a, b) in sheets.items():
        basis = L.lattice_basis(L.k2_generators(F4[a], F4[b]) + L.k3_generators(line))
        res = {name: preserves(basis, op(*args)) for name, args in tests.items()}
        if res["2 alpha"] and not res["alpha"] and not res["1+alpha"] and not res["(1+alpha)/2"]:
            ring = "Z[2 sqrt(-3)], discriminant -48"
        elif res["alpha"] and not res["(1+alpha)/2"]:
            ring = "Z[sqrt(-3)], discriminant -12"
        elif res["(1+alpha)/2"]:
            ring = "Z[(1+sqrt(-3))/2], discriminant -3"
        else:
            ring = "other"
        out["sheets"][sname] = {"preserved": res, "ring": ring}
    print(json.dumps(out, indent=1))


if __name__ == "__main__":
    main()
