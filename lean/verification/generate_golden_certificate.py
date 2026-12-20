#!/usr/bin/env python3
"""Generate the certificate modules for the lattice part of the golden-selection proposition.

Input: the six-axis lattice model of `../../verification/modular/lattice.py` (the
manuscript's computation): the lattice `T (x) Lambda'` of rank ten with the skew form
`Omega = omega_T (x) (6I - J)`, the actions of the generators `z -> z + 1` and
`z -> -1/z` of `PSL_2(F_5)`, and, for each two-primary gluing kernel (a point of
`P^1(F_4)`: three rational, two golden) and each three-primary kernel (a line in
`E[3]`), eight gluing vectors.

Output, under `TavisRuddFiniteGeom/Papers/IcosahedralCubicPencil/`:

* `GoldenGluingData.lean`: the form, the two generator matrices, and for each of the
  twenty kernels a `GluingData` certificate (basis of the overlattice from a Hermite
  form, membership certificates, Gram matrix and inverse, generator actions in the
  basis, and a Smith normal form with transforms and inverses).
* `GoldenGluingCertificate{0..4}.lean`: one module per two-primary kernel, checking the
  four certificates by kernel reduction.

Lean re-checks every certificate; nothing generated here is trusted.

Usage (from the package root):

    uv run --no-project --with sympy==1.14.0 python -I \\
        verification/generate_golden_certificate.py --write | --check
"""

from __future__ import annotations

import importlib.util
import sys
from pathlib import Path

from sympy import Matrix

ROOT = Path(__file__).resolve().parents[1]
OUT = ROOT / "TavisRuddFiniteGeom" / "Papers" / "IcosahedralCubicPencil"
LATTICE = ROOT.parent / "verification" / "modular" / "lattice.py"
NAMESPACE = "TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil"

spec = importlib.util.spec_from_file_location("six_axis_lattice", LATTICE)
L = importlib.util.module_from_spec(spec)
spec.loader.exec_module(L)


def snf_with_transforms(A):
    """U A V = D with D diagonal, U, V unimodular (row and column operations tracked)."""
    m, n = len(A), len(A[0])
    A = [r[:] for r in A]
    U = [[int(i == j) for j in range(m)] for i in range(m)]
    V = [[int(i == j) for j in range(n)] for i in range(n)]

    def rowop(i, j, q):
        A[i] = [a - q * b for a, b in zip(A[i], A[j])]
        U[i] = [a - q * b for a, b in zip(U[i], U[j])]

    def colop(i, j, q):
        for r in A:
            r[i] -= q * r[j]
        for r in V:
            r[i] -= q * r[j]

    def rswap(i, j):
        A[i], A[j] = A[j], A[i]
        U[i], U[j] = U[j], U[i]

    def cswap(i, j):
        for r in A:
            r[i], r[j] = r[j], r[i]
        for r in V:
            r[i], r[j] = r[j], r[i]

    for t in range(min(m, n)):
        while True:
            nz = [(abs(A[i][j]), i, j) for i in range(t, m) for j in range(t, n) if A[i][j]]
            if not nz:
                return U, A, V
            _, i, j = min(nz)
            rswap(t, i)
            cswap(t, j)
            done = True
            for i in range(t + 1, m):
                rowop(i, t, A[i][t] // A[t][t])
                if A[i][t]:
                    done = False
            for j in range(t + 1, n):
                colop(j, t, A[t][j] // A[t][t])
                if A[t][j]:
                    done = False
            if done:
                bad = [i for i in range(t + 1, m) for j in range(t + 1, n) if A[i][j] % A[t][t]]
                if bad:
                    rowop(t, bad[0], -1)
                    continue
                if A[t][t] < 0:
                    A[t] = [-x for x in A[t]]
                    U[t] = [-x for x in U[t]]
                break
    return U, A, V


def ints(M):
    assert all(x.q == 1 for x in M)
    return [[int(M[i, j]) for j in range(M.cols)] for i in range(M.rows)]


E = L.endo_h2()
ZERO = [[0] * 4 for _ in range(4)]
EYE = [[int(i == j) for j in range(4)] for i in range(4)]


def mul4(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(4)) % 2 for j in range(4)] for i in range(4)]


PHI = next(X for X in E if X not in (ZERO, EYE))
F4 = {"0": ZERO, "1": EYE, "phi": PHI, "phi2": mul4(PHI, PHI)}
SHEETS = [("(1:0)", "1", "0"), ("(0:1)", "0", "1"), ("(1:1)", "1", "1"),
          ("(1:phi)", "1", "phi"), ("(1:phi^2)", "1", "phi2")]
LINES = [("(1:0)", (1, 0)), ("(0:1)", (0, 1)), ("(1:1)", (1, 1)), ("(1:2)", (1, 2))]
GA = Matrix(L.act10(L.GA))
GB = Matrix(L.act10(L.GB))
OMEGA = Matrix(L.OMEGA)


def certificate(al, be, line):
    gens = L.k2_generators(F4[al], F4[be]) + L.k3_generators(line)
    assert len(gens) == 8
    basis = L.lattice_basis(gens)
    B = Matrix([[int(6 * basis[j][i]) for j in range(10)] for i in range(10)])
    G6 = Matrix([[int(6 * gens[j][i]) for j in range(8)] for i in range(10)])
    P = 6 * B.inv()
    N = B.inv() * G6
    Xa = B.inv() * GA * B
    Xb = B.inv() * GB * B
    G = B.T * OMEGA * B / 36
    A = Matrix.vstack(Xa - Matrix.eye(10), Xb - Matrix.eye(10))
    U, D, V = snf_with_transforms(ints(A))
    d = D[9][9]
    assert all(D[i][i] == 1 for i in range(9))
    Mp = Matrix.hstack(6 * Matrix.eye(10), G6)
    U2, D2, V2 = snf_with_transforms(ints(Mp))
    UB = Matrix(U2) * B
    Y = Matrix.zeros(18, 10)
    for i in range(10):
        for j in range(10):
            assert UB[i, j] % D2[i][i] == 0
            Y[i, j] = UB[i, j] // D2[i][i]
    X = Matrix(V2) * Y
    Q1, Q2 = X[:10, :], X[10:, :]
    assert 6 * Q1 + G6 * Q2 == B
    return dict(B=ints(B), P=ints(P), G6=ints(G6), N=ints(N), Q1=ints(Q1), Q2=ints(Q2),
                G=ints(G), Gi=ints(G.inv()), Xa=ints(Xa), Xb=ints(Xb), U=U,
                Ui=ints(Matrix(U).inv()), V=V, Vi=ints(Matrix(V).inv()), d=d)


def lit(M, indent):
    rows = [", ".join(str(x) for x in r) for r in M]
    return "!![" + (";\n" + " " * (indent + 3)).join(rows) + "]"


def blocks(M, indent):
    a = [r[:10] for r in M[:10]]
    b = [r[10:] for r in M[:10]]
    c = [r[:10] for r in M[10:]]
    d = [r[10:] for r in M[10:]]
    sp = " " * indent
    return ("Matrix.fromBlocks\n" + sp + "  " + lit(a, indent + 2) + "\n" + sp + "  " +
            lit(b, indent + 2) + "\n" + sp + "  " + lit(c, indent + 2) + "\n" + sp + "  " +
            lit(d, indent + 2))


CASES = [[certificate(al, be, line) for _, line in LINES] for _, al, be in SHEETS]
ORDERS = [6, 6, 6, 3, 3]
for s in range(5):
    for l in range(4):
        assert CASES[s][l]["d"] == ORDERS[s]


def data_module():
    out = f'''import TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil.GluingLattice
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Matrix.Block

/-!
# Data for the lattice part of the golden-selection proposition

This module is generated by `verification/generate_golden_certificate.py` from the
six-axis lattice model of `verification/modular/lattice.py`; it contains definitions
only.

Coordinates on `T ⊗ Λ' ⊗ ℚ = ℚ¹⁰` are indexed by `5a + i` for `a ∈ {{0, 1}}` (a basis
of `T = H₁(E, ℤ)`) and `i ∈ {{0, …, 4}}`, where `Λ' = ℤ^Ω / ℤ𝟏` has the coordinates
`x_i - x_∞` for the five finite points `i` of `P¹(F₅)`.

* `sixAxisForm` is `Ω = ω_T ⊗ (6I - J)`, `ω_T = [[0, 1], [-1, 0]]`.
* `sixAxisGeneratorA`, `sixAxisGeneratorB` are the actions of `z ↦ z + 1` and
  `z ↦ -1/z` on `ℚ¹⁰`.
* `goldenGluingData s l` is the certificate for the two-primary kernel `s` (the
  points `(1:0)`, `(0:1)`, `(1:1)`, `(1:φ)`, `(1:φ²)` of `P¹(F₄)`; the last two are the
  golden points) and the three-primary kernel `l` (the lines `(1:0)`, `(0:1)`,
  `(1:1)`, `(1:2)` of `E[3]`).
-/

namespace {NAMESPACE}

/-- The skew form `Ω = ω_T ⊗ (6I - J)` on `ℚ¹⁰`. -/
def sixAxisForm : Matrix (Fin 10) (Fin 10) ℤ :=
  {lit(L.OMEGA, 2)}

/-- The action of `z ↦ z + 1` on `ℚ¹⁰`. -/
def sixAxisGeneratorA : Matrix (Fin 10) (Fin 10) ℤ :=
  {lit(L.act10(L.GA), 2)}

/-- The action of `z ↦ -1/z` on `ℚ¹⁰`. -/
def sixAxisGeneratorB : Matrix (Fin 10) (Fin 10) ℤ :=
  {lit(L.act10(L.GB), 2)}

'''
    for s in range(5):
        for l in range(4):
            c = CASES[s][l]
            out += f'''/-- The certificate for the two-primary kernel {SHEETS[s][0]} and the three-primary
kernel {LINES[l][0]}. -/
def goldenGluingData_{s}_{l} : GluingData where
  B := {lit(c["B"], 7)}
  P := {lit(c["P"], 7)}
  G₆ := {lit(c["G6"], 8)}
  N := {lit(c["N"], 7)}
  Q₁ := {lit(c["Q1"], 8)}
  Q₂ := {lit(c["Q2"], 8)}
  G := {lit(c["G"], 7)}
  G' := {lit(c["Gi"], 8)}
  Xa := {lit(c["Xa"], 8)}
  Xb := {lit(c["Xb"], 8)}
  U := {blocks(c["U"], 4)}
  U' := {blocks(c["Ui"], 4)}
  V := {lit(c["V"], 7)}
  V' := {lit(c["Vi"], 8)}
  d := {c["d"]}

'''
    arms = "".join(f"  | {s}, {l} => goldenGluingData_{s}_{l}\n" for s in range(5) for l in range(4))
    out += f'''/-- The twenty certificates, indexed by the two-primary kernel and the three-primary
kernel. -/
def goldenGluingData : Fin 5 → Fin 4 → GluingData
{arms}
end {NAMESPACE}
'''
    return out


def cert_module(s):
    out = f'''import TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil.GoldenGluingData

/-!
# Kernel checks for the two-primary kernel {SHEETS[s][0]}

This module is generated by `verification/generate_golden_certificate.py`.  Each
theorem checks, by kernel reduction, all integer identities of one
`GluingData` certificate (`GluingData.Valid`) against the six-axis form and the two
generator actions.
-/

namespace {NAMESPACE}

'''
    for l in range(4):
        out += f'''/-- Kernel check of the certificate for the kernels {SHEETS[s][0]} and {LINES[l][0]}. -/
theorem goldenGluingData_{s}_{l}_valid :
    goldenGluingData_{s}_{l}.Valid sixAxisForm sixAxisGeneratorA sixAxisGeneratorB := by
  decide +kernel

'''
    out += f"end {NAMESPACE}\n"
    return out


MODULES = {"GoldenGluingData.lean": data_module}
for s in range(5):
    MODULES[f"GoldenGluingCertificate{s}.lean"] = (lambda s=s: cert_module(s))


def main() -> None:
    if len(sys.argv) != 2 or sys.argv[1] not in ("--write", "--check"):
        sys.exit("usage: generate_golden_certificate.py --write | --check")
    bad = []
    for name, make in MODULES.items():
        text = make()
        path = OUT / name
        if sys.argv[1] == "--write":
            path.write_text(text, encoding="utf-8")
        elif not path.is_file() or path.read_text(encoding="utf-8") != text:
            bad.append(name)
    if bad:
        sys.exit("MISMATCH: " + ", ".join(bad))
    print("OK")


if __name__ == "__main__":
    main()
