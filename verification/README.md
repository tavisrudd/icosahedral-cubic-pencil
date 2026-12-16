# Verification guide

Each directory carries `SHA256SUMS`; `make hashes` checks them all and `make evidence` replays every
program and compares its output with the stored certificate byte for byte.

| Directory            | Program            | Certifies                                                                                                   | Replay (from the directory)                                                           |
|----------------------|--------------------|-------------------------------------------------------------------------------------------------------------|----------------------------------------------------------------------------------------|
| `dictionary`         | `dictionary.py`    | invariance of s and c; the invariant cubics form a pencil; (h−1)Σx³ + 6g₃ = hs + 3c; discriminant and Fricke identities | `uv run --no-project --with sympy==1.14.0 python -I dictionary.py --check`  |
| `theorem-a`          | `theorem_a.py`     | the equivariant Pfaffian theorem, items (1)–(4), exactly over ℚ(ζ₅): tensors, Pfaffian identity, map, resultant, Wronskian, fibres, j = 71³/2160 | `uv run --no-project --with sympy==1.14.0 python -I theorem_a.py --check`   |
| `theorem-a`          | `check_modp.py`    | independent check modulo 11, 31, 41, 61, 71, 101, 131 by a different method                                 | `uv run --no-project python -I check_modp.py`                                          |
| `modular`             | `modular.py`       | Hauptmodul and Fricke identities, q-expansions, the class-number-one table                                 | `uv run --no-project --with sympy==1.14.0 python -I modular.py`                        |
| `modular`             | `fermat.py`        | the Fermat cubic is the member h = −√−3                                                                     | `uv run --no-project --with sympy==1.14.0 python -I fermat.py`                         |
| `modular`             | `pointcount.py`    | #X_h(𝔽_p) = 1 + p + p² + p³ − 5p·a_p(R_z) for 7 ≤ p ≤ 23 (evidence)                                         | `uv run --no-project --with numpy==2.5.4 python -I pointcount.py`                      |
| `modular`             | `lattice.py`, `cm27.py` | fixed subgroups and the z = 27 endomorphism order in the six-axis lattice model                       | `uv run --no-project --with sympy==1.14.0 python -I lattice.py` (likewise `cm27.py`)  |
| `klein`               | `klein.py`         | Klein's cubic is the member z = 5 + 8√−11, exactly over ℚ(ζ₁₁)                                              | `uv run --no-project --with sympy==1.14.0 python -I klein.py`                          |
| `klein`               | `klein_count.py`   | point-count cross-check over 𝔽₂₃ and 𝔽₃₁                                                                    | `uv run --no-project --with numpy==2.5.4 python -I klein_count.py`                     |
| `universal-section`  | `generic.gp`       | the torsor class is ±κ(P₂): the κ(P₂) cubic is irreducible over ℚ(h) and has a root in ℚ(ρ)                 | `gp -q -f generic.gp < /dev/null` (PARI/GP 2.17.3)                                     |
| `universal-section`  | `sections.gp`      | closed forms of P₁, P₂ and that they lie on R_z                                                             | `gp -q -f sections.gp < /dev/null`                                                     |
| `universal-section`  | `specialize.gp`    | at h = 3, 7 the presentation field is that of φ̂⁻¹(P₂) and not that of φ̂⁻¹(P₁)                              | `gp -q -f specialize.gp < /dev/null 2>/dev/null`                                       |
| `prime11`            | `prime11.py`       | Klein's member reduces at the prime above 11 to a chordal member; 2s + 7c is one such reduction             | `python3 -I prime11.py --check`                                                        |

Programs without `--check` print their certificate; compare with the stored `.json` or `.out` file.
Trust boundary: SymPy and PARI/GP polynomial arithmetic and factorization are trusted executions.

## Recover a member from a finite list

Work in `verification/modular`. Specify the candidate values of h = 3/t
or replace `--h 1 3 27` by `--height H` for all positive reduced fractions
with numerator and denominator at most H. Opposite signs represent the
same z = h². First run without `--count` to select a prime. Then supply
the projective count at that prime with the same candidate list.

```sh
uv run --no-project --with sympy==1.14.0 python -I reconstruct.py --h 1 3 27 --limit 17
uv run --no-project --with sympy==1.14.0 python -I reconstruct.py --h 1 3 27 --limit 17 --count 4965 | cmp - reconstruct.json
```

At p = 17 the counts for z = 1, 9, 729 are 5475, 5730, 4965.
The signed traces are −3, −6, 3. The absolute traces identify the
Fricke pair 1 and 729. The direct cubic counts in `pointcount.json`
provide an independent check at residues h = 1, 3, 10.

The program scans primes from 7 through the inclusive limit with
p ≡ 2 mod 3. It skips poles and excluded elliptic parameters, sums
the quadratic character of the cubic on the right of the elliptic
equation, and requires distinct traces and distinct absolute traces
across different Fricke orbits. It checks smoothness of the cubic
threefolds by reducing the five partial derivatives times every
degree-four monomial over the prime field. Rank 210 means the entire
degree-six piece of the polynomial ring belongs to the Jacobian ideal,
so there is no projective singularity. Conversely, for smooth reduction
the five quadrics form a regular sequence with quotient Hilbert series
(1 + x)⁵, so degree six suffices. The trace formula then applies by
smooth proper base change. Output is a lookup table for the given
list only. Failure through the limit makes no assertion about larger
primes. The finite example illustrates the theorem, whose proof uses
no search.
