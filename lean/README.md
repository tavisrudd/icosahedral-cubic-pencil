# Lean companion to *Equivariant Pfaffian Presentations of the Icosahedral Cubic Pencil*

This Mathlib-only Lean 4 package formalizes the finite and algebraic core of
the manuscript `icosahedral_cubic_pencil.tex` in the parent directory.  Its
reviewer-facing entry point is

```text
TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil.PaperInterface
```

which imports twelve reviewer modules:

```text
TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil.PaperInterface.PencilCoordinates
TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil.PaperInterface.InvariantCubicPencil
TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil.PaperInterface.EquivariantPresentationSpace
TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil.PaperInterface.ChordalPresentation
TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil.PaperInterface.SpecialMembers
TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil.PaperInterface.GoldenSelection
TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil.PaperInterface.BinaryIcosahedralGroup
TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil.PaperInterface.BinaryIcosahedralRepresentations
TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil.PaperInterface.PfaffianPresentations
TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil.PaperInterface.KleinMembersAtEleven
TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil.PaperInterface.KleinMembersExactness
TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil.PaperInterface.PresentationTorsorGroupTheory
```

and its axiom audit is

```text
TavisRuddFiniteGeom.Papers.IcosahedralCubicPencil.Verification.AxiomAudit
```

## Trust boundary

Lean's kernel checks every reviewer terminal. The package declares no
axioms and uses no admissions or native or compiled evaluation.
The terminal `kleinMember_exactness` assumes `AdlerBound K`, defined in
`Hypotheses/Adler.lean`. It requires the projective linear automorphisms
of Klein's cubic modulo scalars to form a finite set of size at most 660.
The comparison with Adler (1978) remains open.

Finite statements (the Paley matrix, the fractional linear
action of the matrices over `F₅` on the six points, the two orbits of
triples, the orbit form `g₃`, arithmetic in `F₁₁` and `ℤ[√-11]`, and matrix
identities over `ℤ[ζ₅]`) are checked by exhaustive `decide` computations,
carried out by kernel reduction over the stated finite domain.  Identities in
`ℤ[ζ₅]` are computed in `CyclotomicFiveInt`, the ring `ℤ[ζ]/(ζ⁴ + ζ³ + ζ² + ζ + 1)`
in the power basis, and transported by the ring homomorphism sending its `ζ` to
a root of the same polynomial in the target ring.

The certificate modules are generated from the manuscript's certificate
`../verification/theorem-a/theorem_a.json` and from the action of `PSL₂(F₅)`
on `P¹(F₅)`, by `verification/generate_presentation_certificates.py`
(`PresentationTensors`, `EquivariantPresentationCertificate`,
`PfaffianIdentityCertificate`) and
`verification/generate_invariant_cubic_certificate.py`
(`InvariantCubicCertificate`), `verification/generate_fermat_certificate.py`
(`FermatMemberCertificate`), `verification/generate_golden_certificate.py` from
the six-axis lattice model of `../verification/modular/lattice.py`
(`GoldenGluingData`, `GoldenGluingCertificate0` to `GoldenGluingCertificate4`), and
`verification/generate_klein_certificate.py` (`CyclotomicElevenInt`, `KleinMemberData`,
`KleinMemberCertificate`),
`verification/generate_weil_eleven_certificate.py` (the Weil matrices,
group and generator checks, scalar witnesses and pair classification), `verification/generate_binary_icosahedral_certificate.py`
(`BinaryIcosahedralCertificate`), and
`verification/generate_binary_icosahedral_characters.py` (`BinaryIcosahedralCharacterData`,
`BinaryIcosahedralClassCertificate`, `BinaryIcosahedralRepresentationCertificate`), and
`verification/generate_six_point_certificate.py` (`SixPointCertificate`), and
`verification/generate_block_presentation_certificates.py` (`BlockGeneratorData` and the eight
`BlockCertificate*` modules).  They contain data tables, cofactors and
certificate matrices; Lean re-checks every generated identity, by kernel
reduction or by `ring`, so the generators are not trusted.  Each generator has
a `--check` mode that regenerates the modules in memory and compares them with
the tracked files.  The source-only checker rejects the usual
escape hatches (`sorry`, `admit`, `axiom`, `unsafe`, `native_decide`,
`implemented_by`, `extern`, `opaque`, kernel-skipping options), and the
axiom audit records the exact kernel-reported axioms of every terminal; each
is a subset of `propext`, `Classical.choice` and `Quot.sound`.

The toolchain is Lean `v4.36.0` (`lean-toolchain`) with Mathlib at its
release tag `v4.36.0`, commit `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`
(`lakefile.toml`, `lake-manifest.json`).

## What is formalized

Coordinates are those of the manuscript: the six points `Ω = P¹(F₅)` carry
labels `0, …, 5` for `∞, 0, 1, 2, 3, 4`; `s = ∑ x_ω³` is `powerSumCubic`, the
Paley triangle form `c` is `paleyTriangleCubic`, the orbit form `g₃` is
`orbitCubic`; the Pfaffian map is `[ρ : σ] ↦ [N : D]` with
`N = 3ρ(ρ² + 3σ²)` (`pfaffianMapNumerator`) and `D = σ(5σ² - 9ρ²)`
(`pfaffianMapDenominator`), and the fibre cubic
`3ρ³ + 9tρ² + 9ρ - 5t` is `fibreCubic t`.  Forms are stated over an arbitrary
commutative ring; statements about the Pfaffian map are over a field in which
`2`, `3` and `5` are non-zero, that is, of characteristic `0` or `p ≥ 7`.

* Pencil coordinates.  The triangle sign is constant on the two
  `PSL₂(F₅)`-orbits of triples; `c` is invariant under `SL₂(F₅)` acting by
  fractional linear maps and changes sign under a matrix of non-square
  determinant; `s` is invariant under all permutations; and
  `(h - 1) s + 6 g₃ = h s + 3 c` on the sum-zero hyperplane.
* The invariant cubic forms on `H`.  Over a field with `2, 3, 5 ≠ 0`, a
  homogeneous cubic form on the sum-zero hyperplane is invariant under
  `SL₂(F₅)` exactly when it is `α s + β c`, and `s`, `c` are linearly
  independent: the invariant cubic forms are a pencil.
* The binary icosahedral group.  The subgroup of `SL₂` generated by the two
  matrices of the binary model has order `120`, is isomorphic to `SL₂(F₅)`, and its
  quotient by `{±1}` acts on `P¹(F₅)` as `PSL₂(F₅)`.
* Its irreducible representations.  Over a field with `2, 3, 5 ≠ 0` containing `ζ`,
  the nine representations `Sym⁰U, …, Sym⁵U, U', Sym²U', U ⊗ U'` (`U'` the Galois
  twist `ζ ↦ ζ²`) are irreducible, with orthonormal characters, and the group has nine
  conjugacy classes; over an algebraically closed field every irreducible
  representation is one of them.  The multiplicities `m_r` of a representation satisfy
  `dim V = ∑ m_r dim_r` in the field, vanish off the central character, and in
  characteristic `0` a six-dimensional representation with a central character has
  constituents `2m_U + 4m_{Sym³U} + 6m_{Sym⁵U} + 2m_{U'} = 6` (central character `-1`) or
  `m_1 + 3m_{Sym²U} + 5m_{Sym⁴U} + 3m_{Sym²U'} + 4m_{U⊗U'} = 6` (central character `1`).
* Theorem `thm:pfaffian`, item (1).  Over a field with `2, 3, 5 ≠ 0`
  containing a primitive fifth root of unity `ζ`, the binary icosahedral group
  is the subgroup of `SL₂` generated by the two matrices of the manuscript's
  binary model; `Hom_{2A₅}(Sym⁴U, ∧²(Sym⁵U)^∨)` has dimension two with the
  integral basis `N₀ = (5Q₁ + Q₂)/7`, `N_∞ = (3Q₁ - 5Q₂)/7`; and
  `15 Pf(aN₀ + bN_∞) = -8[5a(a² - 9b²) s + 3√5 b(3a² + 5b²) c]` at the
  six-point coordinates, over every commutative ring containing `ζ`.  The
  Pfaffian of the binary model, the six-point identities
  `7s = 30(K - 10 Cat)` and `7c = -10√5(K + 18 Cat)`, the non-vanishing of
  `Pf(aN₀ + bN_∞)`, and the characteristic-`p` instance (`p ≥ 7`, algebraically
  closed) are separate terminals.
* The six-point model of `H`: over a field with `2, 3, 5 ≠ 0` containing `ζ`, the six-point
  forms are a linear isomorphism from binary quartics `Sym⁴U` onto the sum-zero hyperplane
  `H ⊂ K⁶`, any five of them determine the quartic, and they carry substitution by the
  binary icosahedral group to the fractional linear action of `SL₂(F₅)` on the labels of
  `P¹(F₅)` (through the isomorphism with `SL₂(F₅)` and conjugation by `[[1, 3], [1, 4]]`).
  So `Sym⁴U ≅ H` equivariantly, the group acting on `H` through `PSL₂(F₅)`.
* The chordal presentation: `5N₀ + N_∞ = 4Q₁`, `3 Pf(Q₁) = -2(5s + 3√5 c)`, and
  `Q₁` is fixed by the two generators of the binary icosahedral group; the symmetry
  `(ρ, t) ↦ (-ρ, -t)`; and the Fricke involution `t ↦ 1/(3t)` does not preserve
  the branch values.
* Presentations and special members.  The points `(a : b)` presenting `X_t` are
  exactly those with `a ≠ 0` and `√5 b / a` a root of the fibre cubic; the member
  `t = 2ω + 1` (`t² = -3`) is carried to the Fermat cubic by five explicit linear
  forms over `ℤ[ω]`; the member `t = (4 - g)/9`, `g` the quadratic Gauss sum of
  `F₁₁`, is carried to Klein's cubic by an explicit invertible matrix over
  `ℤ[ζ₁₁]`, checked through the coefficient tensors of both cubics in a computable
  model of `ℤ[ζ₁₁]`; and the `A₅` subgroup of `C₃ × S₅` is `{1} × A₅`, acting as
  `1 ⊕ 4`, while `H` has no fixed vector.
* Under `AdlerBound K`, a finite member is projectively equivalent to
  Klein's cubic exactly when `(9t - 4)² = -11` or `(9t + 4)² = -11`.
  The field must contain a root of the eleventh cyclotomic polynomial
  and have `2, 3, 11, 23 ≠ 0`. The Matsumura–Monsky step from abstract
  isomorphism and a separate conclusion about `z` remain outside Lean.
* The lattice part of the golden selection.  For each of the twenty gluing
  kernels of the six-axis model, the overlattice is unimodular, stable under the
  two generators, and its fixed group is cyclic of order `3` for the two golden
  points and `6` for the three rational ones (`GluingLattice` reads these off
  kernel-checked Smith-form certificates).
* Theorem `thm:pfaffian`, items (2) and (3).  Integral Bézout identities
  `(32ρ² - 15σ²) N + 27ρσ D = 96 ρ⁵` and `27ρσ N + (9ρ² + 32σ²) D = 160 σ⁵`
  show that the map is given by coprime cubics, hence has degree three; it is
  onto over an algebraically closed field; the coefficient pair of the
  Pfaffian formula never vanishes; the fibre over a finite `t` is the root set
  of the fibre cubic, whose discriminant is
  `972 (3t² + 1)(5t² - 9) = -3 (z - 5)(z + 27)(54/z)²`; the branch values are
  exactly `5t² = 9` and `3t² = -1`, each with one double root; and the fibres
  have two points over these four values and three over every other point,
  including `t = ∞`.
* The table of presentations: the explicit roots of the Segre, chordal and
  Klein fibres, the square discriminant of the Fermat fibres, and the oddness
  of the map.
* Proposition `prop:klein-11`: the reduction of the Klein members at the prime
  `(√-11)`, the square `(z - 5)²` of the minimal polynomial modulo `11`, and
  `2 s + 7 c = 10 (9 s + 4 c)` over `F₁₁`.
* The remark after `def:presentation`: a skew form fixed by a non-scalar
  central sign has a block-diagonal Pfaffian, zero or a product.
* Theorem `thm:pfaffian`, item (5), for `V'` a direct sum of the nine model
  irreducible representations.  Kernel-checked certificates show that a block of
  an equivariant `N` between two summands vanishes unless the pair of types is
  one of eight; counting rows against partner columns then gives `det N(x) = 0`
  for every `V'` other than `Sym⁵U` and five lists, and for each of those five a
  quartic coordinate vector is a singular point of `Pf N`, since `N` there is
  supported on three basis vectors.  So `V' = Sym⁵U` or the Pfaffian cubic has
  a singular point.
* The group theory of the presentation torsor: a non-empty fixed set of an
  affine action is a torsor under the invariants of the linear part, and
  `(V/L)^G ≅ H¹(G, L)` when `V^G = 0` and `G` is finite.

Not formalized: item (4) of `thm:pfaffian`; for item (5), the reduction of an
arbitrary six-dimensional `V'` to a direct sum of the model representations and the
count of presentations of a smooth member; the isomorphisms
`Sym³U ≅ Sym³U'`, `Sym⁵U ≅ Sym⁵U'`, `Sym⁴U ≅ Sym⁴U'` and the identification of the
`A₅`-representations with the listed ones; the multiplicity identity in `ℕ` in
characteristic `p ≥ 7`; the transvectant formulas for `Q₁`, `Q₂`, `K` and the six-point
forms (they enter as tables); the irreducibility statements in
the table of presentations, and the geometric arguments about cubic
threefolds, intermediate Jacobians, modular curves or
complex multiplication.  The claim map records the exact extent of each row.

## Claim map

`verification/claims.json` has one row for every theorem, proposition, lemma,
corollary and definition of the manuscript, keyed by its label, with coverage
`absent`, `fragment`, `conditional_deduction` or `complete`, the registered
terminals, and a description of the formal objects, hypotheses, conclusion
and cautions.  The theorems of the introduction restate later results: their
rows list those results under `restates`, register no terminals, and take their
coverage from the rows listed.  Prose assertions outside
theorem-like environments are recorded as prose claims, each anchored to a
verbatim passage of the manuscript.  Every reviewer terminal is registered
exactly once, by one row or, with a reason, as machinery.  Each row also pins,
by digest, the manuscript statement or
anchor and the statements of its terminals; `verification/refresh_claim_digests.py`
records new digests after a row has been re-examined.

Checked coverage snapshot: 25 environment claims and 13 prose claims; 17 absent;
16 fragmentary; 1 conditional; 4 complete; 49 reviewer terminals, of which 2 are
machinery serving no current manuscript claim.

## Building and checking

From this directory, build the library and the axiom audit with:

```text
lake build IcosahedralCubicPencil IcosahedralCubicPencilVerification
```

`flake.nix` provides a development shell with `elan` and the libraries Lean
needs.  The source-only correspondence check is

```text
nix shell nixpkgs#python3 --command python3 \
  verification/check_formal_artifact.py --source-only
```

It requires one claim-map row for every theorem-like manuscript environment,
agreement of each `restates` list and its coverage with the manuscript and the
rows listed, a unique verbatim match for every prose anchor, current statement
and terminal digests, an exact partition of the reviewer terminals among the
rows and the machinery list, and an exact expected-axiom row for every terminal
drawn from `propext`, `Classical.choice` and `Quot.sound`.  After building the
axiom audit, pass its captured standard output to the same checker:

```text
nix shell nixpkgs#python3 --command python3 \
  verification/check_formal_artifact.py --axiom-log AXIOM_AUDIT_STDOUT
```

The second mode parses the kernel-reported dependencies and rejects any
difference from `verification/expected_axioms.txt`.  A source-only pass does
not claim that Lean was built or that the observed axiom output was checked.
