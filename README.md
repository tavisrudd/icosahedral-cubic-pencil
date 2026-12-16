# Equivariant Pfaffian Presentations of the Icosahedral Cubic Pencil

[![DOI](https://img.shields.io/badge/DOI-10.5281%2Fzenodo.25031479-blue.svg)](https://doi.org/10.5281/zenodo.25031479) · Originally published 2026-12-10 ([10.5281/zenodo.25031480](https://doi.org/10.5281/zenodo.25031480))

Tavis Rudd · December 2026

[Manuscript (PDF)](https://tavisrudd.github.io/icosahedral-cubic-pencil/icosahedral_cubic_pencil.pdf) · [TeX source](icosahedral_cubic_pencil.tex) · [Verification guide](verification/README.md) · [Visual companion (PDF)](https://tavisrudd.github.io/icosahedral-cubic-pencil/visual_proof/guide.pdf)

**The cubic threefolds invariant under the icosahedral group A₅, acting irreducibly on ℙ⁴, form a pencil, spanned by the Segre cubic and the six-nodal conference cubic and containing the Fermat and Klein cubics. We prove that every member is the Pfaffian of a skew matrix of linear forms equivariant for the binary icosahedral group, as Ballard, Duncan and Zhang expected; this gives a second proof that the smooth members are A₅-unirational. A smooth member has exactly three such presentations, and the number three is arithmetic: the presentations form a torsor under the A₅-fixed part of the intermediate Jacobian, a group of order three with the Galois structure of the kernel of a three-isogeny of elliptic curves parametrized by the modular curve X₀(3). The intermediate Jacobian is isogenous to the fifth power of one of these curves. We locate the Fermat and Klein cubics at two Galois orbits of CM points. For any finite list of nonzero rational parameters t up to sign, we prove that one suitably chosen prime distinguishes all the corresponding members by point count.**

## Visual companion

Why are there three presentations of a smooth cubic? Follow the three roots to an elliptic curve, then fold the point counts at p = 17 to see what distinguishes a Fricke pair. Read the [print guide](https://tavisrudd.github.io/icosahedral-cubic-pencil/visual_proof/guide.pdf).

[![Cover. A cubic in the pencil and its three presentation parameters.](visual_proof/pages/page-1.png)](https://tavisrudd.github.io/icosahedral-cubic-pencil/visual_proof/guide.pdf)

<p>
<a id="proof-thumbnails" name="proof-thumbnails"></a><a name="user-content-proof-thumbnails"></a>
<a href="https://tavisrudd.github.io/icosahedral-cubic-pencil/visual_proof/guide.pdf#page=2"><img src="visual_proof/pages/page-2.png" width="128" alt="Go to proof plate 1"></a>
<a href="https://tavisrudd.github.io/icosahedral-cubic-pencil/visual_proof/guide.pdf#page=3"><img src="visual_proof/pages/page-3.png" width="128" alt="Go to proof plate 2"></a>
<a href="https://tavisrudd.github.io/icosahedral-cubic-pencil/visual_proof/guide.pdf#page=4"><img src="visual_proof/pages/page-4.png" width="128" alt="Go to proof plate 3"></a>
<a href="https://tavisrudd.github.io/icosahedral-cubic-pencil/visual_proof/guide.pdf#page=5"><img src="visual_proof/pages/page-5.png" width="128" alt="Go to proof plate 4"></a>
<a href="https://tavisrudd.github.io/icosahedral-cubic-pencil/visual_proof/guide.pdf#page=6"><img src="visual_proof/pages/page-6.png" width="128" alt="Go to proof plate 5"></a>
<a href="https://tavisrudd.github.io/icosahedral-cubic-pencil/visual_proof/guide.pdf#page=7"><img src="visual_proof/pages/page-7.png" width="128" alt="Go to proof plate 6"></a>
</p>

<details>
<summary><strong>Show or hide all 6 plates</strong></summary>

<a id="proof-plate-1" name="proof-plate-1"></a><a name="user-content-proof-plate-1"></a>[↑ Thumbnails](#user-content-proof-thumbnails)

[![Plate 1. Pairings of six indices make a cubic Pfaffian.](visual_proof/pages/page-2.png)](https://tavisrudd.github.io/icosahedral-cubic-pencil/visual_proof/guide.pdf#page=2)

<a id="proof-plate-2" name="proof-plate-2"></a><a name="user-content-proof-plate-2"></a>[↑ Thumbnails](#user-content-proof-thumbnails)

[![Plate 2. A degree-three Pfaffian map gives three presentations away from branch points.](visual_proof/pages/page-3.png)](https://tavisrudd.github.io/icosahedral-cubic-pencil/visual_proof/guide.pdf#page=3)

<a id="proof-plate-3" name="proof-plate-3"></a><a name="user-content-proof-plate-3"></a>[↑ Thumbnails](#user-content-proof-thumbnails)

[![Plate 3. The presentations form a three-point torsor without a preferred origin.](visual_proof/pages/page-4.png)](https://tavisrudd.github.io/icosahedral-cubic-pencil/visual_proof/guide.pdf#page=4)

<a id="proof-plate-4" name="proof-plate-4"></a><a name="user-content-proof-plate-4"></a>[↑ Thumbnails](#user-content-proof-thumbnails)

[![Plate 4. The presentation map and a three-isogeny share the same translation character.](visual_proof/pages/page-5.png)](https://tavisrudd.github.io/icosahedral-cubic-pencil/visual_proof/guide.pdf#page=5)

<a id="proof-plate-5" name="proof-plate-5"></a><a name="user-content-proof-plate-5"></a>[↑ Thumbnails](#user-content-proof-thumbnails)

[![Plate 5. An even cycle fixes the golden slope and a swap exchanges the two gluings. Four lines with two choices each give degree eight.](visual_proof/pages/page-6.png)](https://tavisrudd.github.io/icosahedral-cubic-pencil/visual_proof/guide.pdf#page=6)

<a id="proof-plate-6" name="proof-plate-6"></a><a name="user-content-proof-plate-6"></a>[↑ Thumbnails](#user-content-proof-thumbnails)

[![Plate 6. At p = 17 the counts 4965 and 5475 fold onto the same distance from 5220, while 5730 stays separate.](visual_proof/pages/page-7.png)](https://tavisrudd.github.io/icosahedral-cubic-pencil/visual_proof/guide.pdf#page=7)

</details>

## Method

The equivariant skew matrices are written down once in the binary model of the icosahedral group, as transvectants with Klein's invariant form of degree twelve, and their Pfaffian is translated to the six-point coordinates. The torsor theorem combines the count of presentations with Beauville's correspondence between Pfaffian presentations and instanton bundles and with the Iliev–Markushevich–Druel description of the instanton moduli space in the Abel–Jacobi torsor. Equivariant presentations give fixed points. There is no invariant line or unordered pair of lines, so every fixed point represents an invariant instanton bundle, which lifts to the binary cover. The presentations thus form a torsor under the fixed subgroup. Its Galois character is read off from the discriminant of the fibre cubic, and it equals the character of the kernel of the dual isogeny.

The golden gluing distinguishes the two signs of t when the action of A₅ is fixed. Over ℚ the point count recovers z = 9/t² within any prescribed finite list. At the same prime, taking the absolute deviation from the count of projective three-space identifies precisely the Fricke pairs z and 729/z in the list. The verification guide gives a lookup example at p = 17.

## Earlier work

Ballard, Duncan and Zhang stated the Pfaffian property of the smooth members as expected. Tschinkel and Zhang proved it for the Klein, Segre and six-nodal cubics under larger groups; restricted to the binary icosahedral group, their decomposition for the Schur cover of S₅ already gives the two-dimensional space of equivariant matrices, with the Segre and six-nodal presentations as a basis. New here are the Pfaffian map and its branch locus, the presentations of every other member, the classification for smooth members, and the torsor theorem. Hartlieb proved that the intermediate Jacobians are isogenous to fifth powers of elliptic curves and lie on a special curve. The complex multiplication of the Fermat and Klein Jacobians is in Roulleau and in van Geemen and Yamauchi.

## Verification

| Claim                                                                    | Status                                                            | How to check |
|--------------------------------------------------------------------------|-------------------------------------------------------------------|--------------|
| Coordinates of the pencil, discriminant and Fricke identities            | exact replay (SymPy)                                              | `make check` |
| Equivariant Pfaffian identity, the map, branch values, fibres            | exact replay over ℚ(ζ₅); independent check modulo seven primes    | `make check` |
| Hauptmodul identities and the class-number-one table                     | exact replay; q-expansions to q⁴¹                                  | `make check` |
| Fermat and Klein locations; Klein's member at 11                         | exact replay over ℚ(√−3) and ℚ(ζ₁₁); point-count cross-check      | `make check` |
| Torsor class equals ±κ(P₂) over ℚ(h); P₁ excluded                        | exact factorization over ℚ(ρ); specializations (PARI/GP)          | `make check` |
| Marked periods and reconstruction from one point count | proved in the manuscript, with a finite lookup example in the verification guide | reading and replay |
| Torsor theorem, classification of presentations, equivariant Siegel locus | proved in the manuscript, with cited results on instanton bundles | reading      |

From the paper directory, `make check` verifies the hashes, replays the evidence programs and builds the manuscript. TeX comes from the paper's Nix flake; the evidence programs use `uv` with pinned SymPy 1.14.0 and NumPy 2.5.4, and PARI/GP 2.17.3 from nixpkgs.

## Clebsch: Rigidity from Sparse Shadows

This is Paper VI of the six-paper series *Clebsch: Rigidity from Sparse Shadows*. The order is expository: each paper is logically independent of the others.

- **I.** [*Reconstructing the Clebsch Code from Its Deep-Hole Syndrome Locus*](https://github.com/tavisrudd/clebsch-rigidity)
- **II.** [*Quadratic Trade Rigidity and Cubic Orientation in Conic Matching Quotients*](https://github.com/tavisrudd/clebsch-factorization)
- **III.** [*The Clebsch Cubic: Hitchin's Icosahedral Double Cover and Conference-Matrix Rigidity*](https://github.com/tavisrudd/clebsch-passages)
- **IV.** [*Reconstructing PG(2,13), Its Conic, and Polarity from the Minimum Words of a Binary Conic Code*](https://github.com/tavisrudd/q13-passant-code)
- **V.** [*Chordal and Conference Cubics: Golden Frame Determinants of the Icosahedral Pencil*](https://github.com/tavisrudd/chordal-conference-reconstruction)
- **VI.** *Equivariant Pfaffian Presentations of the Icosahedral Cubic Pencil* (this paper)

## AI assistance

This project was developed with extensive assistance from OpenAI Codex and
Anthropic Claude. Under the author's direction, the systems assisted with proof
exploration, literature research, exact computation, verification, and
manuscript drafting and revision. The author checked the resulting arguments,
computations, code, and cited sources, reviewed and edited all AI-assisted
material, and assumes responsibility for all content.

## License

CC BY 4.0. See LICENSE.
