# Wills' (1981) conjecture holds if and only if the dimension is at most 4

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v4` (2026-12-26)  
**Preprint (Zenodo, v4):** https://doi.org/10.5281/zenodo.25663222  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.23956180  
**Hexagon Math:** https://hexagonmath.org/2611.00540

## Abstract

Let P be a lattice polytope in R^n that is symmetric about the origin and has the origin as its only interior lattice point. In 1981 Wills conjectured that each coefficient g_i(P) of the Ehrhart polynomial of P is at most the corresponding coefficient of the cube [-1,1]^n, that is, g_i(P) <= 2^i * C(n,i). Wills proved this for n <= 3, and Henze showed in 2014 that it fails for every n >= 7; the dimensions 4, 5 and 6 remained open. We settle them. In dimension 4 the conjecture holds; the new bounds are g_1(P) <= 8 and g_2(P) <= 24, and, up to unimodular equivalence, g_1(P) = 8 only for the cube, one explicit 24-cell and one explicit cross-polytope. In dimension 5 we give a polytope with 50 vertices in [-1,1]^5 whose linear Ehrhart coefficient is 101/10 > 10; products with segments then give counterexamples in every dimension n >= 6. Hence Wills' conjecture holds in R^n if and only if n <= 4. The proof in dimension 4 combines Ehrhart reciprocity, the lower bound theorem for triangulated 3-spheres and an exhaustive computer enumeration of about three million sets of lattice points, listed up to symmetry.

## Lean 4 Verification

**Partial formalization only.** Lean assumes two steps of this paper’s own proof. Theorem 1.2, Corollary 1.4, Theorem 7.1 and Corollary 7.2 all depend on both steps.

- In Lemma 4.3, `BoundaryTriangulation` supplies the boundary triangulation and the relations and bounds on its face counts.
- In Lemma 5.1(v), `CrossPolytopeNoTiling` supplies the fact that a four-dimensional cross-polytope cannot tile four-dimensional space by integer translates.

Lean 4 source: https://github.com/david44hello/paper_wills-1981-conjecture/tree/main/lean (checked with `lake comparator` using `nanoda` 0.4.32).

Of 138 checked statements, 100 are proved outright using only Lean’s three standard axioms. The other 38 take explicit hypotheses. Besides the two steps above, the inputs comprise four cited results from Ehrhart theory and five computer checks performed outside Lean. No custom axioms are declared. For Theorem 1.3, Lean proves that the example belongs to the required class. The volume of the example is the only computer input for its Ehrhart polynomial, linear coefficient and higher-dimensional products. These deductions also use cited results. The [proof guide](lean/README.md) lists the dependencies.

Theorem numbers as in version 4 of the paper.

Blog and proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_wills-1981-conjecture/

## Contents

- `paper/wills_1981_conjecture_v4.pdf`: the paper (v4, 13 pages).
- `paper/wills_1981_conjecture_v4.tex`: its LaTeX source.
- `paper/ack_ai_note.tex, paper/fig_maxg1.tex, paper/tab_witness.tex`: auxiliary TeX source files.
- `lean/`: the Lean 4 formalization.
- `wills-1981-conjecture/`: programs and data for the paper's computations, and how to run them (362 files, preserved byte-identically from tag `v3.32`).
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3.33`** — [`timestamps/v3.33/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_wills-1981-conjecture/blob/main/timestamps/v3.33/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3.33/SHA256SUMS.txt`](https://github.com/david44hello/paper_wills-1981-conjecture/blob/main/timestamps/v3.33/SHA256SUMS.txt) (440 files: PDF, source archive, lean/, supplemental files) | RFC 3161 (DigiCert): `2026-12-21 02:05:17 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981005** (`2026-12-21 02:07:32 UTC`)
- **`v4`** — [`timestamps/v4/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_wills-1981-conjecture/blob/main/timestamps/v4/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v4/SHA256SUMS.txt`](https://github.com/david44hello/paper_wills-1981-conjecture/blob/main/timestamps/v4/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-26 18:25:40 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981719** (`2026-12-26 18:37:54 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
