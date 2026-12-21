# Wills' (1981) conjecture holds if and only if the dimension is at most 4

**Author:** Dave Goel ([ORCID: 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))

**Preprint (focused v3.33, 13 pages):** [wills_1981_conjecture_v3.33.pdf](wills_1981_conjecture_v3.33.pdf) · [wills_1981_conjecture_v3.33.tex](wills_1981_conjecture_v3.33.tex)
**Zenodo DOI (focused latest):** https://doi.org/10.5281/zenodo.23956180 (v3.33: https://doi.org/10.5281/zenodo.25468245 ; v3.32: https://doi.org/10.5281/zenodo.23956181 )
**Expanded companion edition:** https://doi.org/10.5281/zenodo.23955454
**Lean 4 formalization (`v3.32`):** [`lean/`](https://github.com/david44hello/paper_wills-1981-conjecture/tree/v3.32/lean)
**Computation programs & data:** [`wills-1981-conjecture/`](https://github.com/david44hello/paper_wills-1981-conjecture/tree/main/wills-1981-conjecture)
**Timestamp proofs:** [`timestamps/`](https://github.com/david44hello/paper_wills-1981-conjecture/tree/main/timestamps)

## Summary

Let $P$ be a lattice polytope in $\mathbb{R}^n$ that is symmetric about the origin and has the origin as its only interior lattice point. In 1981 Wills conjectured that each coefficient $`g_i(P)`$ of the Ehrhart polynomial of $P$ is at most the corresponding coefficient of the cube $[-1,1]^n$, that is, $`g_i(P) \le 2^i \binom{n}{i}`$. Wills proved this for $n \le 3$, and Henze showed in 2014 that it fails for every $n \ge 7$; the dimensions $4$, $5$ and $6$ remained open. We settle them. In dimension $4$ the conjecture holds; the new bounds are $`g_1(P) \le 8`$ and $`g_2(P) \le 24`$, and, up to unimodular equivalence, $`g_1(P) = 8`$ only for the cube, one explicit $24$-cell and one explicit cross-polytope. In dimension $5$ we give a polytope with $50$ vertices in $[-1,1]^5$ whose linear Ehrhart coefficient is $101/10 > 10$; products with segments then give counterexamples in every dimension $n \ge 6$. Hence Wills' conjecture holds in $\mathbb{R}^n$ if and only if $n \le 4$. The proof in dimension $4$ combines Ehrhart reciprocity, the lower bound theorem for triangulated $3$-spheres and an exhaustive computer enumeration of about three million sets of lattice points, listed up to symmetry. These results are verified in Lean.

## Lean 4 Verification

These results are verified in Lean 4 given the stated hypotheses described below, checked with `lake comparator` using `nanoda` 0.4.32 ([`lean/`](https://github.com/david44hello/paper_wills-1981-conjecture/tree/v3.32/lean), preserved byte-identically from tag `v3.32`). Of 138 checked statements on tag `v3.32` (covering Theorems 1.2, 1.3, and 7.1 and Corollaries 1.4 and 7.2, including both dimension-four equality classifications, the 50-vertex counterexample in dimension five, and counterexamples in every higher dimension), 100 are proved outright in Lean 4 using only Lean's three standard axioms (zero custom axioms), and 38 follow from explicit external hypotheses consisting of six cited background results (Ehrhart's theorem, properties (E1)–(E3) of Ehrhart polynomials, the boundary triangulation and face-count facts used in Lemma 4.3, and Minkowski's theorem on lattice tilings used in Lemma 5.1(v)) together with five computer-checked calculations (the volume of $W$ and Computations 1, 3, 4, and 5, archived in [`wills-1981-conjecture/`](https://github.com/david44hello/paper_wills-1981-conjecture/tree/main/wills-1981-conjecture) and verified outside Lean; the bound of Computation 2 is proved in Lean, while the separate class-count observations remain computer checks). On tag `v3.32`, the standalone `lake comparator` check using `nanoda` 0.4.32 covers all 138 selected statements from the archived comparison roster.

## What Is in This Repository

- [`lean/`](lean/) — Lean 4 formalization: deduction of Theorems 1.2, 1.3, and 7.1 and Corollaries 1.4 and 7.2 from the paper's computations and cited theorems (75 files, preserved byte-identically from tag `v3.32`).
- [`wills-1981-conjecture/`](wills-1981-conjecture/) — Programs and data for the paper's computations, and how to run them (362 files, preserved byte-identically from tag `v3.32`).

## Rights

Copyright (C) Dave Goel 2026. All rights reserved.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3.33`** — [`timestamps/v3.33/TIMESTAMP_PROOF.md`](timestamps/v3.33/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3.33/SHA256SUMS.txt`](timestamps/v3.33/SHA256SUMS.txt) (440 files: PDF, source archive, lean/, supplemental files) | RFC 3161 (DigiCert): `2026-12-21 02:05:17 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981005** (`2026-12-21 02:07:32 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
