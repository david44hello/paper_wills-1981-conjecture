<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

**Partial formalization only.** Lean assumes two steps of this paper’s own proof. Theorem 1.2, Corollary 1.4, Theorem 7.1 and Corollary 7.2 all depend on both steps. Lean does not prove the full conjecture classification from the standard axioms alone.

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | Lean checked the proofs under the hypotheses in their statements. | passed |
| nanoda | An independent checker checked the exported proofs. | passed |
| Comparator | The proofs match the 138 selected Lean statements. | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_wills-1981-conjecture/
<!-- LIVE-LINKS-END -->

# Wills' (1981) conjecture holds if and only if the dimension is at most 4

Theorem numbers as in version 3.33 of the paper.

Of the 138 statements in [Statements.lean](Wills/Paper/Statements.lean), 100 are proved outright using only Lean’s three standard axioms. The other 38 take one or more of the inputs below as hypotheses. There are no custom axioms.

## What the proof assumes

**Two steps proved by hand in this paper**

- In Lemma 4.3, `BoundaryTriangulation` supplies the boundary triangulation and the relations and bounds on its face counts.
- In Lemma 5.1(v), `CrossPolytopeNoTiling` supplies the fact that a four-dimensional cross-polytope cannot tile four-dimensional space by integer translates.

**Four cited results** in [Basic.lean](Wills/Facts/Basic.lean) give the Ehrhart polynomial (`EhrhartThm`), its leading coefficient (`EhrhartLeading`, E1), reciprocity (`EhrhartReciprocity`, E2) and the facet formula (`FacetFormula`, E3).

**Five computer checks** are the volume of W, equal to 386/15 (`VolW`), and the conclusions of Computations 1, 3, 4 and 5. Their [statements](Wills/Checks/Computations.lean) and [programs and data](../wills-1981-conjecture/) are available here. Lean proves the bound in Computation 2 (`comp2_result`). The separate counts of equivalence classes remain computer checks.

## Which results use these inputs

All four results in this table use both steps of the paper listed above.

| Result | Cited results | Computer checks |
| --- | --- | --- |
| Theorem 1.2, both four-dimensional bounds | E1, E2, E3 | 1, 3, 4, 5 |
| Corollary 1.4, the classification by dimension | Ehrhart’s theorem, E1, E2, E3 | VolW, 1, 3, 4, 5 |
| Theorem 7.1, equality in the linear coefficient bound | E2, E3 | 1, 3, 4, 5 |
| Corollary 7.2, equality in the quadratic coefficient bound | E1, E2, E3 | 1, 3, 4, 5 |

**Theorem 1.3** uses neither of the two steps. Lean proves outright that the five-dimensional example W belongs to the required class. Its linear coefficient of 101/10 follows from E1, E2 and VolW. The polynomial and the product construction in higher dimensions additionally use Ehrhart’s theorem.

## How to verify

Install Git, [Lean](https://lean-lang.org/install/), Python 3 and ripgrep. Run the following commands.

```bash
git clone --branch main --single-branch https://github.com/david44hello/paper_wills-1981-conjecture.git
cd paper_wills-1981-conjecture/lean
./check.sh
```

The script checks the local project. The separate comparison with `lake comparator` and nanoda 0.4.32 used the proof sources at tag `v3.32`. The checkers verify the deductions. The stated hypotheses remain inputs.

Copyright (C) Dave Goel 2026–now. All rights reserved.
