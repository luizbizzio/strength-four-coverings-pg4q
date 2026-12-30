# Point and line deletion in PG(4,q): covering numbers of strength four

Luiz Bizzio and James Sealtiel.

**[Read the paper (PDF)](paper/main.pdf)** · Also on Hexagon: [hexagon:2612.12181](https://hexagonmath.org/2612.12181)

The case of strength three is in an earlier note by Luiz Bizzio, *Two families of triple covering numbers from PG(3,q)*: <https://doi.org/10.5281/zenodo.25700343>.

A (v, k, 4) covering is a family of k-subsets (blocks) of a v-set such that every four points lie in a block. C(v, k, 4) is the least number of blocks. This repository contains a paper and two Lean 4 projects for the following results.

| | Statement |
|---|---|
| Theorem 1.1 (point deletion) | C(q⁴+q³+q²+q, q³+q²+q+1, 4) ≥ q⁴+q³+q²+q+1 for every integer q ≥ 3 |
| Theorem 1.2 (line deletion) | C(q⁴+q³+q², q³+q²+q, 4) ≥ q⁴+q³+q²+q+1 for every integer q ≥ 3 |
| Corollary 1.3 | Equality in both for every prime power q ≥ 3; for example C(120,40,4) = C(117,39,4) = 121 |

The upper bounds come from the hyperplanes of PG(4,q) after the deletion of a point or of a line.

The case q = 3 of Theorem 1.1 is C(120,40,4) ≥ 121. The paper does not prove it again: it rests on J. Sealtiel, *The exact covering number C(120,40,4) = 121*, <https://github.com/jamessmath/exact-covering-C120-40-4>, and on its formal proof. That proof is included in `point/` as `DotLean001.C120_exact`.

## Folders

| Folder | Content |
|---|---|
| `paper/` | `main.tex`, `main.pdf`, and `check_draft.py`, which checks the arithmetic of the paper for q = 3, …, 60 |
| `point/` | Lean project for point deletion: Lean 4.19.0, Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b` |
| `line/` | Lean project for line deletion: Lean 4.37.1, Mathlib v4.37.1 (`58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`) |

The two Lean projects are independent. They use different versions of Lean and Mathlib; do not merge them.

## How to build

You need [elan](https://github.com/leanprover/elan). Each folder pins its own toolchain (`lean-toolchain`) and Mathlib (`lake-manifest.json`). A full build needs several gigabytes of disk space for each project.

Point deletion:

```sh
cd point
lake exe cache get
lake build DotLean003.RowPointGlobal DotLean003.RowExactGE4 DotLean003.RowExactAll DotLean003.FamilyQ3
lake env lean Table14PointAudit.lean
```

Line deletion:

```sh
cd line
lake exe cache get
lake build
lake build LineDeletion.Partition
lake env lean Table14LineAudit.lean
```

The last command in each block prints the axioms and the statement of every name in the table below. The default build of `line/` also runs `LineDeletion/Axioms.lean`, which fails if an axiom list changes.

The arithmetic of the paper is checked with:

```sh
python paper/check_draft.py paper/main.tex
```

## From the paper to Lean

The full names begin with `DotLean003.` in `point/` (except `DotLean001.C120_exact`) and with `LineDeletion.` in `line/`.

| Statement of the paper | Project | Lean name |
|---|---|---|
| Theorem 1.1, q ≥ 4, row ending | point | `RowPointGlobal.C_strength4_lower_expanded_row` |
| Theorem 1.1, q ≥ 4, earlier ending | point | `UnifiedPointGlobal.C_strength4_lower_point_only` |
| Theorem 1.1, q ≥ 4, as in Sealtiel's point-deletion paper | point | `C_strength4_lower_expanded` |
| Theorem 1.1, q = 3: C(120,40,4) = 121 | point | `C120_exact` |
| Corollary 1.3, point, row ending | point | `RowPointGlobal.C_strength4_exact_all_row` |
| Corollary 1.3, point, as in Sealtiel's point-deletion paper | point | `C_strength4_exact_all` |
| Theorem 1.2 | line | `lower_bound` |
| Theorem 1.2, repeated or smaller blocks | line | `lower_bound_family` |
| Corollary 1.3, line | line | `coveringNumber_line` |
| C(117,39,4) = 121 | line | `coveringNumber_117_39` |
| Proposition 3.1, point | point | `C_strength4_upper` |
| Proposition 5.3, line, as an inequality | line | `Cfg.signed_count` |
| Proposition 7.1, line | line | `Cfg.src_plane` |
| Bound (7.1), for both values of ε | point | `UnifiedOverlap.Source.multiplicity` |
| Proposition 8.1, general form | point | `UnifiedOverlap.overlap` |
| Proposition 8.1, point | point | `UnifiedOverlap.PointAdapter.point_overlap_any` |
| Proposition 8.1, line | line | `Cfg.overlap_any` |
| Proposition 13.1 | line | `Partition.partition_from_signed_equality` |
| The three numbers for q = 3 after it | line | `Partition.q3_unordered_intersection_counts` |

"Sealtiel's point-deletion paper" is J. Sealtiel, *Point deletion and an exact family of strength-four covering numbers*, <https://github.com/jamessmath/strength-four-point-deletion>, commit `5ab9492`.

## What Lean does not check

- **The statements.** Lean checks that the proofs prove the formal statements. It does not check that these statements say the same as the theorems of the paper. A reader has to compare them, together with the definitions of a covering and of the covering number.
  - Those definitions are `DotLean002.coveringNumber` and `DotLean001.coveringNumber` in `point/`, and `LineDeletion/CoveringNumber.lean` in `line/`.
  - The case q = 3 of `C_strength4_exact_all_row` uses `point/DotLean003/Q3Bridge.lean`, which proves by `rfl` that the two definitions in `point/` are equal.
- **The written text.** Lean does not check the text of the paper. Section 14 of the paper lists where the written proofs and the Lean proofs differ.
- **Axioms.** For every name in the table, `#print axioms` shows only `propext`, `Classical.choice` and `Quot.sound`. The audit files above print this again.

## Review and use of AI

**No person has checked the proofs line by line**, neither the written proofs nor the Lean code. AI systems did a large part of the work on the proofs, the text and the Lean code. The checks that were made were made by AI systems, often of the same kind as the systems that did the work. See [AI_DISCLOSURE.md](AI_DISCLOSURE.md), which is Section 17 of the paper.

Corrections and reviews of the proofs are welcome: see [CONTRIBUTING.md](CONTRIBUTING.md).

## Licence

- The Lean code, the audit files and `paper/check_draft.py` are under the MIT licence: [LICENSE](LICENSE).
- The paper (`paper/main.tex`, `paper/main.pdf`) is under CC BY 4.0: [LICENSE-paper](LICENSE-paper).
- Mathlib is not part of this repository and has its own licence (Apache 2.0).

## Citation

See [CITATION.cff](CITATION.cff).
