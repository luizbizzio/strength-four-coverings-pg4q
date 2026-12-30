# Lean 4 proof: line deletion at strength four

Authors: Luiz Bizzio, and James Sealtiel for `LineDeletion/Overlap.lean` (this version) and `LineDeletion/Partition.lean`.

This is the Lean project for line deletion in the paper in `../paper/`. To build it, see the [README](../README.md) at the root of the repository.

## What is proved

A (v, k, 4) covering is a set of k-point subsets (blocks) of a set with v points, such that any four points lie in a block. C(v, k, 4) is the smallest number of blocks.

| Result | Lean name | File |
|---|---|---|
| C(q⁴+q³+q², q³+q²+q, 4) ≥ q⁴+q³+q²+q+1 for every integer q ≥ 3 | `lower_bound` | `Statement.lean` |
| The same bound when blocks may be repeated and may have fewer points | `lower_bound_family` | `Variants.lean` |
| Equality for prime powers q ≥ 3 | `isLeast`, `coveringNumber_line` | `Theorems.lean` |
| C(117, 39, 4) = 121 | `isLeast_117_39`, `coveringNumber_117_39` | `Theorems.lean` |
| Proposition 13.1 of the paper | `Partition.partition_from_signed_equality` | `Partition.lean` |

All files are in the folder `LineDeletion`, and all names are in the namespace `LineDeletion`.

## Where to read the statements

Lean checks the proofs. A reader still has to check that the formal statements say what they should. Three short files are enough:

1. `FixedStatement.lean`: the lower bound as it was fixed before the proof, and a check that its hypotheses can hold.
2. `CoveringNumber.lean`: the definition of a covering and of C(v, k, t).
3. `Theorems.lean`: the statements with equality.

`Axioms.lean` checks that `lower_bound` proves the fixed statement. It is part of the default build, and it fails if an axiom list contains anything except `propext`, `Classical.choice` and `Quot.sound`. No proof uses `sorry` or `native_decide`.

## PROOF.md

The comments in the Lean files refer to sections of `PROOF.md`. This was the internal written proof, by Astra 6.3, that the Lean proof followed. It is not included here. The paper in `../paper/` now contains the proof.

## Credit

The proof adapts ideas of James Sealtiel, *Point deletion and an exact family of strength-four covering numbers*, <https://github.com/jamessmath/strength-four-point-deletion>, commit `5ab9492`: the selection of points, the plane, the transfers and the capacity estimates. Sections 16 and 17 of the paper give the details.

## Who wrote and checked this

- The Lean code was written by an AI system, Claude Opus 5.6 (Anthropic).
- The version of `Overlap.lean` here, for every selected point with a positive omission, is by James Sealtiel, drafted with ChatGPT.
- `Partition.lean` is by James Sealtiel, prepared with Dot.

**No person has reviewed the written proof or the Lean code line by line.** See [AI_DISCLOSURE.md](../AI_DISCLOSURE.md).

## Licence

MIT, see `LICENSE`. Mathlib is not part of this project; it has its own licence (Apache 2.0).
