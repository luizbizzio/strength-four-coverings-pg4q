/-
Author: Luiz Bizzio. Lean code written by an AI system (Claude Opus 5.6, Anthropic).

The covering number `C(v, k, t)`. Only definitions, and the link between the two usual ways to state
a value. Copied from https://github.com/luizbizzio/covering-papers (triple-coverings-pg3q/lean).
-/
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Nat
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.Lattice.Nat

namespace LineDeletion

/-- `𝓑` is a `(v, k, t)` covering: a finite set of subsets (blocks) of a set with `v` points, each
block has exactly `k` points, and every subset with exactly `t` points lies in a block. -/
def IsCovering (v k t : ℕ) (𝓑 : Finset (Finset (Fin v))) : Prop :=
  (∀ B ∈ 𝓑, B.card = k) ∧ ∀ T : Finset (Fin v), T.card = t → ∃ B ∈ 𝓑, T ⊆ B

/-- The possible numbers of blocks of a `(v, k, t)` covering. -/
def coveringSizes (v k t : ℕ) : Set ℕ :=
  {n | ∃ 𝓑 : Finset (Finset (Fin v)), IsCovering v k t 𝓑 ∧ 𝓑.card = n}

/-- The covering number `C(v, k, t)`: the least number of blocks of a `(v, k, t)` covering.
(If there is no covering, Lean gives the value `0`. The theorems below prove `IsLeast`, which
includes that a covering exists.) -/
noncomputable def coveringNumber (v k t : ℕ) : ℕ := sInf (coveringSizes v k t)

/-- If `n` is the least number of blocks, then `C(v, k, t) = n`. -/
theorem coveringNumber_eq {v k t n : ℕ} (h : IsLeast (coveringSizes v k t) n) :
    coveringNumber v k t = n := h.csInf_eq

end LineDeletion
