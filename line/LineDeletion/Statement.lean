/-
Author: Luiz Bizzio. Lean code written by an AI system (Claude Opus 5.6, Anthropic).

The lower bound for line deletion at strength four. Source: PROOF.md (Astra 6.3, 29 December 2026).
The statement was fixed before the proof.
-/
import LineDeletion.Conclusion

namespace LineDeletion

/-- For every integer `q ≥ 3`, every family of `(q ^ 3 + q ^ 2 + q)`-subsets of a
`(q ^ 4 + q ^ 3 + q ^ 2)`-set such that every 4-subset lies in a member has at least
`q ^ 4 + q ^ 3 + q ^ 2 + q + 1` members. -/
theorem lower_bound (q : ℕ) (hq : 3 ≤ q)
    (X : Type*) [Fintype X] (hX : Fintype.card X = q ^ 4 + q ^ 3 + q ^ 2)
    (𝓑 : Finset (Finset X))
    (hsize : ∀ B ∈ 𝓑, B.card = q ^ 3 + q ^ 2 + q)
    (hcover : ∀ T : Finset X, T.card = 4 → ∃ B ∈ 𝓑, T ⊆ B) :
    q ^ 4 + q ^ 3 + q ^ 2 + q + 1 ≤ 𝓑.card := by
  classical
  by_contra hcon
  exact Cfg.contradiction (q := q) (𝓑 := 𝓑) ⟨hq, hX, hsize, hcover, by omega⟩

end LineDeletion
