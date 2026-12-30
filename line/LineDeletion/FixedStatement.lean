/-
Author: Luiz Bizzio. Lean code written by an AI system (Claude Opus 5.6, Anthropic).

The statement of `lower_bound` as it was fixed before the proof, as a proposition, and a check that
its hypotheses can hold. This file does not import the proof.
-/
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic

namespace LineDeletion

universe u

/-- The statement of the lower bound. -/
def FixedStatement : Prop :=
  ∀ (q : ℕ) (_hq : 3 ≤ q)
    (X : Type u) [Fintype X] (_hX : Fintype.card X = q ^ 4 + q ^ 3 + q ^ 2)
    (𝓑 : Finset (Finset X))
    (_hsize : ∀ B ∈ 𝓑, B.card = q ^ 3 + q ^ 2 + q)
    (_hcover : ∀ T : Finset X, T.card = 4 → ∃ B ∈ 𝓑, T ⊆ B),
    q ^ 4 + q ^ 3 + q ^ 2 + q + 1 ≤ 𝓑.card

/-- The hypotheses are not contradictory: for every `q ≥ 3` such a family exists, namely all
subsets with `q ^ 3 + q ^ 2 + q` points. -/
theorem hypotheses_satisfiable (q : ℕ) (hq : 3 ≤ q) :
    ∃ 𝓑 : Finset (Finset (Fin (q ^ 4 + q ^ 3 + q ^ 2))),
      (∀ B ∈ 𝓑, B.card = q ^ 3 + q ^ 2 + q) ∧
      ∀ T : Finset (Fin (q ^ 4 + q ^ 3 + q ^ 2)), T.card = 4 → ∃ B ∈ 𝓑, T ⊆ B := by
  refine ⟨Finset.univ.powersetCard (q ^ 3 + q ^ 2 + q),
    fun B hB => (Finset.mem_powersetCard.1 hB).2, ?_⟩
  intro T hT
  have h₀ : q ≤ q ^ 4 := Nat.le_self_pow (by norm_num) q
  have h₁ : 0 < q ^ 2 := Nat.pow_pos (by omega)
  have h₂ : T.card ≤ q ^ 3 + q ^ 2 + q := by omega
  have h₃ : q ^ 3 + q ^ 2 + q ≤ (Finset.univ : Finset (Fin (q ^ 4 + q ^ 3 + q ^ 2))).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨B, hTB, -, hB⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ T) h₂ h₃
  exact ⟨B, Finset.mem_powersetCard.2 ⟨Finset.subset_univ B, hB⟩, hTB⟩

end LineDeletion
