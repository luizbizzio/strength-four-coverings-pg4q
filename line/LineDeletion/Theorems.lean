/-
Author: Luiz Bizzio. Lean code written by an AI system (Claude Opus 5.6, Anthropic).

Equality for prime powers `q ≥ 3`, and the value `C(117, 39, 4) = 121`. The definitions are in
`CoveringNumber.lean`.
-/
import LineDeletion.Statement
import LineDeletion.Projective

namespace LineDeletion

/-- For a prime power `q ≥ 3` there is a `(q ^ 4 + q ^ 3 + q ^ 2, q ^ 3 + q ^ 2 + q, 4)` covering
with exactly `q ^ 4 + q ^ 3 + q ^ 2 + q + 1` blocks. -/
theorem exists_covering (q : ℕ) (hq : 3 ≤ q) (hpp : IsPrimePow q) :
    ∃ 𝓑 : Finset (Finset (Fin (q ^ 4 + q ^ 3 + q ^ 2))),
      IsCovering (q ^ 4 + q ^ 3 + q ^ 2) (q ^ 3 + q ^ 2 + q) 4 𝓑 ∧
        𝓑.card = q ^ 4 + q ^ 3 + q ^ 2 + q + 1 := by
  obtain ⟨𝓑, h, hle⟩ := construction hpp
  exact ⟨𝓑, h, le_antisymm hle (lower_bound q hq _ (Fintype.card_fin _) 𝓑 h.1 h.2)⟩

/-- For a prime power `q ≥ 3`, the least number of blocks of a
`(q ^ 4 + q ^ 3 + q ^ 2, q ^ 3 + q ^ 2 + q, 4)` covering is `q ^ 4 + q ^ 3 + q ^ 2 + q + 1`. -/
theorem isLeast (q : ℕ) (hq : 3 ≤ q) (hpp : IsPrimePow q) :
    IsLeast (coveringSizes (q ^ 4 + q ^ 3 + q ^ 2) (q ^ 3 + q ^ 2 + q) 4)
      (q ^ 4 + q ^ 3 + q ^ 2 + q + 1) := by
  refine ⟨exists_covering q hq hpp, ?_⟩
  rintro n ⟨𝓑, h, rfl⟩
  exact lower_bound q hq _ (Fintype.card_fin _) 𝓑 h.1 h.2

/-- `C(q ^ 4 + q ^ 3 + q ^ 2, q ^ 3 + q ^ 2 + q, 4) = q ^ 4 + q ^ 3 + q ^ 2 + q + 1` for prime
powers `q ≥ 3`. -/
theorem coveringNumber_line (q : ℕ) (hq : 3 ≤ q) (hpp : IsPrimePow q) :
    coveringNumber (q ^ 4 + q ^ 3 + q ^ 2) (q ^ 3 + q ^ 2 + q) 4
      = q ^ 4 + q ^ 3 + q ^ 2 + q + 1 :=
  coveringNumber_eq (isLeast q hq hpp)

/-- The least number of blocks of a `(117, 39, 4)` covering is 121. -/
theorem isLeast_117_39 : IsLeast (coveringSizes 117 39 4) 121 :=
  isLeast 3 le_rfl Nat.prime_three.isPrimePow

/-- `C(117, 39, 4) = 121`. -/
theorem coveringNumber_117_39 : coveringNumber 117 39 4 = 121 := coveringNumber_eq isLeast_117_39

end LineDeletion
