import Mathlib
open Finset
namespace DotLean001
abbrev Point := Fin 120
abbrev Family (b : ℕ) := Fin b → Finset Point

def IsCovering (B : Family b) : Prop :=
  (∀ i, (B i).card = 40) ∧
  (∀ S : Finset Point, S.card = 4 → ∃ i, S ⊆ B i)

-- A proposition, not an assumed or proved declaration.
def Exact120 : Prop :=
  (∃ B : Family 121, IsCovering B) ∧
  (∀ b (B : Family b), IsCovering B → 121 ≤ b)

def through (B : Family b) (S : Finset Point) : Finset (Fin b) :=
  univ.filter (fun i => S ⊆ B i)

theorem through_mono (B : Family b) {S T : Finset Point} (h : S ⊆ T) :
    through B T ⊆ through B S := by
  intro i hi
  simp only [through, mem_filter, mem_univ, true_and] at hi ⊢
  exact Subset.trans h hi

theorem through_card_le (B : Family b) (S : Finset Point) :
    (through B S).card ≤ b := by
  have h : through B S ⊆ (univ : Finset (Fin b)) := subset_univ _
  simpa using card_le_card h

theorem covering_through_four (B : Family b) (h : IsCovering B)
    (S : Finset Point) (hs : S.card = 4) : 1 ≤ (through B S).card := by
  obtain ⟨i, hi⟩ := h.2 S hs
  have hm : i ∈ through B S := by simp [through, hi]
  exact Nat.succ_le_of_lt (card_pos.mpr ⟨i, hm⟩)

-- Numerical Schönheim steps, conditional only on the corresponding incidence counts.
theorem triple_bound_arithmetic (n : ℕ) (h : 117 ≤ 37*n) : 4 ≤ n := by omega
theorem pair_bound_arithmetic (n : ℕ) (h : 118*4 ≤ 38*n) : 13 ≤ n := by omega
theorem point_bound_arithmetic (n : ℕ) (h : 119*13 ≤ 39*n) : 40 ≤ n := by omega
theorem block_bound_arithmetic (b : ℕ) (h : 120*40 ≤ 40*b) : 120 ≤ b := by omega
theorem block_eq_120 (b : ℕ) (h : 120*40 ≤ 40*b) (hb : b ≤ 120) : b = 120 := by omega

#print axioms through_mono
#print axioms covering_through_four
#print axioms triple_bound_arithmetic
end DotLean001
