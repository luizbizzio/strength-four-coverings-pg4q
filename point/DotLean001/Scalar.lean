import Mathlib
namespace DotLean001

theorem signed_count_polynomial (h : ℤ) :
    h * ((13+h)*(12+h)-182) = (26+h)*(h*(h-1)) := by ring

theorem triangular_scaled_nonnegative (h : ℤ) : 0 ≤ h*(h-1) := by
  by_cases h0 : h ≤ 0
  · exact mul_nonneg_of_nonpos_of_nonpos h0 (by omega)
  · exact mul_nonneg (by omega) (by omega)

theorem triangular_scaled_zero (h : ℤ) (hz : h*(h-1)=0) : h=0 ∨ h=1 := by
  rcases mul_eq_zero.mp hz with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (by omega)

theorem negative_edge_capacity (s : ℤ) (h0 : 0 ≤ s) (h1 : s ≤ 12) :
    s*(s-1) ≤ 4*(21+s) := by
  interval_cases s <;> norm_num

theorem positive_edge_capacity (h : ℤ) (hh : 2 ≤ h) :
    800 < 24*(26+h+8) := by omega

theorem cross_edge_triangular (h : ℤ) :
    8*h-20 ≤ (if 2 ≤ h then h*(h-1) else 0) := by
  split
  next hh =>
    by_cases h4 : h ≤ 4
    · nlinarith [mul_nonneg_of_nonpos_of_nonpos (show h-4≤0 by omega) (show h-5≤0 by omega)]
    · have h5 : 5 ≤ h := by omega
      nlinarith [mul_nonneg (show 0≤h-4 by omega) (show 0≤h-5 by omega)]
  next hh => omega

theorem global_final_numerical_contradiction (h : 6360 ≤ 5*780) : False := by omega

#print axioms signed_count_polynomial
#print axioms triangular_scaled_nonnegative
#print axioms cross_edge_triangular
#print axioms global_final_numerical_contradiction
end DotLean001
