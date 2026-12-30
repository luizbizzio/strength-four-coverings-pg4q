import Mathlib
namespace DotLean001
-- Algebraic monotonicity step for the two-part Cauchy–Schwarz constraint.
theorem capacity_monotone (n D M h L : ℝ)
    (hn : 0<n) (hN : n<118)
    (hD : D ≤ 118*h) (hL : n*h ≤ L)
    (hcs : (118-n)*L^2+n*(D-L)^2 ≤ n*(118-n)*M) :
    n*h^2*(118-n)+(D-n*h)^2 ≤ M*(118-n) := by
  have H1 : 0 ≤ L-n*h := sub_nonneg.mpr hL
  have H2 : 0 ≤ 118*(L+n*h)-2*n*D := by
    have hmul : 0 ≤ n*(118*h-D) := mul_nonneg hn.le (sub_nonneg.mpr hD)
    nlinarith
  have hdiff : 0 ≤ (L-n*h)*(118*(L+n*h)-2*n*D) := mul_nonneg H1 H2
  have hbound :
      (118-n)*(n*h)^2+n*(D-n*h)^2 ≤ (118-n)*L^2+n*(D-L)^2 := by
    nlinarith only [hdiff]
  have hfact :
      n*(n*h^2*(118-n)+(D-n*h)^2) ≤ n*(M*(118-n)) := by
    nlinarith only [hbound,hcs]
  exact le_of_mul_le_mul_left hfact hn
#print axioms capacity_monotone
end DotLean001
