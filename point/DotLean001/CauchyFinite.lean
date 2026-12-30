import Mathlib
open Finset
open scoped BigOperators
namespace DotLean001
variable {α : Type*} [DecidableEq α]

theorem finite_cauchy_squares (s : Finset α) (v : α→ℝ) :
  (∑ x∈s,v x)^2 ≤ (s.card:ℝ)*(∑ x∈s,(v x)^2) := by
  have hnon : 0 ≤ ∑ i∈s,∑ j∈s,(v i-v j)^2 :=
    sum_nonneg (fun i _ => sum_nonneg (fun j _ => sq_nonneg _))
  have he : (∑ i∈s,∑ j∈s,(v i-v j)^2) =
      2*(s.card:ℝ)*(∑ i∈s,(v i)^2)-2*(∑ i∈s,v i)^2 := by
    have hterm : ∀ i j, (v i-v j)^2 = (v i)^2+(v j)^2-2*v i*v j := by intro i j; ring
    simp_rw [hterm,sum_sub_distrib,sum_add_distrib]
    have h1 : (∑ i∈s,∑ j∈s,(v i)^2) = (s.card:ℝ)*(∑ i∈s,(v i)^2) := by
      simp [nsmul_eq_mul,mul_sum]
    have h2 : (∑ i∈s,∑ j∈s,(v j)^2) = (s.card:ℝ)*(∑ i∈s,(v i)^2) := by
      simp [nsmul_eq_mul]
    have h3 : (∑ i∈s,∑ j∈s,2*v i*v j) = 2*(∑ i∈s,v i)^2 := by
      calc
        _ = ∑ i∈s,(2*v i)*(∑ j∈s,v j) := by
          apply sum_congr rfl
          intro i hi
          rw [mul_sum]
        _ = _ := by rw [←sum_mul,←mul_sum]; ring
    rw [h1,h2,h3]
    ring
  rw [he] at hnon
  linarith

#print axioms finite_cauchy_squares
end DotLean001
