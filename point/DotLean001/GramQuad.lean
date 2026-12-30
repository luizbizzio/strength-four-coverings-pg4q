import DotLean001.ActualGram
import DotLean001.QuadraticBound
open Finset Matrix
open scoped BigOperators
namespace DotLean001
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
theorem quad_add_matrix (A B : Matrix ι ι ℝ) (x : ι→ℝ) :
    quad (A+B) x = quad A x+quad B x := by
  unfold quad
  simp only [Matrix.add_apply,add_mul,sum_add_distrib]
theorem quad_smul_matrix (n : Nat) (A : Matrix ι ι ℝ) (x : ι→ℝ) :
    quad (n • A) x = (n:ℝ)*quad A x := by
  unfold quad
  simp [Matrix.smul_apply,nsmul_eq_mul,mul_assoc,mul_sum]
theorem quad_eye (x : ι→ℝ) : quad (1 : Matrix ι ι ℝ) x=normSq x := by
  classical
  unfold quad normSq
  apply sum_congr rfl
  intro i hi
  simp [Matrix.one_apply,ite_mul,mul_ite,pow_two,eq_comm]
theorem quad_all_ones (x : ι→ℝ) : quad (onesMatrix ι ι) x=(∑ i,x i)^2 := by
  unfold quad onesMatrix
  simp only [one_mul]
  simp_rw [←mul_sum,←sum_mul]
  ring
theorem normSq_pos_of_ne_zero (x : ι→ℝ) (hx : x≠0) : 0<normSq x := by
  classical
  have h : ∃ i,x i≠0 := by
    by_contra! hn
    exact hx (funext hn)
  obtain ⟨i,hi⟩ := h
  unfold normSq
  exact sum_pos' (fun j _ => sq_nonneg _) ⟨i,mem_univ i,sq_pos_of_ne_zero hi⟩
theorem gram_quadratic_identity (B : Family b) (h : IsCovering B) (hb : b≤120) (x : Point→ℝ) :
    quad (incidenceMatrix B*(incidenceMatrix B).transpose) x=
      27*normSq x+13*(∑ i,x i)^2+quad (pointExcessMatrix B) x := by
  rw [gram_point_identity B h hb,quad_add_matrix,quad_add_matrix,quad_smul_matrix,quad_smul_matrix,quad_eye,quad_all_ones]
  norm_num
#print axioms gram_quadratic_identity
end DotLean001
