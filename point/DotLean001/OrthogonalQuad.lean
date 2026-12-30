import DotLean001.InvertibleIncidence
open Finset Matrix
open scoped BigOperators
namespace DotLean001
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
theorem vecMul_eq_transpose_mulVec (U : Matrix ι ι ℝ) (x : ι→ℝ) :
    Matrix.vecMul x U=U.transpose.mulVec x := by
  funext i
  simp only [Matrix.vecMul,Matrix.mulVec,Matrix.transpose_apply,dotProduct]
  apply sum_congr rfl
  intro j hj
  ring
theorem quad_orthogonal_conjugation (U A : Matrix ι ι ℝ) (x : ι→ℝ) :
    quad (U*A*U.transpose) x=quad A (U.transpose.mulVec x) := by
  rw [←quad_eq_dot,←quad_eq_dot]
  have hstar (v : ι→ℝ) : star v=v := by funext i; simp
  simp only [hstar]
  rw [←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,vecMul_eq_transpose_mulVec]
theorem normSq_orthogonal (U : Matrix ι ι ℝ) (hU : U*U.transpose=1) (x : ι→ℝ) :
    normSq (U.transpose.mulVec x)=normSq x := by
  have hh := quad_orthogonal_conjugation U (1:Matrix ι ι ℝ) x
  rw [mul_one,hU,quad_eye,quad_eye] at hh
  exact hh.symm
theorem quad_diagonal (r x : ι→ℝ) :
    quad (Matrix.diagonal r) x=∑ i,r i*(x i)^2 := by
  unfold quad
  apply sum_congr rfl
  intro i hi
  simp [Matrix.diagonal_apply,ite_mul,mul_ite,pow_two,mul_assoc]
theorem quad_diagonal_bounds (r x : ι→ℝ) (h : ∀ i, -13≤r i ∧ r i≤13) :
    -13*normSq x≤quad (Matrix.diagonal r) x ∧ quad (Matrix.diagonal r) x≤13*normSq x := by
  rw [quad_diagonal]
  unfold normSq
  rw [mul_sum,mul_sum]
  exact ⟨sum_le_sum (fun i _=> mul_le_mul_of_nonneg_right (h i).1 (sq_nonneg _)),
    sum_le_sum (fun i _=> mul_le_mul_of_nonneg_right (h i).2 (sq_nonneg _))⟩
theorem orthogonal_quad_bound (U A : Matrix ι ι ℝ) (r x : ι→ℝ)
    (hU : U*U.transpose=1) (hA : A=U*(Matrix.diagonal r)*U.transpose)
    (h : ∀ i,-13≤r i ∧ r i≤13) : -13*normSq x≤quad A x ∧ quad A x≤13*normSq x := by
  rw [hA,quad_orthogonal_conjugation]
  have hh := quad_diagonal_bounds r (U.transpose.mulVec x) h
  rwa [normSq_orthogonal U hU x] at hh
#print axioms orthogonal_quad_bound
end DotLean001
