import Mathlib
open Finset Matrix
open scoped BigOperators
namespace DotLean001
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem intertwining_square_trace (N Ni Phi D : Matrix ι ι ℝ)
    (hl : Ni*N=1) (hr : N*Ni=1) (hinter : N*D=Phi*N) :
    Matrix.trace (D*D)=Matrix.trace (Phi*Phi) := by
  have hsq : N*(D*D)=(Phi*Phi)*N := by
    calc
      _ = (N*D)*D := (mul_assoc _ _ _).symm
      _ = (Phi*N)*D := by rw [hinter]
      _ = Phi*(N*D) := mul_assoc _ _ _
      _ = Phi*(Phi*N) := by rw [hinter]
      _ = (Phi*Phi)*N := (mul_assoc _ _ _).symm
  have he : D*D=Ni*((Phi*Phi)*N) := by
    rw [←hsq,←mul_assoc,hl,one_mul]
  rw [he,Matrix.trace_mul_comm, mul_assoc,hr,mul_one]

theorem symmetric_square_trace (A : Matrix ι ι ℝ) (hsym : ∀ i j,A i j=A j i) :
    Matrix.trace (A*A)=∑ i,∑ j,(A i j)^2 := by
  unfold Matrix.trace
  simp only [Matrix.diag_apply,Matrix.mul_apply,pow_two]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  rw [hsym j i]

theorem ordered_triangular_transfer (N Ni Phi D : Matrix ι ι ℝ)
    (hl : Ni*N=1) (hr : N*Ni=1) (hinter : N*D=Phi*N)
    (hP : ∀ i j,Phi i j=Phi j i) (hD : ∀ i j,D i j=D j i)
    (hlinear : (∑ i,∑ j,D i j)=∑ i,∑ j,Phi i j) :
    (∑ i,∑ j,((D i j)^2-D i j))=∑ i,∑ j,((Phi i j)^2-Phi i j) := by
  have h := intertwining_square_trace N Ni Phi D hl hr hinter
  rw [symmetric_square_trace D hD,symmetric_square_trace Phi hP] at h
  simp only [sum_sub_distrib]
  rw [h,hlinear]

#print axioms intertwining_square_trace
#print axioms ordered_triangular_transfer
end DotLean001
