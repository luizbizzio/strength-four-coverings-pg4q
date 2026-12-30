import Mathlib
open Finset
open scoped BigOperators
namespace DotLean001
variable {ι : Type*} [Fintype ι]
def quad (A : ι → ι → ℝ) (x : ι → ℝ) : ℝ :=
 ∑ i, ∑ j, A i j * x i * x j
def normSq (x : ι → ℝ) : ℝ := ∑ i, x i ^ 2

theorem row_col_quadratic_bound (A : ι → ι → ℝ) (x : ι → ℝ) (r : ℝ)
    (hn : ∀ i j,0≤A i j)
    (hr : ∀ i,∑ j,A i j=r)
    (hc : ∀ j,∑ i,A i j=r) :
    -r*normSq x ≤ quad A x ∧ quad A x ≤ r*normSq x := by
  have hleft : (∑ i,∑ j,A i j * x i^2) = r*normSq x := by
    unfold normSq
    simp_rw [← sum_mul,hr,mul_sum]
  have hright : (∑ i,∑ j,A i j * x j^2) = r*normSq x := by
    rw [sum_comm]
    unfold normSq
    simp_rw [← sum_mul,hc,mul_sum]
  have hup : ∀ i j, 2*(A i j*x i*x j) ≤ A i j*x i^2+A i j*x j^2 := by
    intro i j
    have hh : 0≤A i j*(x i-x j)^2 := mul_nonneg (hn i j) (sq_nonneg _)
    nlinarith only [hh]
  have hlo : ∀ i j, -(A i j*x i^2+A i j*x j^2) ≤ 2*(A i j*x i*x j) := by
    intro i j
    have hh : 0≤A i j*(x i+x j)^2 := mul_nonneg (hn i j) (sq_nonneg _)
    nlinarith only [hh]
  have hu : (∑ i,∑ j, 2*(A i j*x i*x j)) ≤
      ∑ i,∑ j,(A i j*x i^2+A i j*x j^2) :=
    sum_le_sum (fun i _ => sum_le_sum (fun j _ => hup i j))
  have hl : (∑ i,∑ j,-(A i j*x i^2+A i j*x j^2)) ≤
      ∑ i,∑ j,2*(A i j*x i*x j) :=
    sum_le_sum (fun i _ => sum_le_sum (fun j _ => hlo i j))
  simp_rw [sum_add_distrib,←mul_sum,hleft,hright] at hu
  simp_rw [sum_neg_distrib,sum_add_distrib,←mul_sum,hleft,hright] at hl
  unfold quad
  constructor <;> linarith

theorem positive_gram_quadratic (Phi : ι → ι → ℝ) (x : ι → ℝ)
    (hn : ∀ i j,0≤Phi i j)
    (hr : ∀ i,∑ j,Phi i j=13)
    (hsym : ∀ i j, Phi i j=Phi j i)
    (hx : 0<normSq x) :
    0 < 27*normSq x+13*(∑ i,x i)^2+quad Phi x := by
  have hc : ∀ j,∑ i,Phi i j=13 := by intro j; simp_rw [hsym _ j]; exact hr j
  have h := (row_col_quadratic_bound Phi x 13 hn hr hc).1
  nlinarith [sq_nonneg (∑ i,x i)]

#print axioms row_col_quadratic_bound
#print axioms positive_gram_quadratic
end DotLean001
