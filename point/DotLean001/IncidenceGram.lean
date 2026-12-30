import DotLean001.Excess
open Finset Matrix
open scoped BigOperators
namespace DotLean001

def incidenceMatrix (B : Family b) : Matrix Point (Fin b) ℝ :=
  fun x i => if x∈B i then 1 else 0

theorem point_gram_entry (B : Family b) (x y : Point) :
    (incidenceMatrix B * (incidenceMatrix B).transpose) x y =
      ((through B ({x,y} : Finset Point)).card : ℝ) := by
  rw [Matrix.mul_apply]
  have h : ∀ i : Fin b, incidenceMatrix B x i * (incidenceMatrix B).transpose i y =
      (if ({x,y} : Finset Point) ⊆ B i then (1:ℝ) else 0) := by
    intro i
    by_cases hx : x∈B i <;> by_cases hy : y∈B i <;>
      simp [incidenceMatrix,Matrix.transpose_apply,hx,hy,insert_subset_iff]
  simp_rw [h,←sum_filter]
  simp [through,nsmul_eq_mul]

theorem block_gram_entry (B : Family b) (i j : Fin b) :
    ((incidenceMatrix B).transpose * incidenceMatrix B) i j =
      ((B i ∩ B j).card : ℝ) := by
  rw [Matrix.mul_apply]
  have h : ∀ x : Point, (incidenceMatrix B).transpose i x * incidenceMatrix B x j =
      (if x∈B i ∩ B j then (1:ℝ) else 0) := by
    intro x
    by_cases hi : x∈B i <;> by_cases hj : x∈B j <;>
      simp [incidenceMatrix,Matrix.transpose_apply,hi,hj]
  simp_rw [h,←sum_filter]
  simp [nsmul_eq_mul]
  congr 1
  ext x
  simp

theorem gram_diagonal_regular (B : Family b) (h : IsCovering B) (hb : b≤120) (x : Point) :
    (incidenceMatrix B * (incidenceMatrix B).transpose) x x = 40 := by
  rw [point_gram_entry]
  have he : ({x,x} : Finset Point) = {x} := by simp
  rw [he,regular_if_le_120 B h hb x]
  norm_num

theorem gram_block_diagonal (B : Family b) (h : IsCovering B) (i : Fin b) :
    ((incidenceMatrix B).transpose * incidenceMatrix B) i i=40 := by
  rw [block_gram_entry,inter_self,h.1 i]
  norm_num

#print axioms point_gram_entry
#print axioms block_gram_entry
#print axioms gram_diagonal_regular
end DotLean001
