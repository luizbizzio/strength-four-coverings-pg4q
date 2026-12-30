import DotLean001.ActualExcessRows
open Finset Matrix
open scoped BigOperators
namespace DotLean001
theorem block_deviation_symmetric (B : Family b) (i j : Fin b) :
    blockDeviationMatrix B i j=blockDeviationMatrix B j i := by
  by_cases h : i=j
  · subst j; rfl
  · simp [blockDeviationMatrix,h,Ne.symm h,inter_comm]
theorem block_deviation_row_sum (B : Family 120) (h : IsCovering B) (i : Fin 120) :
    (∑ j : Fin 120,blockDeviationMatrix B i j)=13 := by
  have hcast : (∑ j : Fin 120,((B i∩B j).card:ℝ))=1600 := by
    exact_mod_cast block_intersection_sum B h (by omega) i
  have hterm (j : Fin 120) : blockDeviationMatrix B i j =
      ((B i∩B j).card:ℝ)-13-(if i=j then 27 else 0) := by
    by_cases e : i=j
    · subst j
      simp [blockDeviationMatrix,inter_self,h.1 i]
      norm_num
    · simp [blockDeviationMatrix,e]
  simp_rw [hterm,sum_sub_distrib]
  rw [hcast]
  norm_num <;> simp
theorem linear_deviation_transfer (B : Family 120) (h : IsCovering B) :
    (∑ i : Fin 120,∑ j : Fin 120, blockDeviationMatrix B i j)=
    ∑ x : Point,∑ y : Point,pointExcessMatrix B x y := by
  simp_rw [block_deviation_row_sum B h, point_excess_row_sum B h (by omega)]
#print axioms block_deviation_row_sum
#print axioms linear_deviation_transfer
end DotLean001
