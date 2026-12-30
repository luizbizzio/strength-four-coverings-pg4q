import DotLean001.ActualGramPos
import DotLean001.TraceTransfer
import DotLean001.BlockExcessRows
open Finset Matrix
open scoped BigOperators
namespace DotLean001
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
theorem quad_eq_dot (A : Matrix ι ι ℝ) (x : ι→ℝ) :
    dotProduct (star x) (A.mulVec x)=quad A x := by
  simp only [dotProduct,Matrix.mulVec,quad,Pi.star_apply,star_trivial,mul_sum]
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  ring
theorem gram_posdef_actual (B : Family 120) (h : IsCovering B) :
    (incidenceMatrix B*(incidenceMatrix B).transpose).PosDef := by
  constructor
  · unfold Matrix.IsHermitian
    ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, Matrix.mul_apply, Matrix.transpose_apply]
    apply sum_congr rfl
    intro k hk
    ring
  · intro x hx
    rw [quad_eq_dot]
    exact gram_positive_actual B h (by omega) x hx
theorem det_unit_of_gram_pos (N : Matrix ι ι ℝ) (hG : (N*N.transpose).PosDef) : IsUnit N.det := by
  have hp := hG.det_pos
  rw [Matrix.det_mul,Matrix.det_transpose] at hp
  apply isUnit_iff_ne_zero.mpr
  intro hz
  rw [hz,zero_mul] at hp
  exact (lt_irrefl (0:ℝ)) hp
theorem incidence_det_unit (B : Family 120) (h : IsCovering B) : IsUnit (incidenceMatrix B).det :=
  det_unit_of_gram_pos _ (gram_posdef_actual B h)
theorem actual_trace_transfer (B : Family 120) (h : IsCovering B) :
    (∑ i : Fin 120,∑ j : Fin 120,((blockDeviationMatrix B i j)^2-blockDeviationMatrix B i j))=
     ∑ x : Point,∑ y : Point,((pointExcessMatrix B x y)^2-pointExcessMatrix B x y) := by
  have hu := incidence_det_unit B h
  exact ordered_triangular_transfer (incidenceMatrix B) (incidenceMatrix B)⁻¹
    (pointExcessMatrix B) (blockDeviationMatrix B)
    (Matrix.nonsing_inv_mul _ hu) (Matrix.mul_nonsing_inv _ hu)
    (actual_intertwine B h (by omega)) (point_excess_symmetric B)
    (block_deviation_symmetric B) (linear_deviation_transfer B h)
#print axioms gram_posdef_actual
#print axioms incidence_det_unit
#print axioms actual_trace_transfer
end DotLean001
