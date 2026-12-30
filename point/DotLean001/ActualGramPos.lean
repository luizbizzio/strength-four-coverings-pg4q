import DotLean001.GramQuad
import DotLean001.ActualExcessRows
open Finset Matrix
open scoped BigOperators
namespace DotLean001
theorem gram_positive_actual (B : Family b) (h : IsCovering B) (hb : b≤120)
    (x : Point→ℝ) (hx : x≠0) :
    0<quad (incidenceMatrix B*(incidenceMatrix B).transpose) x := by
  rw [gram_quadratic_identity B h hb]
  exact positive_gram_quadratic _ _ (point_excess_nonnegative B h)
    (point_excess_row_sum B h hb) (point_excess_symmetric B) (normSq_pos_of_ne_zero x hx)
#print axioms gram_positive_actual
end DotLean001
