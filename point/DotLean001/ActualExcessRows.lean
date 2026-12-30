import DotLean001.QuadraticBound
import DotLean001.ActualGram
open Finset Matrix
open scoped BigOperators
namespace DotLean001

theorem point_excess_row_sum (B : Family b) (h : IsCovering B) (hb : b≤120) (x : Point) :
    (∑ y : Point, pointExcessMatrix B x y)=13 := by
  unfold pointExcessMatrix
  have hterm (y : Point) : (if x=y then (0:ℝ) else ((through B ({x,y}:Finset Point)).card:ℝ)-13) =
      if y∈(univ \ ({x}:Finset Point)) then (((through B (insert y {x})).card-13 : Nat):ℝ) else 0 := by
    by_cases he : y=x
    · subst y; simp
    · have HP : ({x,y}:Finset Point)=(insert y {x}) := by ext z; simp [or_comm]
      have hc : (insert y ({x}:Finset Point)).card=2 := by simp [he]
      have hmin := pair_min B h _ hc
      simp [he,Ne.symm he,HP,Nat.cast_sub hmin]
  simp_rw [hterm,←sum_filter]
  have hf : (univ.filter (fun y : Point => y∈univ \ ({x}:Finset Point)))=univ \ ({x}:Finset Point) := by ext; simp
  rw [hf]
  rw [←Nat.cast_sum,excess_pair_sum_through_point_lower B h hb x]
  norm_num

theorem block_intersection_sum (B : Family b) (h : IsCovering B) (hb : b≤120) (i : Fin b) :
    (∑ j : Fin b, (B i∩B j).card)=1600 := by
  have he (j : Fin b) : (B i∩B j).card = ∑ x∈B i, if x∈B j then (1:Nat) else 0 := by
    rw [←sum_filter]
    have hf : (B i).filter (fun x => x∈B j)=B i∩B j := by ext; simp
    rw [hf]
    simp
  simp_rw [he]
  rw [sum_comm]
  have hr (x : Point) : (∑ j : Fin b, if x∈B j then (1:Nat) else 0)=40 := by
    rw [←sum_filter]
    have hf : (univ.filter (fun j : Fin b => x∈B j))=through B {x} := by ext; simp [through]
    rw [hf]
    simp [regular_if_le_120 B h hb x]
  simp [hr,h.1 i]

theorem point_excess_quadratic_actual (B : Family b) (h : IsCovering B) (hb : b≤120)
    (x : Point→ℝ) :
    -13*normSq x≤quad (pointExcessMatrix B) x ∧ quad (pointExcessMatrix B) x≤13*normSq x := by
  apply row_col_quadratic_bound _ _ _ (point_excess_nonnegative B h)
  · exact point_excess_row_sum B h hb
  · intro j
    simp_rw [point_excess_symmetric B _ j]
    exact point_excess_row_sum B h hb j
#print axioms point_excess_row_sum
#print axioms block_intersection_sum
end DotLean001
