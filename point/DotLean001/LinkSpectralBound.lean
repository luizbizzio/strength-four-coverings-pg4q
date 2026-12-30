import DotLean001.ActualSpectral
import DotLean001.LinkMoment
open Finset Matrix
open scoped BigOperators
namespace DotLean001
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
def indicatorReal (T : Finset ι) : ι→ℝ := fun i => if i∈T then 1 else 0
theorem normSq_indicator (T : Finset ι) : normSq (indicatorReal T)=(T.card:ℝ) := by
  unfold normSq indicatorReal
  have he (i : ι) : (if i∈T then (1:ℝ) else 0)^2=if i∈T then 1 else 0 := by split <;> norm_num
  simp_rw [he,←sum_filter]
  simp
theorem quad_indicator (A : Matrix ι ι ℝ) (T : Finset ι) :
    quad A (indicatorReal T)=∑ i∈T,∑ j∈T,A i j := by
  unfold quad indicatorReal
  have hterm (i j : ι) :
      A i j * (if i∈T then (1:ℝ) else 0) * (if j∈T then (1:ℝ) else 0) =
      if i∈T then (if j∈T then A i j else 0) else 0 := by
    by_cases hi : i∈T <;> by_cases hj : j∈T <;> simp [hi,hj]
  simp_rw [hterm]
  have hs (i : ι) : (∑ j : ι,if i∈T then (if j∈T then A i j else 0) else 0) =
       if i∈T then ∑ j∈T,A i j else 0 := by
    by_cases hi : i∈T
    · simp [hi,←sum_filter]
    · simp [hi]
  simp_rw [hs,←sum_filter]
  simp

theorem actual_link_deviation_le (B : Family 120) (h : IsCovering B) (S : Finset Point) :
    (orderedLinkDeviation B S:ℝ)≤13*((through B S).card:ℝ) := by
  let T := through B S
  have hp := (actual_block_quadratic_bound B h (indicatorReal T)).2
  rw [normSq_indicator,quad_indicator] at hp
  have hsum : (∑ i∈T,∑ j∈T,blockDeviationMatrix B i j)=(orderedLinkDeviation B S:ℝ) := by
    rw [←Finset.sum_product' T T (blockDeviationMatrix B)]
    unfold orderedLinkDeviation orderedPairs
    push_cast
    rw [sum_filter]
    apply sum_congr rfl
    intro q hq
    rcases q with ⟨i,j⟩
    by_cases he : i=j <;> simp [blockDeviationMatrix,he]
  rwa [hsum] at hp
#print axioms actual_link_deviation_le
end DotLean001
