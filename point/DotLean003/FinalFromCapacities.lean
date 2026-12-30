import DotLean003.FinalAllocationEdgeCapacity
import DotLean003.FinalCounting

namespace DotLean003
open Finset DotLean002
open FinalAllocation
open scoped BigOperators

/-- The actual manuscript's last implication. The point-capacity proof is
a separate dependency, not a hypothesis in the eventual exact theorem. -/
theorem no_diagonal_from_point_capacity {q : ℕ} (hq : 4 ≤ q)
    (B : Spectral.Family q) (cover : Covers (v q) (k q) 4 (v q) B)
    (R : Plan B)
    (hPt : ∀ p∈positive B,localDeviation B p + pointIncoming B R p ≤
      pointCap q * excess B p)
    (hPtS : ∀ p∈positive B,r q+2 ≤ (through B p).card →
      localDeviation B p + pointIncoming B R p < pointCap q * excess B p) : False := by
  classical
  let h := square_regular hq B cover
  have he := actual_edge_capacity hq B h cover R
  obtain ⟨hP,hD⟩ := equality_from_allocations B h (pointIncoming B R)
    (edgeIncoming B R) (actual_allocation_mass hq B h cover R) hPt hPtS he.1 he.2
  have hu : FinalCounting.UnitPointExcess B := by
    apply FinalCounting.unit_from_pair_card B
    intro x y hxy
    have hc : ({x,y}:Finset (Spectral.Pt q)).card=2 := by simp [hxy]
    have hp : ({x,y}:Finset (Spectral.Pt q))∈pairs := by simp [pairs,hxy]
    have hmin := pair_min (by omega : 3≤q) cover _ hc
    by_cases ht : (through B {x,y}).card=r q
    · exact Or.inl ht
    · exact Or.inr (hP _ (mem_filter.mpr ⟨hp,by omega⟩))
  exact FinalCounting.no_equality_cover hq B cover (equality_delta_nonnegative B hD) hu

#print axioms no_diagonal_from_point_capacity
end DotLean003
