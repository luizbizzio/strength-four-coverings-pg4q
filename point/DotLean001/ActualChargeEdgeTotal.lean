import DotLean001.ActualChargeBResidual
open Finset
open scoped BigOperators
namespace DotLean001

theorem actual_edge_allocated_global (B : Family b) (h : IsCovering B)
    (hplane : ∀ S : Finset Point, ∀ hs : S.card=2,
      ∀ ht : (through B S).card=13, 0≤orderedLinkDeviation B S →
      ∃ e : (↥(through B S)) ≃ PLabel,smallSignatureFamily B S e=planeSet) :
    (∑ p∈orderedPairs (univ : Finset Point),
      (negativeLinkAllocation B ({p.1,p.2}:Finset Point)+
      BPositiveEdgeResidual B ({p.1,p.2}:Finset Point)))≤
      ∑ q : Fin b×Fin b,(34+orderedBlockDev B q)*orderedBlockDev B q*(orderedBlockDev B q-1) := by
  rw [sum_add_distrib,←sum_negative_positive_block_weights]
  exact add_le_add (actual_negative_allocated_global B h hplane) (actual_B_residual_global B h)

theorem negative_link_allocation_nonneg (B : Family b) (S : Finset Point) :
    0≤negativeLinkAllocation B S := by
  classical
  unfold negativeLinkAllocation
  split
  · rename_i he
    split
    · exact he.2
    · split <;> omega
  · omega

theorem B_positive_residual_nonneg (B : Family b) (S : Finset Point) :
    0≤BPositiveEdgeResidual B S := by
  classical
  unfold BPositiveEdgeResidual
  split <;> omega

#print axioms actual_edge_allocated_global
end DotLean001
