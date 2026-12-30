import DotLean001.ActualChargeEdgeTotal
import DotLean001.GlobalActualClosure
open Finset
open scoped BigOperators
namespace DotLean001
set_option maxRecDepth 4096
set_option linter.constructorNameAsVariable false

-- The point-directed part of the charge can be accounted for as outgoing
-- source allowances, independently from negative and positive block edges.
theorem actual_charge_allocation_from_outgoing (B : Family 120) (h : IsCovering B)
    (hplane : ∀ S : Finset Point, ∀ hs : S.card=2,
      ∀ ht : (through B S).card=13, 0≤orderedLinkDeviation B S →
      ∃ e : (↥(through B S)) ≃ PLabel,smallSignatureFamily B S e=planeSet)
    (outgoing J : Point×Point→ℝ)
    (hlocal : ∀ p∈orderedPairs (univ : Finset Point), ordPointExcess B p=0 →
      (orderedLinkDeviation B ({p.1,p.2}:Finset Point):ℝ)≤outgoing p+
      (negativeLinkAllocation B ({p.1,p.2}:Finset Point):ℝ)+
      (BPositiveEdgeResidual B ({p.1,p.2}:Finset Point):ℝ))
    (hpoint : (∑ p∈(orderedPairs (univ : Finset Point)).filter (fun p=>ordPointExcess B p=0),
      outgoing p)≤ ∑ p∈(orderedPairs (univ : Finset Point)).filter (fun p=>0<ordPointExcess B p),J p) :
    (∑ p∈(orderedPairs (univ : Finset Point)).filter (fun p=>ordPointExcess B p=0),
      (orderedLinkDeviation B ({p.1,p.2}:Finset Point):ℝ))≤
      (∑ p∈(orderedPairs (univ : Finset Point)).filter (fun p=>0<ordPointExcess B p),J p)+
      ∑ q : Fin 120×Fin 120,(34+(orderedBlockDev B q:ℝ))*twiceTriR (orderedBlockDev B q) := by
  classical
  let ps := orderedPairs (univ : Finset Point)
  let T := ps.filter (fun p=>ordPointExcess B p=0)
  let edge : Point×Point→ℤ := fun p=>negativeLinkAllocation B ({p.1,p.2}:Finset Point)+
    BPositiveEdgeResidual B ({p.1,p.2}:Finset Point)
  have he_nonneg : ∀ p,0≤edge p := fun p=>add_nonneg
    (negative_link_allocation_nonneg B _) (B_positive_residual_nonneg B _)
  have hsub : T⊆ps := filter_subset _ _
  have hE : (∑ p∈T,edge p)≤∑ p∈ps,edge p :=
    sum_le_sum_of_subset_of_nonneg hsub (fun p _ _=>he_nonneg p)
  have hE' := hE.trans (actual_edge_allocated_global B h hplane)
  have hEr : (∑ p∈T,(edge p:ℝ))≤
      ∑ q : Fin 120×Fin 120,(34+(orderedBlockDev B q:ℝ))*twiceTriR (orderedBlockDev B q) := by
    unfold twiceTriR
    -- Parenthesize multiplication in the same manner as the integer cost.
    simp only [←mul_assoc]
    exact_mod_cast hE'
  have hL : (∑ p∈T,(orderedLinkDeviation B ({p.1,p.2}:Finset Point):ℝ))≤
      ∑ p∈T,(outgoing p+(edge p:ℝ)) := by
    apply sum_le_sum
    intro p hp
    have hh := hlocal p (mem_filter.mp hp).1 (mem_filter.mp hp).2
    simp only [edge,Int.cast_add]
    linarith
  rw [sum_add_distrib] at hL
  exact hL.trans (add_le_add hpoint hEr)

#print axioms actual_charge_allocation_from_outgoing
end DotLean001
