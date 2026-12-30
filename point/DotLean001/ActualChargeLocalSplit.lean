import DotLean001.ActualChargeAggregation
open Finset
open scoped BigOperators
namespace DotLean001
set_option maxRecDepth 4096
set_option linter.constructorNameAsVariable false

-- Sum that must leave each ordered source pair through positive point
-- destinations. Edge-paid and negative tight pairs require none.
noncomputable def requiredPointOutgoing (B : Family b) (S : Finset Point) : ℤ := by
  classical
  exact if (through B S).card=13 ∧ 0≤orderedLinkDeviation B S then
    if actualTightProfile B S∈coreProfiles ∨ actualTightProfile B S∈typeAProfiles then
      orderedLinkDeviation B S
    else if actualTightProfile B S=[9,7,5,1] ∧ ¬hasTightSecondNeighbor B S then 2 else 0
  else 0

theorem required_point_outgoing_nonneg (B : Family b) (S : Finset Point) :
    0≤requiredPointOutgoing B S := by
  classical
  unfold requiredPointOutgoing
  split
  · rename_i he
    split
    · exact he.2
    · split <;> omega
  · omega

theorem actual_local_charge_split (B : Family b) (h : IsCovering B)
    (S : Finset Point) (hs : S.card=2) (ht : (through B S).card=13)
    (hplane : 0≤orderedLinkDeviation B S →
      ∃ e : (↥(through B S)) ≃ PLabel,smallSignatureFamily B S e=planeSet) :
    orderedLinkDeviation B S≤ requiredPointOutgoing B S+
      negativeLinkAllocation B S+BPositiveEdgeResidual B S := by
  classical
  by_cases hd : 0≤orderedLinkDeviation B S
  · obtain ⟨e,hcanon⟩ := hplane hd
    have hocc : ∀ L∈planeSet,∃ z : Point,z∉S ∧ labeledSignature B S e z=L := by
      intro L hL
      have hLm : L∈smallSignatureFamily B S e := hcanon.symm ▸ hL
      obtain ⟨z,hz,he⟩ := mem_image.mp hLm
      exact ⟨z,(mem_sdiff.mp (mem_filter.mp hz).1).2,he⟩
    have hc := actual_canonical_surviving_classes B h S hs ht hd e hocc
    by_cases hca : actualTightProfile B S∈coreProfiles ∨ actualTightProfile B S∈typeAProfiles
    · have hO : requiredPointOutgoing B S=orderedLinkDeviation B S := by
        unfold requiredPointOutgoing
        rw [if_pos ⟨ht,hd⟩,if_pos hca]
      rw [hO]
      have hn := negative_link_allocation_nonneg B S
      have hb := B_positive_residual_nonneg B S
      omega
    · by_cases ho : ordinaryOrSpecialProfile B S
      · have hN : negativeLinkAllocation B S=orderedLinkDeviation B S := by
          unfold negativeLinkAllocation
          rw [if_pos ⟨ht,hd⟩,if_pos ho]
        rw [hN]
        have hP := required_point_outgoing_nonneg B S
        have hB := B_positive_residual_nonneg B S
        omega
      · have hb : actualTightProfile B S=[9,7,5,1] := by
          rcases hc with hC|hA|hOrd|hSpec
          · exact (hca (Or.inl hC)).elim
          · exact (hca (Or.inr hA)).elim
          · exact (ho (Or.inl hOrd)).elim
          · simp only [specialProfiles,List.mem_cons,List.mem_singleton,List.not_mem_nil,or_false] at hSpec
            rcases hSpec with hb|h6|h8
            · exact hb
            · exact (ho (Or.inr (Or.inl h6))).elim
            · exact (ho (Or.inr (Or.inr h8))).elim
        have hD := actual_profile_moment_exact B h S hs ht
        rw [hb] at hD
        change orderedLinkDeviation B S=10 at hD
        have hN : negativeLinkAllocation B S=8 := by
          unfold negativeLinkAllocation
          rw [if_pos ⟨ht,hd⟩,if_neg ho,if_pos hb]
        rw [hN]
        by_cases hn : hasTightSecondNeighbor B S
        · simp [requiredPointOutgoing,BPositiveEdgeResidual,BEdgeResidualEligible,
            hb,ht,hd,hca,hn] <;> omega
        · simp [requiredPointOutgoing,BPositiveEdgeResidual,BEdgeResidualEligible,
            hb,ht,hd,hca,hn] <;> omega
  · have hP := required_point_outgoing_nonneg B S
    have hN := negative_link_allocation_nonneg B S
    have hB := B_positive_residual_nonneg B S
    omega

theorem actual_charge_allocation_from_required (B : Family 120) (h : IsCovering B)
    (hplane : ∀ S : Finset Point, ∀ hs : S.card=2,
      ∀ ht : (through B S).card=13, 0≤orderedLinkDeviation B S →
      ∃ e : (↥(through B S)) ≃ PLabel,smallSignatureFamily B S e=planeSet)
    (J : Point×Point→ℝ)
    (hpoint : (∑ p∈(orderedPairs (univ : Finset Point)).filter (fun p=>ordPointExcess B p=0),
      (requiredPointOutgoing B ({p.1,p.2}:Finset Point):ℝ))≤
      ∑ p∈(orderedPairs (univ : Finset Point)).filter (fun p=>0<ordPointExcess B p),J p) :
    (∑ p∈(orderedPairs (univ : Finset Point)).filter (fun p=>ordPointExcess B p=0),
      (orderedLinkDeviation B ({p.1,p.2}:Finset Point):ℝ))≤
      (∑ p∈(orderedPairs (univ : Finset Point)).filter (fun p=>0<ordPointExcess B p),J p)+
      ∑ q : Fin 120×Fin 120,(34+(orderedBlockDev B q:ℝ))*twiceTriR (orderedBlockDev B q) := by
  classical
  apply actual_charge_allocation_from_outgoing B h hplane
    (fun p=>(requiredPointOutgoing B ({p.1,p.2}:Finset Point):ℝ)) J _ hpoint
  intro p hp hzero
  rcases p with ⟨x,y⟩
  have hne : x≠y := ordered_pair_distinct_generic (univ : Finset Point) (x,y) hp
  let S : Finset Point := {x,y}
  have hs : S.card=2 := by simp [S,hne]
  have ht : (through B S).card=13 := by
    unfold ordPointExcess at hzero
    simp only [Prod.fst,Prod.snd,if_neg hne] at hzero
    change ((through B S).card:ℤ)-13=0 at hzero
    omega
  change (orderedLinkDeviation B S:ℝ)≤(requiredPointOutgoing B S:ℝ)+
    (negativeLinkAllocation B S:ℝ)+(BPositiveEdgeResidual B S:ℝ)
  exact_mod_cast actual_local_charge_split B h S hs ht (hplane S hs ht)

#print axioms actual_charge_allocation_from_required
#print axioms actual_local_charge_split
end DotLean001
